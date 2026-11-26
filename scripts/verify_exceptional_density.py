"""Compare the exceptional pin with the exact complete-plane density."""

from fractions import Fraction
from random import Random


class LogField:
    def __init__(self,p,coeffs):
        self.p = p
        e = len(coeffs)
        q = self.q = p**e
        self.period = q-1
        self.chunk = p**((e+1)//2)

        def digit_add(a,b):
            out,place = 0,1
            while a or b:
                out += (a%p+b%p)%p*place
                a,b,place = a//p,b//p,place*p
            return out

        self.tab = [[digit_add(x,y) for y in range(self.chunk)] for x in range(self.chunk)]
        corrections = [sum(((-i*c)%p)*p**j for j,c in enumerate(coeffs)) for i in range(p)]
        self.logs = [-1]*q
        self.exp = []
        x = 1
        for k in range(q-1):
            assert self.logs[x]==-1 and x!=0
            self.exp.append(x)
            self.logs[x] = k
            x = self.add((p*x)%q,corrections[(p*x)//q])
        assert x==1
        self.tr_basis = []
        for i in range(e):
            x = p**i
            s = 0
            for _ in range(e):
                s = self.add(s,x)
                x = self.pow(x,p)
            assert s<p
            self.tr_basis.append(s)

    def add(self,a,b):
        c = self.chunk
        return self.tab[a%c][b%c]+c*self.tab[a//c][b//c]

    def pow(self,x,n):
        return self.exp[(self.logs[x]*n)%self.period] if x else 0

    def mul(self,x,y):
        return self.exp[(self.logs[x]+self.logs[y])%self.period] if x and y else 0

    def sub(self,x,y):
        return self.add(x,self.mul(self.p-1,y))

    def trace(self,x):
        s = 0
        for c in self.tr_basis:
            s += c*(x%self.p)
            x //= self.p
        return s%self.p


def compare(p,coeffs):
    f = LogField(p,coeffs)
    q,m,r = f.q,f.period,p  # r is the primitive indeterminate.
    assert f.exp[1]==r
    expected = f.trace(r)  # H_1(1)=r.

    def in_mask(x):
        a = f.sub(f.pow(x,2*p-1),f.pow(x,p-1))
        return f.trace(f.add(a,f.mul(r,f.pow(x,2*p-2))))==expected

    bits = bytearray((m+7)//8)
    for i,x in enumerate(f.exp):
        if in_mask(x):
            bits[i//8] |= 1<<(i%8)
    mask = int.from_bytes(bits,"little")
    universe = (1<<m)-1

    def good_scalars(points):
        # Bit i is one exactly when scalar exp[i] sends every point into A.
        common = universe
        for x in points:
            k = f.logs[x]
            assert k>=0
            common &= (mask>>k) | ((mask&((1<<k)-1))<<(m-k))
        return common

    total_nonzero_lines,pinned_lines,blocks = 0,0,0
    support = []
    planes = []
    for z in range(p,q,p):
        digit = z//p
        while not digit%p:
            digit //= p
        if digit%p!=1:
            continue
        # One representative under z -> (z+j)/a, j,a in F_p, a nonzero.
        d = f.mul(f.sub(1,r),f.pow(f.sub(f.pow(z,p),z),-1))
        t = f.add(1,f.mul(z,d))
        line = [f.add(t,f.mul(j,d)) for j in range(p)]
        good = good_scalars(line)
        if q<=3125:
            support.append([f.logs[x] for x in line])
        pinned_lines += good & 1
        total_nonzero_lines += good.bit_count()
        carry,level = good,0
        while carry:
            if level==len(planes):
                planes.append(carry)
                break
            carry,planes[level] = carry & planes[level],carry ^ planes[level]
            level += 1
        blocks += 1
    assert blocks==(q-p)//(p*(p-1))
    zero_lines = good_scalars(range(1,p)).bit_count()//(p-1) if in_mask(0) else 0
    size = mask.bit_count()+int(in_mask(0))
    ordered = p*(p-1)*(total_nonzero_lines+zero_lines)+size
    if q<=3125:
        elements = [x for x in range(q) if in_mask(x)]
        kept = set(elements)
        direct,pin = 0,0
        for d in range(q):
            shifts = [f.mul(j,d) for j in range(1,p)]
            h = f.pow(d,p-1)
            target = f.sub(1,f.mul(r,h))
            for t in elements:
                if all(f.add(t,s) in kept for s in shifts):
                    direct += 1
                    if d and f.sub(f.pow(t,p),f.mul(h,t))==target:
                        pin += 1
        assert direct==ordered and pin==p*(p-1)*pinned_lines
    density = Fraction(ordered,q*q)
    ratio = Fraction(pinned_lines,blocks)/density
    squares,occupied = 0,0
    for i,s in enumerate(planes):
        occupied |= s
        squares += (1<<(2*i))*s.bit_count()
        for j in range(i):
            squares += (1<<(i+j+1))*(s & planes[j]).bit_count()
    mean = Fraction(total_nonzero_lines,m*blocks)
    second_moment = Fraction(squares,m*blocks*blocks)-2*mean*density+density*density
    assert second_moment>=0
    print("q",q,"mask size",size,"pin",pinned_lines,"of",blocks,
          "ambient",ordered,"of",q*q,"ratio",round(float(ratio),5),
          "empty pins",m-occupied.bit_count(),"two-line mean-square",float(second_moment),
          "squared count",squares,flush=True)
    if q<=3125:
        greedy_masks(p,m,support)


def greedy_masks(p,m,lines):
    """Produce a checked finite pair of masks with no matched configuration."""
    rng = Random(20261125+m)
    pins = rng.sample(range(m),m//5)
    incidence = [[] for _ in range(m)]
    edges = []
    for b in pins:
        for line in lines:
            edge = [(x+b)%m for x in line]
            for v in edge:
                incidence[v].append(len(edges))
            edges.append(edge)
    largest = set()
    for _ in range(3):
        order = list(range(m))
        rng.shuffle(order)
        counts = bytearray(len(edges))
        selected = set()
        for x in order:
            if all(counts[i]<p-1 for i in incidence[x]):
                selected.add(x)
                for i in incidence[x]:
                    counts[i] += 1
        if len(selected)>len(largest):
            largest = selected
    assert all(any(x not in largest for x in edge) for edge in edges)
    print("configuration-free fixed masks",m+1,"red",len(largest),
          "blue",len(pins),"tested lines",len(edges),flush=True)


if __name__=="__main__":
    for p,coeffs in [(3,[2,1,0,0,0,0]),(3,[2,1,0,1,0,0,0,0,0,0]),
                     (5,[2,4,0,0,0]),(5,[2,3,0,0,0,0,0]),(5,[3,2,1,0,0,0,0,0])]:
        compare(p,coeffs)
