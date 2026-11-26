"""Exact checks for four characteristic-five charts and a one-chart deletion."""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random


class Field:
    def __init__(self, modulus):
        # Coefficients below the leading term of a monic polynomial over F_5.
        e = len(modulus)
        self.q = q = 5**e
        digits = [tuple((a // (5**i)) % 5 for i in range(e)) for a in range(q)]

        def encode(v):
            return sum((d % 5)*5**i for i,d in enumerate(v))

        def mul(a,b):
            out = [0]*(2*e-1)
            for i,x in enumerate(a):
                for j,y in enumerate(b):
                    out[i+j] += x*y
            for i in range(len(out)-1,e-1,-1):
                for j,z in enumerate(modulus):
                    out[i-e+j] -= out[i]*z
            return encode(out[:e])

        self.plus = [[encode(x+y for x,y in zip(a,b)) for b in digits] for a in digits]
        self.times = [[mul(a,b) for b in digits] for a in digits]
        self.neg = [a.index(0) for a in self.plus]
        assert all(1 in a for a in self.times[1:])
        self.inv = [0]+[a.index(1) for a in self.times[1:]]
        self.sq = [self.times[a][a] for a in range(q)]
        self.four = [self.sq[b] for b in self.sq]
        self.five = [self.times[a][self.four[a]] for a in range(q)]
        self.eta = next(a for a in range(1,q) if a not in self.sq)
        self.hs = []
        assigned = set()
        for h in range(1,q):
            if h not in assigned:
                self.hs.append(h)
                assigned.update(self.times[h][v] for v in self.four if v)
        assert len(self.hs)==4 and len(assigned)==q-1
        self.tr = []
        for a in range(q):
            x,t = a,0
            for _ in range(e):
                t = self.plus[t][x]
                x = self.five[x]
            assert t<5
            self.tr.append(t)

    def sub(self,a,b):
        return self.plus[a][self.neg[b]]

    def norm2(self,a,b):
        return self.sub(self.sq[a],self.times[self.eta][self.sq[b]])


def build(f, labels, omit=None):
    q, add, mul = f.q, f.plus, f.times
    names, rows = {}, []
    for a,b,c in labels:
        output = set()

        def add_point(*name):
            output.add(names.setdefault(name,len(names)))

        for height,C in enumerate((c,add[c][f.norm2(a,b)])):
            for j in (2*height,2*height+1):
                if j!=omit:
                    h = f.hs[j]
                    for t in range(1,q):
                        value = add[add[mul[a][f.five[t]]][mul[mul[h][b]][t]]][C]
                        add_point("public",j,t,value)
            # Rows with fixed height value receive an intersecting, cap-two family.
            for j,t in product(range(2),range(q)):
                value = f.sub(add[b][f.sq[a] if j else 0],mul[t][a])
                add_point("height",height,C,"graph",j,t,value)
            add_point("height",height,C,"slope",a)
            for d in range(q):
                if d!=b:
                    add_point("height",height,C,"pair",a,min(b,d),max(b,d))
        for z in range(4):
            add_point("a marker",a,z)
        for z in range(3):
            add_point("b marker",b,z)
        for t in range(q):
            add_point("b graph",b,t,add[c][mul[a][t]])
        for d in range(q):
            if d!=c:
                add_point("vertical",a,b,min(c,d),max(c,d))
        assert len(output)==12*q+2-(q-1 if omit is not None else 0)
        rows.append(output)
    return rows


def direct(f, all_triples):
    q = f.q
    if all_triples:
        labels = list(product(range(q),repeat=3))
    else:
        rng = Random(25)
        labels = sorted({tuple(rng.randrange(q) for _ in range(3)) for _ in range(130)}
                        | {(1,1,c) for c in range(q)}
                        | {(0,b,1) for b in range(q)}
                        | {(a,0,f.neg[f.norm2(a,0)]) for a in range(q)})
    sets = build(f,labels)
    sizes = Counter(len(a & b) for a,b in combinations(sets,2))
    assert set(sizes)=={3,8}
    if all_triples:
        assert sizes[3]==len(sets)*4*q*(q-1)**2//10
        rows = [sum(1<<v for v in a) for a in sets]
        for a,b,c in combinations(rows,3):
            assert (a & b)!=(a & c) or (a & b)!=(b & c)
    print("direct",q,"rows",len(sets),"width",12*q+2,"pair counts",sorted(sizes.items()),
          "triples",comb(len(sets),3) if all_triples else 0)


def linearized(f):
    q, add, mul = f.q,f.plus,f.times
    # Count all fibres of all difference maps; no trace/root formula is used.
    counts = Counter()
    for a,b in product(range(q), repeat=2):
        if a==b==0:
            continue
        bad = 0
        for h in f.hs:
            freq = Counter(add[mul[a][f.five[t]]][mul[mul[h][b]][t]] for t in range(q))
            profile = tuple(sorted(Counter(freq.values()).items()))
            counts[profile] += 1
            if len(freq)!=q:
                bad += 1
                assert set(freq.values())=={5}
        assert bad==int(a!=0 and b!=0)
    print("all chart difference maps",q,sum(counts.values()),sorted(counts.items()))


def deletion(f, omit):
    q, add, mul = f.q,f.plus,f.times
    dense_height = 1-omit//2
    lone = omit ^ 1
    sign = 1 if dense_height==0 else 4
    u,v = 1,f.neg[f.inv[f.hs[lone]]]
    A = mul[sign][f.norm2(u,v)]
    assert A and f.hs[lone]!=0
    # Lines with (a,b,C_dense)=(t,b0+tv,C0+tw) and w!=0.
    checked = 0
    for b0,C0,w in product(range(q),range(q),range(1,q)):
        base_derivative = mul[2][f.sub(0,mul[f.eta][mul[b0][v]])]
        B = add[w][mul[sign][base_derivative]]
        seen = {}
        for t in range(q):
            a,b = t,add[b0][mul[t][v]]
            C = add[C0][mul[t][w]]
            c = f.sub(C,f.norm2(a,b)) if dense_height else C
            color = f.tr[add[B][mul[2][mul[A][t]]]]
            if color:
                seen.setdefault(color,[]).append((a,b,c))
        for group in seen.values():
            for p,r in combinations(group,2):
                a,b,c = p
                d,e,g = r
                C1 = add[c][f.norm2(a,b)] if lone//2 else c
                C2 = add[g][f.norm2(d,e)] if lone//2 else g
                assert C1!=C2
                assert all(add[add[mul[a][f.five[x]]][mul[mul[f.hs[lone]][b]][x]]][C1]
                           !=add[add[mul[d][f.five[x]]][mul[mul[f.hs[lone]][e]][x]]][C2]
                           for x in range(q))
            checked += comb(len(group),3)
            if checked and len(group)>=3:
                sets = build(f,group[:3],omit=omit)
                first,second,third = sets
                assert first & second == first & third == second & third
                print("deleted chart",q,omit,"sunflower",group[:3],"core",len(first & second))
                return
    assert q==5 and checked==0


def mask_bound():
    maxima = []
    for counts in product(range(3), repeat=4):
        masks = [m for m,n in enumerate(counts) for _ in range(n)]
        if all(a & b != a & c or a & b != b & c for a,b,c in combinations(masks,3)):
            maxima.append(len(masks))
    assert max(maxima)==4
    print("two-point mask maximum",max(maxima))


def fourier_supports(f):
    q, add, mul = f.q, f.plus, f.times
    by_row = Counter()
    for u,v in product(range(1,q),repeat=2):
        h,rho = next((h,t) for h in f.hs for t in range(1,q)
                     if mul[u][f.four[t]]==f.neg[mul[h][v]])
        image = {add[mul[u][f.five[t]]][mul[mul[h][v]][t]] for t in range(q)}
        support = {w for w in range(1,q) if all(f.tr[mul[w][x]]==0 for x in image)}
        check = {w for w in range(1,q) if mul[mul[w][u]][f.five[rho]] in range(1,5)}
        assert support==check and len(support)==4
        for w in support:
            by_row[u,w] += 1
    assert set(by_row.values())=={4} and len(by_row)==(q-1)**2
    print("singular Fourier supports",q,len(by_row),"each size four transversally")


def mate_patterns(f):
    q, add, mul = f.q, f.plus, f.times
    for k in range(4):
        h, other = f.hs[k],f.hs[k^1]
        r = mul[other][f.inv[h]]
        den = f.inv[f.sub(1,r)]
        multiplicities = Counter()
        indep_z = 0
        coset_points = 0
        lam = 5 if q>5 else 1
        for z in range(q):
            P = mul[den][f.sub(f.five[z],mul[r][z])]
            R = mul[den][f.sub(f.five[z],z)]
            adj = mul[lam][R]
            independent = all(add[mul[i][P]][mul[j][adj]]>=5
                              for i,j in product(range(5),repeat=2) if i or j)
            solutions = 0
            for rho in range(1,q):
                t,u = mul[rho][P],mul[rho][R]
                target = f.sub(f.five[t],mul[f.four[rho]][t])
                assert f.sub(f.five[u],mul[mul[r][f.four[rho]]][u])==target
                line = tuple(sorted(add[t][mul[j][rho]] for j in range(5)))
                if 0 not in line:
                    assert u!=0
                    multiplicities[line,u] += 1
                if f.tr[rho]==0 and f.tr[t]==1 and f.tr[mul[lam][u]]==2:
                    assert all(f.tr[x]==1 for x in line)
                    solutions += 1
            if independent:
                indep_z += 1
                assert 125*solutions==q
            coset_points += solutions
        assert all(n==20 for n in multiplicities.values())
        assert len({line for line,u in multiplicities})==len(multiplicities)==(q-1)*(q-5)//20
        if q==125:
            assert indep_z and coset_points
        print("forced mates",q,k,len(multiplicities),"lines",indep_z,
              "independent parameters",coset_points,"trace-coset solutions")


if __name__=="__main__":
    mask_bound()
    for modulus in ([0],[2,0],[1,1,0]):
        f = Field(modulus)
        linearized(f)
        mate_patterns(f)
        if f.q<=25:
            fourier_supports(f)
            direct(f,all_triples=(f.q==5))
        if f.q==25:
            for omit in range(4):
                deletion(f,omit)
