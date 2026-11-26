"""Exact finite checks for pointwise and averaged forced-mate identities."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random


class Field:
    def __init__(self, p, modulus):
        e = len(modulus)
        self.p, self.q = p, p**e
        self.all = range(self.q)
        digits = [tuple(x//p**i % p for i in range(e)) for x in self.all]

        def pack(values):
            return sum((v % p) * p**i for i,v in enumerate(values))

        def multiply(a,b):
            seq = [0]*(2*e-1)
            for i,x in enumerate(a):
                for j,y in enumerate(b):
                    seq[i+j] += x*y
            for i in range(2*e-2,e-1,-1):
                for j,c in enumerate(modulus):
                    seq[i-e+j] -= seq[i]*c
            return pack(seq[:e])

        self.add = [[pack(a+b for a,b in zip(x,y)) for y in digits] for x in digits]
        self.mul = [[multiply(x,y) for y in digits] for x in digits]
        self.neg = [row.index(0) for row in self.add]
        self.inv = [0]+[row.index(1) for row in self.mul[1:]]
        self.frob = [self.power(x,p) for x in self.all]
        self.tr = []
        for x in self.all:
            s,y = 0,x
            for _ in range(e):
                s,y = self.add[s][y],self.frob[y]
            assert s<p
            self.tr.append(s)

    def sub(self,a,b):
        return self.add[a][self.neg[b]]

    def power(self,x,e):
        y = 1
        while e:
            if e%2:
                y = self.mul[y][x]
            x = self.mul[x][x]
            e //= 2
        return y


def rank(f, rows):
    pivots = {}
    for values in rows:
        v = values[:]
        for i in sorted(pivots):
            c = v[i]
            if c:
                v = [f.sub(x,f.mul[c][y]) for x,y in zip(v,pivots[i])]
        i = next((i for i,x in enumerate(v) if x),None)
        if i is not None:
            pivots[i] = [f.mul[f.inv[v[i]]][x] for x in v]
    return len(pivots)


def polynomial_checks(f,r,patterns):
    p,q,add,mul = f.p,f.q,f.add,f.mul
    if q<=p*p+p:
        return
    resonances = []
    for u in range(1,q):
        values = []
        for line in patterns[u]:
            d = f.sub(line[1],line[0])
            total = 0
            for x in line:
                term = add[f.sub(f.power(x,2*p-1),f.power(x,p-1))][mul[r][f.power(x,2*p-2)]]
                total = add[total][term]
            ratio = f.power(d,p-1)
            predicted = add[mul[f.sub(1,f.frob[u])][ratio]][mul[mul[r][f.sub(u,1)]][f.mul[ratio][ratio]]]
            assert total==predicted
            values.append(total)
        if not any(values):
            resonances.append(u)
    assert resonances==[1]
    for D in [p-1,p]:
        mons = [(i,j) for i in range(D+1) for j in range(D+1-i)]
        rows = []
        for z in range(p,q):
            d = mul[f.sub(1,r)][f.inv[f.sub(f.frob[z],z)]]
            t = add[1][mul[z][d]]
            rows.append([mul[f.power(t,i)][f.power(d,j)] for i,j in mons])
        assert rank(f,rows)==len(mons)-int(D==p)
    print("degree checks",q,"first planar relation",p,"univariate resonance",2*p-1,
          "unique field-sum resonance",resonances)


def cube_check(f,r,K,w,rng):
    p,q,add,mul = f.p,f.q,f.add,f.mul
    offsets, signs = [0], [1]
    for h in rng.sample(range(1,q),p):
        offsets += [add[s][h] for s in offsets]
        signs += [f.neg[s] for s in signs]
    if len(set(offsets))!=len(offsets):
        return None
    zeros = 0
    for d in f.all:
        denominators = [add[d][s] for s in offsets]
        if 0 in denominators:
            continue
        S,R,frequency = 0,0,0
        for sign,s,y in zip(signs,offsets,denominators):
            factor = mul[sign][f.inv[y]]
            S = add[S][factor]
            R = add[R][mul[factor][K[s]]]
            frequency = add[frequency][mul[factor][K[y]]]
        assert frequency==add[mul[K[d]][S]][R]
        if not frequency:
            zeros += 1
            if S:
                candidate = mul[f.neg[R]][f.inv[S]]
                Y = add[mul[w][d]][mul[r][mul[f.sub(mul[w][d],candidate)][f.inv[f.sub(1,r)]]]]
                assert f.sub(Y,mul[r][f.frob[Y]])==mul[w][d]
    return zeros


def verify(f, all_ratios):
    p,q,add,mul = f.p,f.q,f.add,f.mul
    nonzero = range(1,q)
    powers = [f.power(x,p-1) for x in f.all]
    ratios = [x for x in nonzero if x not in powers]
    rng = Random(q)
    for r in ratios if all_ratios else ratios[:1]:
        directions = {}
        for d in nonzero:
            directions.setdefault(powers[d],d)
        maps = {}
        for a,d in directions.items():
            perm = {f.sub(f.frob[u],mul[mul[r][a]][u]):u for u in f.all}
            assert len(perm)==q
            maps[a] = [perm[f.sub(f.frob[t],mul[a][t])] for t in f.all]
        for left,right in combinations(maps.values(),2):
            assert len({f.sub(x,y) for x,y in zip(left,right)})==q
        for row in maps.values():
            assert len({f.sub(x,t) for t,x in enumerate(row)})==q

        patterns = defaultdict(dict)
        for a,d in directions.items():
            for t,mate in enumerate(maps[a]):
                line = tuple(sorted(add[t][mul[j][d]] for j in range(p)))
                assert patterns[mate].setdefault(line,a)==a
        assert len(patterns[0])==(q-1)//(p-1)
        for u in nonzero:
            lines = patterns[u]
            assert len(lines)==(q-p)//(p*(p-1))
            assert len({x for line in lines for x in line})==p*len(lines)
            trials = Counter()
            for z in range(p,q):
                d = mul[mul[u][f.sub(1,r)]][f.inv[f.sub(f.frob[z],z)]]
                t = add[u][mul[z][d]]
                line = tuple(sorted(add[t][mul[j][d]] for j in range(p)))
                assert lines[line]==powers[d] and maps[powers[d]][t]==u
                trials[line] += 1
            assert set(trials.values())=={p*(p-1)} and len(trials)==len(lines)

        # The additive adjoint is derived by inverting the trace-dual equation.
        dual_preimage = {f.sub(y,mul[r][f.frob[y]]):y for y in f.all}
        assert len(dual_preimage)==q
        for w in nonzero:
            K = [f.sub(mul[w][d],mul[f.sub(1,r)][f.frob[dual_preimage[mul[w][d]]]])
                 for d in f.all]
            for a,d in directions.items():
                frequency = mul[K[d]][f.inv[d]]
                assert all(f.tr[mul[w][u]]==f.tr[mul[frequency][t]]
                           for t,u in enumerate(maps[a]))
            for _ in range(8):
                x,y = rng.randrange(q),rng.randrange(q)
                assert K[add[x][y]]==add[K[x]][K[y]]
            if w==1 and r==ratios[0] and q in (27,125):
                result = []
                while len(result)<10:
                    count = cube_check(f,r,K,w,rng)
                    if count is not None:
                        result.append(count)
                print("distinct-shift cubes",q,len(result),"zero-frequency range",min(result),max(result))

        if q<=27:
            A = {t for t in f.all if rng.random()<0.77}
            B = {t for t in f.all if rng.random()<0.47}
            chosen = [(u,a) for u,lines in patterns.items() for line,a in lines.items()
                      if set(line)<=A]
            by_dir = Counter(a for u,a in chosen)
            counts = []
            diagonal = []
            for shift in f.all:
                moved = [add[u][maps[a][shift]] for u,a in chosen]
                for offset in f.all:
                    count = sum(f.sub(u,offset) in B for u in moved)
                    counts.append(count)
                    if shift==offset:
                        diagonal.append(count)
            n = len(chosen)
            assert sum(counts)==q*len(B)*n and sum(diagonal)==len(B)*n
            # Same-direction line pairs give the only possible covariance.
            centered = sum((q*x-n*len(B))**2 for x in counts)
            assert centered <= q*q*len(B)*(q-len(B))*sum(v*v for v in by_dir.values())
        if p==3 and q==9 and r==ratios[0]:
            edges = {u:next(iter(lines)) for u,lines in patterns.items() if u}
            assert all(len(lines)==1 for u,lines in patterns.items() if u)
            for u,edge in edges.items():
                largest = max(mask.bit_count() for mask in range(1<<q)
                              if any(not (mask>>v & 1) for v in edge))
                assert largest==q-len(patterns[u])
        if r==ratios[0]:
            polynomial_checks(f,r,patterns)
            # Actual pinned counts for a nonlinear trace mask; values may fluctuate.
            A = {t for t in f.all if f.tr[f.power(t,p-1)]!=1}
            data = [sum(set(line)<=A for line in patterns[u]) for u in nonzero]
            print("q",q,"p",p,"directions",len(maps),"lines per nonzero pin",
                  len(patterns[1]),"trace-mask size",len(A),"pinned line range",min(data),max(data))
    print("ratios checked",q,len(ratios) if all_ratios else 1)


if __name__=="__main__":
    for p,modulus,all_ratios in [(3,[1,0],True),(5,[2,0],True),
                                 (3,[1,2,0],True),(5,[1,1,0],False)]:
        verify(Field(p,modulus),all_ratios)
