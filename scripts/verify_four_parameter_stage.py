"""Check the four-parameter construction and the total kernel dimension."""

from collections import Counter
from itertools import combinations, product
from random import Random


def kernel_check(extension):
    p = 7
    q = p**(1+int(extension))

    def plus(x,y):
        return (x%p+y%p)%p + p*((x//p+y//p)%p)

    def times(x,y):
        a,b,c,d = x%p,x//p,y%p,y//p
        return (a*c-b*d)%p + p*((a*d+b*c)%p)  # X squared equals -1.

    def power(x,n):
        result = 1
        while n:
            if n%2:
                result = times(result,x)
            n //= 2
            x = times(x,x)
        return result

    modes = {}
    for h in range(1,q):
        modes.setdefault(power(h,(q-1)//(p-1)),h)
    assert len(modes)==6
    terms = []
    for h in list(modes.values())[:5]:
        terms.append([(t,times(h,power(t,p)),times(power(h,p+1),power(t,p*p)))
                      for t in range(q)])
    mult = [[times(x,y) for y in range(q)] for x in range(q)]
    add = [[plus(x,y) for y in range(q)] for x in range(q)]
    histogram = Counter()
    for lead in range(3):
        for tail in product(range(q),repeat=2-lead):
            a,b,c = (0,)*lead+(1,)+tail
            nullities = []
            for table in terms:
                zeros = sum(add[add[mult[a][x]][mult[b][y]]][mult[c][z]]==0 for x,y,z in table)
                nullities.append({1:0,p:1,p*p:2}[zeros])
            budget = sum(nullities)
            assert budget<=2 and nullities.count(0)>=3
            histogram[budget] += 1
    print("three leading coefficients",q,"projective directions by total nullity",sorted(histogram.items()))


def symbols(label):
    p = 7
    s = len(label)-1
    if s==1:
        a,b = label
        for j,t in product(range(2),range(p)):
            yield ("base graph",j,t,(b+j*a*a-t*a)%p)
        yield ("base marker",a)
        for v in range(p):
            if v!=b:
                yield ("base pair",a,min(v,b),max(v,b))
        return
    vec,c = label[:-1],label[-1]
    heights = [0]
    for i in range(0,s,2):
        b = vec[i+1] if i+1<s else 0
        heights.append((vec[i]**2-3*b*b)%p)  # 3 is a nonsquare mod 7.
    for i,height in enumerate(heights):
        value = (c+height)%p
        for h in range(1,2*s):
            # Over the prime field Frobenius fixes t and the norm coefficient is h**j.
            slope = sum(x*h**j for j,x in enumerate(vec))%p
            for t in range(1,p):
                yield ("public",i,h,t,(value+t*slope)%p)
        for point in symbols(vec):
            yield ("height fibre",i,value,point)
    for d in range(p):
        if d!=c:
            yield ("vertical",vec,min(c,d),max(c,d))


def direct():
    rng = Random(20261125)
    labels = set(rng.sample(list(product(range(7),repeat=4)),65))
    labels.update((1,2,3,c) for c in range(7))
    labels.update((a,b,1,0) for a,b in product(range(4),repeat=2))
    rows = [set(symbols(label)) for label in sorted(labels)]
    assert all(len(row)==348 for row in rows)
    pairs = {(i,j):rows[i] & rows[j] for i,j in combinations(range(len(rows)),2)}
    sizes = [len(pair) for pair in pairs.values()]
    assert min(sizes)==1 and max(sizes)<=225
    triples = 0
    for i,j,l in combinations(range(len(rows)),3):
        assert pairs[i,j]!=pairs[i,l] or pairs[i,j]!=pairs[j,l]
        triples += 1
    print("four-parameter rows",len(rows),"width",348,"pairs",len(pairs),
          "observed range",min(sizes),max(sizes),"triples",triples)


if __name__=="__main__":
    kernel_check(False)
    kernel_check(True)
    direct()
