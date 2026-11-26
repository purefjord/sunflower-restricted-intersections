"""Finite checks for canonical point-link partitions. Uses only the standard library."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random


def charts(q):
    labels = list(product(range(q), repeat=2))
    symbols, rows = {}, []
    for b, c in labels:
        points = [(h, s, t, (c+h*b*b-t*b) % q)
                  for h, s in product(range(2), repeat=2) for t in range(q)]
        points += [("pair", b, min(c, d), max(c, d)) for d in range(q) if c != d]
        bits = 0
        for x in points:
            bits |= 1 << symbols.setdefault(x, len(symbols))
        assert bits.bit_count() == 5*q-1
        rows.append(bits)
    classes = {1: set(), 4: set()}
    for i, j in combinations(range(len(rows)), 2):
        common = (rows[i] & rows[j]).bit_count()
        assert common == (1 if labels[i][0] == labels[j][0] else 4)
        classes[common].add((i, j))
    for A, B, C in combinations(rows, 3):
        assert A & B != A & C or A & B != B & C
    images = {1: set(), 4: set()}
    for alpha in range(1, q):
        for beta, gamma, delta in product(range(q), repeat=3):
            def image(b, c):
                return ((alpha*b+beta) % q)*q + (alpha*alpha*c+gamma*b+delta) % q
            first = image(0, 0)
            for overlap, last in ((1, image(0, 1)), (4, image(1, 0))):
                images[overlap].add(tuple(sorted((first, last))))
    assert images == classes
    print("symmetric family", q, len(rows), 5*q-1, len(classes[1]), len(classes[4]),
          comb(len(rows), 3))


def tournament(q):
    squares = {i*i % q for i in range(1, q)}
    assert len(squares) == (q-1)//2 and q-1 not in squares
    frequency = Counter()
    with_sink = 0
    for Q in combinations(range(q), 4):
        sinks = [x for x in Q if all(y == x or (x-y) % q in squares for y in Q)]
        assert len(sinks) <= 1
        if sinks:
            frequency.update(combinations(Q, 2))
            with_sink += 1
    assert len(frequency) == comb(q, 2) and len(set(frequency.values())) == 1
    prob = F(with_sink, comb(q, 4))
    assert prob == F(q-5, 2*(q-2))
    print("tournament", q, with_sink, comb(q, 4), prob, next(iter(frequency.values())))


def spectral_and_rank():
    # The regular three-class kernel has edge weight 1/2 off the diagonal classes.
    def cycle(t):
        closed = sum(all(path[i] != path[(i+1) % t] for i in range(t))
                     for path in product(range(3), repeat=t))
        return F(closed, 6**t)
    assert (cycle(3), cycle(4)) == (F(1, 36), F(1, 72))
    # A balanced blow-up of a Graham-Pollak partition attains the defect bound.
    for c, m in ((3, 5), (5, 7), (7, 2)):
        n, h = c*m, c-1
        masks = [(set(range(j*m, (j+1)*m)), set(range((j+1)*m, n)))
                 for j in range(c-1)]
        error = 2*sum((1-sum((i in A and j in B) or (j in A and i in B)
                             for A, B in masks))**2 for i, j in combinations(range(n), 2))
        assert (error+n)*(h+1) == n*n
    print("spectral extremizer and rank defect", cycle(3), cycle(4))


def projective_planes():
    q = 3
    def projective(v):
        pivot = next(t for t in v if t)
        inv = pow(pivot, -1, q)
        return tuple(t*inv % q for t in v)
    points = sorted({projective(v) for v in product(range(q), repeat=4) if any(v)})
    index = {v: i for i, v in enumerate(points)}
    lines = set()
    for u, v in combinations(points, 2):
        span = {projective(tuple((a*x+b*y) % q for x, y in zip(u, v)))
                for a, b in product(range(q), repeat=2) if a or b}
        assert len(span) == q+1
        lines.add(sum(1 << index[w] for w in span))
    lines = sorted(lines)
    adjacency = [sum(1 << j for j, other in enumerate(lines) if a & other == 0)
                 for a in lines]
    assert len(lines) == 130 and all(a.bit_count() == 81 for a in adjacency)
    common = [(adjacency[i] & adjacency[j]).bit_count()
              for i, j in combinations(range(len(lines)), 2) if not lines[i] & lines[j]]
    assert set(common) == {48}
    local_ordered = 2*sum(common)
    singleton_triples = 121*local_ordered//6
    four_triples = 1210*comb(13, 3)
    print("planes in PG(4,3)", local_ordered, singleton_triples, four_triples)


def two_bit_laws():
    cases = 0
    patterns = list(product((-1, 1), repeat=2))
    for counts in product(range(13), repeat=4):
        n = sum(counts)
        if not 1 <= n <= 12:
            continue
        a = F(sum(z*x for z, (x, y) in zip(counts, patterns)), n)
        b = F(sum(z*y for z, (x, y) in zip(counts, patterns)), n)
        c = F(sum(z*x*y for z, (x, y) in zip(counts, patterns)), n)
        s, t = sorted((abs(a), abs(b)), reverse=True)
        double = F(2*(counts[0]*counts[3]+counts[1]*counts[2]), n*n)
        assert 4*double == 1-a*a-b*b+c*c
        assert s+t <= 1+abs(c)
        assert a*a+b*b <= s+abs(c)
        assert t <= 1-s+abs(c)
        cases += 1
    print("exact two-bit distributions", cases)


def triple_parities():
    rng = Random(418)
    rows = [{x: rng.choice((-1, 1)) for x in range(13) if rng.randrange(3)}
            for unused in range(21)]
    totals = []
    for t in range(1, 6):
        counts = {}
        for row in rows:
            for T in combinations(sorted(row), t):
                parity = sum(row[x] == -1 for x in T) % 2
                counts.setdefault(T, [0, 0])[parity] += 1
        owners = sum(a*b for a, b in counts.values())
        direct = 0
        for A, B in combinations(rows, 2):
            joint = A.keys() & B.keys()
            num = sum(A[x] != B[x] for x in joint)
            direct += sum(comb(num, j)*comb(len(joint)-num, t-j)
                          for j in range(1, t+1, 2))
        assert direct == owners
        all_pairs = sum(comb(a+b, 2) for a, b in counts.values())
        private_odd = sum(a == b == 1 for a, b in counts.values())
        assert private_odd >= 3*owners-2*all_pairs
        totals.append(owners)
    print("exact subset parity counts", totals)


def four_tournaments():
    edges = list(combinations(range(4), 2))
    types = Counter()
    for directions in product((0, 1), repeat=6):
        arcs = {(a, b) if bit else (b, a) for (a, b), bit in zip(edges, directions)}
        def sink(Q):
            return next((x for x in Q if all(y == x or (y, x) in arcs for y in Q)), None)
        top = sink(range(4))
        if top is None:
            types["no sink"] += 1
            continue
        cyclic = sink([x for x in range(4) if x != top]) is None
        total = sum(sink(T) is not None for T in combinations(range(4), 3))
        marked = sum(sink(T) == top for T in combinations(range(4), 3))
        assert total == 4-int(cyclic) and marked == 3
        types["cyclic remainder" if cyclic else "transitive"] += 1
    assert types == {"no sink": 32, "cyclic remainder": 8, "transitive": 24}
    print("four-vertex tournaments", dict(types))


if __name__ == "__main__":
    for prime in (3, 7, 11):
        charts(prime)
    for prime in (7, 11, 19, 43):
        tournament(prime)
    spectral_and_rank()
    projective_planes()
    two_bit_laws()
    triple_parities()
    four_tournaments()
