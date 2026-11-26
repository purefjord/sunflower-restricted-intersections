"""Direct checks of the signed two-sided point link, using Python's standard library."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb


class Field:
    def __init__(self, p, lower):
        # The modulus is X**len(lower) + sum(lower[i] * X**i).
        degree = len(lower)
        q = p**degree
        self.q = q
        digits = [tuple((x // p**i) % p for i in range(degree)) for x in range(q)]

        def encode(coefficients):
            return sum((u % p) * p**i for i, u in enumerate(coefficients))

        def multiply(a, b):
            result = [0] * (2*degree - 1)
            for i, u in enumerate(a):
                for j, v in enumerate(b):
                    result[i+j] += u*v
            for i in range(2*degree-2, degree-1, -1):
                for j, coefficient in enumerate(lower):
                    result[i-degree+j] -= result[i]*coefficient
            return encode(result[:degree])

        self.add = [[encode(u+v for u, v in zip(a,b)) for b in digits] for a in digits]
        self.mul = [[multiply(a,b) for b in digits] for a in digits]
        assert all(1 in self.mul[x] for x in range(1,q))
        self.neg = [row.index(0) for row in self.add]
        self.square = [self.mul[x][x] for x in range(q)]
        self.cube = [self.mul[x][self.square[x]] for x in range(q)]
        self.trace = []
        for x in range(q):
            t, total = x, 0
            for _ in range(degree):
                total = self.add[total][t]
                t = self.square[t] if p == 2 else self.cube[t]
            assert total < p
            self.trace.append(total)


def check(q, slope_count=None, enumerate_rows=False, two_roots=False):
    f_mod = {3:[0],9:[1,0],27:[1,2,0],81:[2,1,0,0]}
    g_mod = {3:[1,1],9:[1,1,0,0],27:[1,0,1,0,0],81:[1,1,0,0,0,0,0]}
    f, g = Field(3, f_mod[q]), Field(2, g_mod[q])
    squares = set(f.square) - {0}
    slopes = sorted(squares)
    if slope_count is not None:
        slopes = slopes[:slope_count]
    s, Q = len(slopes), g.q
    m, width = q*s, 2*q+2*Q+2
    lam = g.trace.index(1)
    root = [g.square.index(x) for x in range(Q)]
    directions = [slopes]
    if two_roots:
        directions.append(sorted(set(range(1,q))-squares)[:s])
    labels = [(color,side,b,c) for color,bs in enumerate(directions)
              for side,b,c in product(range(2),bs,range(q))]
    pt = {}

    def point(name):
        return pt.setdefault(name, len(pt))

    roots = [point(("root",color)) for color in range(len(directions))]
    rows, negative, pool = [], [], set()
    for color, side, b, c in labels:
        x = roots[color]
        row, minus = {x}, {x} if side else set()
        for t in range(q):
            inp = f.cube[t] if side else t
            z = point(("grid",t,f.add[f.mul[b][inp]][c]))
            row.add(z)
            pool.add(z)
            if color:
                minus.add(z)
        for h, t in product(range(2), range(Q)):
            v = c ^ g.mul[b][t] ^ (root[b] if h else 0)
            z = point(("binary",color,side,h,t,v))
            row.add(z)
            if g.trace[g.mul[lam][g.mul[b][g.square[t]]]]:
                minus.add(z)
        for marker in (0,1):
            row.add(point(("direction",color,side,b,marker)))
        for d in range(q):
            if d != c:
                z = point(("pair",color,side,b,min(c,d),max(c,d)))
                row.add(z)
                if c>d:
                    minus.add(z)
        assert len(row) == width
        rows.append(row)
        negative.append(minus)

    n = len(rows)
    assert n==2*m*len(directions) and len(pool)==q*q
    # The group labels b,c are used only to generate sets. Intersections below
    # are calculated directly from point identifiers.
    witnesses = [set() for _ in rows]
    degrees = [0] * n
    four_degrees = [0] * n
    core_counts = Counter()
    cross_matrix = [[0]*m for _ in range(m)] if q==9 else None
    pair_count = Counter()
    masks = [] if enumerate_rows else None
    for i, row in enumerate(rows):
        if enumerate_rows:
            masks.append(sum(1 << v for v in row))
        for j in range(i):
            common = row & rows[j]
            conflicts = {v for v in common if (v in negative[i]) != (v in negative[j])}
            assert len(conflicts)==1 and len(common) in (1,4)
            if labels[i][0]!=labels[j][0]:
                assert len(common)==1 and common <= pool
                pair_count["different roots",1] += 1
                continue
            x = roots[labels[i][0]]
            across = labels[i][1]!=labels[j][1]
            pair_count[across,len(common)] += 1
            if len(common)==4:
                four_degrees[i] += 1
                four_degrees[j] += 1
                if q==9:
                    core_counts.update(combinations(sorted(common),2))
            if across:
                assert conflicts=={x}
                if len(common)==4:
                    a = common - {x}
                    assert a <= pool
                    if cross_matrix is not None and labels[i][0]==0:
                        cross_matrix[j][i-m] = 1
                    degrees[i] += 1
                    degrees[j] += 1
                    for uv in combinations(sorted(a),2):
                        for l in (i,j):
                            assert uv not in witnesses[l]
                            witnesses[l].add(uv)
            else:
                assert len(common)==4 and len(common & pool)<=1
    assert pair_count[True,4]==len(directions)*m*m//3
    assert pair_count[False,4]==len(directions)*m*(m-1)
    assert pair_count["different roots",1]==(4*m*m if two_roots else 0)
    assert all(v==4*m//3-1 for v in four_degrees)
    assert all(d==m//3 for d in degrees)
    assert all(len(pairs)==m for pairs in witnesses)
    if 2*s==q-1:
        assert all(len(pairs)==comb(len(row & pool),2) for row,pairs in zip(rows,witnesses))
    if enumerate_rows:
        for a,b,c in combinations(masks,3):
            assert (a & b)!=(a & c) or (a & b)!=(b & c)
    if q==9:
        owners = Counter()
        for row in rows:
            owners.update(combinations(sorted(row),2))
        assert all(core_counts[pair]==comb(v,2) for pair,v in owners.items())
        assert max(core_counts.values())==comb(q,2)
        centered = [[3*v-1 for v in row] for row in cross_matrix]
        def dot(a,b):
            return sum(u*v for u,v in zip(a,b))
        gram = [[dot(a,b) for b in centered] for a in centered]
        for g_row,c_row in zip(gram,centered):
            assert [dot(g_row,col) for col in zip(*centered)]==[q*q*x for x in c_row]
        for x,z in product(roots,pool):
            owners_here = [i for i,row in enumerate(rows) if x in row and z in row]
            assert len(owners_here)==2*s
            endpoint_degree, cross_edges = Counter(), []
            for i,j in combinations(owners_here,2):
                edge = (rows[i] & rows[j])-{x,z}
                assert len(edge)==2
                endpoint_degree.update(edge)
                if labels[i][1]!=labels[j][1]:
                    cross_edges.append(edge)
            assert len(cross_edges)==s*s
            assert all(endpoint_degree[v]==1 for edge in cross_edges for v in edge)
    # For every slope pair, find its Fourier support by integer sums over the
    # set of actual intercept differences giving intersections on the grid.
    support = Counter()
    for b,d in product(slopes,repeat=2):
        image = {f.add[f.mul[d][f.cube[t]]][f.neg[f.mul[b][t]]] for t in range(q)}
        assert len(image)==q//3
        modes = []
        for w in range(1,q):
            counts = Counter(f.trace[f.mul[w][c]] for c in image)
            if counts[0]==len(image):
                modes.append(w)
            else:
                assert counts[0]==counts[1]==counts[2]
        assert len(modes)==2
        for w in modes:
            support["row",w,b] += 1
            support["col",w,d] += 1
    assert max(support.values())==1
    if 2*s==q-1:
        assert len(support)==2*s*(q-1)
    print(f"q={q}, Q={Q}, slopes={s}, roots={len(directions)}, rows={n}, width={width}, "
          f"pairs={comb(n,2)}, singleton={pair_count[True,1]+pair_count['different roots',1]}, "
          f"four_across={pair_count[True,4]}, four_within={pair_count[False,4]}, "
          f"private_through_root_per_row={m}, Fourier_norm={q//3}, "
          f"triples_checked={comb(n,3) if enumerate_rows else 0}")


def projective_marginals(d):
    # Enumerate PG(d,3) lines independently by normalizing nonzero vectors.
    def norm(a):
        first = next(v for v in a if v)
        return tuple(first*v % 3 for v in a)
    points = {norm(v) for v in product(range(3),repeat=d+1) if any(v)}
    lines = set()
    for a,b in combinations(points,2):
        other = [norm(tuple((u+j*v)%3 for u,v in zip(a,b))) for j in (1,2)]
        lines.add(frozenset([a,b]+other))
    assert all(len(line)==4 for line in lines)
    assert len(lines)*6==comb(len(points),2)
    plane = {a for a in points if a[0]==0}
    spectrum = Counter(len(line & plane) for line in lines)
    assert set(spectrum) == {1,4}
    assert 6*spectrum[4]==comb(len(plane),2)
    # Choose a uniform point with probability 2/3, a uniform line with 1/3.
    error = (Fraction(2,3)*Fraction(len(points-plane),len(points))
             + Fraction(spectrum[4],len(lines)))
    print(f"PG({d},3): points={len(points)}, hyperplane={len(plane)}, "
          f"lines_meeting_once={spectrum[1]}, contained={spectrum[4]}, mean_error={error}")


def scalar_checks():
    # The lower envelope follows from two analytic inequalities in the note.
    for k in range(201):
        h = Fraction(k,100)
        e = max(h*h/4,(2*h-1)/3)
        assert 1-h+2*e>=Fraction(5,9)
    h = Fraction(2,3)
    assert 1-h+2*max(h*h/4,(2*h-1)/3)==Fraction(5,9)
    # Direct finite form of the factorial-moment identity, including diagonals.
    parent = [{0,1,2,3},{1,2,3},{0,1,2},{0,1},{2,3}]
    for mask in range(1 << 9):
        selected = [{x for x in row if mask >> ((3*i+x)%9) & 1}
                    for i,row in enumerate(parent)]
        n = len(selected)
        p = [Fraction(sum(x in row for row in selected),n) for x in range(4)]
        h = sum(x*x for x in p)
        d = [sum(p[x] for x in row) for row in selected]
        var = sum((v-h)**2 for v in d)/n
        cov = sum((Fraction(sum(x in r and y in r for r in selected),n)-p[x]*p[y])**2
                  for x,y in product(range(4),repeat=2) if x!=y)
        z = [len(a & b) for a,b in product(selected,repeat=2)]
        assert Fraction(sum(u*(u-1) for u in z),n*n)==(
            h*h+2*var+cov-2*sum(u**3 for u in p)+sum(u**4 for u in p))
    print("Verified the projected covariance identity on 512 incidence masks.")


def intersection_labels():
    points = list(range(1,16))
    forbidden = [sum(1 << (v-1) for v in (a,b,c))
                 for a,b,c in combinations(points,3) if (a & b)==(b & c)==(a & c)]
    checked = 0
    for mask in range(1,1 << 15):
        if any(mask & triple == triple for triple in forbidden):
            continue
        selected = [v for v in points if mask & (1 << (v-1))]
        labels = {a & b for a,b in combinations(selected,2)}
        assert len(labels)>=len(selected)-1
        k = max(a.bit_count() for a in selected)
        t = max(1,max(sum((a & z)==z for a in selected)
                      for z in points if z.bit_count()==2))
        s = min((v.bit_count() for v in labels if v.bit_count()>=2), default=2)
        assert (len(selected)-4*k)*(s-1)<=4*k*(k-1)*(t-1)
        checked += 1
    print(f"Verified both cap-free finite counts on {checked} nonempty sunflower-free "
          "families on a four-point ground set with nonempty rows.")


if __name__ == "__main__":
    check(3, enumerate_rows=True)
    check(9, enumerate_rows=True)
    check(27)
    check(27, slope_count=5)
    check(9, enumerate_rows=True, two_roots=True)
    check(27, two_roots=True)
    for dimension in (2,3,4,5):
        projective_marginals(dimension)
    scalar_checks()
    intersection_labels()
