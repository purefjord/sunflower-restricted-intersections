from fractions import Fraction as F
from itertools import combinations, permutations, product
import numpy as np

class Field:
    def __init__(self, q):
        mod = {3: [0], 9: [1, 0], 27: [1, 2, 0]}[q]
        self.q = q
        degree = len(mod)
        vectors = [[x // 3**i % 3 for i in range(degree)] for x in range(q)]

        def number(digits):
            return sum((v % 3) * 3**i for i, v in enumerate(digits[:degree]))

        add, mul = [], []
        for a in vectors:
            add.append([number([x+y for x, y in zip(a, b)]) for b in vectors])
            row = []
            for b in vectors:
                poly = [0]*(2*degree-1)
                for i, x in enumerate(a):
                    for j, y in enumerate(b):
                        poly[i+j] += x*y
                for i in range(len(poly)-1, degree-1, -1):
                    for j, c in enumerate(mod):
                        poly[i-degree+j] -= poly[i]*c
                row.append(number(poly))
            mul.append(row)
        self.add, self.mul = np.array(add), np.array(mul)
        self.neg = np.array([row.index(0) for row in add])
        self.inv = np.array([0]+[row.index(1) for row in mul[1:]])
        self.cube = np.array([mul[mul[x][x]][x] for x in range(q)])
        self.eta = next(i for i in range(1, q) if i not in {mul[x][x] for x in range(q)})
        self.trace = np.zeros(q, dtype=int)
        power = np.arange(q)
        for _ in range(degree):
            self.trace = self.add[self.trace, power]
            power = self.cube[power]
        assert np.all(self.trace < 3)

    def sub(self, a, b):
        return self.add[a, self.neg[b]]

    def div(self, a, b):
        return self.mul[a, self.inv[b]]


def chart(q):
    f = Field(q)
    t = np.arange(q)
    leads = np.array(list(product(t, repeat=2)))
    a, b = leads.T
    base = f.add[f.mul[a[:, None], f.cube], f.mul[b[:, None], t]]
    # One root of the linearized difference is equivalent to bijectivity.
    D = (np.sum(base[:, None, :] == base[None, :, :], axis=2) == 1).astype(np.int64)
    g = (q + 3) // 2
    H = D + g * np.eye(q*q, dtype=np.int64)
    assert np.all(D.sum(axis=1) == g*(q-1))
    assert np.array_equal(H @ H, q*H + g*(g-1))
    if q == 27:
        rng = np.random.default_rng(27)
        ids = rng.choice(q**3, 601, replace=False)
    else:
        ids = np.arange(q**3)
    lead, ci = ids // q, ids % q
    values = f.add[base[lead], ci[:, None]]
    X = np.sum(values[:, None, :] == values[None, :, :], axis=2)
    assert np.array_equal(X == 1, D[lead[:, None], lead])
    assert set(X[~np.eye(len(ids), dtype=bool)]) <= {0, 1, 3}
    rng = np.random.default_rng(91+q)
    idx = rng.permutation(len(ids))
    # Every final row uses two points in each of two separate namespaces.
    # All off-diagonal final intersections therefore respect cap four.
    final = np.zeros((len(ids), 2*q*q), dtype=np.int64)
    for row in range(len(ids)):
        for chart_no, key in enumerate((row, idx[row])):
            for s in ((key+2) % q, (key+3) % q):
                final[row, chart_no*q*q+s*q+values[key, s]] = 1
    Y = final @ final.T
    direct = int(np.sum((X == 1)*Y))
    multiplicities = np.zeros((q*q, final.shape[1]), dtype=np.int64)
    np.add.at(multiplicities, lead, final)
    pushed = int(np.sum(multiplicities*(D @ multiplicities)))
    assert direct == pushed
    norm2 = max(abs(2*g*(q-1)-q*q), 2*abs(q-g), 2*g)
    assert abs(2*direct-int(Y.sum())) <= norm2*int(np.sum(multiplicities**2))
    print("direction and weighted-support check", q, len(ids), direct, pushed, F(norm2, 2))
    return X, D


def trace_terms(M):
    # The three terms for a closed four-walk without adjacent equal vertices.
    S = M*M
    two = int((S*S).sum())
    wedge = int((S.sum(axis=1)**2).sum()) - two
    total = int(((M @ M)**2).sum())
    return (total-2*wedge-two, wedge, two)


def injection_check(X, D):
    N = len(X)
    A = D[np.ix_([0, 1, 3, 5], [0, 1, 3, 5])].copy()
    assert np.linalg.matrix_power(A, 4).trace() > 0
    # Six times the centered indicator for three original agreements.
    B = 6*(X == 3).astype(np.int64)-1
    np.fill_diagonal(B, 0)
    a4, a3, a2 = trace_terms(A)
    b4, b3, b2 = trace_terms(B)
    prediction = F(a4*b4, N*(N-1)*(N-2)*(N-3))
    prediction += F(2*a3*b3, N*(N-1)*(N-2)) + F(a2*b2, N*(N-1))
    injections = np.array(list(permutations(range(N), 4)), dtype=np.int16)
    total = 0
    for group in np.array_split(injections, 20):
        T = A*B[group[:, :, None], group[:, None, :]]
        total += int(((T @ T)**2).sum())
    observed = F(total, len(injections))
    assert a4 and a3 and prediction == observed
    print("injections and mean fourth trace", len(injections), observed)


def signed_checks():
    rng = np.random.default_rng(606)
    X = rng.integers(-1, 2, size=(33, 19))
    M = np.abs(X)
    Y, Z = M @ M.T, X @ X.T
    L = (Y-Z)//2
    assert np.all(2*L == Y-Z)
    assert np.all(L >= 0)
    assert int((Z*Z).sum()) == int(((X.T @ X)**2).sum())
    assert int((Y*Z).sum()) == int(((M.T @ X)**2).sum())
    assert 4*int((L*(L-1)).sum()) == int((Y*Y-2*Y*Z+Z*Z-2*Y+2*Z).sum())
    n = len(M)
    p = M.sum(0)
    mu = int(p@p)
    cov = n*(M.T@M)-p[:, None]*p
    np.fill_diagonal(cov, 0)
    var = n*int((M@p)@(M@p))-mu*mu
    left = (mu-2*n*n)**2+2*var+int((cov*cov).sum())+2*n*n*int(np.sum((Y==2)|(Y==3)))
    tail = int(((Y-1)*(Y-4)*(Y>=5)).sum())
    right = n*n*(4*int((Y==0).sum())+tail)+2*n*int(sum(p**3))-int(sum(p**4))
    assert left == right
    # A triangle-free graph with conditional negative type need not be regular.
    # Check the regular case and the five-cycle obstruction by exact polynomial tests.
    for m in (2, 3, 7):
        H = np.zeros((2*m, 2*m), dtype=np.int64)
        H[:m, m:] = H[m:, :m] = 1
        assert np.linalg.matrix_rank(H) == 2
        assert np.trace(np.linalg.matrix_power(H, 3)) == 0
    C = np.roll(np.eye(5, dtype=np.int64), 1, axis=1)
    C = C+C.T
    f = np.array([1, 1, 0, -1, -1])
    assert sum(f) == 0 and int(f@C@f) > 0
    R = F(49, 50)
    low, high = 7*R/48-F(1,36), (2-R)/9
    assert low-high == F(13, 7200)
    print("signed identities, five-cycle witness, ledger", int(f@C@f), low, high, low-high)
    print("tail defect scaled by n^4", left, right)


def mixed_fibre_experiment(q):
    f = Field(q)
    t = np.arange(q)
    labels = np.array(list(product(t, repeat=3)))
    a, b, c = labels.T
    outputs = f.add[f.add[f.mul[a[:, None], f.cube], f.mul[b[:, None], t]], c[:, None]]
    rng = np.random.default_rng(331+q)
    perm = rng.permutation(q**3)
    sample = np.flatnonzero(outputs[:, 0] == 0)
    U, V = outputs[sample], outputs[perm[sample]]
    first = np.sum(U[:, None] == U[None, :], axis=2)
    second = np.sum(V[:, None] == V[None, :], axis=2)
    counts, norms = [], []
    for j, density in [(0, F(1, 6)), (1, F(1, 4))]:
        W = (first == 1) & (second == j)
        counts.append(int(W.sum()))
        eig = np.linalg.eigvalsh(W.astype(float)-float(density))
        norms.append(round(float(abs(eig).max()), 4))
    if q == 9:
        X = np.sum(outputs[:, None] == outputs[None, :], axis=2)
        W = (X == 3) & (X[perm[:, None], perm] == 3)
        count33 = int(W.sum())
        assert count33 == 2*sum((X[i, :i] == 3) @ (X[perm[i], perm[:i]] == 3).astype(np.int64)
                                for i in range(len(X)))
        print("global raw 33 count", count33)
    print("mixed fibre ordered counts and centered norms", q, counts, norms)


def high_chromatic_link_checks():
    edges = {tuple(sorted((i, (i+1) % 5))) for i in range(5)}
    size = 5
    for _ in range(3):
        sets = [{"x"} for i in range(size)]
        for i, j in combinations(range(size), 2):
            if (i, j) not in edges:
                sets[i].add((i, j))
                sets[j].add((i, j))
        width = max(map(len, sets))
        for i, row in enumerate(sets):
            row.update(("private", i, j) for j in range(width-len(row)))
        assert all(len(row) == width for row in sets)
        for i, j in combinations(range(size), 2):
            assert len(sets[i] & sets[j]) == (1 if (i, j) in edges else 2)
        triples = 0
        for a, b, c in combinations(sets, 3):
            assert a&b != a&c or a&b != b&c
            triples += 1
        print("triangle-free link realization", size, width, triples)
        nxt = set(edges)
        for i, j in edges:
            nxt.update([(j, size+i), (i, size+j)])
        nxt.update((size+i, 2*size) for i in range(size))
        edges, size = nxt, 2*size+1


def cycle_supersaturation_check():
    signs = np.array(list(product((-1, 1), repeat=3)), dtype=np.int64)
    v, d = len(signs), F(1, 3)
    cases = 0
    for weights in product(range(9), repeat=3):
        if sum(weights) > 8:
            continue
        # W/24 is a nonnegative regular step kernel of degree 1/3.
        W = 8-(signs*np.array(weights)) @ signs.T
        W2 = W @ W
        t3 = F(int((W*W2).sum()), (24*v)**3)
        t4 = F(int((W2*W2).sum()), (24*v)**4)
        assert t3 == d**3*(1-sum(F(a, 8)**3 for a in weights))
        assert t4 == d**4*(1+sum(F(a, 8)**4 for a in weights))
        deficit = 2*d**4-t4
        assert F(9, 4)*deficit <= t3 <= 3*deficit
        cases += 1
    print("exact cycle and triangle inequalities", cases)


if __name__ == "__main__":
    X, D = chart(3)
    injection_check(X, D)
    chart(9)
    chart(27)
    signed_checks()
    mixed_fibre_experiment(9)
    mixed_fibre_experiment(27)
    high_chromatic_link_checks()
    cycle_supersaturation_check()
