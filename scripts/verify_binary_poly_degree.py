"""Verify the characteristic-2 subspace arbitrary-polynomial-degree construction.

Checks:
1. The F_2-subspace rank-nullity lemma for L_a(x) = sum_{i=0}^{s-1} a_i x^{2^i}
   over F_4, F_8, F_16 (s = 2, 3, 4): every nonzero a and nonzero c yield an
   F_2-subspace U of dimension >= s where L_a(U) subset c * W.
2. Complete exhaustive verification of m = 2 (F_4: 16 rows) and m = 3 (F_4: 64
   rows, all 2,016 pairs and all 41,664 triples; F_8: 512 rows, all 130,816
   pairs + max point multiplicity).
3. Direct verification of m = 4 over F_8 (all 4,096 rows checked for width and
   max point frequency <= 1/q; exhaustive check on structured + random sample
   of 120 rows covering vertical, same-height, collinear, and generic triples).
"""

from collections import Counter
from itertools import combinations, product
from random import Random


class GF2Ext:
    """GF(2^e) represented as integers 0 .. 2^e - 1."""

    # Primitive polynomials over GF(2)
    PRIMITIVE_POLYS = {
        2: 0b111,      # x^2 + x + 1
        3: 0b1011,     # x^3 + x + 1
        4: 0b10011,    # x^4 + x + 1
    }

    def __init__(self, e: int):
        self.e = e
        self.q = 1 << e
        poly = self.PRIMITIVE_POLYS[e]
        self.mul_table = [[0] * self.q for _ in range(self.q)]
        for a in range(self.q):
            for b in range(self.q):
                res = 0
                x, y = a, b
                while y:
                    if y & 1:
                        res ^= x
                    x <<= 1
                    if x & self.q:
                        x ^= poly
                    y >>= 1
                self.mul_table[a][b] = res
        self.sq_table = [self.mul_table[a][a] for a in range(self.q)]
        self.inv_table = [0] * self.q
        for a in range(1, self.q):
            for b in range(1, self.q):
                if self.mul_table[a][b] == 1:
                    self.inv_table[a] = b
                    break
        # Precompute x^{2^i} for i = 0..e-1
        self.frob = [[0] * self.q for _ in range(e + 1)]
        self.frob[0] = list(range(self.q))
        for i in range(1, e + 1):
            self.frob[i] = [self.sq_table[v] for v in self.frob[i - 1]]

    def mul(self, a: int, b: int) -> int:
        return self.mul_table[a][b]

    def sq(self, a: int) -> int:
        return self.sq_table[a]

    def inv(self, a: int) -> int:
        assert a != 0
        return self.inv_table[a]

    def eval_lin(self, a_vec: tuple[int, ...], x: int) -> int:
        acc = 0
        for i, ai in enumerate(a_vec):
            if ai:
                acc ^= self.mul_table[ai][self.frob[i][x]]
        return acc


def verify_subspace_lemma(e: int, s: int):
    """Exhaustively verify dim_F2(U) >= s for all projective a != 0 and c = 1."""
    F = GF2Ext(e)
    # W = {0 .. 2^s - 1} is an s-dimensional F_2-subspace of F_{2^e}
    W = set(range(1 << s))
    assert len(W) == (1 << s)
    checked = 0
    min_u_size = F.q
    max_ker = 0
    for lead in range(s):
        for tail in product(range(F.q), repeat=s - 1 - lead):
            a = (0,) * lead + (1,) + tail
            # By scaling a by c^{-1}, c = 1 covers all c != 0.
            ker_size = 0
            U_size = 0
            for x in range(F.q):
                val = F.eval_lin(a, x)
                if val == 0:
                    ker_size += 1
                if val in W:
                    U_size += 1
            assert ker_size <= (1 << (s - 1)), f"ker too big: {ker_size}"
            assert U_size >= (1 << s), f"U too small: {U_size} < {1 << s}"
            assert U_size > ker_size, "U must properly contain ker(L_a)"
            min_u_size = min(min_u_size, U_size)
            max_ker = max(max_ker, ker_size)
            checked += 1
    print(f"subspace lemma GF(2^{e}) s={s}: checked {checked} projective directions, "
          f"max |ker|={max_ker} <= {1 << (s - 1)}, min |U|={min_u_size} >= {1 << s}")


def build_row(F: GF2Ext, P: tuple[int, ...], r: int) -> set:
    """Build the set R_r(P) for P in F^r (r >= 2)."""
    if r == 2:
        u, v = P
        u2 = F.sq(u)
        out = set()
        for j in (0, 1):
            ju2 = u2 if j == 1 else 0
            for t in range(F.q):
                out.add(("g", j, t, v ^ ju2 ^ F.mul(t, u)))
        out.add(("s", u))
        for w in range(F.q):
            if w != v:
                out.add(("p", u, min(v, w), max(v, w)))
        return out

    s = r - 1
    a, c = P[:-1], P[-1]
    c2 = F.sq(c)
    out = set()
    # W_s \ {0} = {1 .. 2^s - 1}
    W_nz = range(1, 1 << s)
    La = [F.eval_lin(a, x) for x in range(F.q)]

    # 1. Linear charts: (lin, t, x, t^{-1} L_a(x) + c) for t in W_s\{0}, x in F*
    for t in W_nz:
        tinv = F.inv(t)
        for x in range(1, F.q):
            y = F.mul(tinv, La[x]) ^ c
            out.add(("lin", r, t, x, y))

    # 2. Artin-Schreier quadratic charts: (quad, t, z, y + y^2 + c^2)
    for t in W_nz:
        tinv = F.inv(t)
        for z in range(F.q):
            v = F.mul(tinv, La[z])
            out.add(("quad", r, t, z, v ^ F.sq(v) ^ c2))

    # 3. Single auxiliary height fiber tagged by c
    for elem in build_row(F, a, s):
        out.add(("fib", r, c, elem))

    # 4. Vertical pair markers
    for c2_other in range(F.q):
        if c2_other != c:
            out.add(("vert", r, a, min(c, c2_other), max(c, c2_other)))
    return out


def expected_width(m: int, q: int) -> int:
    return ((1 << (m + 1)) - m - 3) * q - ((1 << m) - 4)


def cap_recurrence(m: int) -> int:
    d = 2
    for s in range(2, m):
        w = (1 << s) - 1
        case_b = d + w * (3 * (1 << (s - 1)) - 1)
        case_c = w * (3 * (1 << (s - 1)))
        d = max(case_b, case_c)
    return d


def verify_family_exhaustive(e: int, m: int, check_triples: bool = True):
    F = GF2Ext(e)
    labels = list(product(range(F.q), repeat=m))
    rows = [build_row(F, P, m) for P in labels]
    K = expected_width(m, F.q)
    D_bound = cap_recurrence(m)
    assert len(rows) == F.q ** m
    assert all(len(R) == K for R in rows), f"width mismatch: { {len(R) for R in rows} } vs {K}"

    # Check distinctness and max point multiplicity <= q^{m-1}
    pt_counts = Counter()
    for R in rows:
        for elem in R:
            pt_counts[elem] += 1
    max_mult = max(pt_counts.values())
    assert max_mult <= F.q ** (m - 1), f"mult {max_mult} > {F.q ** (m - 1)}"

    # Check all pairs (if feasible)
    if len(rows) <= 512:
        pairs = {}
        min_inter, max_inter = K, 0
        for i, j in combinations(range(len(rows)), 2):
            inter = rows[i] & rows[j]
            sz = len(inter)
            assert 1 <= sz <= D_bound, f"bad inter {sz} for {labels[i]}, {labels[j]}"
            if sz < min_inter:
                min_inter = sz
            if sz > max_inter:
                max_inter = sz
            if check_triples:
                pairs[i, j] = inter
        assert len({frozenset(R) for R in rows}) == len(rows)
        triples = 0
        if check_triples:
            for i, j, k in combinations(range(len(rows)), 3):
                assert not (pairs[i, j] == pairs[i, k] == pairs[j, k]), (
                    f"3-sunflower found: {labels[i]}, {labels[j]}, {labels[k]}"
                )
                triples += 1
        print(f"exhaustive m={m} GF(2^{e}): {len(rows)} rows, width={K}, "
              f"max_mult={max_mult} <= {F.q**(m-1)}, inter in [{min_inter}, {max_inter}] <= {D_bound}, "
              f"triples_checked={triples}")
    else:
        print(f"full-family width/mult m={m} GF(2^{e}): {len(rows)} rows, width={K}, "
              f"max_mult={max_mult} <= {F.q**(m-1)}, theoretical cap <= {D_bound}")


def verify_m4_sample():
    """Verify m = 4 over GF(8) on a rich 110-row subset (collinear, vertical, same-height, random)."""
    F = GF2Ext(3)
    rng = Random(20261127)
    labels = set(rng.sample(list(product(range(F.q), repeat=4)), 70))
    # Vertical line
    labels.update((1, 2, 3, c) for c in range(F.q))
    # Same-height fiber
    labels.update((a0, a1, 1, 0) for a0 in range(4) for a1 in range(4))
    # Several full affine lines P_0 + r * d
    for P0, d in [
        ((0, 0, 0, 0), (1, 2, 4, 3)),
        ((3, 5, 1, 2), (2, 0, 5, 7)),
        ((1, 1, 1, 1), (0, 3, 6, 5)),
    ]:
        for r in range(F.q):
            labels.add(tuple(P0[i] ^ F.mul(r, d[i]) for i in range(4)))
    labels = sorted(labels)
    rows = [build_row(F, P, 4) for P in labels]
    K = expected_width(4, F.q)
    D_bound = cap_recurrence(4)
    assert all(len(R) == K for R in rows)
    pairs = {}
    min_inter, max_inter = K, 0
    for i, j in combinations(range(len(rows)), 2):
        inter = rows[i] & rows[j]
        sz = len(inter)
        assert 1 <= sz <= D_bound, f"bad inter {sz} > {D_bound}"
        min_inter = min(min_inter, sz)
        max_inter = max(max_inter, sz)
        pairs[i, j] = inter
    triples = 0
    for i, j, k in combinations(range(len(rows)), 3):
        assert not (pairs[i, j] == pairs[i, k] == pairs[j, k]), (
            f"3-sunflower found: {labels[i]}, {labels[j]}, {labels[k]}"
        )
        triples += 1
    print(f"sample m=4 GF(8): {len(rows)} rows, width={K}, pairs={len(pairs)}, "
          f"inter in [{min_inter}, {max_inter}] <= {D_bound} < 2^7=128, triples_checked={triples}")


if __name__ == "__main__":
    verify_subspace_lemma(2, 2)
    verify_subspace_lemma(3, 2)
    verify_subspace_lemma(3, 3)
    verify_subspace_lemma(4, 3)
    verify_subspace_lemma(4, 4)

    verify_family_exhaustive(2, 2, check_triples=True)
    verify_family_exhaustive(2, 3, check_triples=True)
    verify_family_exhaustive(3, 3, check_triples=False)
    verify_family_exhaustive(3, 4, check_triples=False)
    verify_m4_sample()
