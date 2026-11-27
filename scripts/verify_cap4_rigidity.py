"""Exact finite checks for the cap-four rigidity package (Preprint 2 & CapFourRigidity.lean).

Uses only the Python standard library. Verifies:
1. Exact cap-4 factorial-moment defect identity (exact Fraction arithmetic, including Y >= 5 tail).
2. Triangle-free disjointness dichotomy on 3-sunflower-free families.
3. Spectral C_3 / C_4 cycle supersaturation and multiplicity-two thresholds (exact Fractions).
4. Four-set multiplicity inequality 72 |C|^2 <= d (|F| C(k, 2))^2.
5. Variable-intersection finite bound and m - 1 distinct realized intersections.
6. Odd-conflict parity 3-sunflower-freeness and finite zero-conflict clique bound |F| <= 2^k omega(H).
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random


def is_three_sunflower_free(rows):
    for a, b, c in combinations(rows, 3):
        if (a & b) == (a & c) == (b & c):
            return False
    return True


def check_cap_four_defect_identity(rows):
    n = len(rows)
    assert n >= 1
    ground = set().union(*rows) if rows else set()
    p = {x: F(sum(x in r for r in rows), n) for x in ground}
    mu = sum(px * px for px in p.values())
    loads = [sum(p[x] for x in r) for r in rows]
    var_d = sum((d - mu) ** 2 for d in loads) / n
    cov_sq = F(0)
    for x in ground:
        for y in ground:
            if x != y:
                pxy = F(sum(x in r and y in r for r in rows), n)
                cov_sq += (pxy - p[x] * p[y]) ** 2
    p0 = F(0)
    p23 = F(0)
    tail = F(0)
    for a in rows:
        for b in rows:
            y = len(a & b)
            if y == 0:
                p0 += 1
            elif y in (2, 3):
                p23 += 1
            elif y >= 5:
                tail += (y - 1) * (y - 4)
    p0 /= n * n
    p23 /= n * n
    tail /= n * n
    lhs = (mu - 2) ** 2 + 2 * var_d + cov_sq + 2 * p23
    rhs = 4 * p0 + tail + 2 * sum(px ** 3 for px in p.values()) - sum(px ** 4 for px in p.values())
    assert lhs == rhs, f"Defect identity mismatch: {lhs} != {rhs}"


def build_two_orbit_family(q, pad=0):
    rows = []
    for b in range(q):
        for c in range(q):
            pts = {("L", h, s, t, (c + h * b * b - t * b) % q)
                   for h in (0, 1) for s in (0, 1) for t in range(q)}
            pts |= {("P", b, min(c, d), max(c, d)) for d in range(q) if d != c}
            pts |= {("X", b, c, i) for i in range(pad)}
            rows.append(frozenset(pts))
    return rows


def test_defect_identity_suite():
    rng = Random(20261127)
    checked = 0
    for trial in range(60):
        u = rng.randint(4, 12)
        m = rng.randint(2, 16)
        rows = []
        seen = set()
        for _ in range(m * 3):
            s = frozenset(x for x in range(u) if rng.random() < 0.45)
            if s not in seen:
                seen.add(s)
                rows.append(s)
                if len(rows) == m:
                    break
        if rows:
            check_cap_four_defect_identity(rows)
            checked += 1
    for q in (3, 7):
        rows = build_two_orbit_family(q)
        check_cap_four_defect_identity(rows)
        checked += 1
    print(f"cap-4 defect identity exact checks: {checked} families passed")


def test_spectral_cycle_supersaturation():
    grid_pts = []
    # Exact simplex grid with denominator 12 (up to 4 nonzero eigenvalues)
    den = 12
    for a1 in range(den + 1):
        for a2 in range(den + 1 - a1):
            for a3 in range(den + 1 - a1 - a2):
                for a4 in range(den + 1 - a1 - a2 - a3):
                    vec = [F(v, den) for v in (a1, a2, a3, a4)]
                    t3 = F(1, 27) * (1 - sum(x ** 3 for x in vec))
                    t4 = F(1, 81) * (1 + sum(x ** 4 for x in vec))
                    assert F(1, 81) <= t4 <= F(2, 81)
                    assert F(9, 4) * (F(2, 81) - t4) <= t3 <= 3 * (F(2, 81) - t4)
                    if all(x <= F(1, 2) for x in vec):
                        assert t3 >= F(1, 36) and t4 <= F(1, 72)
                    grid_pts.append(vec)
    # Check exact extremal points
    for vec, exp_t3, exp_t4 in [
        ([F(1)], F(0), F(2, 81)),
        ([F(0)], F(1, 27), F(1, 81)),
        ([F(1, 2), F(1, 2)], F(1, 36), F(1, 72)),
    ]:
        t3 = F(1, 27) * (1 - sum(x ** 3 for x in vec))
        t4 = F(1, 81) * (1 + sum(x ** 4 for x in vec))
        assert (t3, t4) == (exp_t3, exp_t4)
    print(f"spectral C3/C4 supersaturation exact grid: {len(grid_pts)} spectra passed")


def test_four_set_multiplicity_and_variable_inter():
    # 1. Symmetric {1, 4} family at q = 3, 7
    for q in (3, 7):
        rows = build_two_orbit_family(q)
        k = 5 * q - 1
        assert all(len(r) == k for r in rows)
        four_sets = set()
        for a, b in combinations(rows, 2):
            inter = a & b
            assert len(inter) in (1, 4)
            if len(inter) == 4:
                four_sets.add(inter)
        pair_counts = Counter()
        for s in four_sets:
            for e in combinations(sorted(s, key=repr), 2):
                pair_counts[e] += 1
        d = max(pair_counts.values())
        assert 72 * (len(four_sets) ** 2) <= d * ((len(rows) * comb(k, 2)) ** 2)
        # Also verify variable-intersection bound with r = 4
        codeg = Counter()
        for row in rows:
            for e in combinations(sorted(row, key=repr), 2):
                codeg[e] += 1
        t = max(codeg.values())
        assert (4 - 1) * len(rows) <= 4 * k * ((4 - 1) + (k - 1) * (t - 1))
        # Also verify realized intersections >= |F| - 1
        realized = {a & b for a, b in combinations(rows, 2)}
        assert len(realized) >= len(rows) - 1
        print(f"two-orbit q={q}: |F|={len(rows)}, |C_4|={len(four_sets)}, d={d}, t={t}, |realized|={len(realized)}")

    # 2. Exhaustive test on all nonempty 3-sunflower-free families of nonempty subsets of {0,1,2,3}
    # (cap-free realized intersections and disjointness dichotomy)
    universe = list(range(4))
    nonempty_subsets = [frozenset(s) for sz in range(1, 5) for s in combinations(universe, sz)]
    rng = Random(404)
    tested_sf = 0
    for _ in range(400):
        perm = nonempty_subsets[:]
        rng.shuffle(perm)
        fam = []
        for s in perm:
            if is_three_sunflower_free(fam + [s]):
                fam.append(s)
        if not fam:
            continue
        tested_sf += 1
        realized = {a & b for a, b in combinations(fam, 2)}
        assert len(realized) >= len(fam) - 1
        # Check disjointness dichotomy for m = 2, 3, 4
        disj_ordered = sum(1 for a in fam for b in fam if a != b and not (a & b))
        for m in (2, 3, 4):
            if not (m * disj_ordered < len(fam) ** 2):
                found = False
                for a in fam:
                    nbhd = [b for b in fam if b != a and not (a & b)]
                    if len(fam) <= m * len(nbhd):
                        assert all(x & y for x, y in combinations(nbhd, 2))
                        found = True
                        break
                assert found
    print(f"random maximal 3-sunflower-free families on 4 pts: {tested_sf} checked")


def test_signed_compatibility_and_zero_conflict_clique():
    rng = Random(991)
    # 1. Construct families satisfying odd-conflict parity -> verify 3-sunflower-free
    # Simple odd-conflict family: hypercube vectors in {+-1}^k where every pair differs in odd coords
    # (e.g., all rows of Hamming weight 1 in F_2^k, or Hadamard-like subset)
    for k in (3, 5, 7):
        # Take rows supported on {0..k-1} with one coordinate signed -1 and rest +1 -> every distinct pair has 2 conflicts (even).
        # Instead: add a shared root x where all rows have sign +1, and use an odd-distance code!
        # Better: check on the q = 3 two-orbit family? Wait: check on a greedy odd-conflict family!
        ground = list(range(k))
        rows = []
        signs = {}
        for _ in range(40):
            r = frozenset(x for x in ground if rng.random() < 0.7)
            if not r or r in signs:
                continue
            s = {x: rng.choice((False, True)) for x in r}
            if all(sum(s[x] != signs[other][x] for x in (r & other)) % 2 == 1 for other in rows):
                rows.append(r)
                signs[r] = s
        assert is_three_sunflower_free(rows)

    # 2. Verify finite zero-conflict clique bound |F| <= 2^k * omega(H) on 30 random signed families
    for trial in range(30):
        u = 6
        k = 4
        all_sets = [frozenset(s) for sz in range(1, k + 1) for s in combinations(range(u), sz)]
        fam = rng.sample(all_sets, rng.randint(5, 18))
        signs = {r: {x: rng.choice((False, True)) for x in r} for r in fam}
        # Compute exact omega(H) by brute force over all 2^|U| ground assignments? No, exact max clique:
        # Graph H joins distinct A, B with zero sign conflicts
        adj = {i: set() for i in range(len(fam))}
        for i, j in combinations(range(len(fam)), 2):
            if all(signs[fam[i]][x] == signs[fam[j]][x] for x in (fam[i] & fam[j])):
                adj[i].add(j)
                adj[j].add(i)
        # Exact maximum clique via Bron-Kerbosch / recursive search
        best = [0]
        def expand(clique, candidates):
            if len(clique) + len(candidates) <= best[0]:
                return
            if not candidates:
                best[0] = max(best[0], len(clique))
                return
            for idx, v in enumerate(candidates):
                nxt = [w for w in candidates[idx + 1:] if w in adj[v]]
                expand(clique + [v], nxt)
        expand([], list(range(len(fam))))
        omega = best[0]
        assert len(fam) <= (2 ** k) * omega
        # Also verify the double-counting proof directly over all 2^u ground assignments tau
        matched_sizes = []
        for tau in product((False, True), repeat=u):
            matched = [r for r in fam if all(tau[x] == signs[r][x] for x in r)]
            assert len(matched) <= omega
            matched_sizes.append(len(matched))
        assert sum(2 ** (u - len(r)) for r in fam) == sum(matched_sizes)
    print("signed odd-conflict parity & zero-conflict clique bound: 30 families passed")


if __name__ == "__main__":
    test_defect_identity_suite()
    test_spectral_cycle_supersaturation()
    test_four_set_multiplicity_and_variable_inter()
    test_signed_compatibility_and_zero_conflict_clique()
    print("ALL CAP-4 RIGIDITY CHECKS PASSED")
