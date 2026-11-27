"""Verify the shifted cap-interval quadratic ceiling and matching lower bound.

Checks:
1. Exact discriminant identity 4*t*d - (t + d - 1)^2 == 4*t - (d - t - 1)^2 and
   positivity equivalence d < (sqrt(t) + 1)^2 for all 1 <= t <= d <= 50.
2. Exact finite-field verification of the shifted quadratic construction
   (uniformity 3q + t - 1, size q^2, all pairwise intersections = t + 1,
   exhaustive 3-sunflower-freeness) over F_3, F_4, F_5 for t = 1, 2, 3, 4.
3. Exact check of the integer interval step inequality and shifted interval
   constants on explicit finite families.
"""

from itertools import combinations, product
import math


def check_discriminant_table():
    pos_pairs = []
    for t in range(1, 51):
        for d in range(t, 51):
            delta = 4 * t * d - (t + d - 1) ** 2
            assert delta == 4 * t - (d - t - 1) ** 2
            bound = (math.sqrt(t) + 1.0) ** 2
            # Avoid exact boundary only when t is a perfect square and d = (sqrt(t)+1)^2
            is_pos = delta > 0
            assert is_pos == (d < bound - 1e-12)
            if t <= 6 and is_pos:
                pos_pairs.append((t, d, delta))
    # Every width-3 interval {0, t, t+1, t+2} has delta = 4*t - 1 >= 3 > 0
    for t in range(1, 51):
        d = t + 2
        assert 4 * t * d - (t + d - 1) ** 2 == 4 * t - 1 >= 3
    print(f"discriminant table checked for 1 <= t <= d <= 50; "
          f"positive pairs (t<=6): {len(pos_pairs)} entries, e.g. "
          f"(1,3)->{4*1*3-9}, (2,4)->{4*2*4-25}, (2,5)->{4*2*5-36}, (3,6)->{4*3*6-64}, (3,7)->{4*3*7-81}")


def gf4_ops():
    # GF(4) = GF(2)[x]/(x^2 + x + 1)
    mul = [
        [0, 0, 0, 0],
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
    ]
    return 4, (lambda a, b: a ^ b), (lambda a, b: a ^ b), (lambda a, b: mul[a][b])


def gfp_ops(p):
    return p, (lambda a, b: (a + b) % p), (lambda a, b: (a - b) % p), (lambda a, b: (a * b) % p)


def build_shifted_quad(q, add, sub, mul, t_shift):
    s = t_shift - 1
    rows = []
    for u, v in product(range(q), repeat=2):
        u2 = mul(u, u)
        R = set()
        for j in (0, 1):
            base = add(v, u2) if j == 1 else v
            for x in range(q):
                R.add(("g", j, x, sub(base, mul(x, u))))
        R.add(("s", u))
        for w in range(q):
            if w != v:
                R.add(("p", u, min(v, w), max(v, w)))
        for i in range(s):
            R.add(("glob", i))
        rows.append(R)
    return rows


def verify_shifted_quad():
    fields = [("F_3", gfp_ops(3)), ("F_4", gf4_ops()), ("F_5", gfp_ops(5))]
    for fname, (q, add, sub, mul) in fields:
        for t in (1, 2, 3, 4):
            rows = build_shifted_quad(q, add, sub, mul, t)
            k = 3 * q + (t - 1)
            assert len(rows) == q * q
            assert all(len(R) == k for R in rows)
            pairs = {}
            for i, j in combinations(range(len(rows)), 2):
                inter = rows[i] & rows[j]
                assert len(inter) == t + 1
                pairs[i, j] = inter
            triples = 0
            for i, j, l in combinations(range(len(rows)), 3):
                assert not (pairs[i, j] == pairs[i, l] == pairs[j, l])
                triples += 1
            # Verify the step inequality holds for r = 3 on this family
            d = t + 2
            delta = 4 * t * d - (t + d - 1) ** 2
            # Max point degree M: global points have degree q^2 when t >= 2; wait:
            # for t >= 2 the global points have degree q^2 (still O(k^2)!).
            from collections import Counter
            deg = Counter(x for R in rows for x in R)
            M = max(deg.values())
            lhs = (delta ** 3) * (t * d) * len(rows)
            rhs = ((4 * t * d) ** 3) * 3 * ((t + d) * M + t * d + k * k)
            assert lhs <= rhs
        print(f"shifted quad {fname} (t=1..4): {q*q} rows, exact inter=t+1, "
              f"all {math.comb(q*q, 3)} triples 3-sunflower-free, step inequality verified")


if __name__ == "__main__":
    check_discriminant_table()
    verify_shifted_quad()
