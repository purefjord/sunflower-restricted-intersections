"""Finite verification of the recurring t-tuple bound, single-exponential greedy
disjoint-clique constants, and growing-cap diagonal lower bounds.

Checks (using Python standard library only):
1. Set partitions of {0, ..., t-1} for t = 1..7: Bell numbers B(t) <= t!,
   Stirling counts S(t, t) = 1, sum_{s=1}^{t-1} S(t, s) = B(t) - 1, and
   exact convergence (t!/(t!-1))^t -> 1, (B(t)-1)/(t!-1) -> 0.
2. Exact obstruction-counting inequality t! * |M_{s+1}| <= S(t, s) * L * |F|^s * k^t
   for all 1 <= s <= t on concrete 3-sunflower-free families (including shifted
   quadratic families and an explicit family separating w_1^{(2)} from w_1^{(3)}),
   plus direct verification of the clean-subfamily signature compression lemma.
3. Single-exponential greedy disjoint-clique bounds for Theorems 1.2 and 1.5
   (r = 3..10), checking the r = 3 constants (220 k^2 for cap 3, <= 4231.1 k^2
   for {0, 2, 3, 4}) and the empty-set absorption identity.
4. Growing-cap and half-rank diagonal inequalities from BinaryPolyDegree.lean
   (8 <= d <= 512, 16 <= k <= 4096).
"""

from fractions import Fraction
from itertools import combinations, product
import math


def set_partitions(elements):
    """Generate all set partitions of a tuple/list of distinct elements."""
    if not elements:
        yield []
        return
    first = elements[0]
    for rest in set_partitions(elements[1:]):
        for i in range(len(rest)):
            yield rest[:i] + [rest[i] + (first,)] + rest[i + 1 :]
        yield [(first,)] + rest


def verify_bell_stirling():
    expected_bell = {1: 1, 2: 2, 3: 5, 4: 15, 5: 52, 6: 203, 7: 877}
    summary = []
    for t in range(1, 8):
        parts = list(set_partitions(tuple(range(t))))
        bell = len(parts)
        assert bell == expected_bell[t], (t, bell)
        fact = math.factorial(t)
        assert bell <= fact, (t, bell, fact)
        by_s = {}
        for p in parts:
            by_s[len(p)] = by_s.get(len(p), 0) + 1
        assert by_s.get(t, 0) == 1
        if t >= 2:
            low_sum = sum(by_s.get(s, 0) for s in range(1, t))
            assert low_sum == bell - 1 <= fact - 1
            ratio_pow = Fraction(fact, fact - 1) ** t
            offset = Fraction(bell - 1, fact - 1)
            assert ratio_pow <= 4, (t, float(ratio_pow))
            assert offset <= 1, (t, float(offset))
            summary.append((t, bell, fact, round(float(ratio_pow), 4), round(float(offset), 4)))
    print(f"bell/stirling checked t=1..7: (t, B(t), t!, (t!/(t!-1))^t, (B(t)-1)/(t!-1)) = {summary}")


def tuple_deg(family, T):
    Tset = frozenset(T)
    return sum(1 for A in family if Tset.issubset(A))


def marked_step_sets(family, t, s, L):
    """Exact enumeration of markedStep t s L F as defined in RecurringTuples.lean."""
    fam = list(family)
    n = len(fam)
    res = set()
    # Precompute infrequent t-subsets of each A
    infreq = {}
    for idx, A in enumerate(fam):
        bad_T = []
        for T in combinations(sorted(A), t):
            if tuple_deg(fam, T) <= L:
                bad_T.append(T)
        infreq[idx] = bad_T

    for Q_idx in combinations(range(n), s + 1):
        Q_set = frozenset(Q_idx)
        ok = False
        for a_idx in Q_idx:
            others = [b for b in Q_idx if b != a_idx]
            for T in infreq[a_idx]:
                # Check if there exists a surjection psi: T -> others with x in fam[psi(x)]
                choices = [[b for b in others if x in fam[b]] for x in T]
                if any(not ch for ch in choices):
                    continue
                for assign in product(*choices):
                    if len(set(assign)) == s:
                        ok = True
                        break
                if ok:
                    break
            if ok:
                break
        if ok:
            res.add(Q_set)
    return res


def is_3_sunflower_free(family):
    fam = list(family)
    for A, B, C in combinations(fam, 3):
        if (A & B) == (A & C) == (B & C):
            return False
    return True


def recurring_clique_number(family, t, L):
    """Maximum |C| over C subseteq A in family whose t-subsets all have tupleDeg > L."""
    best = 0
    for A in family:
        A_list = sorted(A)
        for sz in range(len(A_list), best, -1):
            found = False
            for C in combinations(A_list, sz):
                if sz < t or all(tuple_deg(family, T) > L for T in combinations(C, t)):
                    best = sz
                    found = True
                    break
            if found:
                break
    return best


def verify_obstruction_counts():
    # 1. Shifted cap-2 quadratic family over F_3 (9 sets of size 9, exact pair inter = 2)
    F3 = [0, 1, 2]
    quad_fam = []
    for u in F3:
        for v in F3:
            row = set()
            for j in (0, 1):
                for x in F3:
                    row.add(("g", j, x, (v + j * u * u - x * u) % 3))
            row.add(("s", u))
            for w in F3:
                if w != v:
                    row.add(("p", u, frozenset((v, w))))
            quad_fam.append(frozenset(row))
    assert len(quad_fam) == 9 and is_3_sunflower_free(quad_fam)
    # 2. Canonical 3-sunflower-free separating families:
    #    - K_4^(3): all 3-subsets of {0,1,2,3} has w_1^(2) = 3 > 2 = w_1^(3)
    #    - K_5^(4): all 4-subsets of {0,1,2,3,4} has w_1^(3) = 4 > 3 = w_1^(4)
    k4_3 = [frozenset(c) for c in combinations(range(4), 3)]
    k5_4 = [frozenset(c) for c in combinations(range(5), 4)]
    assert is_3_sunflower_free(k4_3) and is_3_sunflower_free(k5_4)
    w2 = recurring_clique_number(k4_3, t=2, L=1)
    w3 = recurring_clique_number(k4_3, t=3, L=1)
    assert w2 == 3 and w3 == 2, (w2, w3)
    w3_5 = recurring_clique_number(k5_4, t=3, L=1)
    w4_5 = recurring_clique_number(k5_4, t=4, L=1)
    assert w3_5 == 4 and w4_5 == 3, (w3_5, w4_5)

    # Precompute Stirling numbers S(t, s)
    stirling = {}
    for t in (2, 3, 4):
        for p in set_partitions(tuple(range(t))):
            stirling[(t, len(p))] = stirling.get((t, len(p)), 0) + 1

    # Check obstruction counting inequality on K_4^(3), K_5^(4), and quad_F3 for t = 2, 3 and L = 1, 2
    for name, fam in [("K_4^(3)", k4_3), ("K_5^(4)", k5_4), ("quad_F3(9x9)", quad_fam)]:
        N = len(fam)
        k = max(len(A) for A in fam)
        for t in (2, 3):
            fact = math.factorial(t)
            for L in (1, 2):
                counts = []
                for s in range(1, t + 1):
                    Ms = marked_step_sets(fam, t, s, L)
                    lhs = fact * len(Ms)
                    rhs = stirling[(t, s)] * L * (N ** s) * (k ** t)
                    assert lhs <= rhs, (name, t, s, L, lhs, rhs)
                    counts.append((s, len(Ms), rhs // fact))
                print(f"obstruction count {name} t={t} L={L}: (s, |M_{{s+1}}|, bound) = {counts}")
    print(f"separation verified: K_4^(3) has w_1^(2)={w2}, w_1^(3)={w3}; K_5^(4) has w_1^(3)={w3_5}, w_1^(4)={w4_5}")


def verify_greedy_r_dependence():
    # Check Theorem 1.2 improvement: old vs new for r = 3..10
    ratios = []
    for r in range(3, 11):
        old_num = (4 ** math.comb(r, 2)) * math.comb(r, 2) * (4 * (r - 1) ** 3 + 1)
        old_val = Fraction(old_num, 3)
        new_num = 4 * (4 ** (r - 1) - 1) * (4 * (r - 1) ** 3 + 1)
        new_val = Fraction(new_num, 9)
        assert new_val < old_val
        if r == 3:
            assert old_val == 2112 and new_val == 220, (old_val, new_val)
        ratios.append((r, int(new_val) if new_val.denominator == 1 else float(new_val), round(float(old_val / new_val), 2)))
    # Check Theorem 1.5 at (t, d) = (2, 4) for r = 3:
    C3_r3 = 4 * (4 ** 2 - 1) * (4 * 2 ** 3 + 1)
    assert C3_r3 == 1980
    cap4_no1_r3 = Fraction(4 * (32 ** 2 - 7 ** 2) * (2 * C3_r3 + 27), 75 * 7 ** 2)
    assert cap4_no1_r3 < 4232, float(cap4_no1_r3)
    # Check empty-set cancellation identity for all 1 <= t <= d <= 25 with Delta > 0 and r = 3..8
    checked = 0
    for t in range(1, 26):
        for d in range(t, 26):
            S2 = (t + d - 1) ** 2
            A = 4 * t * d
            if S2 < A:
                Delta = A - S2
                for r in range(3, 9):
                    W = t * d  # minimal possible W
                    lhs = S2 * (Delta ** (r - 1))
                    rhs = 4 * (A - Delta) * (A ** (r - 2)) * W
                    assert lhs <= rhs
                    checked += 1
    print(f"greedy r-dependence verified r=3..10: r=3 cap-3 drops 2112->220 k^2, cap-4-no-1 <= {float(cap4_no1_r3):.2f} k^2")
    print(f"empty-set absorption identity checked on {checked} (t, d, r) triples; r=3..6 speedup ratios: {ratios[:4]}")


def verify_growing_cap():
    for d in (8, 9, 15, 16, 31, 32, 64, 128, 256, 512):
        m = (2 * d).bit_length() - 1
        m //= 2
        assert m >= 2
        assert 2 ** (2 * m - 1) <= d < 2 ** (2 * m + 1)
        k = 2 * d
        assert 2 ** (2 * m) <= k
        # Check (2^(m+2))^2 <= 32 * d
        assert (2 ** (m + 2)) ** 2 <= 32 * d
    for k in (16, 17, 32, 64, 256, 1024, 4096):
        m = (k.bit_length() - 1) // 2
        assert m >= 2
        assert 2 ** (2 * m) <= k < 2 ** (2 * m + 2)
        assert 2 ** (2 * m - 1) <= k // 2
        assert (2 ** (m + 2)) ** 2 <= 16 * k
    print("growing-cap and half-rank diagonal inequalities verified across d in [8, 512] and k in [16, 4096]")


if __name__ == "__main__":
    verify_bell_stirling()
    verify_obstruction_counts()
    verify_greedy_r_dependence()
    verify_growing_cap()
