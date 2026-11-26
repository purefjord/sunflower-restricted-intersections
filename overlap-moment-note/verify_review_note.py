#!/usr/bin/env python3
"""Finite exact audits for the review note; not a proof of its missing theorem.

Run beside verify_tail_free.py. Uses Python's standard library only.
The universal arguments and all assumptions are stated in the PDF/TeX.
"""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import json

from verify_tail_free import stats

ROOT = Path(__file__).resolve().parent


def subsets(s):
    s = tuple(sorted(s))
    for j in range(len(s) + 1):
        for t in combinations(s, j):
            yield frozenset(t)


def no_small_core(F, r):
    for group in combinations(F, r):
        intersections = [a & b for a, b in combinations(group, 2)]
        if len(intersections[0]) <= 1 and all(s == intersections[0] for s in intersections):
            return False
    return True


def check_core(F, kappa):
    F = tuple(F)
    k = len(F[0])
    assert len(set(F)) == len(F) and all(len(a) == k for a in F)
    N = len(F)
    cores = set().union(*(set(subsets(a)) for a in F))
    count = {c: sum(c <= a for a in F) for c in cores}
    objective = {c: Q(count[c], N) * kappa ** len(c) for c in cores}
    best = max(objective.values())
    maxima = [c for c in cores if objective[c] == best]
    assert best >= 1
    for C in maxima:
        residual = [a - C for a in F if C <= a]
        assert len(residual) == count[C] and len(set(residual)) == len(residual)
        assert Q(count[C], N) >= kappa ** (-len(C))
        for t in set().union(*(set(subsets(a)) for a in residual)):
            assert Q(sum(t <= a for a in residual), len(residual)) <= kappa ** (-len(t))
        if N > kappa ** k:
            assert len(C) < k
            assert len(residual) > kappa ** (k - len(C))
    return len(maxima), N > kappa ** k


def main():
    # The square-root estimate is checked by rational bounds:
    # 2q <= (a/2)^2 and q <= a/8 imply q+sqrt(2q) <= 5a/8 < a.
    for r in range(3, 101):
        beta = Q(1, 4 * (r - 1))
        a = beta ** (r - 1)
        q = a * a / 8
        assert 2 * q == (a / 2) ** 2 and q <= a / 8
        assert 5 * a / 8 < a
        c = Q(2 * r - 3, 2 * r - 2)
        assert 1 - c == 2 * beta
        for j in range(r - 1):
            alpha = beta ** j
            assert alpha >= beta ** (r - 2)
            assert 2 * beta * alpha * alpha - alpha * (5 * a / 8) >= beta * alpha * alpha
    assert (Q(1, 9) - Q(1, 288)) ** 2 - Q(10, 3) * Q(1, 288) == Q(1, 82944)

    edges = [frozenset(e) for e in combinations(range(5), 2)]
    laws = restrictions = moment_laws = core_calls = maximizing_cores = proper_cases = 0
    per_r = {r: 0 for r in (3, 4, 5)}
    for mask in range(1, 1 << len(edges)):
        F = [edges[j] for j in range(len(edges)) if (mask >> j) & 1]
        w0 = [1 + (j % 3) for j in range(len(F))]
        w = [Q(z, sum(w0)) for z in w0]
        s = stats(F, w)
        points = sorted(set().union(*F))
        p = {x: sum(wi for a, wi in zip(F, w) if x in a) for x in points}
        q = max(p.values())
        for r in (3, 4, 5):
            if not no_small_core(F, r):
                continue
            laws += 1
            per_r[r] += 1
            c = Q(2 * r - 3, 2 * r - 2)
            Hs = {tuple(range(len(F)))}
            Hs.update(tuple(j for j, b in enumerate(F) if not (a & b)) for a in F)
            Hs.update(tuple(j for j in range(len(F)) if j % m == 0) for m in (2, 3))
            for H in Hs:
                alpha = sum(w[j] for j in H)
                e = sum(w[i] * w[j] for i in H for j in H if not (F[i] & F[j]))
                I = sum(w[i] * w[j] * len(F[i] & F[j]) for i in H for j in H)
                u = sum(w[i] * w[j] for i in H for j in H if len(F[i] & F[j]) == 1)
                assert u <= Q(r - 2, r - 1) * I
                assert e >= alpha * alpha - c * I
                restrictions += 1
            if s['good']:
                qs = Q(1, 288) if r == 3 else Q(1, 4 * (r - 1)) ** (2 * r - 2) / 8
                assert q > qs
                moment_laws += 1
        for kappa in (Q(3, 2), Q(2), Q(3)):
            nmax, proper = check_core(F, kappa)
            core_calls += 1
            maximizing_cores += nmax
            proper_cases += proper

    # Explicit rank-three examples, including a genuinely nonempty maximizing core.
    rooted = [frozenset({99, *e}) for e in combinations(range(8), 2)]
    dense = [frozenset(e) for e in combinations(range(7), 3)]
    for F in (rooted, dense):
        for kappa in (Q(2), Q(3)):
            nmax, proper = check_core(F, kappa)
            core_calls += 1
            maximizing_cores += nmax
            proper_cases += proper
    rooted_cores = set().union(*(set(subsets(a)) for a in rooted))
    scores = {c: Q(sum(c <= a for a in rooted), len(rooted)) * 3 ** len(c) for c in rooted_cores}
    assert {c for c, score in scores.items() if score == max(scores.values())} == {frozenset({99})}

    result = {
        'status': 'All exact finite checks passed. Missing theorem E remains unproved.',
        'fixed_petal_constants_checked': list(range(3, 101)),
        'weighted_laws_by_petal_count': per_r,
        'weighted_laws_total': laws,
        'restriction_inequalities_checked': restrictions,
        'moment_admissible_laws_checked': moment_laws,
        'maximal_core_family_parameter_pairs': core_calls,
        'maximizing_cores_checked': maximizing_cores,
        'cases_above_kappa_to_rank': proper_cases,
        'rooted_example_unique_maximizing_core': [99],
        'scope': 'Finite stress checks; universal proofs are in the review note. No novelty or general extraction claim.'
    }
    (ROOT / 'review_verification_results.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k: v for k, v in result.items() if k != 'fixed_petal_constants_checked'}, indent=2))


if __name__ == '__main__':
    main()
