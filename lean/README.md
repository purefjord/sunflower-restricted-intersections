# `SunflowerCrownJewels` — Lean 4 Formalization

Machine-checked **Lean 4 + Mathlib** proofs of the four headline theorems in this repository, with **zero `sorry`**, **zero custom axioms**, and **zero compiler warnings**.

## Build & Verify

Install [elan](https://github.com/leanprover/elan), then run:

```bash
cd lean
lake exe cache get   # fetch prebuilt Mathlib .olean cache
lake build           # compile and check all modules
```

To audit the exact axiom footprint of every main theorem:

```bash
lake env lean --stdin <<'EOF'
import SunflowerCrownJewels
#print axioms SunflowerCrownJewels.CapThree.card_le_of_pairCap_two
#print axioms SunflowerCrownJewels.CapThree.card_le_of_pairCap_three
#print axioms SunflowerCrownJewels.OverlapMoment.weighted_turan
#print axioms SunflowerCrownJewels.OverlapMoment.exists_frequent_point_three
#print axioms SunflowerCrownJewels.OverlapMoment.exists_frequent_point_general
#print axioms SunflowerCrownJewels.OverlapMoment.sunflower_bound_of_missing_theorem_E
#print axioms SunflowerCrownJewels.RecurringPairs.card_le_recurring_pairs_sharp
#print axioms SunflowerCrownJewels.RecurringPairs.card_le_recurring_pairs
#print axioms SunflowerCrownJewels.RecurringPairs.card_le_recurring_pairs_one
#print axioms SunflowerCrownJewels.CubicCapEight.exists_cubic_cap_eight_field
#print axioms SunflowerCrownJewels.CubicCapEight.exists_cubic_cap_eight_pow_two
#print axioms SunflowerCrownJewels.CubicCapEight.exists_cubic_cap_eight_all_ranks
EOF
```

Every theorem above depends exclusively on Lean's three standard foundations: `[propext, Classical.choice, Quot.sound]`.

## Modules

See [`formalization.yaml`](formalization.yaml) for the machine-readable mapping between manuscript theorems and Lean declarations.

* [`SunflowerCrownJewels/Basic.lean`](SunflowerCrownJewels/Basic.lean): Core definitions (`IsSunflower`, `IsSmallCoreSunflower`, `SunflowerFree`, `SmallCoreSunflowerFree`, `PairCap`, `RankLe`, `Uniform`) and monotonicity lemmas.
* [`SunflowerCrownJewels/CapThree.lean`](SunflowerCrownJewels/CapThree.lean): Hitting-set bounds for caps 0, 1, 2 (`M_r(k,2) ≤ (r-1)^3 k^2`), covariance inequality, disjoint-pair lower bound, normalized clique induction, and the full cap-3 quadratic bound (`3 * |F| ≤ 4^C(r,2) * C(r,2) * (4(r-1)^3 + 1) * k^2`) for all `r ≥ 3`, `k ≥ 1`.
* [`SunflowerCrownJewels/OverlapMoment.lean`](SunflowerCrownJewels/OverlapMoment.lean): Elementary finite-induction proof of the weighted Turán bound, local intersection inequality, exact covariance energy identity, restriction bounds, Theorem 1 (`q > 1/288` for `r = 3`), Proposition 2 (`q > q_r^*` for all `r ≥ 3`), and Theorem 3 (exact maximal-core reduction from Missing Theorem E to `|F| ≤ κ_r^k`).
* [`SunflowerCrownJewels/RecurringPairs.lean`](SunflowerCrownJewels/RecurringPairs.lean): Finite Bernoulli expectation on `F.powerset`, counting bounds for marked row pairs and triples, deletion, signature compression, private padding, and the cap-free recurring-pair clique bound (Eq. 38) plus the sharper `L = 1` integer corollary (`|F| ≤ 4 k^2 ((r-1) S_r)^2`).
* [`SunflowerCrownJewels/CubicCapEight.lean`](SunflowerCrownJewels/CubicCapEight.lean): Characteristic-2 finite-field geometry and index-2 Artin–Schreier subgroup pigeonhole lemma, explicit `(6q - 4)`-uniform cap-8 `3`-sunflower-free family of size `q^3` over any binary field `F` (`|F| ≥ 4`), instantiation on `GaloisField 2 m` (`m ≥ 2`), and privately padded universal lower bound `(k + 4)^3 < 12^3 * |F|` for all `k ≥ 20`.
