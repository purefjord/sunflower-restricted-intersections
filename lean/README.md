# `SunflowerCrownJewels` — Lean 4 Formalization

Machine-checked **Lean 4 + Mathlib** proofs of all main theorems in this repository, with **zero `sorry`** and **zero custom axioms**.

## Build & Verify

Install [elan](https://github.com/leanprover/elan), then run:

```bash
cd lean
lake exe cache get   # fetch prebuilt Mathlib .olean cache
lake build           # compile and check all modules
```

To audit the exact axiom footprint of all 45 headline theorems:

```bash
lake env lean --stdin <<'EOF'
import SunflowerCrownJewels
#print axioms SunflowerCrownJewels.CapThree.card_le_of_pairCap_two
#print axioms SunflowerCrownJewels.CapThree.card_le_of_pairCap_three
#print axioms SunflowerCrownJewels.IntervalCap.card_le_of_pairCap
#print axioms SunflowerCrownJewels.IntervalCap.card_le_of_pairInterInInterval_step
#print axioms SunflowerCrownJewels.IntervalCap.card_le_of_pairInterInInterval_width_two
#print axioms SunflowerCrownJewels.IntervalCap.card_le_cap_four_no_singletons
#print axioms SunflowerCrownJewels.IntervalCap.card_le_cap_six_min_three
#print axioms SunflowerCrownJewels.IntervalCap.exists_quadratic_interval_field
#print axioms SunflowerCrownJewels.IntervalCap.exists_quadratic_interval_all_ranks
#print axioms SunflowerCrownJewels.OverlapMoment.weighted_turan
#print axioms SunflowerCrownJewels.OverlapMoment.exists_frequent_point_three
#print axioms SunflowerCrownJewels.OverlapMoment.exists_frequent_point_general
#print axioms SunflowerCrownJewels.OverlapMoment.sunflower_bound_of_missing_theorem_E
#print axioms SunflowerCrownJewels.RecurringPairs.card_le_recurring_pairs_sharp
#print axioms SunflowerCrownJewels.RecurringPairs.card_le_recurring_pairs
#print axioms SunflowerCrownJewels.RecurringPairs.card_le_recurring_pairs_one
#print axioms SunflowerCrownJewels.RecurringTuples.card_le_recurring_tuples_sharp
#print axioms SunflowerCrownJewels.RecurringTuples.card_le_recurring_tuples
#print axioms SunflowerCrownJewels.RecurringTuples.card_le_recurring_tuples_nat
#print axioms SunflowerCrownJewels.CubicCapEight.exists_cubic_cap_eight_field
#print axioms SunflowerCrownJewels.CubicCapEight.exists_cubic_cap_eight_pow_two
#print axioms SunflowerCrownJewels.CubicCapEight.exists_cubic_cap_eight_all_ranks
#print axioms SunflowerCrownJewels.BinaryPolyDegree.exists_binary_poly_degree_field
#print axioms SunflowerCrownJewels.BinaryPolyDegree.exists_binary_poly_degree_pow_two
#print axioms SunflowerCrownJewels.BinaryPolyDegree.exists_binary_poly_degree_all_ranks
#print axioms SunflowerCrownJewels.BinaryPolyDegree.exists_binary_growing_cap
#print axioms SunflowerCrownJewels.BinaryPolyDegree.exists_binary_diagonal_superpoly
#print axioms SunflowerCrownJewels.CapFourRigidity.cap_four_moment_defect_identity
#print axioms SunflowerCrownJewels.CapFourRigidity.exists_subfamily_small_disj_or_intersecting
#print axioms SunflowerCrownJewels.CapFourRigidity.spectral_cycle_supersaturation
#print axioms SunflowerCrownJewels.CapFourRigidity.spectral_cycle_multiplicity_two
#print axioms SunflowerCrownJewels.CapFourRigidity.graham_pollak_defect_ineq
#print axioms SunflowerCrownJewels.CapFourRigidity.graham_pollak_biclique_partition
#print axioms SunflowerCrownJewels.CapFourRigidity.exists_two_orbit_one_four_field
#print axioms SunflowerCrownJewels.CapFourRigidity.exists_two_orbit_one_four_all_ranks
#print axioms SunflowerCrownJewels.CapFourRigidity.card_fourInter_le_of_pair_multiplicity
#print axioms SunflowerCrownJewels.CapFourRigidity.card_le_of_min_inter_and_pair_codegree
#print axioms SunflowerCrownJewels.CapFourRigidity.card_realized_intersections_ge
#print axioms SunflowerCrownJewels.CapFourRigidity.sunflowerFree_of_odd_sign_conflicts
#print axioms SunflowerCrownJewels.CapFourRigidity.subset_parity_identity
#print axioms SunflowerCrownJewels.CapFourRigidity.private_odd_subset_bound
#print axioms SunflowerCrownJewels.CapFourRigidity.card_le_two_pow_mul_zeroConflict_clique
#print axioms SunflowerCrownJewels.SignedPointLink.exists_signed_point_link_field
#print axioms SunflowerCrownJewels.SignedPointLink.exists_signed_point_link_pow_three
#print axioms SunflowerCrownJewels.SignedPointLink.exists_two_root_signed_point_link_pow_three
EOF
```

Every theorem above depends exclusively on Lean's three standard foundations: `[propext, Classical.choice, Quot.sound]`.

## Modules

See [`formalization.yaml`](formalization.yaml) for the machine-readable mapping between manuscript theorems and Lean declarations.

* [`SunflowerCrownJewels/Basic.lean`](SunflowerCrownJewels/Basic.lean): Core definitions (`IsSunflower`, `IsSmallCoreSunflower`, `SunflowerFree`, `SmallCoreSunflowerFree`, `PairCap`, `RankLe`, `Uniform`) and monotonicity lemmas.
* [`SunflowerCrownJewels/CapThree.lean`](SunflowerCrownJewels/CapThree.lean): Hitting-set bounds for caps 0, 1, 2 (`M_r(k,2) ≤ (r-1)^3 k^2`), covariance inequality, disjoint-pair lower bound, greedy disjoint-clique induction, and the single-exponential-`r` cap-3 quadratic bound (`9 * |F| ≤ 4 (4^{r-1} - 1) (4(r-1)^3 + 1) k^2`, giving `|F| ≤ 220 k^2` at `r = 3`) for all `r ≥ 3`, `k ≥ 1`.
* [`SunflowerCrownJewels/IntervalCap.lean`](SunflowerCrownJewels/IntervalCap.lean): General fixed-cap bound `M_r(k, d) = O_{r,d}(k^{d-1})`, single-exponential-`r` zero-exponent-loss shifted cap-interval reduction whenever `(t + d - 1)^2 < 4 t d`, unconditional quadratic ceiling `M_r(k, {0, t, t+1, t+2}) = Θ_{r,t}(k^2)` (including `M_3(k, {0,2,3,4}) ≤ 4231 k^2` and `M_r(k, {0,3,4,5,6}) = O_r(k^3)`), and matching finite-field quadratic lower bound (`M_r(k, 2) > k^2 / 36` for `k ≥ 6`).
* [`SunflowerCrownJewels/OverlapMoment.lean`](SunflowerCrownJewels/OverlapMoment.lean): Elementary finite-induction proof of the weighted Turán bound, local intersection inequality, exact covariance energy identity, restriction bounds, Theorem 1 (`q > 1/288` for `r = 3`), Proposition 2 (`q > q_r^*` for all `r ≥ 3`), and Theorem 3 (exact maximal-core reduction from Missing Theorem E to `|F| ≤ κ_r^k`).
* [`SunflowerCrownJewels/RecurringPairs.lean`](SunflowerCrownJewels/RecurringPairs.lean): Finite Bernoulli expectation on `F.powerset`, counting bounds for marked row pairs and triples, deletion, signature compression, private padding, and the cap-free recurring-pair clique bound (Eq. 38) plus the sharper `L = 1` integer corollary (`|F| ≤ 4 k^2 ((r-1) S_r)^2`).
* [`SunflowerCrownJewels/RecurringTuples.lean`](SunflowerCrownJewels/RecurringTuples.lean): Generalization of `RecurringPairs` to arbitrary `t`-tuples (`t ≥ 2`), proving `B(t) ≤ t!`, uniform Stirling-partition obstruction counts `t! * |M_{s+1}| ≤ S(t, s) * L * |F|^s * k^t`, and `|F| ≤ L k^t (t!/(t!-1) * (r-1) S_r + (B(t)-1)/(t!-1))^t ≤ L k^t (2(r-1)S_r + 1)^t`.
* [`SunflowerCrownJewels/CubicCapEight.lean`](SunflowerCrownJewels/CubicCapEight.lean): Characteristic-2 finite-field geometry and index-2 Artin–Schreier subgroup pigeonhole lemma, explicit `(6q - 4)`-uniform cap-8 `3`-sunflower-free family of size `q^3` over any binary field `F` (`|F| ≥ 4`), instantiation on `GaloisField 2 m` (`m ≥ 2`), and privately padded universal lower bound `(k + 4)^3 < 12^3 * |F|` for all `k ≥ 20`.
* [`SunflowerCrownJewels/BinaryPolyDegree.lean`](SunflowerCrownJewels/BinaryPolyDegree.lean): Characteristic-2 subspace-scaled linearized polynomial construction achieving every fixed polynomial degree `m ≥ 2` at exponential pair cap `D_m ≤ 2^{2m-1} - 6`, width `< 2^{m+1} q`, and max point frequency `≤ 1/q`, yielding `k^m < (2^{m+2})^m * |F|` for all `r ≥ 3`, `m ≥ 2`, `k ≥ 2^{2m}`, plus growing-cap (`8 ≤ d ≤ k/2`) and half-rank diagonal (`d = k/2`) superpolynomial lower bounds.
* [`SunflowerCrownJewels/CapFourRigidity.lean`](SunflowerCrownJewels/CapFourRigidity.lean): Fifteen finite structural rigidity theorems for cap-four sunflower-free families: exact cap-4 factorial-moment defect identity, triangle-free disjointness dichotomy, spectral `C_3`/`C_4` cycle supersaturation and multiplicity-two thresholds, finite Graham–Pollak defect inequality and biclique partition bound, symmetric two-orbit `{1, 4}` quadratic construction over `𝔽_q` (`q ≡ 3 mod 4`) and all ranks `k ≥ 14` with explicit transitive ground automorphisms, four-set multiplicity bound (`72 |C|^2 ≤ d (|F| C(k,2))^2`), variable-intersection finite bound, `m - 1` distinct realized pair intersections, odd-conflict 3-sunflower-freeness, exact subset-parity double-counting identity, sharp `m = 2` private-subset bound (`3 S_odd ≤ 2 S_all + S_{priv,odd}`), and finite signed zero-conflict clique inequality (`|F| ≤ 2^k ω(H)`).
* [`SunflowerCrownJewels/SignedPointLink.lean`](SunflowerCrownJewels/SignedPointLink.lean): Three headline theorems formalizing Theorem 5.8 (explicit `𝔽_{3^e}/𝔽_{2^b}` single-root and two-root signed two-sided cap-4 point-link constructions of width `2q + 2Q + 2`, exact `{1, 4}` pairwise intersections, exact `1` sign conflict per distinct pair, `SunflowerFree 3`, exact `q * s` grid private triples through the root per row saturating `C(q, 2)` when `s = (q - 1)/2`, and exact `(2/3, 1/3 - 1/n)` global pair densities in the two-root family).
