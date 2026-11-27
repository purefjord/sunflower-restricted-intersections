# Contents & Manuscript Map

A complete index of the manuscripts, Lean 4 formalizations, finite verification scripts, and raw research records in this repository.

---

## 1. Standalone Preprints

### 1.1 Restricted-Intersection Sunflower-Free Families
* **Directory:** [`preprints/restricted-intersection-sunflowers/`](preprints/restricted-intersection-sunflowers/)
* **PDF (auto-built from `main`):** [restricted_intersection_sunflowers.pdf](https://github.com/purefjord/sunflower-restricted-intersections/releases/download/latest-papers/restricted_intersection_sunflowers.pdf)
* **LaTeX source:** [`preprints/restricted-intersection-sunflowers/main.tex`](preprints/restricted-intersection-sunflowers/main.tex)
* **Contents:**
  * **Theorem 1.2 & Proposition 1.3** — Single-exponential-$`r`$ quadratic ceiling $`9 M_r(k, 3) \le 4(4^{r-1}-1)(4(r-1)^3+1) k^2 = O(r^3 4^r k^2)`$ ($`M_3(k, 3) \le 220 k^2`$) for all $`r \ge 3`$ and explicit shifted quadratic lower bound $`M_r(k, \{0, t, t+1, t+2\}) > ((k - t + 1)/6)^2`$ ($`M_r(k, 2) > k^2/36`$ for $`k \ge 6`$).
    * Lean 4: [`CapThree.lean`](lean/SunflowerCrownJewels/CapThree.lean) (`card_le_of_pairCap_two`, `card_le_of_pairCap_three`), [`IntervalCap.lean`](lean/SunflowerCrownJewels/IntervalCap.lean) (`exists_quadratic_interval_field`, `exists_quadratic_interval_all_ranks`)
  * **Corollary 1.4 & Theorem 1.5** — Fixed-cap upper bound $`M_r(k, d) = O_{r,d}(k^{d-1})`$ ($`d \ge 3`$) and single-exponential-$`r`$ zero-exponent-loss shifted cap-interval ceilings $`M_r(k, \{0, t, t+1, t+2\}) = \Theta_{r,t}(k^2)`$ for all $`t \ge 1`$ (including $`M_3(k, \{0,2,3,4\}) \le 4231 k^2`$ and $`M_r(k, \{0,3,4,5,6\}) = O_r(k^3)`$).
    * Lean 4: [`IntervalCap.lean`](lean/SunflowerCrownJewels/IntervalCap.lean) (`card_le_of_pairCap`, `card_le_of_pairInterInInterval_step`, `card_le_of_pairInterInInterval_width_two`, `card_le_cap_four_no_singletons`, `card_le_cap_six_min_three`)
    * Python check: [`scripts/verify_interval_cap.py`](scripts/verify_interval_cap.py)
  * **Theorem 1.6** — Explicit $`\mathbb{F}_{2^m}`$ cap-8 cubic lower bound $`M_r(k, 8) \ge M_3(k, 8) > ((k+4)/12)^3`$ ($`r \ge 3`$, $`k \ge 20`$), locating the superquadratic cap threshold in $`4 \le \dots \le d_0(4) \le d_0(3) \le 8`$.
    * Lean 4: [`CubicCapEight.lean`](lean/SunflowerCrownJewels/CubicCapEight.lean) (`exists_cubic_cap_eight_field`, `exists_cubic_cap_eight_pow_two`, `exists_cubic_cap_eight_all_ranks`)
    * Complementary char-5 mixing $`\{3,8\}`$ construction checked in [`scripts/verify_cubic_cap8.py`](scripts/verify_cubic_cap8.py).
  * **Theorem 1.7** — Inductive characteristic-$`2`$ subspace-scaled linearized construction achieving every fixed polynomial degree at exponential cap: $`M_r(k, 2^{2m-1}) > (k/2^{m+2})^m`$ ($`D_m \le 2^{2m-1} - 6`$, $`\alpha(d) \ge (\frac{1}{2} - o(1))\log_2 d`$), plus growing-cap ($`8 \le d \le k/2`$) and half-rank diagonal ($`d = \lfloor k/2 \rfloor`$) superpolynomial lower bounds.
    * Lean 4: [`BinaryPolyDegree.lean`](lean/SunflowerCrownJewels/BinaryPolyDegree.lean) (`exists_binary_poly_degree_field`, `exists_binary_poly_degree_pow_two`, `exists_binary_poly_degree_all_ranks`, `exists_binary_growing_cap`, `exists_binary_diagonal_superpoly`)
    * Python checks: [`scripts/verify_binary_poly_degree.py`](scripts/verify_binary_poly_degree.py), plus odd-char $`m=4`$ comparison in [`scripts/verify_four_parameter_stage.py`](scripts/verify_four_parameter_stage.py).
  * **Theorem 1.8, Corollary 1.9 & Theorem 1.10** — Cap-free recurring-pair bound $`|\mathcal{F}| \le 4 L k^2\bigl((r-1)S_r(w_L) + \frac{L-1}{4L}\bigr)^2`$ ($`L=1`$: $`4k^2((r-1)S_r(w_1))^2`$) and recurring-$`t`$-tuple generalization $`|\mathcal{F}| \le L k^t \bigl(\frac{t!}{t!-1}(r-1)S_r(w_L^{(t)}) + \frac{B(t)-1}{t!-1}\bigr)^t`$ ($`t \ge 2`$, $`B(t) \le t!`$).
    * Lean 4: [`RecurringPairs.lean`](lean/SunflowerCrownJewels/RecurringPairs.lean) (`card_le_recurring_pairs_sharp`, `card_le_recurring_pairs`, `card_le_recurring_pairs_one`), [`RecurringTuples.lean`](lean/SunflowerCrownJewels/RecurringTuples.lean) (`card_le_recurring_tuples_sharp`, `card_le_recurring_tuples`, `card_le_recurring_tuples_nat`)
    * Python check: [`scripts/verify_recurring_tuples.py`](scripts/verify_recurring_tuples.py)

### 1.2 Structural Rigidity of Cap-Four Sunflower-Free Set Families
* **Directory:** [`preprints/cap-four-rigidity/`](preprints/cap-four-rigidity/)
* **PDF (auto-built from `main`):** [cap_four_rigidity.pdf](https://github.com/purefjord/sunflower-restricted-intersections/releases/download/latest-papers/cap_four_rigidity.pdf)
* **LaTeX source:** [`preprints/cap-four-rigidity/main.tex`](preprints/cap-four-rigidity/main.tex)
* **Contents:**
  * **Theorems 2.1, 2.4 & 2.5; Lemma 2.2; Corollary 2.3** — Exact cap-4 factorial-moment defect identity, triangle-free disjointness dichotomy, unique balanced bipartite point-link graphon limit $`W_{\mathrm{bip}}`$ ($`2/3`$ across, $`0`$ within), and spectral $`C_3/C_4`$ cycle supersaturation ($`\frac{9}{4}(\frac{2}{81}-\bar{t}_4) \le \bar{t}_3 \le 3(\frac{2}{81}-\bar{t}_4)`$, $`\liminf \bar{k} S_1 \ge \frac{81}{4}\varepsilon^2`$).
    * Lean 4: [`CapFourRigidity.lean`](lean/SunflowerCrownJewels/CapFourRigidity.lean) (`cap_four_moment_defect_identity`, `exists_subfamily_small_disj_or_intersecting`, `spectral_cycle_supersaturation`, `spectral_cycle_multiplicity_two`)
  * **Theorems 3.1, 3.2 & 3.5; Propositions 3.3 & 3.4** — Finite Graham–Pollak defect inequality $`\sum_{i \neq j}(L(i,j)-1)^2 \ge \frac{n^2}{h+1} - n`$ & biclique bound $`h \ge n - 1`$, two-orbit cap-four quadratic ceiling $`M_3^{\text{2-orbit}}(k,4) = O(k^2)`$ (plus incidence-transitive variant and symmetric supersaturation $`\liminf \bar{k} S_1 \ge 1/324`$), and matching explicit two-orbit $`\{1, 4\}`$ construction of size $`q^2`$ over $`\mathbb{F}_q`$ ($`q \equiv 3 \bmod 4`$) padded to all ranks $`k \ge 14`$.
    * Lean 4: [`CapFourRigidity.lean`](lean/SunflowerCrownJewels/CapFourRigidity.lean) (`graham_pollak_defect_ineq`, `graham_pollak_biclique_partition`, `exists_two_orbit_one_four_field`, `exists_two_orbit_one_four_all_ranks`)
  * **Theorems 4.1, 4.3, 4.4 & 4.5** — Four-set multiplicity bound $`72|\mathcal{C}|^2 \le d\bigl(|\mathcal{F}|\binom{k}{2}\bigr)^2`$ ($`|\mathcal{F}| = O(k^2\sqrt{\max(1,D)})`$), cap-free variable-intersection bound $`(r-1)|\mathcal{F}| \le 4k((r-1)+(k-1)(t-1))`$, $`|\mathcal{I}(\mathcal{F})| \ge |\mathcal{F}| - 1`$ distinct realized intersections, and uniform $`5/9`$ global row-retention lower bound.
    * Lean 4: [`CapFourRigidity.lean`](lean/SunflowerCrownJewels/CapFourRigidity.lean) (`card_fourInter_le_of_pair_multiplicity`, `card_le_of_min_inter_and_pair_codegree`, `card_realized_intersections_ge`)
  * **Theorems 5.1, 5.4, 5.6 & 5.8; Proposition 5.3; Corollary 5.7** — Odd-conflict $`3`$-sunflower-freeness and finite zero-conflict clique bound $`|\mathcal{F}| \le 2^k \omega(H)`$, signed energy $`B`$ dichotomy (diverging rank vs.\ four-point tournament sink test), exact subset-parity identity & sharp $`m=2`$ private-subset bound ($`3 S_{\mathrm{odd}} \le 2 S_{\mathrm{all}} + S_{\mathrm{priv,odd}}`$, giving $`\frac{1+2\gamma}{3} - o(1)`$ private-triple fraction), and explicit $`\mathbb{F}_{3^e}/\mathbb{F}_{2^b}`$ balanced point-link model with $`\Theta(k^2)`$ private triples per row (and exact $`(2/3, 1/3 - 1/n)`$ global pair densities in the two-root version).
    * Lean 4: [`CapFourRigidity.lean`](lean/SunflowerCrownJewels/CapFourRigidity.lean) (`sunflowerFree_of_odd_sign_conflicts`, `subset_parity_identity`, `private_odd_subset_bound`, `card_le_two_pow_mul_zeroConflict_clique`), [`SignedPointLink.lean`](lean/SunflowerCrownJewels/SignedPointLink.lean) (`exists_signed_point_link_field`, `exists_signed_point_link_pow_three`, `exists_two_root_signed_point_link_pow_three`)
    * Python checks: [`scripts/verify_cap4_rigidity.py`](scripts/verify_cap4_rigidity.py), [`scripts/verify_two_orbit_symmetry.py`](scripts/verify_two_orbit_symmetry.py), [`scripts/verify_point_link_triples.py`](scripts/verify_point_link_triples.py)

### 1.3 An Overlap-Moment Criterion for Sunflowers *(Companion Note)*
* **Directory:** [`preprints/overlap-moment-criterion/`](preprints/overlap-moment-criterion/)
* **PDF (auto-built from `main`):** [erdos20_review_note.pdf](https://github.com/purefjord/sunflower-restricted-intersections/releases/download/latest-papers/erdos20_review_note.pdf) (also committed locally at [`erdos20_review_note.pdf`](preprints/overlap-moment-criterion/erdos20_review_note.pdf))
* **LaTeX source:** [`preprints/overlap-moment-criterion/erdos20_review_note.tex`](preprints/overlap-moment-criterion/erdos20_review_note.tex)
* **Contents:**
  * **Theorem 1 & Proposition 2** — Under $`M = \mathbb{E}|A\cap B| \le 1`$, $`\mathrm{Var}(|A\cap B|) \le M`$, and no $`r`$-sunflower of core size $`\le 1`$, $`\max_x p_x > q_r^*`$ ($`q_3^* = 1/288`$).
  * **Theorem 3** — Exact maximal-core reduction from Missing Theorem E to $`|\mathcal{F}| \le \kappa_r^k`$ *(now vacuous under a constant-base bound $`S_r(k) \le C_r^k`$ such as OpenAI's Nov 2026 preprint)*.
  * Lean 4: [`OverlapMoment.lean`](lean/SunflowerCrownJewels/OverlapMoment.lean) (`weighted_turan`, `exists_frequent_point_three`, `exists_frequent_point_general`, `sunflower_bound_of_missing_theorem_E`)
  * Verifiers: [`verify_tail_free.py`](preprints/overlap-moment-criterion/verify_tail_free.py), [`verify_review_note.py`](preprints/overlap-moment-criterion/verify_review_note.py)

---

## 2. Lean 4 Formalization Library

* **Directory:** [`lean/`](lean/)
* **Documentation:** [`lean/README.md`](lean/README.md)
* **Machine-readable catalogue:** [`lean/formalization.yaml`](lean/formalization.yaml)
* **Toolchain:** `leanprover/lean4:v4.37.0-rc1` (with Mathlib pinned in [`lean/lake-manifest.json`](lean/lake-manifest.json))
* **Audit status:** 45 headline theorems audited automatically in CI (`.github/workflows/ci.yml`), zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only.

---

## 3. Finite Verification Scripts

* **Directory:** [`scripts/`](scripts/) ([full index](scripts/README.md))
* Covers shifted cap-interval discriminants and constructions, characteristic-2 subspace arbitrary-degree and growing-cap constructions ($`m = 2, 3, 4`$), Bell/Stirling recurring $`t`$-tuple obstruction counts and single-exponential-$`r`$ constants, cap-four defect identity / spectral supersaturation / multiplicity / signed clique checks, odd-char linearized $`m = 4`$ checks, finite-field forced-mate identities, degree-$`(2p-1)`$ resonance, char-5 cap-8 mixing and deletions, signed two-sided point links, two-orbit symmetry & Graham–Pollak defect checks, shuffled cubic charts, Zykov link extrema, projective normal curves, and singleton-core survival. All 14 scripts run in CI.

---

## 4. Raw Research Records & Archive

* **Directory:** [`archive/`](archive/) ([full index](archive/README.md))
* [`archive/erdos20_research_record.pdf`](archive/erdos20_research_record.pdf) — 201-page working research record (19–20 Nov 2026), containing additional unformalized material (cap-2 stability $`p_3 \ge 1/36 - o(1)`$, intersecting cap-4 bound $`\limsup I_3(k,4)/k^3 \le 1/6`$, edited ternary cubic charts, Deligne Weil II bootstrap).
* [`archive/quadratic_and_cubic_scales.md`](archive/quadratic_and_cubic_scales.md) — Continuation working log (23–26 Nov 2026), including the two-orbit quadratic theorem, balanced bipartite point-link graphon limit, multiplicity bounds, and characteristic-5 forced-mate equidistribution.
* [`archive/erdos20_capacity_and_ground27.zip`](archive/erdos20_capacity_and_ground27.zip) — Finite support-30, rank-5 equality-case search archive (19 Oct 2026).
