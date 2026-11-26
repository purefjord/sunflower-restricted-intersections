# Contents & Manuscript Map

A complete index of the manuscripts, Lean 4 formalizations, finite verification scripts, and raw research records in this repository.

---

## 1. Standalone Preprints

### 1.1 Restricted-Intersection Sunflower-Free Families
* **Directory:** [`preprints/restricted-intersection-sunflowers/`](preprints/restricted-intersection-sunflowers/)
* **PDF (auto-built from `main`):** [restricted_intersection_sunflowers.pdf](https://github.com/purefjord/sunflower-restricted-intersections/releases/download/latest-papers/restricted_intersection_sunflowers.pdf)
* **LaTeX source:** [`preprints/restricted-intersection-sunflowers/main.tex`](preprints/restricted-intersection-sunflowers/main.tex)
* **Contents:**
  * **Theorem 1.2 & Proposition 1.3** — Quadratic ceiling $`M_r(k, 3) = \Theta_r(k^2)`$ for all $`r \ge 3`$ and explicit cap-2 lower bound $`M_r(k, 2) > k^2/81`$ ($`k \ge 9`$).
    * Lean 4: [`CapThree.lean`](lean/SunflowerCrownJewels/CapThree.lean) (`card_le_of_pairCap_two`, `card_le_of_pairCap_three`)
  * **Corollary 1.4** — Fixed-cap upper bound $`M_r(k, d) = O_{r,d}(k^{d-1})`$ for all $`r \ge 3`$, $`d \ge 3`$.
  * **Theorem 1.5** — Explicit $`\mathbb{F}_{2^m}`$ cap-8 cubic lower bound $`M_3(k, 8) > ((k+4)/12)^3`$ ($`k \ge 20`$), pinning the superquadratic cap threshold to $`d \in \{4,5,6,7,8\}`$.
    * Lean 4: [`CubicCapEight.lean`](lean/SunflowerCrownJewels/CubicCapEight.lean) (`exists_cubic_cap_eight_field`, `exists_cubic_cap_eight_pow_two`, `exists_cubic_cap_eight_all_ranks`)
    * Complementary char-5 mixing $`\{3,8\}`$ construction checked in [`scripts/verify_cubic_cap8.py`](scripts/verify_cubic_cap8.py).
  * **Theorem 1.6** — Inductive linearized-polynomial construction achieving every fixed polynomial degree: $`M_3(k, D_m) = \Omega_m(k^m)`$ with $`D_m \le (4m)^{m-1}`$ and max point frequency $`\le 1/q`$.
    * Finite $`m=4`$ check: [`scripts/verify_four_parameter_stage.py`](scripts/verify_four_parameter_stage.py).
  * **Theorem 1.7 & Corollary 1.8** — Cap-free recurring-pair clique bound $`|\mathcal{F}| \le 4 L k^2\bigl((r-1)S_r(w_L) + \frac{L-1}{4L}\bigr)^2`$ and sharp $`L=1`$ corollary $`|\mathcal{F}| \le 4k^2((r-1)S_r(w_1))^2`$.
    * Lean 4: [`RecurringPairs.lean`](lean/SunflowerCrownJewels/RecurringPairs.lean) (`card_le_recurring_pairs_sharp`, `card_le_recurring_pairs`, `card_le_recurring_pairs_one`)

### 1.2 An Overlap-Moment Criterion for Sunflowers *(Companion Note)*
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
* **Audit status:** 12 headline theorems audited automatically in CI (`.github/workflows/ci.yml`), zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only.

---

## 3. Finite Verification Scripts

* **Directory:** [`scripts/`](scripts/) ([full index](scripts/README.md))
* Covers finite-field forced-mate identities, degree-$`(2p-1)`$ resonance, char-5 cap-8 mixing and deletions, the 4-parameter linearized stage ($`m=4`$), signed two-sided point links, two-orbit symmetry & Graham–Pollak defect checks, shuffled cubic charts, Zykov link extrema, projective normal curves, and singleton-core survival. All 10 scripts run in CI.

---

## 4. Raw Research Records & Archive

* **Directory:** [`archive/`](archive/) ([full index](archive/README.md))
* [`archive/erdos20_research_record.pdf`](archive/erdos20_research_record.pdf) — 201-page working research record (19–20 Nov 2026), containing additional unformalized material (cap-2 stability $`p_3 \ge 1/36 - o(1)`$, intersecting cap-4 bound $`\limsup I_3(k,4)/k^3 \le 1/6`$, edited ternary cubic charts, Deligne Weil II bootstrap).
* [`archive/quadratic_and_cubic_scales.md`](archive/quadratic_and_cubic_scales.md) — Continuation working log (23–26 Nov 2026), including the two-orbit quadratic theorem, balanced bipartite point-link graphon limit, multiplicity bounds, and characteristic-5 forced-mate equidistribution.
* [`archive/erdos20_capacity_and_ground27.zip`](archive/erdos20_capacity_and_ground27.zip) — Finite support-30, rank-5 equality-case search archive (19 Oct 2026).
