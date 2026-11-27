# Sunflower-Free Families with Restricted Intersections

[![CI](https://github.com/purefjord/sunflower-restricted-intersections/actions/workflows/ci.yml/badge.svg)](https://github.com/purefjord/sunflower-restricted-intersections/actions/workflows/ci.yml)
[![Latest PDFs](https://img.shields.io/badge/PDF-latest--papers-blue)](https://github.com/purefjord/sunflower-restricted-intersections/releases/tag/latest-papers)

This repository contains mathematical manuscripts, **Lean 4 / Mathlib machine-checked proofs**, explicit finite-field constructions, and reproducible finite verification scripts studying **restricted-intersection sunflower-free set families** ($`M_r(k, d)`$) in the fixed-cap, growing-rank regime, together with a cap-free recurring-pair bound and a companion overlap-moment criterion.

### Direct PDF Downloads

Compiled automatically by GitHub Actions on every push to `main` (no login required):

* **Main manuscript:** [restricted_intersection_sunflowers.pdf](https://github.com/purefjord/sunflower-restricted-intersections/releases/download/latest-papers/restricted_intersection_sunflowers.pdf) ([LaTeX source](preprints/restricted-intersection-sunflowers/main.tex) · [README](preprints/restricted-intersection-sunflowers/README.md))
* **Companion note:** [erdos20_review_note.pdf](https://github.com/purefjord/sunflower-restricted-intersections/releases/download/latest-papers/erdos20_review_note.pdf) ([LaTeX source](preprints/overlap-moment-criterion/erdos20_review_note.tex) · [README](preprints/overlap-moment-criterion/README.md))

---

## Navigating the Collection

* Use the **[manuscript & theorem map](CONTENTS.md)** for a complete catalogue of every result, its Lean formalization, and its finite verifiers.
* [`preprints/`](preprints/) holds the standalone manuscripts, LaTeX sources, build instructions, and BibTeX blocks:
  * [`preprints/restricted-intersection-sunflowers/`](preprints/restricted-intersection-sunflowers/) — the main unconditional paper ($`M_r(k,3) = O(r^3 4^r k^2)`$, $`M_r(k, \{0, t, t+1, t+2\}) = \Theta_{r,t}(k^2)`$, $`M_r(k,d) = O_{r,d}(k^{d-1})`$, $`M_r(k,8) = \Omega(k^3)`$, $`M_r(k, 2^{2m-1}) = \Omega_m(k^m)`$, growing-cap superpolynomial lower bounds, and cap-free recurring-pair and recurring-$`t`$-tuple bounds).
  * [`preprints/overlap-moment-criterion/`](preprints/overlap-moment-criterion/) — the standalone October 2026 overlap-moment frequent-point criterion and finite stress checks.
* [`lean/`](lean/) contains the Lean 4 (`v4.37.0-rc1`) + Mathlib library (`SunflowerCrownJewels`, ~9,300 lines, **0 `sorry`**, 27 headline theorems audited in CI to depend only on `propext`, `Classical.choice`, and `Quot.sound`) and its machine-readable [formalization catalogue](lean/formalization.yaml).
* [`scripts/`](scripts/) contains standalone Python and Node.js finite verification scripts ([index](scripts/README.md)).
* [`archive/`](archive/) preserves the raw working session records and finite-search archives ([index](archive/README.md)).

---

## Summary of Main Results

Let $`M_r(k, L)`$ denote the maximum cardinality of an $`r`$-sunflower-free family of distinct sets of size at most $`k`$ with all pairwise intersections in $`L`$ (empty core allowed), and write $`M_r(k, d) := M_r(k, \{0, \dots, d\})`$.

| Result | Statement | Verification |
| :--- | :--- | :--- |
| **Cap-three quadratic ceiling** | $`9 M_r(k, 3) \le 4(4^{r-1} - 1)\bigl(4(r-1)^3 + 1\bigr) k^2 = O(r^3 4^r k^2)`$ ($`M_3(k, 3) \le 220 k^2`$) for all $`r \ge 3`$, $`k \ge 1`$; hence $`M_r(k, d) = O_{r,d}(k^{d-1})`$ for $`d \ge 3`$ | Lean 4 ([`CapThree.lean`](lean/SunflowerCrownJewels/CapThree.lean), [`IntervalCap.lean`](lean/SunflowerCrownJewels/IntervalCap.lean)) |
| **Shifted cap-interval ceilings** | Single-exponential-$`r`$ zero-exponent-loss reduction whenever $`d < (\sqrt{t} + 1)^2`$, giving $`M_r(k, \{0, t, t+1, t+2\}) = \Theta_{r,t}(k^2)`$ for all $`t \ge 1`$ ($`M_3(k, \{0,2,3,4\}) \le 4231 k^2`$, $`M_r(k, \{0,3,4,5,6\}) = O_r(k^3)`$), plus $`M_r(k, 2) > k^2/36`$ ($`k \ge 6`$) | Lean 4 ([`IntervalCap.lean`](lean/SunflowerCrownJewels/IntervalCap.lean)) & Python ([`verify_interval_cap.py`](scripts/verify_interval_cap.py)) |
| **Cap-eight cubic lower bound** | Explicit $`\mathbb{F}_{2^m}`$ $`(6q-4)`$-uniform cap-8 $`3`$-sunflower-free family of size $`q^3`$, giving $`M_r(k, 8) \ge M_3(k, 8) > \bigl((k+4)/12\bigr)^3`$ for all $`r \ge 3`$, $`k \ge 20`$; locates the superquadratic threshold in $`4 \le \dots \le d_0(4) \le d_0(3) \le 8`$ | Lean 4 ([`CubicCapEight.lean`](lean/SunflowerCrownJewels/CubicCapEight.lean)) |
| **Arbitrary polynomial degree & growing-cap bridge** | Characteristic-$`2`$ subspace-scaled linearized construction over $`\mathbb{F}_{2^e}`$ ($`e \ge m-1`$) gives $`M_r(k, 2^{2m-1}) > (k / 2^{m+2})^m`$ ($`D_m \le 2^{2m-1} - 6`$, $`\alpha(d) \ge (\frac{1}{2} - o(1))\log_2 d`$) and for any growing cap $`8 \le d \le k/2`$, $`M_r(k, d) > (k / (4\sqrt{2d}))^{\lfloor\frac{1}{2}\log_2(2d)\rfloor}`$ | Lean 4 ([`BinaryPolyDegree.lean`](lean/SunflowerCrownJewels/BinaryPolyDegree.lean)) & Python ([`verify_binary_poly_degree.py`](scripts/verify_binary_poly_degree.py)) |
| **Cap-free recurring-pair & recurring-$`t`$-tuple bounds** | $`\lvert\mathcal{F}\rvert \le 4 L k^2 \bigl((r-1)S_r(w_L) + \frac{L-1}{4L}\bigr)^2`$ ($`L=1`$: $`4 k^2 ((r-1)S_r(w_1))^2`$) and for every $`t \ge 2`$, $`\lvert\mathcal{F}\rvert \le L k^t \bigl(\frac{t!}{t!-1}(r-1)S_r(w_L^{(t)}) + \frac{B(t)-1}{t!-1}\bigr)^t \le L k^t (2(r-1)S_r(w_L^{(t)}) + 1)^t`$ ($`B(t) \le t!`$) | Lean 4 ([`RecurringPairs.lean`](lean/SunflowerCrownJewels/RecurringPairs.lean), [`RecurringTuples.lean`](lean/SunflowerCrownJewels/RecurringTuples.lean)) & Python ([`verify_recurring_tuples.py`](scripts/verify_recurring_tuples.py)) |
| **Overlap-moment criterion** *(companion)* | Under $`\mathbb{E}\lvert A\cap B\rvert \le 1`$, $`\mathrm{Var}(\lvert A\cap B\rvert) \le \mathbb{E}\lvert A\cap B\rvert`$, and no core-$`\le 1`$ $`r`$-sunflower, $`\max_x p_x > q_r^{\ast}`$ ($`q_3^{\ast} = 1/288`$) | Lean 4 ([`OverlapMoment.lean`](lean/SunflowerCrownJewels/OverlapMoment.lean)) |

---

## Scope, Context & Provenance

* **Relation to Erdős Problem #20:** On November 24, 2026, OpenAI released a Lean-formalized preprint ([*An exponential bound for sunflowers*](https://github.com/openai/math/blob/main/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf)) proving the unrestricted fixed-petal bound $`S_r(k) \le C_r^k`$. That exponential bound is orthogonal to the **fixed-cap polynomial regime** $`M_r(k, d)`$ studied here (the superquadratic threshold $`d \in \{4,5,6,7,8\}`$, the cap-four quadratic question $`M_3(k,4) = O(k^2)`$, and the polynomial exponent growth $`\alpha(d)`$ all remain open). Combining any constant-base bound $`S_r(w) \le C_r^w`$ with our recurring-pair theorem upgrades it to $`\lvert\mathcal{F}\rvert \le 4(r-1)^2 k^2 C_r^{2 w_1}`$; meanwhile, the companion note's extraction target ("Missing theorem E") becomes vacuous under $`S_r(k) \le C_r^k`$.
* **How the results were produced:** The mathematical exploration, constructions, proofs, Lean 4 formalizations, and exposition in this repository were developed with substantial AI assistance (ChatGPT/Codex and Gemini). The formalized theorems in `lean/` are machine-checked by Lean 4 with zero `sorry` and standard axioms only; unformalized results in [`preprints/`](preprints/) and [`archive/`](archive/) have not undergone independent expert peer review. We defer fully to the mathematics community on matters of credit, priority, and concurrent work.

---

## License

* **Lean 4 formalizations, CI workflows & verification scripts (`lean/`, `scripts/`, `*.py`, `*.js`):** [MIT License](LICENSE).
* **Manuscripts, notes, TeX sources & PDFs (`preprints/`, `archive/`):** [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) (see [LICENSE](LICENSE)).
