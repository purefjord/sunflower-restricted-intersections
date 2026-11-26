# [Restricted-Intersection Sunflower-Free Families](https://github.com/purefjord/sunflower-restricted-intersections/releases/download/latest-papers/restricted_intersection_sunflowers.pdf)

November 2026 edition · [Compiled PDF (latest CI release)](https://github.com/purefjord/sunflower-restricted-intersections/releases/download/latest-papers/restricted_intersection_sunflowers.pdf) · [LaTeX source](main.tex)

This standalone manuscript isolates the core unconditional theorems on restricted-intersection sunflower-free set families $`M_r(k, d)`$ in the fixed-$`d`$, growing-$`k`$ regime, together with a cap-free recurring-pair reduction:

1. **Quadratic ceiling at cap three (Theorem 1.2 & Proposition 1.3):** $`M_r(k, 3) = \Theta_r(k^2)`$ for every fixed $`r \ge 3`$, beating naive hitting-set induction by a factor of $`k`$ and yielding $`M_r(k, d) = O_{r,d}(k^{d-1})`$ for all $`d \ge 3`$ (Corollary 1.4).
2. **Cubic lower bound at cap eight (Theorem 1.5):** Explicit binary-field $`(6q-4)`$-uniform cap-8 $`3`$-sunflower-free family of size $`q^3`$, giving $`M_3(k, 8) > ((k+4)/12)^3`$ for all $`k \ge 20`$ and locating the superquadratic cap threshold in $`\{4,5,6,7,8\}`$.
3. **Arbitrary polynomial degree (Theorem 1.6):** Inductive linearized-polynomial construction over finite fields yielding $`M_3(k, D_m) = \Omega_m(k^m)`$ for every fixed $`m \ge 2`$ with $`D_m \le (4m)^{m-1}`$ and vanishing maximum point frequency $`\le 1/q`$.
4. **Cap-free recurring-pair bound (Theorem 1.7 & Corollary 1.8):** $`|\mathcal{F}| \le 4 L k^2 \bigl((r-1)S_r(w_L) + \frac{L-1}{4L}\bigr)^2`$ (and $`|\mathcal{F}| \le 4 k^2((r-1)S_r(w_1))^2`$ for $`L=1`$), upgrading any constant-base bound $`S_r(w) \le C_r^w`$ to a bound exponential in $`w_1(\mathcal{F})`$ rather than $`k`$.

## Lean 4 Formalization

Theorems 1.2, 1.5, and 1.7 are formally verified in Lean 4 / Mathlib with zero `sorry` and standard axioms `[propext, Classical.choice, Quot.sound]` only (see [`lean/formalization.yaml`](../../lean/formalization.yaml)):

* Theorem 1.2 & Eq. (1): [`CapThree.card_le_of_pairCap_two`](../../lean/SunflowerCrownJewels/CapThree.lean#L241), [`CapThree.card_le_of_pairCap_three`](../../lean/SunflowerCrownJewels/CapThree.lean#L957)
* Theorem 1.5: [`CubicCapEight.exists_cubic_cap_eight_field`](../../lean/SunflowerCrownJewels/CubicCapEight.lean#L1332), [`CubicCapEight.exists_cubic_cap_eight_pow_two`](../../lean/SunflowerCrownJewels/CubicCapEight.lean#L1348), [`CubicCapEight.exists_cubic_cap_eight_all_ranks`](../../lean/SunflowerCrownJewels/CubicCapEight.lean#L1370)
* Theorem 1.7: [`RecurringPairs.card_le_recurring_pairs_sharp`](../../lean/SunflowerCrownJewels/RecurringPairs.lean#L698), [`RecurringPairs.card_le_recurring_pairs`](../../lean/SunflowerCrownJewels/RecurringPairs.lean#L943), [`RecurringPairs.card_le_recurring_pairs_one`](../../lean/SunflowerCrownJewels/RecurringPairs.lean#L970)

Finite checks for Theorem 1.6 ($`m = 4`$) and the characteristic-5 mixing cap-8 remark are in [`scripts/verify_four_parameter_stage.py`](../../scripts/verify_four_parameter_stage.py) and [`scripts/verify_cubic_cap8.py`](../../scripts/verify_cubic_cap8.py).

## Building Locally

```sh
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
```

## Citation

```bibtex
@misc{lindstrom2026restricted_sunflowers,
  author       = {Christoffer Lindstr{\"o}m},
  title        = {Restricted-Intersection Sunflower-Free Families: Quadratic Ceiling at Cap Three, Cubic and Arbitrary-Degree Constructions, and a Recurring-Pair Reduction},
  howpublished = {GitHub repository \url{https://github.com/purefjord/sunflower-restricted-intersections}},
  year         = {2026},
  month        = nov
}
```
