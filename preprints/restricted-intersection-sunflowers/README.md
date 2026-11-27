# [Restricted-Intersection Sunflower-Free Families](https://github.com/purefjord/sunflower-restricted-intersections/releases/download/latest-papers/restricted_intersection_sunflowers.pdf)

November 2026 edition · [Compiled PDF (latest CI release)](https://github.com/purefjord/sunflower-restricted-intersections/releases/download/latest-papers/restricted_intersection_sunflowers.pdf) · [LaTeX source](main.tex)

This standalone manuscript isolates the core unconditional theorems on restricted-intersection sunflower-free set families $`M_r(k, L)`$ and $`M_r(k, d)`$ in the fixed-cap, growing-$`k`$ regime, together with a cap-free recurring-pair reduction:

1. **Quadratic ceiling at cap three & shifted cap intervals (Theorems 1.2 & 1.5, Proposition 1.3, Corollary 1.4):** Single-exponential-$`r`$ ceiling $`9 M_r(k, 3) \le 4(4^{r-1}-1)(4(r-1)^3+1) k^2 = O(r^3 4^r k^2)`$ ($`M_3(k, 3) \le 220 k^2`$, $`M_r(k, 2) > k^2/36`$ for $`k \ge 6`$) and $`M_r(k, d) = O_{r,d}(k^{d-1})`$ for all $`d \ge 3`$; zero-exponent-loss reduction whenever $`d < (\sqrt{t} + 1)^2`$, yielding $`M_r(k, \{0, t, t+1, t+2\}) = \Theta_{r,t}(k^2)`$ for all $`t \ge 1`$ ($`M_3(k, \{0,2,3,4\}) \le 4231 k^2`$, $`M_r(k, \{0,3,4,5,6\}) = O_r(k^3)`$).
2. **Cubic lower bound at cap eight (Theorem 1.6):** Explicit binary-field $`(6q-4)`$-uniform cap-8 $`3`$-sunflower-free family of size $`q^3`$, giving $`M_r(k, 8) \ge M_3(k, 8) > ((k+4)/12)^3`$ for all $`r \ge 3`$, $`k \ge 20`$ and locating the superquadratic cap threshold in $`4 \le \dots \le d_0(4) \le d_0(3) \le 8`$.
3. **Arbitrary polynomial degree at exponential cap & growing-cap bridge (Theorem 1.7):** Inductive characteristic-$`2`$ subspace-scaled linearized construction over $`\mathbb{F}_{2^e}`$ ($`e \ge m - 1`$) yielding $`M_r(k, 2^{2m-1}) > (k / 2^{m+2})^m`$ ($`D_m \le 2^{2m-1} - 6`$, $`\alpha(d) \ge (\frac{1}{2} - o(1))\log_2 d`$) and for any growing cap $`8 \le d \le k/2`$, $`M_r(k, d) > (k / (4\sqrt{2d}))^{\lfloor\frac{1}{2}\log_2(2d)\rfloor}`$ (at $`d = \lfloor k/2\rfloor`$, $`M_r(k, \lfloor k/2\rfloor) > (\sqrt{k}/4)^{\lfloor\frac{1}{2}\log_2 k\rfloor}`$).
4. **Cap-free recurring-pair & recurring-$`t`$-tuple bounds (Theorems 1.8 & 1.10, Corollary 1.9):** $`|\mathcal{F}| \le 4 L k^2 \bigl((r-1)S_r(w_L) + \frac{L-1}{4L}\bigr)^2`$ ($`L=1`$: $`4 k^2((r-1)S_r(w_1))^2`$) and for all $`t \ge 2`$, $`|\mathcal{F}| \le L k^t \bigl(\frac{t!}{t!-1}(r-1)S_r(w_L^{(t)}) + \frac{B(t)-1}{t!-1}\bigr)^t \le L k^t(2(r-1)S_r(w_L^{(t)}) + 1)^t`$ ($`B(t) \le t!`$).

## Lean 4 Formalization

All headline theorems (Theorems 1.2, 1.5, 1.6, 1.7, 1.8, 1.10, Proposition 1.3, and Corollary 1.4) are formally verified in Lean 4 / Mathlib with zero `sorry` and standard axioms `[propext, Classical.choice, Quot.sound]` only (see [`lean/formalization.yaml`](../../lean/formalization.yaml)):

* Theorem 1.2 & Eq. (1): [`CapThree.card_le_of_pairCap_two`](../../lean/SunflowerCrownJewels/CapThree.lean#L243), [`CapThree.card_le_of_pairCap_three`](../../lean/SunflowerCrownJewels/CapThree.lean#L1066)
* Proposition 1.3, Corollary 1.4 & Theorem 1.5: [`IntervalCap.card_le_of_pairCap`](../../lean/SunflowerCrownJewels/IntervalCap.lean#L56), [`IntervalCap.card_le_of_pairInterInInterval_step`](../../lean/SunflowerCrownJewels/IntervalCap.lean#L463), [`IntervalCap.card_le_of_pairInterInInterval_width_two`](../../lean/SunflowerCrownJewels/IntervalCap.lean#L579), [`IntervalCap.card_le_cap_four_no_singletons`](../../lean/SunflowerCrownJewels/IntervalCap.lean#L646), [`IntervalCap.card_le_cap_six_min_three`](../../lean/SunflowerCrownJewels/IntervalCap.lean#L687), [`IntervalCap.exists_quadratic_interval_all_ranks`](../../lean/SunflowerCrownJewels/IntervalCap.lean#L1113)
* Theorem 1.6: [`CubicCapEight.exists_cubic_cap_eight_field`](../../lean/SunflowerCrownJewels/CubicCapEight.lean#L1332), [`CubicCapEight.exists_cubic_cap_eight_pow_two`](../../lean/SunflowerCrownJewels/CubicCapEight.lean#L1348), [`CubicCapEight.exists_cubic_cap_eight_all_ranks`](../../lean/SunflowerCrownJewels/CubicCapEight.lean#L1370)
* Theorem 1.7: [`BinaryPolyDegree.exists_binary_poly_degree_field`](../../lean/SunflowerCrownJewels/BinaryPolyDegree.lean#L1420), [`BinaryPolyDegree.exists_binary_poly_degree_pow_two`](../../lean/SunflowerCrownJewels/BinaryPolyDegree.lean#L1484), [`BinaryPolyDegree.exists_binary_poly_degree_all_ranks`](../../lean/SunflowerCrownJewels/BinaryPolyDegree.lean#L1508), [`BinaryPolyDegree.exists_binary_growing_cap`](../../lean/SunflowerCrownJewels/BinaryPolyDegree.lean#L1641), [`BinaryPolyDegree.exists_binary_diagonal_superpoly`](../../lean/SunflowerCrownJewels/BinaryPolyDegree.lean#L1701)
* Theorem 1.8: [`RecurringPairs.card_le_recurring_pairs_sharp`](../../lean/SunflowerCrownJewels/RecurringPairs.lean#L698), [`RecurringPairs.card_le_recurring_pairs`](../../lean/SunflowerCrownJewels/RecurringPairs.lean#L943), [`RecurringPairs.card_le_recurring_pairs_one`](../../lean/SunflowerCrownJewels/RecurringPairs.lean#L970)
* Theorem 1.10: [`RecurringTuples.card_le_recurring_tuples_sharp`](../../lean/SunflowerCrownJewels/RecurringTuples.lean#L797), [`RecurringTuples.card_le_recurring_tuples`](../../lean/SunflowerCrownJewels/RecurringTuples.lean#L1100), [`RecurringTuples.card_le_recurring_tuples_nat`](../../lean/SunflowerCrownJewels/RecurringTuples.lean#L1134)

Finite checks for Theorems 1.5, 1.7, and 1.10, the single-exponential-$`r`$ constants, the odd-characteristic $`m = 4`$ variant, and the characteristic-5 mixing cap-8 remark are in [`scripts/verify_interval_cap.py`](../../scripts/verify_interval_cap.py), [`scripts/verify_binary_poly_degree.py`](../../scripts/verify_binary_poly_degree.py), [`scripts/verify_recurring_tuples.py`](../../scripts/verify_recurring_tuples.py), [`scripts/verify_four_parameter_stage.py`](../../scripts/verify_four_parameter_stage.py), and [`scripts/verify_cubic_cap8.py`](../../scripts/verify_cubic_cap8.py).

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
