# [Structural Rigidity of Cap-Four Sunflower-Free Set Families](https://github.com/purefjord/sunflower-restricted-intersections/releases/download/latest-papers/cap_four_rigidity.pdf)

November 2026 edition · [Compiled PDF (latest CI release)](https://github.com/purefjord/sunflower-restricted-intersections/releases/download/latest-papers/cap_four_rigidity.pdf) · [LaTeX source](main.tex)

This standalone manuscript distills the unconditional structural rigidity theory for hypothetical superquadratic cap-four $`3`$-sunflower-free set families ($`|\mathcal{F}|/k^2 \to \infty`$), isolating four interlocking pillars:

1. **Exact defect identity, unique point-link graphon, and spectral cycle supersaturation (Theorems 2.1, 2.4, 2.5; Lemma 2.2; Corollary 2.3):** Exact cap-4 factorial-moment defect identity forcing concentration on intersection sizes $`\{1, 4\}`$ with limiting frequencies $`(2/3, 1/3)`$, unique cut-distance convergence of typical singleton-intersection links $`J_x`$ to the balanced bipartite graphon $`W_{\mathrm{bip}}`$ ($`2/3`$ across, $`0`$ within), and spectral cycle supersaturation $`\frac{9}{4}(\frac{2}{81} - \bar{t}_4) - o(1) \le \bar{t}_3 \le 3(\frac{2}{81} - \bar{t}_4) + o(1)`$ ($`\liminf \bar{k}\, S_1 \ge \frac{81}{4}\varepsilon^2`$ under any four-cycle deficit $`\varepsilon`$).
2. **Graham–Pollak defect inequality and two-orbit quadratic rigidity (Theorems 3.1, 3.2, 3.5; Propositions 3.3, 3.4):** Finite biclique defect inequality $`\sum_{i \neq j}(L(i,j) - 1)^2 \ge \frac{n^2}{h+1} - n`$, unconditional quadratic ceiling $`|\mathcal{F}| = O(k^2)`$ under any ground automorphism group with at most two orbits on unordered row pairs (plus incidence- and four-pair-transitive variant and symmetric supersaturation $`\liminf \bar{k} S_1 \ge 1/324`$), and matching explicit two-orbit $`\{1, 4\}`$ family of size $`q^2`$ over every $`\mathbb{F}_q`$ ($`q \equiv 3 \bmod 4`$), padded to all ranks $`k \ge 14`$.
3. **Four-set multiplicities, variable-intersection bounds, and $`5/9`$ global retention (Theorems 4.1, 4.3, 4.4, 4.5):** Finite four-set multiplicity bound $`72|\mathcal{C}|^2 \le d\bigl(|\mathcal{F}|\binom{k}{2}\bigr)^2`$ yielding $`|\mathcal{F}| = O(k^2\sqrt{\max(1, D)})`$, cap-free variable-intersection bound $`(r - 1)|\mathcal{F}| \le 4k((r - 1) + (k - 1)(t - 1))`$, $`|\mathcal{I}(\mathcal{F})| \ge |\mathcal{F}| - 1`$ distinct realized pair intersections, and uniform global row-retention lower bound $`\mathbb{E}\bigl||P_I \cap P_J| - 1\bigr| \ge 5/9 - o(1)`$.
4. **Signed compatibility dichotomy, private triples, and a two-sided point-link model (Theorems 5.1, 5.4, 5.6, 5.8; Proposition 5.3; Corollary 5.7):** Odd-conflict parity $`3`$-sunflower-freeness and finite zero-conflict clique bound $`|\mathcal{F}| \le 2^k \omega(H)`$; signed energy $`B = \sum_{x \neq y}(\mathbb{E}[s_x s_y])^2`$ dichotomy (diverging effective rank when $`B = \Omega(1)`$ vs.\ four-point tournament sink test and $`\frac{1 + 2\gamma}{3} - o(1)`$ private-triple fraction via the exact subset-parity identity when $`B \to 0`$); and an explicit $`\mathbb{F}_{3^e}/\mathbb{F}_{2^b}`$ balanced link realizing $`\Theta(k^2)`$ private triples per row (and exact $`(2/3, 1/3 - 1/n)`$ global pair densities in its two-root extension).

## Lean 4 Formalization

All eighteen finite structural theorems and explicit constructions in this paper are formally machine-checked in [`lean/SunflowerCrownJewels/CapFourRigidity.lean`](../../lean/SunflowerCrownJewels/CapFourRigidity.lean) and [`lean/SunflowerCrownJewels/SignedPointLink.lean`](../../lean/SunflowerCrownJewels/SignedPointLink.lean) with zero `sorry` and standard axioms `[propext, Classical.choice, Quot.sound]` only (see [`lean/formalization.yaml`](../../lean/formalization.yaml)):

* Theorem 2.1 & Lemma 2.2: [`CapFourRigidity.cap_four_moment_defect_identity`](../../lean/SunflowerCrownJewels/CapFourRigidity.lean#L220), [`CapFourRigidity.exists_subfamily_small_disj_or_intersecting`](../../lean/SunflowerCrownJewels/CapFourRigidity.lean#L286)
* Theorem 2.5(1) & Proposition 3.4: [`CapFourRigidity.spectral_cycle_supersaturation`](../../lean/SunflowerCrownJewels/CapFourRigidity.lean#L392), [`CapFourRigidity.spectral_cycle_multiplicity_two`](../../lean/SunflowerCrownJewels/CapFourRigidity.lean#L441)
* Theorem 3.1: [`CapFourRigidity.graham_pollak_defect_ineq`](../../lean/SunflowerCrownJewels/CapFourRigidity.lean#L648), [`CapFourRigidity.graham_pollak_biclique_partition`](../../lean/SunflowerCrownJewels/CapFourRigidity.lean#L802)
* Theorem 3.5: [`CapFourRigidity.exists_two_orbit_one_four_field`](../../lean/SunflowerCrownJewels/CapFourRigidity.lean#L1359), [`CapFourRigidity.exists_two_orbit_one_four_all_ranks`](../../lean/SunflowerCrownJewels/CapFourRigidity.lean#L1652)
* Theorems 4.1, 4.3 & 4.4: [`CapFourRigidity.card_fourInter_le_of_pair_multiplicity`](../../lean/SunflowerCrownJewels/CapFourRigidity.lean#L1697), [`CapFourRigidity.card_le_of_min_inter_and_pair_codegree`](../../lean/SunflowerCrownJewels/CapFourRigidity.lean#L1853), [`CapFourRigidity.card_realized_intersections_ge`](../../lean/SunflowerCrownJewels/CapFourRigidity.lean#L2068)
* Theorems 5.1 & 5.6: [`CapFourRigidity.sunflowerFree_of_odd_sign_conflicts`](../../lean/SunflowerCrownJewels/CapFourRigidity.lean#L2164), [`CapFourRigidity.subset_parity_identity`](../../lean/SunflowerCrownJewels/CapFourRigidity.lean#L2305), [`CapFourRigidity.private_odd_subset_bound`](../../lean/SunflowerCrownJewels/CapFourRigidity.lean#L2447), [`CapFourRigidity.card_le_two_pow_mul_zeroConflict_clique`](../../lean/SunflowerCrownJewels/CapFourRigidity.lean#L2470)
* Theorem 5.8: [`SignedPointLink.exists_signed_point_link_field`](../../lean/SunflowerCrownJewels/SignedPointLink.lean#L1994), [`SignedPointLink.exists_signed_point_link_pow_three`](../../lean/SunflowerCrownJewels/SignedPointLink.lean#L2066), [`SignedPointLink.exists_two_root_signed_point_link_pow_three`](../../lean/SunflowerCrownJewels/SignedPointLink.lean#L2135)

Companion finite Python verification scripts (all executed in CI): [`scripts/verify_cap4_rigidity.py`](../../scripts/verify_cap4_rigidity.py), [`scripts/verify_two_orbit_symmetry.py`](../../scripts/verify_two_orbit_symmetry.py), and [`scripts/verify_point_link_triples.py`](../../scripts/verify_point_link_triples.py).

## Building Locally

```sh
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
```

## Citation

```bibtex
@misc{lindstrom2026cap_four_rigidity,
  author       = {Christoffer Lindstr{\"o}m},
  title        = {Structural Rigidity of Cap-Four Sunflower-Free Set Families: Point-Link Graphons, Two-Orbit Symmetry, Multiplicities, and Signed Compatibility},
  howpublished = {GitHub repository \url{https://github.com/purefjord/sunflower-restricted-intersections}},
  year         = {2026},
  month        = nov
}
```
