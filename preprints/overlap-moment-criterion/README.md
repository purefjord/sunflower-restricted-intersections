# [An Overlap-Moment Criterion for Sunflowers](https://github.com/purefjord/sunflower-restricted-intersections/releases/download/latest-papers/erdos20_review_note.pdf) *(Companion Note)*

October 19, 2026 edition · [Compiled PDF (latest CI release)](https://github.com/purefjord/sunflower-restricted-intersections/releases/download/latest-papers/erdos20_review_note.pdf) · [Committed PDF](erdos20_review_note.pdf) · [LaTeX source](erdos20_review_note.tex)

This standalone 6-page companion note proves a tail-free overlap-moment criterion: any probability law $`\mu`$ on distinct finite sets of size at least $`2`$ avoiding $`r`$-sunflowers of core size $`0`$ or $`1`$ with $`\mathbb{E}|A\cap B| \le 1`$ and $`\mathrm{Var}(|A\cap B|) \le \mathbb{E}|A\cap B|`$ must have a ground point of frequency strictly exceeding $`q_r^*`$ ($`q_3^* = 1/288`$). It also proves an exact maximal-core reduction from an extraction hypothesis ("Missing theorem E") to $`|\mathcal{F}| \le \kappa_r^k`$.

> **Scope note:** Under any constant-base exponential sunflower bound $`S_r(k) \le C_r^k`$ (such as OpenAI's November 24, 2026 Lean-formalized preprint in `openai/math`), Missing Theorem E holds vacuously. This note is preserved as a clean standalone record of the overlap-moment frequent-point theorem and its formalization.

## Lean 4 Formalization

All main results are formally machine-checked in [`lean/SunflowerCrownJewels/OverlapMoment.lean`](../../lean/SunflowerCrownJewels/OverlapMoment.lean) with zero `sorry` and standard axioms only:

* Weighted Turán bound: [`OverlapMoment.weighted_turan`](../../lean/SunflowerCrownJewels/OverlapMoment.lean#L75)
* Theorem 1 ($`r=3`$, $`q > 1/288`$): [`OverlapMoment.exists_frequent_point_three`](../../lean/SunflowerCrownJewels/OverlapMoment.lean#L1303)
* Proposition 2 (general $`r \ge 3`$, $`q > q_r^*`$): [`OverlapMoment.exists_frequent_point_general`](../../lean/SunflowerCrownJewels/OverlapMoment.lean#L1314)
* Theorem 3 (maximal-core reduction): [`OverlapMoment.sunflower_bound_of_missing_theorem_E`](../../lean/SunflowerCrownJewels/OverlapMoment.lean#L1335)

## Finite Stress Verifiers & Build

```sh
python3 verify_tail_free.py
python3 verify_review_note.py
pdflatex -interaction=nonstopmode erdos20_review_note.tex
pdflatex -interaction=nonstopmode erdos20_review_note.tex
```

See [`README.txt`](README.txt) for original packet hashes ([`SHA256.json`](SHA256.json)) and [`prior_moment_note.txt`](prior_moment_note.txt) for historical examples.
