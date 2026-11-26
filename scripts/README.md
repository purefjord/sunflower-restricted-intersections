# Finite Verification Scripts

Standalone scripts verifying finite-field constructions, deletion identities, spectral bounds, and algebraic lemmas from [`preprints/restricted-intersection-sunflowers/`](../preprints/restricted-intersection-sunflowers/) and [`archive/quadratic_and_cubic_scales.md`](../archive/quadratic_and_cubic_scales.md). All scripts run automatically in GitHub Actions CI.

| Script | Runtime / Deps | What it checks |
| :--- | :--- | :--- |
| [`verify_four_parameter_stage.py`](verify_four_parameter_stage.py) | Python 3 stdlib | Linearized kernel-sum bound over $`\mathbb{F}_7, \mathbb{F}_{49}`$ and the $`m=4`$ stage of Theorem 1.6 |
| [`verify_cubic_cap8.py`](verify_cubic_cap8.py) | Python 3 stdlib | Characteristic-5 mixing cap-8 construction ($`\{3,8\}`$ intersections), Fourier supports, forced mates, and chart deletions |
| [`verify_mate_checks.py`](verify_mate_checks.py) | Python 3 stdlib | Characteristic-3/5 forced-mate rational parametrizations and translation variance identities |
| [`verify_exceptional_density.py`](verify_exceptional_density.py) | Python 3 stdlib | Degree-$`(2p-1)`$ resonance masks, two-line mean-square counts, and finite greedy masks |
| [`verify_point_link_triples.py`](verify_point_link_triples.py) | Python 3 stdlib | Signed two-sided cap-4 point-link construction, $`\mathrm{PG}(d,3)`$ marginals, and cap-free finite counts |
| [`verify_two_orbit_symmetry.py`](verify_two_orbit_symmetry.py) | Python 3 stdlib | Symmetric $`q^2`$-row $`\{1,4\}`$ family, $`\mathrm{PG}(4,3)`$ plane links, tournament sinks, and Graham–Pollak defect equality |
| [`verify_shuffled_cubic_charts.py`](verify_shuffled_cubic_charts.py) | Python 3 + NumPy | Shuffled cubic charts, fourth-trace sampling identity, Mycielski links, and cycle supersaturation |
| [`verify_link_extremum.js`](verify_link_extremum.js) | Node.js stdlib | Exhaustive finite check of the Zykov two-color link extremum ($`v = 3,\dots,7`$) |
| [`verify_projective_normals.js`](verify_projective_normals.js) | Node.js stdlib | Characteristic-3 normal curves, trace cosets, and deletion minima ($`q = 9, 27`$) |
| [`verify_quadratic_survival.js`](verify_quadratic_survival.js) | Node.js stdlib | Singleton-core survival and incidence counts on the anisotropic quadratic family ($`q = 9`$) |

## Running All Scripts

```bash
python3 scripts/verify_mate_checks.py
python3 scripts/verify_exceptional_density.py
python3 scripts/verify_cubic_cap8.py
python3 scripts/verify_four_parameter_stage.py
python3 scripts/verify_point_link_triples.py
python3 scripts/verify_two_orbit_symmetry.py
python3 scripts/verify_shuffled_cubic_charts.py

node scripts/verify_link_extremum.js
node scripts/verify_projective_normals.js
node scripts/verify_quadratic_survival.js
```
