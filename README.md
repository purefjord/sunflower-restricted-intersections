# Sunflower-Free Families with Restricted Intersections

[![CI](https://github.com/purefjord/sunflower-restricted-intersections/actions/workflows/ci.yml/badge.svg)](https://github.com/purefjord/sunflower-restricted-intersections/actions/workflows/ci.yml)

Research notes, **Lean 4 / Mathlib machine-checked proofs** of the four headline theorems, explicit constructions, and reproducible finite verification scripts investigating **restricted-intersection sunflower-free set families** ($M_r(k, d)$) and **overlap-moment criteria**, motivated by **Erdős Problem #20** (the Erdős–Rado Sunflower Conjecture).

> **Status & Provenance:** On November 24, 2026, OpenAI released a Lean-formalized preprint ([*An exponential bound for sunflowers*](https://github.com/openai/math/blob/main/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf)) proving the unrestricted fixed-petal bound $S_r(k) \le C_r^k$ (Erdős Problem #20). That result does **not** address the fixed-cap polynomial regime $M_r(k, d)$ studied here (such as $M_r(k,3) = \Theta_r(k^2)$, $M_3(k,8) = \Omega(k^3)$, $M_3(k,D_m) = \Omega_m(k^m)$, or the open superquadratic threshold $d \in \{4,5,6,7,8\}$ and cap-four quadratic question $M_3(k,4) = O(k^2)$), and it combines directly with our recurring-pair theorem to yield $N \le 4(r-1)^2 k^2 C_r^{2 w_1}$. The four headline results below are formally machine-checked in Lean 4 (`lean/`, zero `sorry`, standard axioms only). This work was developed with substantial AI assistance (ChatGPT/Codex and Gemini) in exploration, calculation, formalization, and exposition; independent expert review and full literature-priority verification remain open.

> **Start Here (Standalone Paper):** For a concise, self-contained presentation of the core unconditional theorems (cap-three quadratic ceiling, cap-two quadratic lower bound, binary cubic cap-eight construction, arbitrary polynomial-degree lower bounds, and the cap-free recurring-pair reduction), see [`papers/restricted_intersection_sunflowers.tex`](papers/restricted_intersection_sunflowers.tex) (compiled PDFs are also uploaded automatically as the `compiled-papers` artifact on each [CI run](https://github.com/purefjord/sunflower-restricted-intersections/actions/workflows/ci.yml)).

---

## Lean 4 Formal Verification (Crown Jewels)

The [`lean/`](lean/) directory contains a complete **Lean 4 (`v4.37.0-rc1`) + Mathlib** formalization (`SunflowerCrownJewels`, ~5,100 lines, **0 `sorry`**, **0 custom axioms**, verified via `#print axioms` to depend only on `propext`, `Classical.choice`, and `Quot.sound`) of the four core standalone theorems:

| Module | Formalized Theorem(s) | Mathematical Statement | Paper Reference |
| :--- | :--- | :--- | :--- |
| [`CapThree.lean`](lean/SunflowerCrownJewels/CapThree.lean) | `card_le_of_pairCap_two`, `card_le_of_pairCap_three` | $3\lvert F\rvert \le 4^{\binom{r}{2}}\binom{r}{2}\bigl(4(r-1)^3+1\bigr)k^2$ for every $r \ge 3$, $k \ge 1$ | PDF pp. 2–3, Eqs. (1)–(6) |
| [`OverlapMoment.lean`](lean/SunflowerCrownJewels/OverlapMoment.lean) | `weighted_turan`, `exists_frequent_point_three`, `exists_frequent_point_general`, `sunflower_bound_of_missing_theorem_E` | Under $M \le 1$, $\mathrm{Var}(J) \le M$, and no $r$-sunflower of core size $\le 1$, $\exists x,\, p_x > q_r^{\ast}$ ($q_3^{\ast} = \frac{1}{288}$); plus maximal-core reduction from Missing Theorem E | `overlap-moment-note/erdos20_review_note.tex`, Thm. 1, Prop. 2, Thm. 3 |
| [`RecurringPairs.lean`](lean/SunflowerCrownJewels/RecurringPairs.lean) | `card_le_recurring_pairs_sharp`, `card_le_recurring_pairs`, `card_le_recurring_pairs_one` | $\lvert F\rvert \le 4Lk^2\bigl((r-1)S_r(w_L)+\frac{1}{4}\bigr)^2$ (and $\lvert F\rvert \le 4k^2((r-1)S_r(w_1))^2$ for $L=1$) | PDF pp. 55–56, Eq. (38) |
| [`CubicCapEight.lean`](lean/SunflowerCrownJewels/CubicCapEight.lean) | `exists_cubic_cap_eight_field`, `exists_cubic_cap_eight_pow_two`, `exists_cubic_cap_eight_all_ranks` | Explicit binary-field $\mathbb{F}_{2^m}$ cap-8 $3$-sunflower-free family of size $q^3$, width $6q-4$, and $(k+4)^3 < 12^3 \lvert F\rvert$ for all $k \ge 20$ | PDF pp. 25–27, Eq. (18) |

See [`lean/README.md`](lean/README.md) for build and axiom-verification commands.

---

## Main Proved Results in This Repository

Let $M_r(k, d)$ denote the maximum size of a family of distinct $k$-element sets with pairwise intersections of size at most $d$ and no $r$-petal sunflower (including empty-core sunflowers).

### 1. Restricted-intersection bounds & constructions (November 2026)

Contained in [`papers/erdos20_research_record.pdf`](papers/erdos20_research_record.pdf) (19–20 Nov 2026, pp. 1–187) and [`papers/quadratic_and_cubic_scales.md`](papers/quadratic_and_cubic_scales.md) (23–26 Nov 2026):

* **Quadratic cap-three bound for all petal counts:** For every fixed $r \ge 3$,

  $$
  M_r(k, 3) \le 4^{\binom{r}{2}}\binom{r}{2}\bigl[4(r-1)^3 + 1\bigr]\frac{k^2}{3} = \Theta_r(k^2)
  $$

  (PDF pp. 2–4, matched by orthogoval projective planes).
* **Sharp cap-two sunflower density & stability:** When $N/k^2 \to \infty$ at cap 2, three-petal sunflower density satisfies $p_3 \ge \frac{1}{36} - o(1)$, with unique stability around two disjoint triangles on 6 coordinates — while quadratic graphs $az^2 + bz + c$ show the quadratic-scale density bound fails at large petal counts such as $r = 20$ (PDF pp. 4–7, 15).
* **Superquadratic and arbitrary polynomial-degree lower bounds:**
  * Binary cap-eight cubic family: $M_3(k, 8) \ge \bigl((k+4)/12\bigr)^3$ (width $6q - 4$, improved to $4q + O(\sqrt{q})$; PDF pp. 25–27).
  * Globally mixing characteristic-five cap-eight cubic family (minimum pair intersection 3, width $12q + 2$) and an inductive linearized-polynomial construction achieving every fixed polynomial degree: $M_3(k, D_m) \ge c_m k^m$ with $D_m \le (4m)^{m-1}$ (Markdown).
  * Together with $M_3(k,3) = O(k^2)$, this narrows the smallest cap permitting superquadratic three-petal growth to $d \in \{4, 5, 6, 7, 8\}$.
* **Cap-four structure & partial upper bounds:**
  * Intersecting cap-four upper bound: $\limsup_{k\to\infty} I_3(k,4)/k^3 \le \frac{1}{6}$ via vanishing operator norm of the side-prediction operator and orthogonal three-anchor predictions (PDF pp. 34–36).
  * Unique balanced bipartite point-link graphon (density $0$ within sides, $2/3$ across) for typical point links in any hypothetical superquadratic cap-four family (PDF pp. 20–22; Markdown).
  * **Two-orbit quadratic theorem:** Any cap-four 3-sunflower-free family whose ground-permutation symmetry group has at most two orbits on unordered pairs of distinct sets satisfies $n = O(k^2)$, via canonical eigenvector bipartitions and the Graham–Pollak theorem (Markdown).
  * Multiplicity bound $N = O\bigl(k^2(1 + \sqrt{D})\bigr)$ where $D$ bounds the number of distinct four-point intersections containing any ground pair (PDF p. 45; Markdown).
* **Cap-free recurring-pair bounds (all $r \ge 3$):**
  * **Recurring-pair clique bound:** If $w_L$ is the largest subset inside one row whose every pair appears in more than $L$ rows, then

    $$
    N \le 4 L k^2 \bigl((r-1)S_r(w_L) + \frac{1}{4}\bigr)^2
    $$

    (PDF pp. 55–56), giving $N \le 4(r-1)^2 k^2 [Cr\log(w_1+2)]^{2w_1}$ via Bell–Chueluecha–Warnke and $N \le 4(r-1)^2 k^2 C_r^{2 w_1}$ when combined with any constant-base bound $S_r(w) \le C_r^w$ (such as OpenAI's November 2026 preprint).
  * **Cap-free row-marking deletion & incidence-coloring entropy bounds:** PDF pp. 69–71 and Markdown.
* **Cubic-chart deletion obstructions & forced-mate equidistribution:**
  * Analysis of edited ternary cubic charts $ax^3+bx+c$ (PDF pp. 73–187, including a Deligne Weil II weight-gap bootstrap to constant Weyl-operator norms on pp. 169–171) and characteristic-five forced-mate equidistribution for polynomial trace masks and prime-field coordinate masks of degree $\le 4$ (Markdown).

### 2. Overlap-moment frequent-point criterion (October 2026)

Contained in [`overlap-moment-note/`](overlap-moment-note/):

* [`overlap-moment-note/erdos20_review_note.pdf`](overlap-moment-note/erdos20_review_note.pdf) (LaTeX source: [`erdos20_review_note.tex`](overlap-moment-note/erdos20_review_note.tex)): Proves that any probability law $\mu$ on distinct sets of size $\ge 2$ avoiding $r$-sunflowers of core size 0 or 1 with $\mathbb{E}\lvert A\cap B\rvert \le 1$ and $\mathrm{Var}(\lvert A\cap B\rvert) \le \mathbb{E}\lvert A\cap B\rvert$ must have a ground point of frequency $> q_r^{\ast}$ ($q_3^{\ast} = 1/288$). *(Note: Its accompanying extraction target "Missing theorem E" becomes vacuous under a constant-base bound $S_r(k) \le C_r^k$ such as OpenAI's November 2026 preprint, so this note is kept solely as a standalone companion record of the moment criterion.)*

---

## Repository Structure

```text
.
├── lean/                                # Lean 4 + Mathlib formalizations of the 4 headline theorems
│   ├── lakefile.toml                    # Lake project manifest (Mathlib dependency)
│   ├── lean-toolchain                   # Pinned Lean 4 toolchain (v4.37.0-rc1)
│   ├── lake-manifest.json               # Exact Mathlib commit lockfile
│   ├── README.md                        # Lean build & axiom-audit instructions
│   ├── SunflowerCrownJewels.lean        # Library root module
│   └── SunflowerCrownJewels/
│       ├── Basic.lean                   # Shared definitions (IsSunflower, SunflowerFree, PairCap, ...)
│       ├── CapThree.lean                # M_r(k, 3) = O_r(k^2) for all r >= 3
│       ├── OverlapMoment.lean           # Weighted Turán, q > 1/288, q > q_r^*, Theorem 3 reduction
│       ├── RecurringPairs.lean          # Cap-free recurring-pair clique bound (Eq. 38)
│       └── CubicCapEight.lean           # Explicit F_{2^m} cubic cap-8 construction (M_3(k,8) = Omega(k^3))
├── papers/
│   ├── restricted_intersection_sunflowers.tex  # Standalone LaTeX manuscript of the core unconditional theorems
│   ├── erdos20_research_record.pdf             # 201-page compiled record (19–20 Nov 2026, numbered pp. 1–187)
│   └── quadratic_and_cubic_scales.md           # Continuation notes (23–26 Nov 2026)
├── scripts/                             # Standalone verifiers extracted from quadratic_and_cubic_scales.md
│   ├── verify_mate_checks.py            # Characteristic-3/5 forced-mate identities (stdlib only)
│   ├── verify_exceptional_density.py    # Degree-(2p-1) resonance & two-line counts (stdlib only)
│   ├── verify_cubic_cap8.py             # Characteristic-5 cubic cap-8 family & deletions (stdlib only)
│   ├── verify_four_parameter_stage.py   # 4-parameter linearized kernel & family checks (stdlib only)
│   ├── verify_point_link_triples.py     # Signed two-sided point-link construction (stdlib only)
│   ├── verify_two_orbit_symmetry.py     # Two-orbit family, tournament & parity checks (stdlib only)
│   ├── verify_shuffled_cubic_charts.py  # Shuffled cubic charts & cycle bounds (requires NumPy)
│   ├── verify_link_extremum.js          # Finite Zykov extremum check (Node.js)
│   ├── verify_projective_normals.js     # Characteristic-3 normal curves & trace cosets (Node.js)
│   └── verify_quadratic_survival.js     # Singleton-core survival on quadratic charts (Node.js)
├── overlap-moment-note/                 # 6-page standalone overlap-moment review draft & verifiers (19 Oct 2026)
│   ├── erdos20_review_note.pdf
│   ├── erdos20_review_note.tex
│   ├── verify_tail_free.py
│   ├── verify_review_note.py
│   └── ...
└── archive/
    └── erdos20_capacity_and_ground27.zip # Finite support-30, rank-5 equality-case search archive (19 Oct 2026)
```

---

## Building the Lean 4 Formalization

Requires [elan](https://github.com/leanprover/elan) (which automatically installs the pinned Lean toolchain from `lean/lean-toolchain`):

```bash
cd lean
lake exe cache get   # downloads prebuilt Mathlib .olean files
lake build           # verifies all four crown-jewel modules (0 sorry)
```

---

## Running the Verification Scripts

All Python scripts except `verify_shuffled_cubic_charts.py` use only the Python 3 standard library.

```bash
# Core November verification scripts (Python 3 stdlib)
python3 scripts/verify_mate_checks.py
python3 scripts/verify_exceptional_density.py
python3 scripts/verify_cubic_cap8.py
python3 scripts/verify_four_parameter_stage.py
python3 scripts/verify_point_link_triples.py
python3 scripts/verify_two_orbit_symmetry.py

# Requires NumPy
python3 scripts/verify_shuffled_cubic_charts.py

# JavaScript checks (Node.js, no external packages)
node scripts/verify_link_extremum.js
node scripts/verify_projective_normals.js
node scripts/verify_quadratic_survival.js

# October overlap-moment review verifiers (Python 3 stdlib)
cd overlap-moment-note
python3 verify_tail_free.py
python3 verify_review_note.py
```

*(Note: A few older auxiliary scripts referenced in the November PDF — `erdos20_sources.zip` — and `fixed_mask_tail.py` from the late-November markdown were external session archives not bundled here.)*

---

## License

* **Lean 4 formalizations & verification scripts (`lean/`, `scripts/`, `*.py`, `*.js`):** Licensed under the [MIT License](LICENSE).
* **Mathematical notes, TeX sources, and PDFs (`papers/`, `overlap-moment-note/*.pdf`, `*.tex`, `*.md`, `*.txt`):** Licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) (see [LICENSE](LICENSE)).
