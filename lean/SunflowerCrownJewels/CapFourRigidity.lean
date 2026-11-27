import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic
import SunflowerCrownJewels.Basic
import SunflowerCrownJewels.CapThree

/-!
# Structural Rigidity of Cap-Four Sunflower-Free Set Families

Machine-checked Lean 4 proofs of the finite structural theorems in the cap-four rigidity package:

1. **Exact cap-4 factorial-moment defect identity** (`cap_four_moment_defect_identity`) and
   triangle-free disjointness dichotomy (`exists_subfamily_small_disj_or_intersecting`).
2. **Spectral `C_3` / `C_4` cycle supersaturation** (`spectral_cycle_supersaturation`) and
   multiplicity-two symmetry threshold (`spectral_cycle_multiplicity_two`).
3. **Finite Graham–Pollak defect inequality** (`graham_pollak_defect_ineq`) and the classical
   Graham–Pollak biclique partition bound (`graham_pollak_biclique_partition`).
4. **Symmetric two-orbit `{1, 4}` quadratic construction** over finite fields with `q ≡ 3 (mod 4)`
   (`exists_two_orbit_one_four_field`) and for all ranks `k ≥ 14`
   (`exists_two_orbit_one_four_all_ranks`), with explicit ground-set automorphisms acting
   transitively on unordered `1`-pairs and unordered `4`-pairs.
5. **Four-set multiplicity bound** (`card_fourInter_le_of_pair_multiplicity`),
   **variable-intersection finite bound** (`card_le_of_min_inter_and_pair_codegree`), and
   **distinct realized pair intersections** (`card_realized_intersections_ge`).
6. **Signed compatibility theorems**: odd-conflict 3-sunflower-freeness
   (`sunflowerFree_of_odd_sign_conflicts`), exact subset-parity double-counting identity
   (`subset_parity_identity`), sharp `m = 2` private-subset scalar bound
   (`private_odd_subset_bound`), and the finite signed zero-conflict clique inequality
   (`card_le_two_pow_mul_zeroConflict_clique`).
-/

namespace SunflowerCrownJewels.CapFourRigidity

open Finset BigOperators
open SunflowerCrownJewels
open SunflowerCrownJewels.CapThree

/-! ### Part 1: Exact Cap-4 Factorial-Moment Defect Identity & Disjointness Dichotomy -/

section MomentDefect

variable {α : Type*} [DecidableEq α]

/-- Row load `D(A) = ∑_{x ∈ A} p_x` for a member `A` of `F`. -/
noncomputable def rowLoad (F : Finset (Finset α)) (A : Finset α) : ℝ :=
  ∑ x ∈ ground F, if x ∈ A then marg F x else 0

/-- Empirical variance `Var(D)` of the row load `D(A)` over uniform `A ∈ F`. -/
noncomputable def rowLoadVar (F : Finset (Finset α)) : ℝ :=
  (1 / (F.card : ℝ)) * ∑ A ∈ F, (rowLoad F A - meanInter F) ^ 2

/-- Sum of squared off-diagonal incidence covariances `∑_{x ≠ y} (p_{xy} - p_x p_y)^2`. -/
noncomputable def offDiagCovSqSum (F : Finset (Finset α)) : ℝ :=
  ∑ x ∈ ground F, ∑ y ∈ (ground F).erase x, (pairMarg F x y - marg F x * marg F y) ^ 2

/-- Probability `Pr(Y = 0)` for independent uniform `(A, B) ∈ F × F`. -/
noncomputable def probInterZero (F : Finset (Finset α)) : ℝ :=
  (((F ×ˢ F).filter (fun p => (p.1 ∩ p.2).card = 0)).card : ℝ) / (F.card : ℝ) ^ 2

/-- Probability `Pr(Y ∈ {2, 3})` for independent uniform `(A, B) ∈ F × F`. -/
noncomputable def probInterTwoOrThree (F : Finset (Finset α)) : ℝ :=
  (((F ×ˢ F).filter (fun p => (p.1 ∩ p.2).card = 2 ∨ (p.1 ∩ p.2).card = 3)).card : ℝ) /
    (F.card : ℝ) ^ 2

/-- Upper tail `T = E[(Y - 1)(Y - 4) 1_{Y ≥ 5}]` for independent uniform `(A, B) ∈ F × F`. -/
noncomputable def capFourTail (F : Finset (Finset α)) : ℝ :=
  (∑ A ∈ F, ∑ B ∈ F,
    if 5 ≤ (A ∩ B).card then (((A ∩ B).card : ℝ) - 1) * (((A ∩ B).card : ℝ) - 4) else 0) /
    (F.card : ℝ) ^ 2

/-- Exact pointwise algebraic decomposition of `(y - 1)(y - 4)` on `ℕ`. -/
lemma nat_cap_four_poly (y : ℕ) :
    ((y : ℝ) - 1) * ((y : ℝ) - 4) =
      4 * (if y = 0 then (1 : ℝ) else 0) -
      2 * (if y = 2 ∨ y = 3 then (1 : ℝ) else 0) +
      (if 5 ≤ y then ((y : ℝ) - 1) * ((y : ℝ) - 4) else 0) := by
  by_cases h0 : y = 0
  · subst h0; norm_num
  by_cases h1 : y = 1
  · subst h1; norm_num
  by_cases h2 : y = 2
  · subst h2; norm_num
  by_cases h3 : y = 3
  · subst h3; norm_num
  by_cases h4 : y = 4
  · subst h4; norm_num
  have h5 : 5 ≤ y := by omega
  simp [h0, h2, h3, h5]

/-- Exact factorial-moment covariance identity for any nonempty finite family `F`:
`E[Y(Y - 1)] = μ^2 + 2 Var(D) + ∑_{x ≠ y} C_{xy}^2 - 2 ∑_x p_x^3 + ∑_x p_x^4`. -/
theorem exact_factorial_moment_identity {F : Finset (Finset α)} (hFne : F.Nonempty) :
    (∑ A ∈ F, ∑ B ∈ F, ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1)) / (F.card : ℝ) ^ 2 =
      (meanInter F) ^ 2 + 2 * rowLoadVar F + offDiagCovSqSum F -
        2 * (∑ x ∈ ground F, (marg F x) ^ 3) + (∑ x ∈ ground F, (marg F x) ^ 4) := by
  set N : ℝ := (F.card : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr hFne.card_pos
  have hNne : N ≠ 0 := ne_of_gt hNpos
  set U := ground F
  set lam := meanInter F
  have hLHS : (∑ A ∈ F, ∑ B ∈ F, ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1)) / N ^ 2 =
      ∑ x ∈ U, ∑ y ∈ U.erase x, (pairMarg F x y) ^ 2 := by
    rw [sum_inter_falling_eq, Finset.sum_div]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro y _
    unfold pairMarg
    rw [div_pow]
  have hsum_a : (∑ A ∈ F, rowLoad F A) = N * lam := by
    unfold rowLoad
    rw [Finset.sum_comm]
    have hx : ∀ x ∈ U, (∑ A ∈ F, if x ∈ A then marg F x else 0) = N * (marg F x) ^ 2 := by
      intro x _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      unfold marg
      change ((F.filter (fun A => x ∈ A)).card : ℝ) * (((F.filter (fun A => x ∈ A)).card : ℝ) / N) =
        N * (((F.filter (fun A => x ∈ A)).card : ℝ) / N) ^ 2
      field_simp [hNne]
    calc ∑ x ∈ U, ∑ A ∈ F, (if x ∈ A then marg F x else 0)
        = ∑ x ∈ U, N * (marg F x) ^ 2 := Finset.sum_congr rfl hx
      _ = N * lam := by rw [← Finset.mul_sum]; rfl
  have hsum_a2 : (∑ A ∈ F, (rowLoad F A) ^ 2) =
      N * ((∑ x ∈ U, (marg F x) ^ 3) +
        ∑ x ∈ U, ∑ y ∈ U.erase x, marg F x * marg F y * pairMarg F x y) := by
    have hexp : ∀ A ∈ F, (rowLoad F A) ^ 2 =
        ∑ x ∈ U, ∑ y ∈ U, (if x ∈ A ∧ y ∈ A then marg F x * marg F y else 0) := by
      intro A _
      unfold rowLoad
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]
    calc ∑ A ∈ F, (rowLoad F A) ^ 2
        = ∑ A ∈ F, ∑ x ∈ U, ∑ y ∈ U, (if x ∈ A ∧ y ∈ A then marg F x * marg F y else 0) :=
            Finset.sum_congr rfl hexp
      _ = ∑ x ∈ U, ∑ y ∈ U, ∑ A ∈ F, (if x ∈ A ∧ y ∈ A then marg F x * marg F y else 0) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x _
            exact Finset.sum_comm
      _ = ∑ x ∈ U, ∑ y ∈ U, N * (marg F x * marg F y * pairMarg F x y) := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro y _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            unfold pairMarg
            change ((F.filter (fun A => x ∈ A ∧ y ∈ A)).card : ℝ) * (marg F x * marg F y) =
              N * (marg F x * marg F y * (((F.filter (fun A => x ∈ A ∧ y ∈ A)).card : ℝ) / N))
            field_simp [hNne]
      _ = N * ∑ x ∈ U, ∑ y ∈ U, marg F x * marg F y * pairMarg F x y := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.mul_sum]
      _ = N * ((∑ x ∈ U, (marg F x) ^ 3) +
            ∑ x ∈ U, ∑ y ∈ U.erase x, marg F x * marg F y * pairMarg F x y) := by
            congr 1
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro x hx
            rw [← Finset.add_sum_erase U _ hx]
            congr 1
            have hxx : pairMarg F x x = marg F x := by
              unfold pairMarg marg
              have hfilt : F.filter (fun A => x ∈ A ∧ x ∈ A) = F.filter (fun A => x ∈ A) := by
                ext A; simp
              rw [hfilt]
            rw [hxx]; ring
  have hvar_eq : rowLoadVar F =
      (∑ x ∈ U, (marg F x) ^ 3) +
        (∑ x ∈ U, ∑ y ∈ U.erase x, marg F x * marg F y * pairMarg F x y) - lam ^ 2 := by
    unfold rowLoadVar
    have hsq : ∑ A ∈ F, (rowLoad F A - lam) ^ 2 =
        (∑ A ∈ F, (rowLoad F A) ^ 2) - 2 * lam * (∑ A ∈ F, rowLoad F A) + N * lam ^ 2 := by
      have : ∀ A ∈ F, (rowLoad F A - lam) ^ 2 =
          (rowLoad F A) ^ 2 - 2 * lam * rowLoad F A + lam ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    change (1 / N) * (∑ A ∈ F, (rowLoad F A - lam) ^ 2) = _
    rw [hsq, hsum_a2, hsum_a]
    field_simp [hNne]
    ring
  have hcov_eq : offDiagCovSqSum F =
      (∑ x ∈ U, ∑ y ∈ U.erase x, (pairMarg F x y) ^ 2) -
      2 * (∑ x ∈ U, ∑ y ∈ U.erase x, marg F x * marg F y * pairMarg F x y) +
      (lam ^ 2 - ∑ x ∈ U, (marg F x) ^ 4) := by
    unfold offDiagCovSqSum
    have hsq : ∀ x ∈ U, ∑ y ∈ U.erase x, (pairMarg F x y - marg F x * marg F y) ^ 2 =
        (∑ y ∈ U.erase x, (pairMarg F x y) ^ 2) -
        2 * (∑ y ∈ U.erase x, marg F x * marg F y * pairMarg F x y) +
        (∑ y ∈ U.erase x, (marg F x) ^ 2 * (marg F y) ^ 2) := by
      intro x _
      have : ∀ y ∈ U.erase x, (pairMarg F x y - marg F x * marg F y) ^ 2 =
          (pairMarg F x y) ^ 2 - 2 * (marg F x * marg F y * pairMarg F x y) +
          (marg F x) ^ 2 * (marg F y) ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    congr 1
    have hlam2 : lam ^ 2 = (∑ x ∈ U, (marg F x) ^ 4) +
        ∑ x ∈ U, ∑ y ∈ U.erase x, (marg F x) ^ 2 * (marg F y) ^ 2 := by
      dsimp only [lam, meanInter]
      rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x hx
      rw [Finset.mul_sum, ← Finset.add_sum_erase U _ hx]
      congr 1; ring
    linarith
  rw [hLHS, hvar_eq, hcov_eq]
  ring

/-- **Headline Theorem (Exact Cap-4 Defect Identity):**
For any nonempty finite family `F` of finite sets,
`(μ - 2)^2 + 2 Var(D) + ∑_{x ≠ y} C_{xy}^2 + 2 Pr(Y ∈ {2, 3}) =
  4 Pr(Y = 0) + T + 2 ∑_x p_x^3 - ∑_x p_x^4`. -/
theorem cap_four_moment_defect_identity {F : Finset (Finset α)} (hFne : F.Nonempty) :
    (meanInter F - 2) ^ 2 + 2 * rowLoadVar F + offDiagCovSqSum F + 2 * probInterTwoOrThree F =
      4 * probInterZero F + capFourTail F +
        2 * (∑ x ∈ ground F, (marg F x) ^ 3) - (∑ x ∈ ground F, (marg F x) ^ 4) := by
  set N : ℝ := (F.card : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr hFne.card_pos
  have hNne : N ≠ 0 := ne_of_gt hNpos
  have hmean : (∑ A ∈ F, ∑ B ∈ F, ((A ∩ B).card : ℝ)) / N ^ 2 = meanInter F := by
    rw [sum_inter_card_eq, Finset.sum_div]
    apply Finset.sum_congr rfl; intro x _
    unfold marg; rw [div_pow]
  have hfact := exact_factorial_moment_identity hFne
  have hpoly_sum :
      (∑ A ∈ F, ∑ B ∈ F, (((A ∩ B).card : ℝ) - 1) * (((A ∩ B).card : ℝ) - 4)) / N ^ 2 =
        4 * probInterZero F - 2 * probInterTwoOrThree F + capFourTail F := by
    have h1 : (∑ A ∈ F, ∑ B ∈ F, (((A ∩ B).card : ℝ) - 1) * (((A ∩ B).card : ℝ) - 4)) =
        4 * (∑ A ∈ F, ∑ B ∈ F, if (A ∩ B).card = 0 then (1 : ℝ) else 0) -
        2 * (∑ A ∈ F, ∑ B ∈ F, if (A ∩ B).card = 2 ∨ (A ∩ B).card = 3 then (1 : ℝ) else 0) +
        (∑ A ∈ F, ∑ B ∈ F,
          if 5 ≤ (A ∩ B).card then (((A ∩ B).card : ℝ) - 1) * (((A ∩ B).card : ℝ) - 4) else 0) := by
      have hcongr : ∀ A ∈ F, ∀ B ∈ F,
          (((A ∩ B).card : ℝ) - 1) * (((A ∩ B).card : ℝ) - 4) =
          4 * (if (A ∩ B).card = 0 then (1 : ℝ) else 0) -
          2 * (if (A ∩ B).card = 2 ∨ (A ∩ B).card = 3 then (1 : ℝ) else 0) +
          (if 5 ≤ (A ∩ B).card then (((A ∩ B).card : ℝ) - 1) * (((A ∩ B).card : ℝ) - 4) else 0) :=
        fun A _ B _ => nat_cap_four_poly (A ∩ B).card
      trans (∑ A ∈ F, ∑ B ∈ F,
        (4 * (if (A ∩ B).card = 0 then (1 : ℝ) else 0) -
         2 * (if (A ∩ B).card = 2 ∨ (A ∩ B).card = 3 then (1 : ℝ) else 0) +
         (if 5 ≤ (A ∩ B).card then (((A ∩ B).card : ℝ) - 1) * (((A ∩ B).card : ℝ) - 4) else 0)))
      · exact Finset.sum_congr rfl (fun A hA => Finset.sum_congr rfl (fun B hB => hcongr A hA B hB))
      · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h0card : (∑ A ∈ F, ∑ B ∈ F, if (A ∩ B).card = 0 then (1 : ℝ) else 0) =
        (((F ×ˢ F).filter (fun p => (p.1 ∩ p.2).card = 0)).card : ℝ) := by
      rw [← Finset.sum_product', Finset.sum_boole]
    have h23card : (∑ A ∈ F, ∑ B ∈ F, if (A ∩ B).card = 2 ∨ (A ∩ B).card = 3 then (1 : ℝ) else 0) =
        (((F ×ˢ F).filter (fun p => (p.1 ∩ p.2).card = 2 ∨ (p.1 ∩ p.2).card = 3)).card : ℝ) := by
      rw [← Finset.sum_product', Finset.sum_boole]
    rw [h1, h0card, h23card]
    unfold probInterZero probInterTwoOrThree capFourTail
    ring
  have hpoly_lhs :
      (∑ A ∈ F, ∑ B ∈ F, (((A ∩ B).card : ℝ) - 1) * (((A ∩ B).card : ℝ) - 4)) / N ^ 2 =
        (∑ A ∈ F, ∑ B ∈ F, ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1)) / N ^ 2 -
        4 * meanInter F + 4 := by
    have h1 : (∑ A ∈ F, ∑ B ∈ F, (((A ∩ B).card : ℝ) - 1) * (((A ∩ B).card : ℝ) - 4)) =
        (∑ A ∈ F, ∑ B ∈ F, ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1)) -
        4 * (∑ A ∈ F, ∑ B ∈ F, ((A ∩ B).card : ℝ)) + 4 * N ^ 2 := by
      have hterm : ∀ A ∈ F, ∀ B ∈ F,
          (((A ∩ B).card : ℝ) - 1) * (((A ∩ B).card : ℝ) - 4) =
          ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1) - 4 * ((A ∩ B).card : ℝ) + 4 :=
        fun _ _ _ _ => by ring
      trans (∑ A ∈ F, ∑ B ∈ F,
        (((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1) - 4 * ((A ∩ B).card : ℝ) + 4))
      · exact Finset.sum_congr rfl (fun A hA => Finset.sum_congr rfl (fun B hB => hterm A hA B hB))
      · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
        ring
    rw [h1, ← hmean]
    field_simp [hNne]
  linarith

/-- Triangle-free disjointness dichotomy: in any 3-sunflower-free family `F` of nonempty sets,
for every integer `m ≥ 1`, either the disjoint-pair density is strictly below `1 / m`
(`m * |disjPairs F| < |F|^2`), or there exists a pairwise-intersecting subfamily `F' ⊆ F`
of size at least `|F| / m`. -/
theorem exists_subfamily_small_disj_or_intersecting {F : Finset (Finset α)} {m : ℕ}
    (hsf : SunflowerFree 3 F) (hnonempty : ∀ A ∈ F, A.Nonempty) :
    m * (disjPairs F).card < F.card ^ 2 ∨
      ∃ F' ⊆ F, F.card ≤ m * F'.card ∧ ∀ A ∈ F', ∀ B ∈ F', A ≠ B → (A ∩ B).Nonempty := by
  by_cases hlt : m * (disjPairs F).card < F.card ^ 2
  · exact Or.inl hlt
  · right
    have hge : F.card ^ 2 ≤ m * (disjPairs F).card := Nat.le_of_not_lt hlt
    by_cases hFempty : F = ∅
    · subst hFempty
      exact ⟨∅, Subset.rfl, by simp, by simp⟩
    · have hFne : F.Nonempty := Finset.ne_empty_iff_nonempty.mp hFempty
      have hcard_sum : (disjPairs F).card =
          ∑ A ∈ F, (F.filter (fun B => A ≠ B ∧ Disjoint A B)).card := by
        unfold disjPairs
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
        apply Finset.sum_congr rfl; intro A _
        rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      have hex : ∃ A ∈ F, F.card ≤ m * (F.filter (fun B => A ≠ B ∧ Disjoint A B)).card := by
        by_contra hall
        push Not at hall
        have hsum_lt : ∑ A ∈ F, m * (F.filter (fun B => A ≠ B ∧ Disjoint A B)).card <
            ∑ _A ∈ F, F.card := Finset.sum_lt_sum_of_nonempty hFne hall
        rw [← Finset.mul_sum, ← hcard_sum, Finset.sum_const, smul_eq_mul, ← sq] at hsum_lt
        omega
      rcases hex with ⟨A, hAF, hAdeg⟩
      refine ⟨F.filter (fun B => A ≠ B ∧ Disjoint A B), Finset.filter_subset _ F, hAdeg, ?_⟩
      intro B hB C hC hBC
      simp only [Finset.mem_filter] at hB hC
      by_contra hnotne
      have hBCdisj : Disjoint B C := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact Finset.not_nonempty_iff_eq_empty.mp hnotne
      have hSsub : ({A, B, C} : Finset (Finset α)) ⊆ F := by
        intro X hX
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl | rfl
        · exact hAF
        · exact hB.1
        · exact hC.1
      have hScard : ({A, B, C} : Finset (Finset α)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hBC]
        · simp [hB.2.1, hC.2.1]
      apply hsf {A, B, C} hSsub hScard
      apply isSunflower_of_pairwiseDisjoint
      intro X hX Y hY hXY
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
      · exact absurd rfl hXY
      · exact hB.2.2
      · exact hC.2.2
      · exact hB.2.2.symm
      · exact absurd rfl hXY
      · exact hBCdisj
      · exact hC.2.2.symm
      · exact hBCdisj.symm
      · exact absurd rfl hXY

end MomentDefect

/-! ### Part 2: Spectral `C_3` / `C_4` Cycle Supersaturation -/

section SpectralCycle

/-- Superadditivity of `f(a) = 4 a^3 - 3 a^4` on `a, b ≥ 0`, `a + b ≤ 1`. -/
lemma poly_four_cube_sub_three_fourth_superadd {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    (4 * a ^ 3 - 3 * a ^ 4) + (4 * b ^ 3 - 3 * b ^ 4) ≤
      4 * (a + b) ^ 3 - 3 * (a + b) ^ 4 := by
  have hdiff :
      (4 * (a + b) ^ 3 - 3 * (a + b) ^ 4) -
        ((4 * a ^ 3 - 3 * a ^ 4) + (4 * b ^ 3 - 3 * b ^ 4)) =
      12 * a * b * (a + b) * (1 - (a + b)) + 6 * a ^ 2 * b ^ 2 := by ring
  have h1 : 0 ≤ 12 * a * b * (a + b) * (1 - (a + b)) := by
    have hsum : 0 ≤ a + b := by linarith
    have hrem : 0 ≤ 1 - (a + b) := by linarith
    positivity
  have h2 : 0 ≤ 6 * a ^ 2 * b ^ 2 := by positivity
  linarith

lemma sum_poly_four_cube_sub_three_fourth_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) (ha : ∀ j ∈ s, 0 ≤ a j) (hsum : ∑ j ∈ s, a j ≤ 1) :
    ∑ j ∈ s, (4 * (a j) ^ 3 - 3 * (a j) ^ 4) ≤
      4 * (∑ j ∈ s, a j) ^ 3 - 3 * (∑ j ∈ s, a j) ^ 4 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx0 : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have ha' : ∀ j ∈ s, 0 ≤ a j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hs0 : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg ha'
    have hsum_ins : a x + ∑ j ∈ s, a j ≤ 1 := by
      simpa [Finset.sum_insert hx] using hsum
    have hsum' : ∑ j ∈ s, a j ≤ 1 := by linarith
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    calc (4 * (a x) ^ 3 - 3 * (a x) ^ 4) + ∑ j ∈ s, (4 * (a j) ^ 3 - 3 * (a j) ^ 4)
        ≤ (4 * (a x) ^ 3 - 3 * (a x) ^ 4) +
            (4 * (∑ j ∈ s, a j) ^ 3 - 3 * (∑ j ∈ s, a j) ^ 4) := by
            linarith [ih ha' hsum']
      _ ≤ 4 * (a x + ∑ j ∈ s, a j) ^ 3 - 3 * (a x + ∑ j ∈ s, a j) ^ 4 :=
            poly_four_cube_sub_three_fourth_superadd hx0 hs0 hsum_ins

/-- **Headline Theorem (Spectral `C_3` / `C_4` Cycle Supersaturation):**
For any finite family of nonnegative normalized negative eigenvalues `a_j ≥ 0` with `∑ a_j ≤ 1`,
the limiting cycle densities `t_3 = (1/27)(1 - ∑ a_j^3)` and `t_4 = (1/81)(1 + ∑ a_j^4)` satisfy
`1/81 ≤ t_4 ≤ 2/81` and `(9/4)(2/81 - t_4) ≤ t_3 ≤ 3(2/81 - t_4)`. -/
theorem spectral_cycle_supersaturation {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) (ha : ∀ j ∈ s, 0 ≤ a j) (hsum : ∑ j ∈ s, a j ≤ 1) :
    let t3 : ℝ := (1 / 27 : ℝ) * (1 - ∑ j ∈ s, (a j) ^ 3)
    let t4 : ℝ := (1 / 81 : ℝ) * (1 + ∑ j ∈ s, (a j) ^ 4)
    (1 / 81 : ℝ) ≤ t4 ∧ t4 ≤ 2 / 81 ∧
      (9 / 4 : ℝ) * (2 / 81 - t4) ≤ t3 ∧ t3 ≤ 3 * (2 / 81 - t4) := by
  intro t3 t4
  have ha_le1 : ∀ j ∈ s, a j ≤ 1 := by
    intro j hj
    have hrest : 0 ≤ ∑ i ∈ s.erase j, a i :=
      Finset.sum_nonneg (fun i hi => ha i (Finset.mem_of_mem_erase hi))
    have hsplit : a j + ∑ i ∈ s.erase j, a i = ∑ i ∈ s, a i := Finset.add_sum_erase s a hj
    linarith
  have hS4_nonneg : 0 ≤ ∑ j ∈ s, (a j) ^ 4 :=
    Finset.sum_nonneg (fun j hj => pow_nonneg (ha j hj) 4)
  have hS4_le_S3 : ∑ j ∈ s, (a j) ^ 4 ≤ ∑ j ∈ s, (a j) ^ 3 := by
    apply Finset.sum_le_sum; intro j hj
    have h0 := ha j hj
    have h1 := ha_le1 j hj
    have h3 : 0 ≤ (a j) ^ 3 := pow_nonneg h0 3
    have : (a j) ^ 4 = (a j) ^ 3 * a j := by ring
    nlinarith
  have hS3_le_S1 : ∑ j ∈ s, (a j) ^ 3 ≤ ∑ j ∈ s, a j := by
    apply Finset.sum_le_sum; intro j hj
    have h0 := ha j hj
    have h1 := ha_le1 j hj
    have hsq : (a j) ^ 2 ≤ 1 := by nlinarith
    have : (a j) ^ 3 = (a j) ^ 2 * a j := by ring
    nlinarith
  have hf_le : ∑ j ∈ s, (4 * (a j) ^ 3 - 3 * (a j) ^ 4) ≤ 1 := by
    set S := ∑ j ∈ s, a j
    have hS0 : 0 ≤ S := Finset.sum_nonneg ha
    have hpoly_le_one : 4 * S ^ 3 - 3 * S ^ 4 ≤ 1 := by
      have hid : 1 - (4 * S ^ 3 - 3 * S ^ 4) = (1 - S) ^ 2 * (1 + 2 * S + 3 * S ^ 2) := by ring
      have hpos : 0 ≤ (1 - S) ^ 2 * (1 + 2 * S + 3 * S ^ 2) := by
        apply mul_nonneg (sq_nonneg _)
        nlinarith [sq_nonneg S]
      linarith
    exact (sum_poly_four_cube_sub_three_fourth_le s a ha hsum).trans hpoly_le_one
  have hf_expand :
      ∑ j ∈ s, (4 * (a j) ^ 3 - 3 * (a j) ^ 4) =
        4 * (∑ j ∈ s, (a j) ^ 3) - 3 * (∑ j ∈ s, (a j) ^ 4) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  dsimp only [t3, t4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Headline Theorem (Symmetry Multiplicity-Two Spectral Threshold):**
If every normalized negative eigenvalue satisfies `a_j ≤ 1/2` (as forced when every nonzero
negative eigenvalue has multiplicity at least two), then `t_3 ≥ 1/36` and `t_4 ≤ 1/72`. -/
theorem spectral_cycle_multiplicity_two {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) (ha : ∀ j ∈ s, 0 ≤ a j)
    (hsum : ∑ j ∈ s, a j ≤ 1) (hhalf : ∀ j ∈ s, a j ≤ 1 / 2) :
    (1 / 36 : ℝ) ≤ (1 / 27 : ℝ) * (1 - ∑ j ∈ s, (a j) ^ 3) ∧
      (1 / 81 : ℝ) * (1 + ∑ j ∈ s, (a j) ^ 4) ≤ 1 / 72 := by
  have hS3 : ∑ j ∈ s, (a j) ^ 3 ≤ (1 / 4 : ℝ) * ∑ j ∈ s, a j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j hj
    have h0 := ha j hj
    have h1 := hhalf j hj
    have : (a j) ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [show (a j) ^ 3 = (a j) ^ 2 * a j by ring]
  have hS4 : ∑ j ∈ s, (a j) ^ 4 ≤ (1 / 8 : ℝ) * ∑ j ∈ s, a j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j hj
    have h0 := ha j hj
    have h1 := hhalf j hj
    have h2 : (a j) ^ 2 ≤ 1 / 4 := by nlinarith
    have h3 : (a j) ^ 3 ≤ 1 / 8 := by nlinarith [show (a j) ^ 3 = (a j) ^ 2 * a j by ring]
    nlinarith [show (a j) ^ 4 = (a j) ^ 3 * a j by ring]
  constructor <;> linarith

end SpectralCycle

/-! ### Part 3: Finite Graham–Pollak Defect Inequality & Biclique Partition Bound -/

section GrahamPollak

open Matrix

/-- Number of bicliques `(A r, B r)` separating `i` and `j`. -/
def sepCount {n h : ℕ} (A B : Fin h → Finset (Fin n)) (i j : Fin n) : ℕ :=
  (Finset.univ.filter (fun r : Fin h => (i ∈ A r ∧ j ∈ B r) ∨ (i ∈ B r ∧ j ∈ A r))).card

/-- The defect matrix `M = J - T`, where `T_{ij} = L(i, j)` for `i ≠ j` and `T_{ii} = 0`. -/
def defectMatrix {n h : ℕ} (A B : Fin h → Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => 1 - (sepCount A B i j : ℝ))

lemma sepCount_self {n h : ℕ} (A B : Fin h → Finset (Fin n))
    (hdisj : ∀ r, Disjoint (A r) (B r)) (i : Fin n) :
    sepCount A B i i = 0 := by
  unfold sepCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _
  rintro (⟨hA, hB⟩ | ⟨hB, hA⟩) <;> exact Finset.disjoint_left.mp (hdisj r) hA hB

lemma sepCount_symm {n h : ℕ} (A B : Fin h → Finset (Fin n)) (i j : Fin n) :
    sepCount A B i j = sepCount A B j i := by
  unfold sepCount
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

lemma defectMatrix_isHermitian {n h : ℕ} (A B : Fin h → Finset (Fin n)) :
    (defectMatrix A B).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, defectMatrix, Matrix.of_apply,
    sepCount_symm A B j i]

lemma defectMatrix_trace {n h : ℕ} (A B : Fin h → Finset (Fin n))
    (hdisj : ∀ r, Disjoint (A r) (B r)) :
    (defectMatrix A B).trace = (n : ℝ) := by
  simp only [Matrix.trace, Matrix.diag, defectMatrix, Matrix.of_apply, sepCount_self A B hdisj,
    Nat.cast_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]

lemma defectMatrix_quadForm {n h : ℕ} (A B : Fin h → Finset (Fin n))
    (hdisj : ∀ r, Disjoint (A r) (B r)) (u : Fin n → ℝ) :
    u ⬝ᵥ (defectMatrix A B *ᵥ u) =
      (∑ i : Fin n, u i) ^ 2 -
        2 * ∑ r : Fin h, (∑ i ∈ A r, u i) * (∑ j ∈ B r, u j) := by
  have hsep_cast : ∀ i j : Fin n,
      (sepCount A B i j : ℝ) =
        ∑ r : Fin h,
          ((if i ∈ A r then (1 : ℝ) else 0) * (if j ∈ B r then 1 else 0) +
           (if i ∈ B r then (1 : ℝ) else 0) * (if j ∈ A r then 1 else 0)) := by
    intro i j
    unfold sepCount
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl; intro r _
    by_cases hiA : i ∈ A r <;> by_cases hjB : j ∈ B r <;>
      by_cases hiB : i ∈ B r <;> by_cases hjA : j ∈ A r
    · exfalso; exact Finset.disjoint_left.mp (hdisj r) hiA hiB
    · exfalso; exact Finset.disjoint_left.mp (hdisj r) hiA hiB
    · simp [hiA, hjB, hiB, hjA]
    · simp [hiA, hjB, hiB, hjA]
    · exfalso; exact Finset.disjoint_left.mp (hdisj r) hiA hiB
    · exfalso; exact Finset.disjoint_left.mp (hdisj r) hiA hiB
    · simp [hiA, hjB, hiB, hjA]
    · simp [hiA, hjB, hiB, hjA]
    · exfalso; exact Finset.disjoint_left.mp (hdisj r) hjA hjB
    · simp [hiA, hjB, hiB, hjA]
    · simp [hiA, hjB, hiB, hjA]
    · simp [hiA, hjB, hiB, hjA]
    · simp [hiA, hjB, hiB, hjA]
    · simp [hiA, hjB, hiB, hjA]
    · simp [hiA, hjB, hiB, hjA]
    · simp [hiA, hjB, hiB, hjA]
  have hmul : ∀ i : Fin n, (defectMatrix A B *ᵥ u) i =
      (∑ j : Fin n, u j) -
        ∑ r : Fin h,
          ((if i ∈ A r then (1 : ℝ) else 0) * (∑ j ∈ B r, u j) +
           (if i ∈ B r then (1 : ℝ) else 0) * (∑ j ∈ A r, u j)) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, defectMatrix, Matrix.of_apply, sub_mul, one_mul,
      Finset.sum_sub_distrib, hsep_cast]
    congr 1
    trans (∑ j : Fin n, ∑ r : Fin h,
      ((if i ∈ A r then (1 : ℝ) else 0) * (if j ∈ B r then 1 else 0) * u j +
       (if i ∈ B r then (1 : ℝ) else 0) * (if j ∈ A r then 1 else 0) * u j))
    · apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r _; ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.sum_add_distrib]
      congr 1
      · trans (∑ j : Fin n, (if i ∈ A r then (1 : ℝ) else 0) * (if j ∈ B r then u j else 0))
        · apply Finset.sum_congr rfl; intro j _
          by_cases hj : j ∈ B r <;> simp [hj]
        · rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
      · trans (∑ j : Fin n, (if i ∈ B r then (1 : ℝ) else 0) * (if j ∈ A r then u j else 0))
        · apply Finset.sum_congr rfl; intro j _
          by_cases hj : j ∈ A r <;> simp [hj]
        · rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  calc u ⬝ᵥ (defectMatrix A B *ᵥ u)
      = ∑ i : Fin n, u i * ((∑ j : Fin n, u j) -
          ∑ r : Fin h,
            ((if i ∈ A r then (1 : ℝ) else 0) * (∑ j ∈ B r, u j) +
             (if i ∈ B r then (1 : ℝ) else 0) * (∑ j ∈ A r, u j))) := by
          simp only [dotProduct]
          exact Finset.sum_congr rfl (fun i _ => by rw [hmul i])
    _ = (∑ i : Fin n, u i) ^ 2 -
          ∑ i : Fin n, ∑ r : Fin h,
            (u i * (if i ∈ A r then (1 : ℝ) else 0) * (∑ j ∈ B r, u j) +
             u i * (if i ∈ B r then (1 : ℝ) else 0) * (∑ j ∈ A r, u j)) := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
          congr 1
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r _; ring
    _ = (∑ i : Fin n, u i) ^ 2 -
          2 * ∑ r : Fin h, (∑ i ∈ A r, u i) * (∑ j ∈ B r, u j) := by
          congr 1
          rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          have hA : (∑ i : Fin n, u i * (if i ∈ A r then (1 : ℝ) else 0)) = ∑ i ∈ A r, u i := by
            trans (∑ i : Fin n, if i ∈ A r then u i else 0)
            · apply Finset.sum_congr rfl; intro i _
              by_cases hi : i ∈ A r <;> simp [hi]
            · rw [Finset.sum_ite_mem, Finset.univ_inter]
          have hB : (∑ i : Fin n, u i * (if i ∈ B r then (1 : ℝ) else 0)) = ∑ i ∈ B r, u i := by
            trans (∑ i : Fin n, if i ∈ B r then u i else 0)
            · apply Finset.sum_congr rfl; intro i _
              by_cases hi : i ∈ B r <;> simp [hi]
            · rw [Finset.sum_ite_mem, Finset.univ_inter]
          rw [hA, hB]; ring

lemma isHermitian_trace_mul_self_eq_sum_sq_eigenvalues {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    (M * M).trace = ∑ i : Fin n, (hM.eigenvalues i) ^ 2 := by
  have hspec := hM.spectral_theorem
  set U := hM.eigenvectorUnitary
  set D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)
  have hM_eq : M = (U : Matrix (Fin n) (Fin n) ℝ) * D * star (U : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply, U, D] using hspec
  have hUU : star (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  have hUU' : (U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_mul_star_self U
  have hM2 : M * M = (U : Matrix (Fin n) (Fin n) ℝ) * (D * D) * star (U : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hM_eq]
    calc (U : Matrix (Fin n) (Fin n) ℝ) * D * star (U : Matrix (Fin n) (Fin n) ℝ) *
          ((U : Matrix (Fin n) (Fin n) ℝ) * D * star (U : Matrix (Fin n) (Fin n) ℝ))
        = (U : Matrix (Fin n) (Fin n) ℝ) * D *
            (star (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)) *
            D * star (U : Matrix (Fin n) (Fin n) ℝ) := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) * (D * D) * star (U : Matrix (Fin n) (Fin n) ℝ) := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hM2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Function.comp_apply,
    RCLike.ofReal_real_eq_id, id_eq, sq]

lemma defectMatrix_trace_sq {n h : ℕ} (A B : Fin h → Finset (Fin n))
    (hdisj : ∀ r, Disjoint (A r) (B r)) :
    (defectMatrix A B * defectMatrix A B).trace =
      (n : ℝ) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ((sepCount A B i j : ℝ) - 1) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, defectMatrix, Matrix.of_apply]
  have hterm : ∀ i : Fin n,
      (∑ j : Fin n, (1 - (sepCount A B i j : ℝ)) * (1 - (sepCount A B j i : ℝ))) =
        1 + ∑ j ∈ Finset.univ.erase i, ((sepCount A B i j : ℝ) - 1) ^ 2 := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [sepCount_self A B hdisj i]
    · apply Finset.sum_congr rfl; intro j _
      rw [sepCount_symm A B j i]; ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **Headline Theorem (Finite Graham–Pollak Defect Inequality):**
For any `h` complete bipartite graphs `(A_r, B_r)` on `Fin n` with `A_r ∩ B_r = ∅`,
the separation counts `L(i, j)` satisfy
`∑_{i ≠ j} (L(i, j) - 1)^2 ≥ n^2 / (h + 1) - n`. -/
theorem graham_pollak_defect_ineq {n h : ℕ} (A B : Fin h → Finset (Fin n))
    (hdisj : ∀ r, Disjoint (A r) (B r)) :
    (n : ℝ) ^ 2 / ((h : ℝ) + 1) - (n : ℝ) ≤
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ((sepCount A B i j : ℝ) - 1) ^ 2 := by
  set M := defectMatrix A B
  have hM : M.IsHermitian := defectMatrix_isHermitian A B
  set lam : Fin n → ℝ := hM.eigenvalues
  set b := hM.eigenvectorBasis
  set P : Finset (Fin n) := Finset.univ.filter (fun i => 0 < lam i)
  -- Step 1: Show P.card ≤ h + 1 by linear algebra on the subspace where u^T M u = 0.
  have hPcard : P.card ≤ h + 1 := by
    by_contra hlt
    have hgt : h + 1 < P.card := Nat.lt_of_not_le hlt
    -- Define the linear map Φ : (P → ℝ) →ₗ[ℝ] (Option (Fin h) → ℝ)
    -- sending c ↦ (∑ i, u i, fun r => ∑ i ∈ A r, u i), where u = ∑ k : P, c k • (b k).ofLp.
    let v : P → (Fin n → ℝ) := fun k => (b k.1).ofLp
    let Φ : (P → ℝ) →ₗ[ℝ] (Option (Fin h) → ℝ) :=
      { toFun := fun c => fun opt =>
          match opt with
          | none => ∑ i : Fin n, (∑ k : P, c k * v k i)
          | some r => ∑ i ∈ A r, (∑ k : P, c k * v k i)
        map_add' := fun c₁ c₂ => by
          ext opt; cases opt with
          | none =>
            simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          | some r =>
            simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun a c => by
          ext opt; cases opt with
          | none =>
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
          | some r =>
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
    have hfin_dom : Module.finrank ℝ (P → ℝ) = P.card := by
      rw [Module.finrank_pi, Fintype.card_coe]
    have hfin_cod : Module.finrank ℝ (Option (Fin h) → ℝ) = h + 1 := by
      rw [Module.finrank_pi, Fintype.card_option, Fintype.card_fin]
    have hnotinj : ¬ Function.Injective Φ := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨c, hc_ker, hc_ne⟩
    rw [LinearMap.mem_ker] at hc_ker
    set u : Fin n → ℝ := fun i => ∑ k : P, c k * v k i
    have hu_sum : ∑ i : Fin n, u i = 0 := by
      have := congrFun hc_ker none
      simpa [Φ, u] using this
    have hu_A : ∀ r : Fin h, ∑ i ∈ A r, u i = 0 := by
      intro r
      have := congrFun hc_ker (some r)
      simpa [Φ, u] using this
    -- On one hand, u^T M u = 0 by defectMatrix_quadForm.
    have hq_zero : u ⬝ᵥ (M *ᵥ u) = 0 := by
      rw [defectMatrix_quadForm A B hdisj u, hu_sum]
      simp [hu_A]
    -- On the other hand, u = ∑ k : P, c k • (b k).ofLp gives u^T M u = ∑ k : P, lam k * (c k)^2 > 0.
    have hMu : M *ᵥ u = fun i => ∑ k : P, (c k * lam k.1) * v k i := by
      have hcomb : u = ∑ k : P, c k • v k := by
        ext i; simp [u, Finset.sum_apply]
      rw [hcomb, Matrix.mulVec_sum]
      ext i
      simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl; intro k _
      have heig : M *ᵥ v k = lam k.1 • v k := hM.mulVec_eigenvectorBasis k.1
      rw [heig, Pi.smul_apply, smul_eq_mul]; ring
    have horth : ∀ k l : P, v k ⬝ᵥ v l = if k = l then 1 else 0 := by
      intro k l
      have heq_dot : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (b k.1) (b l.1) = v k ⬝ᵥ v l := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, v]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [← heq_dot]
      have ho := b.orthonormal
      by_cases hkl : k = l
      · subst hkl
        simp [ho.1]
      · have hne : k.1 ≠ l.1 := fun h => hkl (Subtype.ext h)
        simp [hkl, ho.2 hne]
    have hq_pos : u ⬝ᵥ (M *ᵥ u) = ∑ k : P, lam k.1 * (c k) ^ 2 := by
      simp only [dotProduct, u, hMu]
      trans (∑ k : P, ∑ l : P, c k * (c l * lam l.1) * (v k ⬝ᵥ v l))
      · trans (∑ i : Fin n, ∑ k : P, ∑ l : P, (c k * v k i) * ((c l * lam l.1) * v l i))
        · apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.mul_sum]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro l _
          simp only [dotProduct, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring
      · apply Finset.sum_congr rfl; intro k _
        simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ring
    have hstrict : 0 < ∑ k : P, lam k.1 * (c k) ^ 2 := by
      have hexk : ∃ k : P, c k ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hc_ne (funext hall)
      rcases hexk with ⟨k0, hk0⟩
      apply Finset.sum_pos'
      · intro k _
        have hlk : 0 < lam k.1 := (Finset.mem_filter.mp k.2).2
        positivity
      · refine ⟨k0, Finset.mem_univ k0, ?_⟩
        have hlk0 : 0 < lam k0.1 := (Finset.mem_filter.mp k0.2).2
        have hck0 : 0 < (c k0) ^ 2 := sq_pos_of_ne_zero hk0
        positivity
    linarith
  -- Step 2: Trace and Cauchy–Schwarz on the positive eigenvalues.
  have htrace_le : (n : ℝ) ≤ ∑ i ∈ P, lam i := by
    have ht : (n : ℝ) = ∑ i : Fin n, lam i := by
      rw [← defectMatrix_trace A B hdisj]
      simpa [lam] using hM.trace_eq_sum_eigenvalues
    rw [ht]
    calc ∑ i : Fin n, lam i
        = (∑ i ∈ P, lam i) + ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 < lam i), lam i := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < lam i) lam]
      _ ≤ ∑ i ∈ P, lam i := by
            have hnonpos : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 < lam i), lam i ≤ 0 :=
              Finset.sum_nonpos (fun i hi => le_of_not_gt (Finset.mem_filter.mp hi).2)
            linarith
  have hcs : (∑ i ∈ P, lam i) ^ 2 ≤ (P.card : ℝ) * ∑ i ∈ P, (lam i) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℝ)) lam
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hsum_sq_le : ∑ i ∈ P, (lam i) ^ 2 ≤ ∑ i : Fin n, (lam i) ^ 2 := by
    apply Finset.sum_le_univ_sum_of_nonneg
    intro i; exact sq_nonneg _
  have hPcard_real : (P.card : ℝ) ≤ (h : ℝ) + 1 := by exact_mod_cast hPcard
  have hsum_sq_eq : ∑ i : Fin n, (lam i) ^ 2 =
      (n : ℝ) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ((sepCount A B i j : ℝ) - 1) ^ 2 := by
    rw [← isHermitian_trace_mul_self_eq_sum_sq_eigenvalues hM, defectMatrix_trace_sq A B hdisj]
  have hn_sq : (n : ℝ) ^ 2 ≤ ((h : ℝ) + 1) *
      ((n : ℝ) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ((sepCount A B i j : ℝ) - 1) ^ 2) := by
    have h0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hP0 : 0 ≤ ∑ i ∈ P, (lam i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    calc (n : ℝ) ^ 2
        ≤ (∑ i ∈ P, lam i) ^ 2 := by nlinarith
      _ ≤ (P.card : ℝ) * ∑ i ∈ P, (lam i) ^ 2 := hcs
      _ ≤ ((h : ℝ) + 1) * ∑ i ∈ P, (lam i) ^ 2 :=
            mul_le_mul_of_nonneg_right hPcard_real hP0
      _ ≤ ((h : ℝ) + 1) * ∑ i : Fin n, (lam i) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_sq_le (by positivity)
      _ = ((h : ℝ) + 1) *
            ((n : ℝ) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ((sepCount A B i j : ℝ) - 1) ^ 2) := by
            rw [hsum_sq_eq]
  have hhpos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  rw [sub_le_iff_le_add, div_le_iff₀ hhpos]
  linarith

/-- **Headline Theorem (Classical Graham–Pollak Biclique Partition Bound):**
Any partition of the edges of `K_n` into `h` complete bipartite graphs satisfies `n - 1 ≤ h`. -/
theorem graham_pollak_biclique_partition {n h : ℕ} (A B : Fin h → Finset (Fin n))
    (hdisj : ∀ r, Disjoint (A r) (B r))
    (hexact : ∀ i j : Fin n, i ≠ j → sepCount A B i j = 1) :
    n - 1 ≤ h := by
  have hdef := graham_pollak_defect_ineq A B hdisj
  have hzero : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ((sepCount A B i j : ℝ) - 1) ^ 2 = 0 := by
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j hj
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [hexact i j hne]; norm_num
  rw [hzero] at hdef
  have hhpos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  have hmul : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((h : ℝ) + 1) := by
    have h1 : (n : ℝ) ^ 2 / ((h : ℝ) + 1) ≤ (n : ℝ) := by linarith
    exact (div_le_iff₀ hhpos).mp h1
  by_cases hn : n = 0
  · omega
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hle_real : (n : ℝ) ≤ (h : ℝ) + 1 := by nlinarith
    have hle_nat : n ≤ h + 1 := by exact_mod_cast hle_real
    omega

end GrahamPollak

/-! ### Part 4: Symmetric Two-Orbit `{1, 4}` Quadratic Construction -/

section TwoOrbitConstruction

/-- In any finite field `F` with `|F| ≡ 3 (mod 4)`, `-1` is not a square and `1 ≠ -1`. -/
lemma neg_one_ne_one_of_card_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    (hmod : Fintype.card F % 4 = 3) : (-1 : F) ≠ 1 := by
  intro heq
  have h2 : ∀ x : F, x + 1 + 1 = x := by
    intro x
    have h11 : (1 : F) + 1 = 0 := by
      calc (1 : F) + 1 = 1 + (-1) := by rw [heq]
        _ = 0 := add_neg_cancel 1
    rw [add_assoc, h11, add_zero]
  have hfix : ∀ x : F, x + 1 ≠ x := by
    intro x h
    have : (1 : F) = 0 := by linear_combination h
    exact one_ne_zero this
  -- `x ↦ x + 1` is a fixed-point-free involution, so `|F|` is even.
  have heven : Even (Fintype.card F) := by
    classical
    let s : Finset (Finset F) := Finset.univ.image (fun x : F => ({x, x + 1} : Finset F))
    have hcard2 : ∀ p ∈ s, p.card = 2 := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
      rw [Finset.card_pair (hfix x).symm]
    have hdisj : (s : Set (Finset F)).PairwiseDisjoint id := by
      intro p hp q hq hpq
      rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨y, _, rfl⟩
      rw [Function.onFun, id_eq, Finset.disjoint_left]
      intro z hzx hzy
      apply hpq
      simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hzx hzy
      rcases hzx with hzx | hzx <;> rcases hzy with hzy | hzy
      · have hxy : x = y := hzx.symm.trans hzy
        rw [hxy]
      · have hxy : x = y + 1 := hzx.symm.trans hzy
        rw [hxy, h2 y, Finset.pair_comm]
      · have hxy : y = x + 1 := hzy.symm.trans hzx
        rw [hxy, h2 x, Finset.pair_comm]
      · have hxy : x = y := by linear_combination hzx.symm.trans hzy
        rw [hxy]
    have hunion : s.biUnion id = Finset.univ := by
      ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      exact ⟨{x, x + 1}, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩,
        Finset.mem_insert_self x _⟩
    have htot : Fintype.card F = 2 * s.card := by
      calc Fintype.card F = (Finset.univ : Finset F).card := rfl
        _ = (s.biUnion id).card := by rw [hunion]
        _ = ∑ p ∈ s, p.card := Finset.card_biUnion hdisj
        _ = ∑ _p ∈ s, 2 := Finset.sum_congr rfl hcard2
        _ = 2 * s.card := by simp [mul_comm]
    exact ⟨s.card, by omega⟩
  rcases heven with ⟨k, hk⟩
  omega

lemma not_isSquare_neg_one_of_card_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hmod : Fintype.card F % 4 = 3) : ¬ IsSquare (-1 : F) := by
  rintro ⟨x, hx⟩
  have hxne : x ≠ 0 := by
    intro h0; subst h0
    simp at hx
  let u : Fˣ := Units.mk0 x hxne
  have hcard_u : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  set m := Fintype.card F / 4
  have hcard_eq : Fintype.card Fˣ = 2 * (2 * m + 1) := by omega
  have hpow : u ^ (2 * (2 * m + 1)) = 1 := by
    rw [← hcard_eq]
    exact pow_card_eq_one
  have hcast : (x : F) ^ (2 * (2 * m + 1)) = 1 := by
    have := congrArg (fun z : Fˣ => (z : F)) hpow
    simpa [u] using this
  have hsq : x ^ 2 = -1 := by rw [sq, ← hx]
  have hodd : (-1 : F) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
  have heq : (-1 : F) = 1 := by
    calc (-1 : F) = (-1 : F) ^ (2 * m + 1) := hodd.symm
      _ = (x ^ 2) ^ (2 * m + 1) := by rw [hsq]
      _ = x ^ (2 * (2 * m + 1)) := by rw [← pow_mul]
      _ = 1 := hcast
  exact neg_one_ne_one_of_card_mod_four_eq_three hmod heq

lemma isSquare_or_isSquare_neg {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hmod : Fintype.card F % 4 = 3) (a : F) (ha : a ≠ 0) :
    IsSquare a ∨ IsSquare (-a) := by
  have hneg1_ne1 : (-1 : F) ≠ 1 := neg_one_ne_one_of_card_mod_four_eq_three hmod
  have hnot_sq : ¬ IsSquare (-1 : F) := not_isSquare_neg_one_of_card_mod_four_eq_three hmod
  let S : Finset Fˣ := Finset.univ.image (fun x : Fˣ => x ^ 2)
  let T : Finset Fˣ := S.image (fun y : Fˣ => (-1 : Fˣ) * y)
  have hScard : 2 * S.card = Fintype.card Fˣ := by
    have hfib : ∀ y ∈ S, (Finset.univ.filter (fun x : Fˣ => x ^ 2 = y)).card = 2 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      have hset : Finset.univ.filter (fun z : Fˣ => z ^ 2 = x ^ 2) = {x, -x} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hz
          have hcz : (z : F) ^ 2 = (x : F) ^ 2 := by
            have := congrArg (fun w : Fˣ => (w : F)) hz; simpa using this
          have hfac : ((z : F) - (x : F)) * ((z : F) + (x : F)) = 0 := by linear_combination hcz
          rcases mul_eq_zero.mp hfac with h1 | h2
          · left; exact Units.ext (sub_eq_zero.mp h1)
          · right; exact Units.ext (eq_neg_of_add_eq_zero_left h2)
        · rintro (rfl | rfl) <;> simp
      rw [hset, Finset.card_pair]
      intro hxeq
      have hcx : (x : F) = -(x : F) := congrArg (fun w : Fˣ => (w : F)) hxeq
      have h1 : (1 : F) = -1 := by
        have hne : (x : F) ≠ 0 := x.ne_zero
        have : (x : F) * 1 = (x : F) * (-1) := by simpa using hcx
        exact mul_left_cancel₀ hne this
      exact hneg1_ne1 h1.symm
    symm
    calc Fintype.card Fˣ
        = (Finset.univ : Finset Fˣ).card := rfl
      _ = ∑ y ∈ S, (Finset.univ.filter (fun x : Fˣ => x ^ 2 = y)).card := by
            rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fˣ => x ^ 2)
              (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))]
      _ = ∑ _y ∈ S, 2 := Finset.sum_congr rfl hfib
      _ = 2 * S.card := by simp [mul_comm]
  have hTcard : T.card = S.card := by
    unfold T
    apply Finset.card_image_of_injective
    intro y₁ y₂ h; exact mul_left_cancel h
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro z hzS hzT
    rcases Finset.mem_image.mp hzS with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hzT with ⟨y, hyS, hyz⟩
    rcases Finset.mem_image.mp hyS with ⟨w, _, rfl⟩
    apply hnot_sq
    refine ⟨(x : F) * (w : F)⁻¹, ?_⟩
    have hcz : (-1 : F) * (w : F) ^ 2 = (x : F) ^ 2 := by
      have := congrArg (fun u : Fˣ => (u : F)) hyz; simpa using this
    have hw : (w : F) ≠ 0 := w.ne_zero
    field_simp [hw]
    linear_combination hcz
  have hunion : S ∪ T = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, hTcard, ← two_mul, hScard]
  let u : Fˣ := Units.mk0 a ha
  have hu : u ∈ S ∪ T := by rw [hunion]; exact Finset.mem_univ u
  rcases Finset.mem_union.mp hu with huS | huT
  · left
    rcases Finset.mem_image.mp huS with ⟨x, _, hx⟩
    refine ⟨(x : F), ?_⟩
    have := congrArg (fun w : Fˣ => (w : F)) hx
    simpa [u, sq] using this.symm
  · right
    rcases Finset.mem_image.mp huT with ⟨y, hyS, hyu⟩
    rcases Finset.mem_image.mp hyS with ⟨x, _, rfl⟩
    refine ⟨(x : F), ?_⟩
    have := congrArg (fun w : Fˣ => (w : F)) hyu
    have h1 : -((x : F) ^ 2) = a := by simpa [u] using this
    rw [← sq]; linear_combination h1

/-- Ground universe for the symmetric two-orbit `{1, 4}` family over `F` with `p` private points
per row. -/
inductive TwoOrbitGround (F : Type*) (p : ℕ) where
  | list (h s : Bool) (t z : F) : TwoOrbitGround F p
  | pair (b : F) (S : Finset F) : TwoOrbitGround F p
  | priv (bc : F × F) (i : Fin p) : TwoOrbitGround F p
  deriving DecidableEq

/-- Row `(b, c)` of the symmetric two-orbit `{1, 4}` family over `F` with `p` private points. -/
def twoOrbitRow {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p : ℕ) (bc : F × F) :
    Finset (TwoOrbitGround F p) :=
  let b := bc.1
  let c := bc.2
  let listPts : Finset (TwoOrbitGround F p) :=
    ((Finset.univ : Finset (Bool × Bool × F))).image
      (fun hst => TwoOrbitGround.list hst.1 hst.2.1 hst.2.2
        (c + (if hst.1 then b ^ 2 else 0) - hst.2.2 * b))
  let pairPts : Finset (TwoOrbitGround F p) :=
    ((Finset.univ : Finset F).erase c).image
      (fun d => TwoOrbitGround.pair b ({c, d} : Finset F))
  let privPts : Finset (TwoOrbitGround F p) :=
    (Finset.univ : Finset (Fin p)).image (fun i => TwoOrbitGround.priv bc i)
  listPts ∪ pairPts ∪ privPts

/-- The family of `q^2` rows `{ twoOrbitRow p (b, c) : (b, c) ∈ F × F }`. -/
def twoOrbitFamily (F : Type*) [Field F] [Fintype F] [DecidableEq F] (p : ℕ) :
    Finset (Finset (TwoOrbitGround F p)) :=
  (Finset.univ : Finset (F × F)).image (twoOrbitRow p)

lemma mem_twoOrbitRow_list {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p : ℕ)
    (b c t z : F) (h s : Bool) :
    TwoOrbitGround.list h s t z ∈ twoOrbitRow p (b, c) ↔
      z = c + (if h then b ^ 2 else 0) - t * b := by
  unfold twoOrbitRow
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    TwoOrbitGround.list.injEq, reduceCtorEq, and_false, exists_false, or_false]
  constructor
  · rintro ⟨⟨h', s', t'⟩, rfl, rfl, rfl, hz⟩
    exact hz.symm
  · intro hz
    exact ⟨(h, s, t), rfl, rfl, rfl, hz.symm⟩

lemma mem_twoOrbitRow_pair {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p : ℕ)
    (b c b' : F) (S : Finset F) :
    TwoOrbitGround.pair b' S ∈ twoOrbitRow p (b, c) ↔
      b' = b ∧ ∃ d : F, d ≠ c ∧ S = {c, d} := by
  unfold twoOrbitRow
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, Finset.mem_erase, and_true,
    TwoOrbitGround.pair.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or]
  constructor
  · rintro ⟨d, hdc, hb, hS⟩
    exact ⟨hb.symm, d, hdc, hS.symm⟩
  · rintro ⟨rfl, d, hdc, rfl⟩
    exact ⟨d, hdc, rfl, rfl⟩

lemma mem_twoOrbitRow_priv {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p : ℕ)
    (bc bc' : F × F) (i : Fin p) :
    TwoOrbitGround.priv bc' i ∈ twoOrbitRow p bc ↔ bc' = bc := by
  unfold twoOrbitRow
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    TwoOrbitGround.priv.injEq, reduceCtorEq, and_false, exists_false, false_or]
  constructor
  · rintro ⟨j, hbc, _⟩; exact hbc.symm
  · rintro rfl; exact ⟨i, rfl, rfl⟩

lemma card_twoOrbitRow {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p : ℕ) (bc : F × F) :
    (twoOrbitRow p bc).card = 5 * Fintype.card F - 1 + p := by
  unfold twoOrbitRow
  have hd12 : Disjoint
      (((Finset.univ : Finset (Bool × Bool × F))).image
        (fun hst => (TwoOrbitGround.list hst.1 hst.2.1 hst.2.2
          (bc.2 + (if hst.1 then bc.1 ^ 2 else 0) - hst.2.2 * bc.1) : TwoOrbitGround F p)))
      (((Finset.univ : Finset F).erase bc.2).image
        (fun d => (TwoOrbitGround.pair bc.1 ({bc.2, d} : Finset F) : TwoOrbitGround F p))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
    cases h
  have hd123 : Disjoint
      ((((Finset.univ : Finset (Bool × Bool × F))).image
        (fun hst => (TwoOrbitGround.list hst.1 hst.2.1 hst.2.2
          (bc.2 + (if hst.1 then bc.1 ^ 2 else 0) - hst.2.2 * bc.1) : TwoOrbitGround F p))) ∪
      (((Finset.univ : Finset F).erase bc.2).image
        (fun d => (TwoOrbitGround.pair bc.1 ({bc.2, d} : Finset F) : TwoOrbitGround F p))))
      ((Finset.univ : Finset (Fin p)).image
        (fun i => (TwoOrbitGround.priv bc i : TwoOrbitGround F p))) := by
    rw [Finset.disjoint_left]; intro x hx12 hx3
    rcases Finset.mem_image.mp hx3 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp hx12 with hx1 | hx2
    · rcases Finset.mem_image.mp hx1 with ⟨_, _, h⟩; cases h
    · rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩; cases h
  rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  have hc1 : (((Finset.univ : Finset (Bool × Bool × F))).image
      (fun hst => (TwoOrbitGround.list hst.1 hst.2.1 hst.2.2
        (bc.2 + (if hst.1 then bc.1 ^ 2 else 0) - hst.2.2 * bc.1) : TwoOrbitGround F p))).card =
      4 * Fintype.card F := by
    rw [Finset.card_image_of_injective]
    · simp; ring
    · intro a b hab
      simp only [TwoOrbitGround.list.injEq] at hab
      ext <;> simp [hab.1, hab.2.1, hab.2.2.1]
  have hc2 : (((Finset.univ : Finset F).erase bc.2).image
      (fun d => (TwoOrbitGround.pair bc.1 ({bc.2, d} : Finset F) : TwoOrbitGround F p))).card =
      Fintype.card F - 1 := by
    rw [Finset.card_image_of_injOn]
    · simp [Finset.card_erase_of_mem]
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.mem_coe, Finset.mem_erase] at hd₁ hd₂
      simp only [TwoOrbitGround.pair.injEq] at heq
      have hmem : d₁ ∈ ({bc.2, d₂} : Finset F) := by
        rw [← heq.2]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hd₁.1
  have hc3 : ((Finset.univ : Finset (Fin p)).image
      (fun i => (TwoOrbitGround.priv bc i : TwoOrbitGround F p))).card = p := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j h
      simp only [TwoOrbitGround.priv.injEq] at h
      exact h.2
  rw [hc1, hc2, hc3]
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  omega

lemma inter_twoOrbitRow_same_b {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p : ℕ)
    {b c₁ c₂ : F} (hne : c₁ ≠ c₂) :
    twoOrbitRow p (b, c₁) ∩ twoOrbitRow p (b, c₂) =
      {TwoOrbitGround.pair b ({c₁, c₂} : Finset F)} := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_singleton]
  rcases x with ⟨h, s, t, z⟩ | ⟨b', S⟩ | ⟨bc', i⟩
  · simp only [mem_twoOrbitRow_list, reduceCtorEq, iff_false, not_and]
    intro h1 h2
    exact hne (by linear_combination h2 - h1)
  · simp only [mem_twoOrbitRow_pair, TwoOrbitGround.pair.injEq]
    constructor
    · rintro ⟨⟨rfl, d₁, hd₁, rfl⟩, ⟨_, d₂, hd₂, hS⟩⟩
      refine ⟨rfl, ?_⟩
      have hc2 : c₂ ∈ ({c₁, d₁} : Finset F) := by rw [hS]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc2
      have hd1_eq : d₁ = c₂ := (hc2.resolve_left hne.symm).symm
      rw [hd1_eq]
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨rfl, c₂, hne.symm, rfl⟩, ⟨rfl, c₁, hne, Finset.pair_comm c₁ c₂⟩⟩
  · simp only [mem_twoOrbitRow_priv, reduceCtorEq, iff_false]
    rintro ⟨h1, h2⟩
    have := h1.symm.trans h2
    exact hne (congrArg Prod.snd this)

lemma inter_twoOrbitRow_diff_b {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p : ℕ)
    {b₁ c₁ b₂ c₂ : F} (hb : b₁ ≠ b₂) :
    twoOrbitRow p (b₁, c₁) ∩ twoOrbitRow p (b₂, c₂) =
      (Finset.univ : Finset (Bool × Bool)).image (fun hs =>
        let t := (c₂ - c₁) / (b₂ - b₁) + (if hs.1 then b₁ + b₂ else 0)
        TwoOrbitGround.list hs.1 hs.2 t (c₁ + (if hs.1 then b₁ ^ 2 else 0) - t * b₁)) := by
  have hsub : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr hb.symm
  ext x
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
  rcases x with ⟨h, s, t, z⟩ | ⟨b', S⟩ | ⟨bc', i⟩
  · simp only [mem_twoOrbitRow_list, TwoOrbitGround.list.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      have ht : t = (c₂ - c₁) / (b₂ - b₁) + (if h then b₁ + b₂ else 0) := by
        cases h <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero] at h1 h2 ⊢
        · have hlin : t * (b₂ - b₁) = c₂ - c₁ := by linear_combination h2 - h1
          field_simp [hsub]; linear_combination hlin
        · have hlin : t * (b₂ - b₁) = c₂ - c₁ + (b₂ ^ 2 - b₁ ^ 2) := by linear_combination h2 - h1
          field_simp [hsub]; linear_combination hlin
      refine ⟨(h, s), rfl, rfl, ht.symm, ?_⟩
      rw [h1, ht]
    · rintro ⟨⟨h', s'⟩, rfl, rfl, rfl, rfl⟩
      refine ⟨rfl, ?_⟩
      cases h' <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero] <;> field_simp [hsub] <;> ring
  · simp only [mem_twoOrbitRow_pair, reduceCtorEq, exists_false, iff_false]
    rintro ⟨⟨rfl, _⟩, ⟨h2, _⟩⟩
    exact hb h2
  · simp only [mem_twoOrbitRow_priv, reduceCtorEq, exists_false, iff_false]
    rintro ⟨h1, h2⟩
    exact hb (congrArg Prod.fst (h1.symm.trans h2))

lemma twoOrbitRow_injective {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 ≤ Fintype.card F) (p : ℕ) :
    Function.Injective (twoOrbitRow (F := F) p) := by
  intro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ heq
  by_contra hne
  have hinter_card : (twoOrbitRow p (b₁, c₁) ∩ twoOrbitRow p (b₂, c₂)).card =
      5 * Fintype.card F - 1 + p := by
    rw [heq, Finset.inter_self, card_twoOrbitRow]
  by_cases hb : b₁ = b₂
  · subst hb
    have hc : c₁ ≠ c₂ := fun h => hne (by rw [h])
    rw [inter_twoOrbitRow_same_b p hc, Finset.card_singleton] at hinter_card
    omega
  · rw [inter_twoOrbitRow_diff_b p hb] at hinter_card
    have hle : ((Finset.univ : Finset (Bool × Bool)).image (fun hs : Bool × Bool =>
        let t := (c₂ - c₁) / (b₂ - b₁) + (if hs.1 then b₁ + b₂ else 0)
        (TwoOrbitGround.list hs.1 hs.2 t
          (c₁ + (if hs.1 then b₁ ^ 2 else 0) - t * b₁) : TwoOrbitGround F p))).card ≤ 4 :=
      (Finset.card_image_le).trans (by simp)
    omega

/-- Explicit ground-set automorphism induced by `(α, β, γ, δ)` with `α ≠ 0`. -/
def twoOrbitGroundPerm {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p : ℕ)
    (α : Fˣ) (β γ δ : F) : Equiv.Perm (TwoOrbitGround F p) where
  toFun
    | TwoOrbitGround.list h s t z =>
        let t' := (α : F) * t + γ / (α : F) + (if h then 2 * β else 0)
        TwoOrbitGround.list h s t' ((α : F) ^ 2 * z + δ + (if h then β ^ 2 else 0) - β * t')
    | TwoOrbitGround.pair b S =>
        TwoOrbitGround.pair ((α : F) * b + β) (S.image (fun c => (α : F) ^ 2 * c + γ * b + δ))
    | TwoOrbitGround.priv (b, c) i =>
        TwoOrbitGround.priv ((α : F) * b + β, (α : F) ^ 2 * c + γ * b + δ) i
  invFun
    | TwoOrbitGround.list h s t' z' =>
        let t := (t' - γ / (α : F) - (if h then 2 * β else 0)) / (α : F)
        let z := (z' - δ - (if h then β ^ 2 else 0) + β * t') / (α : F) ^ 2
        TwoOrbitGround.list h s t z
    | TwoOrbitGround.pair b' S' =>
        let b := (b' - β) / (α : F)
        TwoOrbitGround.pair b (S'.image (fun c' => (c' - γ * b - δ) / (α : F) ^ 2))
    | TwoOrbitGround.priv (b', c') i =>
        let b := (b' - β) / (α : F)
        TwoOrbitGround.priv (b, (c' - γ * b - δ) / (α : F) ^ 2) i
  left_inv x := by
    have hα : (α : F) ≠ 0 := α.ne_zero
    have hα2 : (α : F) ^ 2 ≠ 0 := pow_ne_zero 2 hα
    rcases x with ⟨h, s, t, z⟩ | ⟨b, S⟩ | ⟨⟨b, c⟩, i⟩
    · simp only [TwoOrbitGround.list.injEq, true_and]
      constructor
      · field_simp [hα]; ring
      · field_simp [hα, hα2]; ring
    · simp only [TwoOrbitGround.pair.injEq]
      have hb : ((α : F) * b + β - β) / (α : F) = b := by field_simp [hα]; ring
      refine ⟨hb, ?_⟩
      rw [hb, Finset.image_image]
      ext c
      simp only [Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨c₀, hc₀, rfl⟩
        have hc : ((α : F) ^ 2 * c₀ + γ * b + δ - γ * b - δ) / (α : F) ^ 2 = c₀ := by
          field_simp [hα2]; ring
        rwa [hc]
      · intro hc
        refine ⟨c, hc, ?_⟩
        field_simp [hα2]; ring
    · simp only [TwoOrbitGround.priv.injEq, Prod.mk.injEq, and_true]
      have hb : ((α : F) * b + β - β) / (α : F) = b := by field_simp [hα]; ring
      refine ⟨hb, ?_⟩
      rw [hb]; field_simp [hα2]; ring
  right_inv x := by
    have hα : (α : F) ≠ 0 := α.ne_zero
    have hα2 : (α : F) ^ 2 ≠ 0 := pow_ne_zero 2 hα
    rcases x with ⟨h, s, t', z'⟩ | ⟨b', S'⟩ | ⟨⟨b', c'⟩, i⟩
    · simp only [TwoOrbitGround.list.injEq, true_and]
      have ht' : (α : F) * ((t' - γ / (α : F) - (if h then 2 * β else 0)) / (α : F)) +
          γ / (α : F) + (if h then 2 * β else 0) = t' := by
        field_simp [hα]; ring
      refine ⟨ht', ?_⟩
      rw [ht']; field_simp [hα2]; ring
    · simp only [TwoOrbitGround.pair.injEq]
      have hb' : (α : F) * ((b' - β) / (α : F)) + β = b' := by field_simp [hα]; ring
      refine ⟨hb', ?_⟩
      rw [Finset.image_image]
      ext c'
      simp only [Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨c₀, hc₀, rfl⟩
        have hc : (α : F) ^ 2 * ((c₀ - γ * ((b' - β) / (α : F)) - δ) / (α : F) ^ 2) +
            γ * ((b' - β) / (α : F)) + δ = c₀ := by
          field_simp [hα2]; ring
        rwa [hc]
      · intro hc'
        refine ⟨c', hc', ?_⟩
        field_simp [hα2]; ring
    · simp only [TwoOrbitGround.priv.injEq, Prod.mk.injEq, and_true]
      have hb' : (α : F) * ((b' - β) / (α : F)) + β = b' := by field_simp [hα]; ring
      refine ⟨hb', ?_⟩
      field_simp [hα2]; ring

lemma map_twoOrbitRow {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p : ℕ)
    (α : Fˣ) (β γ δ b c : F) :
    (twoOrbitRow p (b, c)).image (twoOrbitGroundPerm p α β γ δ) =
      twoOrbitRow p ((α : F) * b + β, (α : F) ^ 2 * c + γ * b + δ) := by
  have hα : (α : F) ≠ 0 := α.ne_zero
  have hα2 : (α : F) ^ 2 ≠ 0 := pow_ne_zero 2 hα
  let π := twoOrbitGroundPerm p α β γ δ
  ext y
  rw [Finset.mem_image]
  have hiff : (∃ x ∈ twoOrbitRow p (b, c), π x = y) ↔ π.symm y ∈ twoOrbitRow p (b, c) := by
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨π.symm y, hy, π.apply_symm_apply y⟩
  rw [hiff]
  rcases y with ⟨h, s, t', z'⟩ | ⟨b', S'⟩ | ⟨⟨b', c'⟩, i⟩
  · simp only [π, twoOrbitGroundPerm, Equiv.coe_fn_symm_mk, mem_twoOrbitRow_list]
    constructor
    · intro hz
      cases h <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero, sub_zero] at hz ⊢
      · have hz' := congrArg (fun w => (α : F) ^ 2 * w) hz
        field_simp [hα, hα2] at hz'
        linear_combination hz'
      · have hz' := congrArg (fun w => (α : F) ^ 2 * w) hz
        field_simp [hα, hα2] at hz'
        linear_combination hz'
    · intro hz'
      cases h <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero, sub_zero] at hz' ⊢
      · field_simp [hα, hα2]; linear_combination hz'
      · field_simp [hα, hα2]; linear_combination hz'
  · simp only [π, twoOrbitGroundPerm, Equiv.coe_fn_symm_mk, mem_twoOrbitRow_pair]
    constructor
    · rintro ⟨hb, d, hdc, hS⟩
      have hb' : b' = (α : F) * b + β := by
        have := congrArg (fun w => (α : F) * w) hb
        field_simp [hα] at this
        linear_combination this
      refine ⟨hb', (α : F) ^ 2 * d + γ * b + δ, ?_, ?_⟩
      · intro heq
        apply hdc
        have : (α : F) ^ 2 * d = (α : F) ^ 2 * c := by linear_combination heq
        exact mul_left_cancel₀ hα2 this
      · ext x'
        have hx' : x' ∈ S' ↔ (x' - γ * b - δ) / (α : F) ^ 2 ∈ S'.image (fun w => (w - γ * b - δ) / (α : F) ^ 2) := by
          rw [Finset.mem_image]
          constructor
          · intro h; exact ⟨x', h, rfl⟩
          · rintro ⟨w, hw, heq⟩
            have h1 : w - γ * b - δ = x' - γ * b - δ := by
              have := congrArg (fun u => (α : F) ^ 2 * u) heq
              field_simp [hα2] at this
              exact this
            have : w = x' := by linear_combination h1
            rwa [← this]
        rw [hx', ← hb, hS, hb]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h1 | h2)
          · left; have := congrArg (fun u => (α : F) ^ 2 * u) h1
            field_simp [hα2] at this; linear_combination this
          · right; have := congrArg (fun u => (α : F) ^ 2 * u) h2
            field_simp [hα2] at this; linear_combination this
        · rintro (rfl | rfl)
          · left; field_simp [hα2]; ring
          · right; field_simp [hα2]; ring
    · rintro ⟨rfl, d', hd'ne, rfl⟩
      have hb : ((α : F) * b + β - β) / (α : F) = b := by field_simp [hα]; ring
      refine ⟨hb, (d' - γ * b - δ) / (α : F) ^ 2, ?_, ?_⟩
      · intro heq
        apply hd'ne
        have := congrArg (fun u => (α : F) ^ 2 * u) heq
        field_simp [hα2] at this
        linear_combination this
      · rw [hb, Finset.image_insert, Finset.image_singleton]
        congr 1
        field_simp [hα2]; ring
  · simp only [π, twoOrbitGroundPerm, Equiv.coe_fn_symm_mk, mem_twoOrbitRow_priv, Prod.mk.injEq]
    constructor
    · rintro ⟨hb, hc⟩
      have hb' : b' = (α : F) * b + β := by
        have := congrArg (fun u => (α : F) * u) hb
        field_simp [hα] at this; linear_combination this
      refine ⟨hb', ?_⟩
      rw [hb] at hc
      have := congrArg (fun u => (α : F) ^ 2 * u) hc
      field_simp [hα2] at this; linear_combination this
    · rintro ⟨rfl, rfl⟩
      have hb : ((α : F) * b + β - β) / (α : F) = b := by field_simp [hα]; ring
      refine ⟨hb, ?_⟩
      rw [hb]; field_simp [hα2]; ring

/-- **Headline Theorem (Symmetric Two-Orbit `{1, 4}` Family over `𝔽_q`, `q ≡ 3 mod 4`):**
For any finite field `F` with `|F| ≡ 3 (mod 4)` and any private padding `p : ℕ`,
`twoOrbitFamily F p` is a `(5 * |F| - 1 + p)`-uniform `3`-sunflower-free family of cardinality
`|F|^2` whose distinct pairs all intersect in `1` or `4` elements, with explicit ground-set
automorphisms preserving the family and acting transitively on unordered `1`-pairs and
unordered `4`-pairs. -/
theorem exists_two_orbit_one_four_field (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hmod : Fintype.card F % 4 = 3) (p : ℕ) :
    let ℱ := twoOrbitFamily F p
    ℱ.card = (Fintype.card F) ^ 2 ∧
    Uniform (5 * Fintype.card F - 1 + p) ℱ ∧
    SunflowerFree 3 ℱ ∧
    (∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → (A ∩ B).card = 1 ∨ (A ∩ B).card = 4) ∧
    (∀ A₁ ∈ ℱ, ∀ B₁ ∈ ℱ, ∀ A₂ ∈ ℱ, ∀ B₂ ∈ ℱ,
      A₁ ≠ B₁ → A₂ ≠ B₂ → (A₁ ∩ B₁).card = (A₂ ∩ B₂).card →
      ∃ π : Equiv.Perm (TwoOrbitGround F p),
        ℱ.image (fun A => A.image π) = ℱ ∧
        ((A₁.image π = A₂ ∧ B₁.image π = B₂) ∨ (A₁.image π = B₂ ∧ B₁.image π = A₂))) := by
  intro ℱ
  have hcard2 : 2 ≤ Fintype.card F := by omega
  have hinj := twoOrbitRow_injective (F := F) hcard2 p
  have hcardF : ℱ.card = (Fintype.card F) ^ 2 := by
    unfold ℱ twoOrbitFamily
    rw [Finset.card_image_of_injective _ hinj]
    simp [sq]
  have hunif : Uniform (5 * Fintype.card F - 1 + p) ℱ := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨bc, _, rfl⟩
    exact card_twoOrbitRow p bc
  have hinter_size : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → (A ∩ B).card = 1 ∨ (A ∩ B).card = 4 := by
    intro A hA B hB hne
    rcases Finset.mem_image.mp hA with ⟨⟨b₁, c₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨⟨b₂, c₂⟩, _, rfl⟩
    by_cases hb : b₁ = b₂
    · subst hb
      have hc : c₁ ≠ c₂ := fun h => hne (by rw [h])
      left
      rw [inter_twoOrbitRow_same_b p hc, Finset.card_singleton]
    · right
      rw [inter_twoOrbitRow_diff_b p hb, Finset.card_image_of_injective]
      · simp
      · intro x y hxy
        simp only [TwoOrbitGround.list.injEq] at hxy
        ext <;> simp [hxy.1, hxy.2.1]
  have hsf : SunflowerFree 3 ℱ := by
    intro S hSF hScard hsun
    rcases Finset.card_eq_three.mp hScard with ⟨A, B, C, hAB, hAC, hBC, rfl⟩
    rcases hsun with ⟨K, hK⟩
    have hAF : A ∈ ℱ := hSF (by simp)
    have hBF : B ∈ ℱ := hSF (by simp)
    have hCF : C ∈ ℱ := hSF (by simp)
    rcases Finset.mem_image.mp hAF with ⟨⟨b₁, c₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hBF with ⟨⟨b₂, c₂⟩, _, rfl⟩
    rcases Finset.mem_image.mp hCF with ⟨⟨b₃, c₃⟩, _, rfl⟩
    have h12 : twoOrbitRow p (b₁, c₁) ∩ twoOrbitRow p (b₂, c₂) = K := hK _ (by simp) _ (by simp) hAB
    have h13 : twoOrbitRow p (b₁, c₁) ∩ twoOrbitRow p (b₃, c₃) = K := hK _ (by simp) _ (by simp) hAC
    have h23 : twoOrbitRow p (b₂, c₂) ∩ twoOrbitRow p (b₃, c₃) = K := hK _ (by simp) _ (by simp) hBC
    by_cases hb12 : b₁ = b₂
    · subst hb12
      have hc12 : c₁ ≠ c₂ := fun h => hAB (by rw [h])
      have hpt : TwoOrbitGround.pair b₁ ({c₁, c₂} : Finset F) ∈ K := by
        rw [← h12, inter_twoOrbitRow_same_b p hc12]; simp
      have hpt3 : TwoOrbitGround.pair b₁ ({c₁, c₂} : Finset F) ∈ twoOrbitRow p (b₃, c₃) := by
        have := h13.symm ▸ hpt
        exact (Finset.mem_inter.mp this).2
      rw [mem_twoOrbitRow_pair] at hpt3
      rcases hpt3 with ⟨rfl, d, _, hpair⟩
      have hc3 : c₃ ∈ ({c₁, c₂} : Finset F) := by rw [hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc3
      rcases hc3 with rfl | rfl
      · exact hAC rfl
      · exact hBC rfl
    · by_cases hb13 : b₁ = b₃
      · subst hb13
        have hc13 : c₁ ≠ c₃ := fun h => hAC (by rw [h])
        have hpt : TwoOrbitGround.pair b₁ ({c₁, c₃} : Finset F) ∈ K := by
          rw [← h13, inter_twoOrbitRow_same_b p hc13]; simp
        have hpt2 : TwoOrbitGround.pair b₁ ({c₁, c₃} : Finset F) ∈ twoOrbitRow p (b₂, c₂) := by
          have := h12.symm ▸ hpt
          exact (Finset.mem_inter.mp this).2
        rw [mem_twoOrbitRow_pair] at hpt2
        exact hb12 hpt2.1
      · by_cases hb23 : b₂ = b₃
        · subst hb23
          have hc23 : c₂ ≠ c₃ := fun h => hBC (by rw [h])
          have hpt : TwoOrbitGround.pair b₂ ({c₂, c₃} : Finset F) ∈ K := by
            rw [← h23, inter_twoOrbitRow_same_b p hc23]; simp
          have hpt1 : TwoOrbitGround.pair b₂ ({c₂, c₃} : Finset F) ∈ twoOrbitRow p (b₁, c₁) := by
            have := h12.symm ▸ hpt
            exact (Finset.mem_inter.mp this).1
          rw [mem_twoOrbitRow_pair] at hpt1
          exact hb12 hpt1.1.symm
        · -- All three slopes distinct: compare the `h = false` and `h = true` meeting coordinates.
          have h12_eq_13 : twoOrbitRow p (b₁, c₁) ∩ twoOrbitRow p (b₂, c₂) =
              twoOrbitRow p (b₁, c₁) ∩ twoOrbitRow p (b₃, c₃) := h12.trans h13.symm
          rw [inter_twoOrbitRow_diff_b p hb12, inter_twoOrbitRow_diff_b p hb13] at h12_eq_13
          have h0_mem :
              (TwoOrbitGround.list false false ((c₂ - c₁) / (b₂ - b₁) + 0)
                (c₁ + 0 - ((c₂ - c₁) / (b₂ - b₁) + 0) * b₁) : TwoOrbitGround F p) ∈
              (Finset.univ : Finset (Bool × Bool)).image (fun hs =>
                let t := (c₃ - c₁) / (b₃ - b₁) + (if hs.1 then b₁ + b₃ else 0)
                (TwoOrbitGround.list hs.1 hs.2 t
                  (c₁ + (if hs.1 then b₁ ^ 2 else 0) - t * b₁) : TwoOrbitGround F p)) := by
            rw [← h12_eq_13]
            exact Finset.mem_image.mpr ⟨(false, false), Finset.mem_univ _, by simp⟩
          rcases Finset.mem_image.mp h0_mem with ⟨⟨h', s'⟩, _, heq0⟩
          simp only [TwoOrbitGround.list.injEq] at heq0
          rcases heq0 with ⟨rfl, rfl, ht0, _⟩
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at ht0
          have h1_mem :
              (TwoOrbitGround.list true false ((c₂ - c₁) / (b₂ - b₁) + (b₁ + b₂))
                (c₁ + b₁ ^ 2 - ((c₂ - c₁) / (b₂ - b₁) + (b₁ + b₂)) * b₁) : TwoOrbitGround F p) ∈
              (Finset.univ : Finset (Bool × Bool)).image (fun hs =>
                let t := (c₃ - c₁) / (b₃ - b₁) + (if hs.1 then b₁ + b₃ else 0)
                (TwoOrbitGround.list hs.1 hs.2 t
                  (c₁ + (if hs.1 then b₁ ^ 2 else 0) - t * b₁) : TwoOrbitGround F p)) := by
            rw [← h12_eq_13]
            exact Finset.mem_image.mpr ⟨(true, false), Finset.mem_univ _, by simp⟩
          rcases Finset.mem_image.mp h1_mem with ⟨⟨h'', s''⟩, _, heq1⟩
          simp only [TwoOrbitGround.list.injEq] at heq1
          rcases heq1 with ⟨rfl, rfl, ht1, _⟩
          simp only [↓reduceIte] at ht1
          exact hb23 (by linear_combination ht0 - ht1)
  -- Helper: every `twoOrbitGroundPerm p α β γ δ` preserves `ℱ`.
  have hpres : ∀ (α : Fˣ) (β γ δ : F),
      ℱ.image (fun A => A.image (twoOrbitGroundPerm p α β γ δ)) = ℱ := by
    intro α β γ δ
    have hα : (α : F) ≠ 0 := α.ne_zero
    have hα2 : (α : F) ^ 2 ≠ 0 := pow_ne_zero 2 hα
    ext X
    simp only [ℱ, twoOrbitFamily, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨⟨b, c⟩, rfl⟩, rfl⟩
      exact ⟨((α : F) * b + β, (α : F) ^ 2 * c + γ * b + δ), (map_twoOrbitRow p α β γ δ b c).symm⟩
    · rintro ⟨⟨b', c'⟩, rfl⟩
      let b := (b' - β) / (α : F)
      let c := (c' - γ * b - δ) / (α : F) ^ 2
      refine ⟨twoOrbitRow p (b, c), ⟨(b, c), rfl⟩, ?_⟩
      rw [map_twoOrbitRow p α β γ δ b c]
      congr 1
      ext
      · dsimp only [b]; field_simp [hα]; ring
      · dsimp only [c]; field_simp [hα2]; ring
  -- Helper: map any canonical base pair to any target pair of the same intersection size.
  have hfrom_base : ∀ (b₁ c₁ b₂ c₂ : F), (b₁, c₁) ≠ (b₂, c₂) →
      (b₁ = b₂ → ∃ (α : Fˣ) (β γ δ : F),
        let π := twoOrbitGroundPerm p α β γ δ
        ((twoOrbitRow p (0, 0)).image π = twoOrbitRow p (b₁, c₁) ∧
         (twoOrbitRow p (0, 1)).image π = twoOrbitRow p (b₂, c₂)) ∨
        ((twoOrbitRow p (0, 0)).image π = twoOrbitRow p (b₂, c₂) ∧
         (twoOrbitRow p (0, 1)).image π = twoOrbitRow p (b₁, c₁))) ∧
      (b₁ ≠ b₂ → ∃ (α : Fˣ) (β γ δ : F),
        let π := twoOrbitGroundPerm p α β γ δ
        (twoOrbitRow p (0, 0)).image π = twoOrbitRow p (b₁, c₁) ∧
        (twoOrbitRow p (1, 0)).image π = twoOrbitRow p (b₂, c₂)) := by
    intro b₁ c₁ b₂ c₂ hne
    constructor
    · intro hb
      subst hb
      have hc : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr (fun h => hne (by rw [h]))
      rcases isSquare_or_isSquare_neg hmod (c₂ - c₁) hc with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hrne : r ≠ 0 := by intro h0; subst h0; simp at hr; exact hc hr
        refine ⟨Units.mk0 r hrne, b₁, 0, c₁, Or.inl ⟨?_, ?_⟩⟩
        · rw [map_twoOrbitRow]; congr 1; ext <;> simp
        · rw [map_twoOrbitRow]; congr 1; ext
          · simp
          · simp only [Units.val_mk0, mul_one, mul_zero, add_zero]
            linear_combination -hr
      · have hrne : r ≠ 0 := by
          intro h0; subst h0; simp at hr
          exact hc (by linear_combination -hr)
        refine ⟨Units.mk0 r hrne, b₁, 0, c₂, Or.inr ⟨?_, ?_⟩⟩
        · rw [map_twoOrbitRow]; congr 1; ext <;> simp
        · rw [map_twoOrbitRow]; congr 1; ext
          · simp
          · simp only [Units.val_mk0, mul_one, mul_zero, add_zero]
            linear_combination -hr
    · intro hb
      have hsub : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr hb.symm
      refine ⟨Units.mk0 (b₂ - b₁) hsub, b₁, c₂ - c₁, c₁, ?_, ?_⟩
      · rw [map_twoOrbitRow]; congr 1; ext <;> simp
      · rw [map_twoOrbitRow]; congr 1; ext <;> simp [Units.mk0]
  -- Combine base maps via composition `π₂ * π₁⁻¹` to get full transitivity on each orbit.
  have htrans : ∀ A₁ ∈ ℱ, ∀ B₁ ∈ ℱ, ∀ A₂ ∈ ℱ, ∀ B₂ ∈ ℱ,
      A₁ ≠ B₁ → A₂ ≠ B₂ → (A₁ ∩ B₁).card = (A₂ ∩ B₂).card →
      ∃ π : Equiv.Perm (TwoOrbitGround F p),
        ℱ.image (fun A => A.image π) = ℱ ∧
        ((A₁.image π = A₂ ∧ B₁.image π = B₂) ∨ (A₁.image π = B₂ ∧ B₁.image π = A₂)) := by
    intro A₁ hA₁ B₁ hB₁ A₂ hA₂ B₂ hB₂ hne₁ hne₂ hcard_eq
    rcases Finset.mem_image.mp hA₁ with ⟨⟨b₁, c₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hB₁ with ⟨⟨b₁', c₁'⟩, _, rfl⟩
    rcases Finset.mem_image.mp hA₂ with ⟨⟨b₂, c₂⟩, _, rfl⟩
    rcases Finset.mem_image.mp hB₂ with ⟨⟨b₂', c₂'⟩, _, rfl⟩
    have hp1 : (b₁, c₁) ≠ (b₁', c₁') := fun h => hne₁ (by rw [h])
    have hp2 : (b₂, c₂) ≠ (b₂', c₂') := fun h => hne₂ (by rw [h])
    have hcomp_pres : ∀ π₁ π₂ : Equiv.Perm (TwoOrbitGround F p),
        ℱ.image (fun A => A.image π₁) = ℱ →
        ℱ.image (fun A => A.image π₂) = ℱ →
        ℱ.image (fun A => A.image (π₁.symm.trans π₂)) = ℱ := by
      intro π₁ π₂ h1 h2
      have h1inv : ℱ.image (fun A => A.image π₁.symm) = ℱ := by
        calc ℱ.image (fun A => A.image π₁.symm)
            = (ℱ.image (fun A => A.image π₁)).image (fun A => A.image π₁.symm) := by rw [h1]
          _ = ℱ := by
                rw [Finset.image_image]
                ext X; simp only [Finset.mem_image, Function.comp_apply]
                constructor
                · rintro ⟨A, hA, rfl⟩
                  have : (A.image π₁).image π₁.symm = A := by
                    rw [Finset.image_image]; simp
                  rwa [this]
                · intro hX
                  refine ⟨X, hX, ?_⟩
                  rw [Finset.image_image]; simp
      calc ℱ.image (fun A => A.image (π₁.symm.trans π₂))
          = (ℱ.image (fun A => A.image π₁.symm)).image (fun A => A.image π₂) := by
              rw [Finset.image_image]
              apply Finset.image_congr; intro A _
              simp [Function.comp_apply, Finset.image_image]
        _ = ℱ := by rw [h1inv, h2]
    have hinv_img : ∀ (π : Equiv.Perm (TwoOrbitGround F p)) (X Y : Finset (TwoOrbitGround F p)),
        X.image π = Y → Y.image π.symm = X := by
      intro π X Y hXY
      rw [← hXY, Finset.image_image]; simp
    by_cases hb1 : b₁ = b₁'
    · have hc1 : (twoOrbitRow p (b₁, c₁) ∩ twoOrbitRow p (b₁', c₁')).card = 1 := by
        subst hb1
        have hcc : c₁ ≠ c₁' := fun h => hp1 (by rw [h])
        rw [inter_twoOrbitRow_same_b p hcc, Finset.card_singleton]
      have hb2 : b₂ = b₂' := by
        by_contra hne
        rw [inter_twoOrbitRow_diff_b p hne, Finset.card_image_of_injective] at hcard_eq
        · simp [hc1] at hcard_eq
        · intro x y hxy; simp only [TwoOrbitGround.list.injEq] at hxy
          ext <;> simp [hxy.1, hxy.2.1]
      obtain ⟨α₁, β₁, γ₁, δ₁, h1⟩ := (hfrom_base b₁ c₁ b₁' c₁' hp1).1 hb1
      obtain ⟨α₂, β₂, γ₂, δ₂, h2⟩ := (hfrom_base b₂ c₂ b₂' c₂' hp2).1 hb2
      let π₁ := twoOrbitGroundPerm p α₁ β₁ γ₁ δ₁
      let π₂ := twoOrbitGroundPerm p α₂ β₂ γ₂ δ₂
      refine ⟨π₁.symm.trans π₂, hcomp_pres π₁ π₂ (hpres α₁ β₁ γ₁ δ₁) (hpres α₂ β₂ γ₂ δ₂), ?_⟩
      have hstep : ∀ (X : Finset (TwoOrbitGround F p)),
          X.image (π₁.symm.trans π₂) = (X.image π₁.symm).image π₂ := by
        intro X; rw [Finset.image_image]; rfl
      rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · left; rw [hstep, hstep, hinv_img π₁ _ _ h1a, hinv_img π₁ _ _ h1b]; exact ⟨h2a, h2b⟩
      · right; rw [hstep, hstep, hinv_img π₁ _ _ h1a, hinv_img π₁ _ _ h1b]; exact ⟨h2a, h2b⟩
      · right; rw [hstep, hstep, hinv_img π₁ _ _ h1b, hinv_img π₁ _ _ h1a]; exact ⟨h2b, h2a⟩
      · left; rw [hstep, hstep, hinv_img π₁ _ _ h1b, hinv_img π₁ _ _ h1a]; exact ⟨h2b, h2a⟩
    · have hc1 : (twoOrbitRow p (b₁, c₁) ∩ twoOrbitRow p (b₁', c₁')).card = 4 := by
        rw [inter_twoOrbitRow_diff_b p hb1, Finset.card_image_of_injective]
        · simp
        · intro x y hxy; simp only [TwoOrbitGround.list.injEq] at hxy
          ext <;> simp [hxy.1, hxy.2.1]
      have hb2 : b₂ ≠ b₂' := by
        intro heq; subst heq
        have hcc : c₂ ≠ c₂' := fun h => hp2 (by rw [h])
        rw [inter_twoOrbitRow_same_b p hcc, Finset.card_singleton] at hcard_eq
        omega
      obtain ⟨α₁, β₁, γ₁, δ₁, h1a, h1b⟩ := (hfrom_base b₁ c₁ b₁' c₁' hp1).2 hb1
      obtain ⟨α₂, β₂, γ₂, δ₂, h2a, h2b⟩ := (hfrom_base b₂ c₂ b₂' c₂' hp2).2 hb2
      let π₁ := twoOrbitGroundPerm p α₁ β₁ γ₁ δ₁
      let π₂ := twoOrbitGroundPerm p α₂ β₂ γ₂ δ₂
      refine ⟨π₁.symm.trans π₂, hcomp_pres π₁ π₂ (hpres α₁ β₁ γ₁ δ₁) (hpres α₂ β₂ γ₂ δ₂), Or.inl ?_⟩
      have hstep : ∀ (X : Finset (TwoOrbitGround F p)),
          X.image (π₁.symm.trans π₂) = (X.image π₁.symm).image π₂ := by
        intro X; rw [Finset.image_image]; rfl
      rw [hstep, hstep, hinv_img π₁ _ _ h1a, hinv_img π₁ _ _ h1b]
      exact ⟨h2a, h2b⟩
  exact ⟨hcardF, hunif, hsf, hinter_size, htrans⟩

lemma three_pow_odd_mod_four (j : ℕ) : 3 ^ (2 * j + 1) % 4 = 3 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have : 3 ^ (2 * (j + 1) + 1) = 9 * 3 ^ (2 * j + 1) := by ring
    rw [this]; omega

lemma exists_odd_pow_three_between {k : ℕ} (hk : 14 ≤ k) :
    ∃ j : ℕ, 5 * 3 ^ (2 * j + 1) - 1 ≤ k ∧ k + 1 < 45 * 3 ^ (2 * j + 1) := by
  let P : ℕ → Prop := fun j => 5 * 3 ^ (2 * j + 1) - 1 ≤ k
  let j := Nat.findGreatest P k
  have hj_le : 5 * 3 ^ (2 * j + 1) - 1 ≤ k := by
    have h0 : P 0 := by dsimp [P]; omega
    exact Nat.findGreatest_spec (P := P) (m := 0) (Nat.zero_le k) h0
  have hj_gt : ¬ (5 * 3 ^ (2 * (j + 1) + 1) - 1 ≤ k) := by
    intro hle
    have hlt : j + 1 ≤ k := by
      have h3 : 2 * (j + 1) + 1 < 3 ^ (2 * (j + 1) + 1) := Nat.lt_pow_self (by decide : 1 < 3)
      omega
    have hle_j : j + 1 ≤ j := Nat.le_findGreatest hlt hle
    omega
  have hpow : 5 * 3 ^ (2 * (j + 1) + 1) = 45 * 3 ^ (2 * j + 1) := by ring
  refine ⟨j, hj_le, ?_⟩
  omega

/-- **Headline Theorem (Universal Two-Orbit `{1, 4}` Quadratic Lower Bound for All `k ≥ 14`):**
For every `k ≥ 14`, there exists a finite ground type `α` and a `k`-uniform `3`-sunflower-free
family `ℱ` with pairwise intersections in `{1, 4}`, `((k + 1) : ℕ)^2 < 45^2 * |ℱ|`, and
ground-set automorphisms acting transitively on unordered `1`-pairs and unordered `4`-pairs. -/
theorem exists_two_orbit_one_four_all_ranks {k : ℕ} (hk : 14 ≤ k) :
    ∃ (α : Type) (_ : DecidableEq α) (ℱ : Finset (Finset α)),
      Uniform k ℱ ∧
      SunflowerFree 3 ℱ ∧
      (∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → (A ∩ B).card = 1 ∨ (A ∩ B).card = 4) ∧
      (k + 1) ^ 2 < 45 ^ 2 * ℱ.card ∧
      (∀ A₁ ∈ ℱ, ∀ B₁ ∈ ℱ, ∀ A₂ ∈ ℱ, ∀ B₂ ∈ ℱ,
        A₁ ≠ B₁ → A₂ ≠ B₂ → (A₁ ∩ B₁).card = (A₂ ∩ B₂).card →
        ∃ π : Equiv.Perm α,
          ℱ.image (fun A => A.image π) = ℱ ∧
          ((A₁.image π = A₂ ∧ B₁.image π = B₂) ∨ (A₁.image π = B₂ ∧ B₁.image π = A₂))) := by
  obtain ⟨j, hj_le, hj_gt⟩ := exists_odd_pow_three_between hk
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fintype (GaloisField 3 (2 * j + 1)) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 3 (2 * j + 1)) := Classical.decEq _
  have hcard : Fintype.card (GaloisField 3 (2 * j + 1)) = 3 ^ (2 * j + 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 (2 * j + 1) (Nat.succ_ne_zero _)
  have hmod : Fintype.card (GaloisField 3 (2 * j + 1)) % 4 = 3 := by
    rw [hcard]; exact three_pow_odd_mod_four j
  let p := k - (5 * 3 ^ (2 * j + 1) - 1)
  have hp_eq : 5 * Fintype.card (GaloisField 3 (2 * j + 1)) - 1 + p = k := by rw [hcard]; omega
  obtain ⟨hFcard, hFunif, hFsf, hFinter, hFtrans⟩ :=
    exists_two_orbit_one_four_field (GaloisField 3 (2 * j + 1)) hmod p
  refine ⟨TwoOrbitGround (GaloisField 3 (2 * j + 1)) p, inferInstance,
    twoOrbitFamily (GaloisField 3 (2 * j + 1)) p, ?_, hFsf, hFinter, ?_, hFtrans⟩
  · simpa [hp_eq] using hFunif
  · rw [hFcard, hcard]
    have hmul : (k + 1) ^ 2 < (45 * 3 ^ (2 * j + 1)) ^ 2 := Nat.pow_lt_pow_left hj_gt (by decide)
    calc (k + 1) ^ 2 < (45 * 3 ^ (2 * j + 1)) ^ 2 := hmul
      _ = 45 ^ 2 * (3 ^ (2 * j + 1)) ^ 2 := by ring

end TwoOrbitConstruction

/-! ### Part 5: Four-Set Multiplicities, Variable-Intersection Bounds, & Realized Intersections -/

section MultiplicitiesAndVariableInter

variable {α : Type*} [DecidableEq α]

/-- **Headline Theorem (Finite Four-Set Multiplicity Bound):**
In any `3`-sunflower-free cap-4 family `F` of rank `≤ k`, if `C` is a collection of `4`-element
sets realized as pairwise intersections in `F` such that every `2`-element ground subset lies in
at most `d` members of `C`, then `72 * |C|^2 ≤ d * (|F| * C(k, 2))^2`
(equivalently `6 |C| ≤ |F| C(k, 2) √(d / 2)`). -/
theorem card_fourInter_le_of_pair_multiplicity {k d : ℕ} {F C : Finset (Finset α)}
    (hsf : SunflowerFree 3 F) (hrank : RankLe k F) (hcap : PairCap 4 F)
    (hC4 : ∀ S ∈ C, S.card = 4)
    (hCreal : ∀ S ∈ C, ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ A ∩ B = S)
    (hCd : ∀ e : Finset α, e.card = 2 → (C.filter (fun S => e ⊆ S)).card ≤ d) :
    72 * C.card ^ 2 ≤ d * (F.card * k.choose 2) ^ 2 := by
  let E := (ground F).powersetCard 2
  let m : Finset α → ℕ := fun e => (F.filter (fun A => e ⊆ A)).card
  let h : Finset α → ℕ := fun e => (C.filter (fun S => e ⊆ S)).card
  -- Every S ∈ C has at most 2 owners in F (else a 3-sunflower with core S).
  have howners_le2 : ∀ S ∈ C, (F.filter (fun A => S ⊆ A)).card ≤ 2 := by
    intro S hSC
    by_contra hlt
    have hge3 : 3 ≤ (F.filter (fun A => S ⊆ A)).card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge3
    apply hsf T (hTsub.trans (Finset.filter_subset _ F)) hTcard
    refine ⟨S, fun A hA B hB hAB => ?_⟩
    have hAF := Finset.mem_filter.mp (hTsub hA)
    have hBF := Finset.mem_filter.mp (hTsub hB)
    apply (Finset.eq_of_subset_of_card_le (Finset.subset_inter hAF.2 hBF.2) _).symm
    rw [hC4 S hSC]
    exact hcap A hAF.1 B hBF.1 hAB
  -- Every S ∈ C is a subset of ground F.
  have hCsub : ∀ S ∈ C, S ⊆ ground F := by
    intro S hSC
    obtain ⟨A, hAF, _, _, _, rfl⟩ := hCreal S hSC
    exact Finset.inter_subset_left.trans (subset_ground hAF)
  -- For every e ∈ E, h e ≤ (m e).choose 2, hence 2 * (h e)^2 ≤ d * (m e)^2.
  have hpair_ineq : ∀ e ∈ E, 2 * (h e) ^ 2 ≤ d * (m e) ^ 2 := by
    intro e he
    have he2 : e.card = 2 := (Finset.mem_powersetCard.mp he).2
    have hhd : h e ≤ d := hCd e he2
    -- Map each S ∈ C.filter (e ⊆ ·) to its pair of owners {A, B} ⊆ F.filter (e ⊆ ·).
    have hh_choose : h e ≤ (m e).choose 2 := by
      let Ce := C.filter (fun S => e ⊆ S)
      let Fe := F.filter (fun A => e ⊆ A)
      have hcard_map : Ce.card ≤ (Fe.powersetCard 2).card := by
        let f : Finset α → Finset (Finset α) := fun S => F.filter (fun A => S ⊆ A)
        have hmap_sub : Ce.image f ⊆ Fe.powersetCard 2 := by
          intro P hP
          rcases Finset.mem_image.mp hP with ⟨S, hSCe, rfl⟩
          rcases Finset.mem_filter.mp hSCe with ⟨hSC, heS⟩
          rw [Finset.mem_powersetCard]
          constructor
          · intro A hA
            rcases Finset.mem_filter.mp hA with ⟨hAF, hSA⟩
            exact Finset.mem_filter.mpr ⟨hAF, heS.trans hSA⟩
          · obtain ⟨A, hAF, B, hBF, hAB, hABeq⟩ := hCreal S hSC
            have hge2 : 2 ≤ (f S).card := by
              have hsub2 : ({A, B} : Finset (Finset α)) ⊆ f S := by
                intro X hX
                simp only [Finset.mem_insert, Finset.mem_singleton] at hX
                rcases hX with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨hAF, hABeq ▸ Finset.inter_subset_left⟩
                · exact Finset.mem_filter.mpr ⟨hBF, hABeq ▸ Finset.inter_subset_right⟩
              have := Finset.card_le_card hsub2
              rwa [Finset.card_pair hAB] at this
            have hle2 := howners_le2 S hSC
            dsimp only [f] at hge2 ⊢
            omega
        have hinj : Set.InjOn f (Ce : Set (Finset α)) := by
          intro S₁ hS₁ S₂ hS₂ hfeq
          rcases Finset.mem_filter.mp hS₁ with ⟨hS₁C, _⟩
          rcases Finset.mem_filter.mp hS₂ with ⟨hS₂C, _⟩
          obtain ⟨A, hAF, B, hBF, hAB, hABeq⟩ := hCreal S₁ hS₁C
          have hA1 : A ∈ f S₁ := Finset.mem_filter.mpr ⟨hAF, hABeq ▸ Finset.inter_subset_left⟩
          have hB1 : B ∈ f S₁ := Finset.mem_filter.mpr ⟨hBF, hABeq ▸ Finset.inter_subset_right⟩
          rw [hfeq] at hA1 hB1
          have hS2sub : S₂ ⊆ S₁ := by
            rw [← hABeq]
            exact Finset.subset_inter (Finset.mem_filter.mp hA1).2 (Finset.mem_filter.mp hB1).2
          exact (Finset.eq_of_subset_of_card_le hS2sub (by rw [hC4 S₁ hS₁C, hC4 S₂ hS₂C])).symm
        calc Ce.card = (Ce.image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Fe.powersetCard 2).card := Finset.card_le_card hmap_sub
      simpa [h, m, Finset.card_powersetCard] using hcard_map
    have h2choose : 2 * (m e).choose 2 ≤ (m e) ^ 2 := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (m e)).two_dvd]
      calc m e * (m e - 1) ≤ m e * m e := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = (m e) ^ 2 := (sq (m e)).symm
    have h2h : 2 * h e ≤ (m e) ^ 2 := (Nat.mul_le_mul_left 2 hh_choose).trans h2choose
    calc 2 * (h e) ^ 2 = h e * (2 * h e) := by ring
      _ ≤ d * (m e) ^ 2 := Nat.mul_le_mul hhd h2h
  -- Cross-multiply without square roots: 2 * h e₁ * h e₂ ≤ d * m e₁ * m e₂.
  have hcross : ∀ e₁ ∈ E, ∀ e₂ ∈ E, 2 * h e₁ * h e₂ ≤ d * m e₁ * m e₂ := by
    intro e₁ he₁ e₂ he₂
    have hsq : (2 * h e₁ * h e₂) ^ 2 ≤ (d * m e₁ * m e₂) ^ 2 := by
      calc (2 * h e₁ * h e₂) ^ 2
          = (2 * (h e₁) ^ 2) * (2 * (h e₂) ^ 2) := by ring
        _ ≤ (d * (m e₁) ^ 2) * (d * (m e₂) ^ 2) :=
              Nat.mul_le_mul (hpair_ineq e₁ he₁) (hpair_ineq e₂ he₂)
        _ = (d * m e₁ * m e₂) ^ 2 := by ring
    by_contra hlt
    have hgt : d * m e₁ * m e₂ < 2 * h e₁ * h e₂ := Nat.lt_of_not_ge hlt
    have hsq_lt : (d * m e₁ * m e₂) ^ 2 < (2 * h e₁ * h e₂) ^ 2 :=
      Nat.pow_lt_pow_left hgt (by decide)
    omega
  have hsum_sq : 2 * (∑ e ∈ E, h e) ^ 2 ≤ d * (∑ e ∈ E, m e) ^ 2 := by
    calc 2 * (∑ e ∈ E, h e) ^ 2
        = ∑ e₁ ∈ E, ∑ e₂ ∈ E, 2 * h e₁ * h e₂ := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro e₁ _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro e₂ _; ring
      _ ≤ ∑ e₁ ∈ E, ∑ e₂ ∈ E, d * m e₁ * m e₂ :=
            Finset.sum_le_sum (fun e₁ he₁ => Finset.sum_le_sum (fun e₂ he₂ => hcross e₁ he₁ e₂ he₂))
      _ = d * (∑ e ∈ E, m e) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro e₁ _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro e₂ _; ring
  -- Double count ∑ h e = 6 * |C| and ∑ m e ≤ |F| * C(k, 2).
  have hsum_h : ∑ e ∈ E, h e = 6 * C.card := by
    calc ∑ e ∈ E, h e
        = ∑ e ∈ E, ∑ S ∈ C, if e ⊆ S then 1 else 0 := by
            apply Finset.sum_congr rfl; intro e _
            rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ S ∈ C, ∑ e ∈ E, if e ⊆ S then 1 else 0 := Finset.sum_comm
      _ = ∑ S ∈ C, (S.powersetCard 2).card := by
            apply Finset.sum_congr rfl; intro S hSC
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1
            ext e
            simp only [E, Finset.mem_filter, Finset.mem_powersetCard]
            exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (hCsub S hSC), h.2⟩, h.1⟩⟩
      _ = ∑ _S ∈ C, 6 := by
            apply Finset.sum_congr rfl; intro S hSC
            rw [Finset.card_powersetCard, hC4 S hSC]; decide
      _ = 6 * C.card := by simp [mul_comm]
  have hsum_m : ∑ e ∈ E, m e ≤ F.card * k.choose 2 := by
    calc ∑ e ∈ E, m e
        = ∑ e ∈ E, ∑ A ∈ F, if e ⊆ A then 1 else 0 := by
            apply Finset.sum_congr rfl; intro e _
            rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ A ∈ F, ∑ e ∈ E, if e ⊆ A then 1 else 0 := Finset.sum_comm
      _ = ∑ A ∈ F, (A.powersetCard 2).card := by
            apply Finset.sum_congr rfl; intro A hAF
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1
            ext e
            simp only [E, Finset.mem_filter, Finset.mem_powersetCard]
            exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (subset_ground hAF), h.2⟩, h.1⟩⟩
      _ = ∑ A ∈ F, A.card.choose 2 := by
            apply Finset.sum_congr rfl; intro A _; exact Finset.card_powersetCard 2 A
      _ ≤ ∑ _A ∈ F, k.choose 2 :=
            Finset.sum_le_sum (fun A hAF => Nat.choose_le_choose 2 (hrank A hAF))
      _ = F.card * k.choose 2 := by simp
  calc 72 * C.card ^ 2 = 2 * (6 * C.card) ^ 2 := by ring
    _ = 2 * (∑ e ∈ E, h e) ^ 2 := by rw [hsum_h]
    _ ≤ d * (∑ e ∈ E, m e) ^ 2 := hsum_sq
    _ ≤ d * (F.card * k.choose 2) ^ 2 :=
          Nat.mul_le_mul_left d (Nat.pow_le_pow_left hsum_m 2)

/-- **Headline Theorem (Variable-Intersection Finite Bound):**
If `F` is `3`-sunflower-free with nonempty sets of size `≤ k`, every nonsingleton pair
intersection has size at least `r ≥ 2`, and every distinct ground pair lies in at most `t ≥ 1`
members of `F`, then `(r - 1) * |F| ≤ 4 * k * ((r - 1) + (k - 1) * (t - 1))`. -/
theorem card_le_of_min_inter_and_pair_codegree {k r t : ℕ} {F : Finset (Finset α)}
    (hr : 2 ≤ r) (ht : 1 ≤ t)
    (hsf : SunflowerFree 3 F) (hrank : RankLe k F)
    (hnonempty : ∀ A ∈ F, A.Nonempty)
    (hmin : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → 2 ≤ (A ∩ B).card → r ≤ (A ∩ B).card)
    (hcodeg : ∀ x y : α, x ≠ y → (F.filter (fun A => x ∈ A ∧ y ∈ A)).card ≤ t) :
    (r - 1) * F.card ≤ 4 * k * ((r - 1) + (k - 1) * (t - 1)) := by
  -- Step 1: Bound every point link `(r - 1) * |pointLink F x| ≤ 2 * ((r - 1) + (k - 1) * (t - 1))`.
  have hlink : ∀ x : α,
      (r - 1) * (F.filter (fun A => x ∈ A)).card ≤ 2 * ((r - 1) + (k - 1) * (t - 1)) := by
    intro x
    rw [← card_pointLink F x]
    set L := pointLink F x
    have hLsf : SunflowerFree 3 L := sunflowerFree_pointLink x hsf
    have hLrank : ∀ B ∈ L, B.card ≤ k - 1 := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
      rcases Finset.mem_filter.mp hA with ⟨hAF, hxA⟩
      rw [Finset.card_erase_of_mem hxA]
      exact Nat.sub_le_sub_right (hrank A hAF) 1
    have hLdeg : ∀ y : α, (L.filter (fun B => y ∈ B)).card ≤ t := by
      intro y
      by_cases hyx : y = x
      · subst hyx
        have hempty : L.filter (fun B => y ∈ B) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro B hB
          rcases Finset.mem_image.mp hB with ⟨A, _, rfl⟩
          exact Finset.notMem_erase y A
        rw [hempty, Finset.card_empty]; omega
      · have hle : (L.filter (fun B => y ∈ B)).card ≤ (F.filter (fun A => x ∈ A ∧ y ∈ A)).card := by
          have hsub : L.filter (fun B => y ∈ B) ⊆
              (F.filter (fun A => x ∈ A ∧ y ∈ A)).image (fun A => A.erase x) := by
            intro B hB
            rcases Finset.mem_filter.mp hB with ⟨hBL, hyB⟩
            rcases Finset.mem_image.mp hBL with ⟨A, hA, rfl⟩
            rcases Finset.mem_filter.mp hA with ⟨hAF, hxA⟩
            exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, hxA, (Finset.mem_erase.mp hyB).2⟩, rfl⟩
          exact (Finset.card_le_card hsub).trans Finset.card_image_le
        exact hle.trans (hcodeg x y (Ne.symm hyx))
    have hLinter : ∀ B₁ ∈ L, ∀ B₂ ∈ L, B₁ ≠ B₂ → (B₁ ∩ B₂).Nonempty → r - 1 ≤ (B₁ ∩ B₂).card := by
      intro B₁ hB₁ B₂ hB₂ hne hne_int
      rcases Finset.mem_image.mp hB₁ with ⟨A₁, hA₁, rfl⟩
      rcases Finset.mem_image.mp hB₂ with ⟨A₂, hA₂, rfl⟩
      rcases Finset.mem_filter.mp hA₁ with ⟨hA₁F, hxA₁⟩
      rcases Finset.mem_filter.mp hA₂ with ⟨hA₂F, hxA₂⟩
      have hAne : A₁ ≠ A₂ := fun h => hne (by rw [h])
      have heq : A₁.erase x ∩ A₂.erase x = (A₁ ∩ A₂).erase x := by ext z; simp [and_left_comm]
      have hxint : x ∈ A₁ ∩ A₂ := Finset.mem_inter.mpr ⟨hxA₁, hxA₂⟩
      have hpos : 1 ≤ ((A₁ ∩ A₂).erase x).card := by
        rw [← heq]; exact hne_int.card_pos
      have hcard_er : ((A₁ ∩ A₂).erase x).card = (A₁ ∩ A₂).card - 1 := Finset.card_erase_of_mem hxint
      have hge2 : 2 ≤ (A₁ ∩ A₂).card := by omega
      have hger := hmin A₁ hA₁F A₂ hA₂F hAne hge2
      rw [heq, hcard_er]; omega
    -- Closed neighborhood bound in the intersection graph of L.
    have hnbhd : ∀ B ∈ L,
        (r - 1) * (L.filter (fun B' => B' = B ∨ ¬ Disjoint B B')).card ≤
          (r - 1) + (k - 1) * (t - 1) := by
      intro B hBL
      set N_open := L.filter (fun B' => B' ≠ B ∧ ¬ Disjoint B B')
      have hsplit : (L.filter (fun B' => B' = B ∨ ¬ Disjoint B B')).card ≤ 1 + N_open.card := by
        have hsub : L.filter (fun B' => B' = B ∨ ¬ Disjoint B B') ⊆ insert B N_open := by
          intro B' hB'
          rcases Finset.mem_filter.mp hB' with ⟨hB'L, hEq | hnd⟩
          · rw [hEq]; exact Finset.mem_insert_self B _
          · by_cases heq : B' = B
            · rw [heq]; exact Finset.mem_insert_self B _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hB'L, heq, hnd⟩)
        exact (Finset.card_le_card hsub).trans (by
          simpa [add_comm] using Finset.card_insert_le B N_open)
      have hopen : (r - 1) * N_open.card ≤ (k - 1) * (t - 1) := by
        calc (r - 1) * N_open.card
            = ∑ _B' ∈ N_open, (r - 1) := by simp [mul_comm]
          _ ≤ ∑ B' ∈ N_open, (B ∩ B').card := by
                apply Finset.sum_le_sum; intro B' hB'
                rcases Finset.mem_filter.mp hB' with ⟨hB'L, hne, hnd⟩
                have hne_int : (B ∩ B').Nonempty := by
                  rw [Finset.not_disjoint_iff] at hnd
                  rcases hnd with ⟨y, hyB, hyB'⟩
                  exact ⟨y, Finset.mem_inter.mpr ⟨hyB, hyB'⟩⟩
                exact hLinter B hBL B' hB'L hne.symm hne_int
          _ = ∑ B' ∈ N_open, ∑ y ∈ B, if y ∈ B' then 1 else 0 := by
                apply Finset.sum_congr rfl; intro B' _
                simp
          _ = ∑ y ∈ B, ∑ B' ∈ N_open, if y ∈ B' then 1 else 0 := Finset.sum_comm
          _ ≤ ∑ _y ∈ B, (t - 1) := by
                apply Finset.sum_le_sum; intro y hyB
                rw [Finset.sum_boole, Nat.cast_id]
                have hsub : N_open.filter (fun B' => y ∈ B') ⊆
                    (L.filter (fun B' => y ∈ B')).erase B := by
                  intro B' hB'
                  rcases Finset.mem_filter.mp hB' with ⟨hB'N, hyB'⟩
                  rcases Finset.mem_filter.mp hB'N with ⟨hB'L, hne, _⟩
                  exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hB'L, hyB'⟩⟩
                have hBmem : B ∈ L.filter (fun B' => y ∈ B') := Finset.mem_filter.mpr ⟨hBL, hyB⟩
                calc (N_open.filter (fun B' => y ∈ B')).card
                    ≤ ((L.filter (fun B' => y ∈ B')).erase B).card := Finset.card_le_card hsub
                  _ = (L.filter (fun B' => y ∈ B')).card - 1 := Finset.card_erase_of_mem hBmem
                  _ ≤ t - 1 := Nat.sub_le_sub_right (hLdeg y) 1
          _ = B.card * (t - 1) := by simp
          _ ≤ (k - 1) * (t - 1) := Nat.mul_le_mul_right _ (hLrank B hBL)
      calc (r - 1) * (L.filter (fun B' => B' = B ∨ ¬ Disjoint B B')).card
          ≤ (r - 1) * (1 + N_open.card) := Nat.mul_le_mul_left _ hsplit
        _ = (r - 1) + (r - 1) * N_open.card := by ring
        _ ≤ (r - 1) + (k - 1) * (t - 1) := Nat.add_le_add_left hopen _
    -- Take a maximal pairwise-disjoint subfamily D ⊆ L (at most 2 members).
    let P := L.powerset.filter (fun D => ∀ B₁ ∈ D, ∀ B₂ ∈ D, B₁ ≠ B₂ → Disjoint B₁ B₂)
    have hPne : P.Nonempty := ⟨∅, by simp [P]⟩
    obtain ⟨D, hDP, hDmax⟩ := Finset.exists_max_image P Finset.card hPne
    rcases Finset.mem_filter.mp hDP with ⟨hDL_pow, hDdisj⟩
    have hDL : D ⊆ L := Finset.mem_powerset.mp hDL_pow
    have hDcard : D.card ≤ 2 := by
      by_contra hlt
      have hge3 : 3 ≤ D.card := by omega
      obtain ⟨T, hTD, hTcard⟩ := Finset.exists_subset_card_eq hge3
      exact hLsf T (hTD.trans hDL) hTcard
        (isSunflower_of_pairwiseDisjoint (fun X hX Y hY hne => hDdisj X (hTD hX) Y (hTD hY) hne))
    have hcover : L ⊆ D.biUnion (fun B => L.filter (fun B' => B' = B ∨ ¬ Disjoint B B')) := by
      intro B' hB'L
      by_cases hB'D : B' ∈ D
      · exact Finset.mem_biUnion.mpr ⟨B', hB'D, Finset.mem_filter.mpr ⟨hB'L, Or.inl rfl⟩⟩
      · have hnotP : insert B' D ∉ P := by
          intro hm
          have := hDmax (insert B' D) hm
          rw [Finset.card_insert_of_notMem hB'D] at this
          omega
        have hnd : ¬ (∀ X ∈ insert B' D, ∀ Y ∈ insert B' D, X ≠ Y → Disjoint X Y) := by
          intro hd
          exact hnotP (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hB'L hDL), hd⟩)
        push Not at hnd
        rcases hnd with ⟨X, hX, Y, hY, hXY, hndXY⟩
        rcases Finset.mem_insert.mp hX with rfl | hXD
        · rcases Finset.mem_insert.mp hY with rfl | hYD
          · exact absurd rfl hXY
          · exact Finset.mem_biUnion.mpr ⟨Y, hYD,
              Finset.mem_filter.mpr ⟨hB'L, Or.inr (fun h => hndXY h.symm)⟩⟩
        · rcases Finset.mem_insert.mp hY with rfl | hYD
          · exact Finset.mem_biUnion.mpr ⟨X, hXD, Finset.mem_filter.mpr ⟨hB'L, Or.inr hndXY⟩⟩
          · exact absurd (hDdisj X hXD Y hYD hXY) hndXY
    calc (r - 1) * L.card
        ≤ (r - 1) * (D.biUnion (fun B => L.filter (fun B' => B' = B ∨ ¬ Disjoint B B'))).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hcover)
      _ ≤ (r - 1) * ∑ B ∈ D, (L.filter (fun B' => B' = B ∨ ¬ Disjoint B B')).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ B ∈ D, (r - 1) * (L.filter (fun B' => B' = B ∨ ¬ Disjoint B B')).card :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ _B ∈ D, ((r - 1) + (k - 1) * (t - 1)) :=
            Finset.sum_le_sum (fun B hBD => hnbhd B (hDL hBD))
      _ = D.card * ((r - 1) + (k - 1) * (t - 1)) := by simp
      _ ≤ 2 * ((r - 1) + (k - 1) * (t - 1)) := Nat.mul_le_mul_right _ hDcard
  -- Step 2: Cover F by the union of a maximal pairwise-disjoint subfamily S ⊆ F (|S| ≤ 2).
  let Q := F.powerset.filter (fun S => ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
  have hQne : Q.Nonempty := ⟨∅, by simp [Q]⟩
  obtain ⟨S, hSQ, hSmax⟩ := Finset.exists_max_image Q Finset.card hQne
  rcases Finset.mem_filter.mp hSQ with ⟨hSF_pow, hSdisj⟩
  have hSF : S ⊆ F := Finset.mem_powerset.mp hSF_pow
  have hScard : S.card ≤ 2 := by
    by_contra hlt
    have hge3 : 3 ≤ S.card := by omega
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hge3
    exact hsf T (hTS.trans hSF) hTcard
      (isSunflower_of_pairwiseDisjoint (fun X hX Y hY hne => hSdisj X (hTS hX) Y (hTS hY) hne))
  let H := S.biUnion id
  have hHcard : H.card ≤ 2 * k := by
    calc H.card ≤ ∑ A ∈ S, A.card := Finset.card_biUnion_le
      _ ≤ ∑ _A ∈ S, k := Finset.sum_le_sum (fun A hAS => hrank A (hSF hAS))
      _ = S.card * k := by simp
      _ ≤ 2 * k := Nat.mul_le_mul_right k hScard
  have hFcover : F ⊆ H.biUnion (fun x => F.filter (fun A => x ∈ A)) := by
    intro A hAF
    by_cases hAS : A ∈ S
    · obtain ⟨x, hxA⟩ := hnonempty A hAF
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_biUnion.mpr ⟨A, hAS, hxA⟩,
        Finset.mem_filter.mpr ⟨hAF, hxA⟩⟩
    · have hnotQ : insert A S ∉ Q := by
        intro hm
        have := hSmax (insert A S) hm
        rw [Finset.card_insert_of_notMem hAS] at this
        omega
      have hnd : ¬ (∀ X ∈ insert A S, ∀ Y ∈ insert A S, X ≠ Y → Disjoint X Y) := by
        intro hd
        exact hnotQ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hAF hSF), hd⟩)
      push Not at hnd
      rcases hnd with ⟨X, hX, Y, hY, hXY, hndXY⟩
      rw [Finset.not_disjoint_iff] at hndXY
      rcases hndXY with ⟨x, hxX, hxY⟩
      rcases Finset.mem_insert.mp hX with rfl | hXS
      · rcases Finset.mem_insert.mp hY with rfl | hYS
        · exact absurd rfl hXY
        · exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_biUnion.mpr ⟨Y, hYS, hxY⟩,
            Finset.mem_filter.mpr ⟨hAF, hxX⟩⟩
      · rcases Finset.mem_insert.mp hY with rfl | hYS
        · exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_biUnion.mpr ⟨X, hXS, hxX⟩,
            Finset.mem_filter.mpr ⟨hAF, hxY⟩⟩
        · exact absurd (hSdisj X hXS Y hYS hXY) (Finset.not_disjoint_iff.mpr ⟨x, hxX, hxY⟩)
  calc (r - 1) * F.card
      ≤ (r - 1) * (H.biUnion (fun x => F.filter (fun A => x ∈ A))).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hFcover)
    _ ≤ (r - 1) * ∑ x ∈ H, (F.filter (fun A => x ∈ A)).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ x ∈ H, (r - 1) * (F.filter (fun A => x ∈ A)).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _x ∈ H, (2 * ((r - 1) + (k - 1) * (t - 1))) :=
          Finset.sum_le_sum (fun x _ => hlink x)
    _ = H.card * (2 * ((r - 1) + (k - 1) * (t - 1))) := by simp
    _ ≤ (2 * k) * (2 * ((r - 1) + (k - 1) * (t - 1))) := Nat.mul_le_mul_right _ hHcard
    _ = 4 * k * ((r - 1) + (k - 1) * (t - 1)) := by ring

/-- Set of distinct pairwise intersections realized by distinct members of `F`. -/
def realizedInters (F : Finset (Finset α)) : Finset (Finset α) :=
  ((F ×ˢ F).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 ∩ p.2)

/-- **Headline Theorem (Distinct Realized Pair Intersections):**
Among `m ≥ 1` members of a `3`-sunflower-free family `F`, at least `m - 1` distinct sets
occur as pairwise intersections. -/
theorem card_realized_intersections_ge {F : Finset (Finset α)}
    (hsf : SunflowerFree 3 F) (hFne : F.Nonempty) :
    F.card - 1 ≤ (realizedInters F).card := by
  induction hn : F.card generalizing F with
  | zero => exact absurd hn (Nat.ne_of_gt hFne.card_pos)
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have hge2 : 2 ≤ F.card := by omega
      have hI_ne : (realizedInters F).Nonempty := by
        obtain ⟨A, hAF, B, hBF, hAB⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
        exact ⟨A ∩ B, Finset.mem_image.mpr
          ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hAF, hBF⟩, hAB⟩, rfl⟩⟩
      obtain ⟨S, hSI, hSmax⟩ := Finset.exists_max_image (realizedInters F) Finset.card hI_ne
      -- Every pair of distinct owners of S intersects in S, so S has at most 2 owners.
      let O := F.filter (fun A => S ⊆ A)
      have hO_inter : ∀ A ∈ O, ∀ B ∈ O, A ≠ B → A ∩ B = S := by
        intro A hA B hB hAB
        rcases Finset.mem_filter.mp hA with ⟨hAF, hSA⟩
        rcases Finset.mem_filter.mp hB with ⟨hBF, hSB⟩
        have hABinI : A ∩ B ∈ realizedInters F := Finset.mem_image.mpr
          ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hAF, hBF⟩, hAB⟩, rfl⟩
        exact (Finset.eq_of_subset_of_card_le (Finset.subset_inter hSA hSB) (hSmax (A ∩ B) hABinI)).symm
      have hO_le2 : O.card ≤ 2 := by
        by_contra hlt
        have hge3 : 3 ≤ O.card := by omega
        obtain ⟨T, hTO, hTcard⟩ := Finset.exists_subset_card_eq hge3
        exact hsf T (hTO.trans (Finset.filter_subset _ F)) hTcard
          ⟨S, fun A hA B hB hAB => hO_inter A (hTO hA) B (hTO hB) hAB⟩
      rcases Finset.mem_image.mp hSI with ⟨⟨A₀, B₀⟩, hAB₀, hAB₀_eq⟩
      rcases Finset.mem_filter.mp hAB₀ with ⟨hprod, hne₀⟩
      rcases Finset.mem_product.mp hprod with ⟨hA₀F, hB₀F⟩
      have hA₀O : A₀ ∈ O := Finset.mem_filter.mpr ⟨hA₀F, hAB₀_eq ▸ Finset.inter_subset_left⟩
      have hB₀O : B₀ ∈ O := Finset.mem_filter.mpr ⟨hB₀F, hAB₀_eq ▸ Finset.inter_subset_right⟩
      let F' := F.erase A₀
      have hF'card : F'.card = m' + 1 := by
        rw [Finset.card_erase_of_mem hA₀F, hn]; omega
      have hF'ne : F'.Nonempty := Finset.card_pos.mp (by omega)
      have hIsub : realizedInters F' ⊆ (realizedInters F).erase S := by
        intro T hT
        rcases Finset.mem_image.mp hT with ⟨⟨X, Y⟩, hXY, rfl⟩
        rcases Finset.mem_filter.mp hXY with ⟨hXYp, hXYne⟩
        rcases Finset.mem_product.mp hXYp with ⟨hXF', hYF'⟩
        have hXF : X ∈ F := Finset.mem_of_mem_erase hXF'
        have hYF : Y ∈ F := Finset.mem_of_mem_erase hYF'
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr
          ⟨(X, Y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hXF, hYF⟩, hXYne⟩, rfl⟩⟩
        intro heq
        have hXO : X ∈ O := Finset.mem_filter.mpr ⟨hXF, heq ▸ Finset.inter_subset_left⟩
        have hYO : Y ∈ O := Finset.mem_filter.mpr ⟨hYF, heq ▸ Finset.inter_subset_right⟩
        have hXA₀ : X ≠ A₀ := (Finset.mem_erase.mp hXF').1
        have hYA₀ : Y ≠ A₀ := (Finset.mem_erase.mp hYF').1
        have hsub3 : ({A₀, X, Y} : Finset (Finset α)) ⊆ O := by
          intro Z hZ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
          rcases hZ with rfl | rfl | rfl <;> assumption
        have hcard3 : ({A₀, X, Y} : Finset (Finset α)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hXYne]
          · simp [hXA₀.symm, hYA₀.symm]
        have := Finset.card_le_card hsub3
        omega
      have hIH := ih (sunflowerFree_mono (Finset.erase_subset A₀ F) hsf) hF'ne hF'card
      have hcard_er : (realizedInters F').card ≤ (realizedInters F).card - 1 := by
        rw [← Finset.card_erase_of_mem hSI]
        exact Finset.card_le_card hIsub
      dsimp only [F'] at hcard_er
      have hIpos : 1 ≤ (realizedInters F).card := hI_ne.card_pos
      omega

end MultiplicitiesAndVariableInter

/-! ### Part 6: Signed Compatibility, Subset-Parity Identity, Private Subsets, & Zero-Conflict Cliques -/

section SignedCompatibility

variable {α : Type*} [DecidableEq α]

lemma even_sum_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) (h : ∀ x ∈ s, Even (f x)) :
    Even (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add
      (ih (fun y hy => h y (Finset.mem_insert_of_mem hy)))

/-- Number of shared points where two rows `A, B` receive opposite signs under `σ`. -/
def signConflicts (σ : Finset α → α → Bool) (A B : Finset α) : ℕ :=
  ((A ∩ B).filter (fun x => σ A x ≠ σ B x)).card

/-- **Headline Theorem (Odd-Conflict Parity 3-Sunflower-Freeness Criterion):**
If a family `F` admits an incidence signing `σ` such that every pair of distinct rows has an
odd number of conflicting shared coordinates, then `F` is `3`-sunflower-free. -/
theorem sunflowerFree_of_odd_sign_conflicts {F : Finset (Finset α)}
    (σ : Finset α → α → Bool)
    (hodd : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Odd (signConflicts σ A B)) :
    SunflowerFree 3 F := by
  intro S hSF hScard hsun
  rcases Finset.card_eq_three.mp hScard with ⟨A, B, C, hAB, hAC, hBC, rfl⟩
  rcases hsun with ⟨K, hK⟩
  have hAF : A ∈ F := hSF (by simp)
  have hBF : B ∈ F := hSF (by simp)
  have hCF : C ∈ F := hSF (by simp)
  have h12 : A ∩ B = K := hK A (by simp) B (by simp) hAB
  have h13 : A ∩ C = K := hK A (by simp) C (by simp) hAC
  have h23 : B ∩ C = K := hK B (by simp) C (by simp) hBC
  have heven : Even (signConflicts σ A B + signConflicts σ A C + signConflicts σ B C) := by
    unfold signConflicts
    rw [h12, h13, h23]
    have hsum :
        (K.filter (fun x => σ A x ≠ σ B x)).card +
        (K.filter (fun x => σ A x ≠ σ C x)).card +
        (K.filter (fun x => σ B x ≠ σ C x)).card =
        ∑ x ∈ K,
          ((if σ A x ≠ σ B x then 1 else 0) +
           (if σ A x ≠ σ C x then 1 else 0) +
           (if σ B x ≠ σ C x then 1 else 0)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    rw [hsum]
    apply even_sum_nat
    intro x _
    cases σ A x <;> cases σ B x <;> cases σ C x <;> decide
  have hodd_sum : Odd (signConflicts σ A B + signConflicts σ A C + signConflicts σ B C) := by
    have h1 := hodd A hAF B hBF hAB
    have h2 := hodd A hAF C hCF hAC
    have h3 := hodd B hBF C hCF hBC
    rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩; rcases h3 with ⟨c, hc⟩
    exact ⟨a + b + c + 1, by omega⟩
  exact (Nat.not_even_iff_odd.mpr hodd_sum) heven

/-- Parity of negative (`true`) signs of row `A` on subset `T`: `true` iff odd count. -/
def subsetSignParity (σ : Finset α → α → Bool) (A T : Finset α) : Bool :=
  decide (Odd (T.filter (fun x => σ A x = true)).card)

/-- Number of owners of `T` in `F` with even (`false`) product sign on `T`. -/
def posSignOwners (F : Finset (Finset α)) (σ : Finset α → α → Bool) (T : Finset α) : ℕ :=
  (F.filter (fun A => T ⊆ A ∧ subsetSignParity σ A T = false)).card

/-- Number of owners of `T` in `F` with odd (`true`) product sign on `T`. -/
def negSignOwners (F : Finset (Finset α)) (σ : Finset α → α → Bool) (T : Finset α) : ℕ :=
  (F.filter (fun A => T ⊆ A ∧ subsetSignParity σ A T = true)).card

lemma subsetSignParity_ne_iff (σ : Finset α → α → Bool) (A B T : Finset α) :
    subsetSignParity σ A T ≠ subsetSignParity σ B T ↔
      Odd (T.filter (fun x => σ A x ≠ σ B x)).card := by
  unfold subsetSignParity
  have hsum_mod :
      ∑ x ∈ T, ((if σ A x = true then 1 else 0) + (if σ B x = true then 1 else 0)) ≡
      ∑ x ∈ T, (if σ A x ≠ σ B x then 1 else 0) [MOD 2] := by
    induction T using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      have hxmod : ((if σ A x = true then 1 else 0) + (if σ B x = true then 1 else 0)) ≡
          (if σ A x ≠ σ B x then 1 else 0) [MOD 2] := by
        cases σ A x <;> cases σ B x <;> decide
      exact hxmod.add ih
  have h1 : (T.filter (fun x => σ A x = true)).card + (T.filter (fun x => σ B x = true)).card =
      ∑ x ∈ T, ((if σ A x = true then 1 else 0) + (if σ B x = true then 1 else 0)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
  have h2 : (T.filter (fun x => σ A x ≠ σ B x)).card =
      ∑ x ∈ T, (if σ A x ≠ σ B x then 1 else 0) := by
    simp only [Finset.sum_boole, Nat.cast_id]
  have hmod2 : ((T.filter (fun x => σ A x = true)).card + (T.filter (fun x => σ B x = true)).card) % 2 =
      (T.filter (fun x => σ A x ≠ σ B x)).card % 2 := by
    rw [h1, h2]; exact hsum_mod
  set a := (T.filter (fun x => σ A x = true)).card
  set b := (T.filter (fun x => σ B x = true)).card
  set c := (T.filter (fun x => σ A x ≠ σ B x)).card
  simp only [ne_eq, decide_eq_decide, Nat.odd_iff]
  omega

/-- Counting `t`-subsets of `S` intersecting `C ⊆ S` in `a` elements (for `a ≤ t`). -/
lemma card_powersetCard_inter_card_eq {S C : Finset α} (hCS : C ⊆ S) {t a : ℕ} (hat : a ≤ t) :
    ((S.powersetCard t).filter (fun T => (T ∩ C).card = a)).card =
      C.card.choose a * (S \ C).card.choose (t - a) := by
  have hunion_eq : ∀ T : Finset α, (T ∩ C) ∪ (T \ C) = T := by
    intro T; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hxC : x ∈ C <;> simp [hxC]
  have hdisj_eq : ∀ T : Finset α, Disjoint (T ∩ C) (T \ C) := by
    intro T; rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  let lhs := (S.powersetCard t).filter (fun T => (T ∩ C).card = a)
  let rhs := C.powersetCard a ×ˢ (S \ C).powersetCard (t - a)
  have hbij : lhs.card = rhs.card := by
    refine Finset.card_bij (fun T _ => (T ∩ C, T \ C)) ?_ ?_ ?_
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTpow, hTa⟩
      rcases Finset.mem_powersetCard.mp hTpow with ⟨hTS, hTt⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hTa⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hTS Subset.rfl, ?_⟩⟩
      have hpart : (T ∩ C).card + (T \ C).card = T.card := by
        rw [← Finset.card_union_of_disjoint (hdisj_eq T), hunion_eq T]
      dsimp only
      omega
    · intro T₁ _ T₂ _ heq
      simp only [Prod.mk.injEq] at heq
      rw [← hunion_eq T₁, ← hunion_eq T₂, heq.1, heq.2]
    · rintro ⟨U, V⟩ hUV
      rcases Finset.mem_product.mp hUV with ⟨hU, hV⟩
      rcases Finset.mem_powersetCard.mp hU with ⟨hUC, hUa⟩
      rcases Finset.mem_powersetCard.mp hV with ⟨hVSC, hVta⟩
      have hdisj : Disjoint U V :=
        Finset.disjoint_left.mpr (fun x hxU hxV => (Finset.mem_sdiff.mp (hVSC hxV)).2 (hUC hxU))
      refine ⟨U ∪ V, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact Finset.union_subset (hUC.trans hCS) (hVSC.trans Finset.sdiff_subset)
      · rw [Finset.card_union_of_disjoint hdisj, hUa, hVta]; omega
      · have hUCeq : (U ∪ V) ∩ C = U := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxU | hxV, hxC⟩
            · exact hxU
            · exact absurd hxC (Finset.mem_sdiff.mp (hVSC hxV)).2
          · intro hxU; exact ⟨Or.inl hxU, hUC hxU⟩
        rw [hUCeq, hUa]
      · ext x
        · simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxU | hxV, hxC⟩
            · exact hxU
            · exact absurd hxC (Finset.mem_sdiff.mp (hVSC hxV)).2
          · intro hxU; exact ⟨Or.inl hxU, hUC hxU⟩
        · simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hxU | hxV, hxC⟩
            · exact absurd (hUC hxU) hxC
            · exact hxV
          · intro hxV; exact ⟨Or.inr hxV, (Finset.mem_sdiff.mp (hVSC hxV)).2⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]

/-- **Headline Theorem (Exact Subset-Parity Double-Counting Identity):**
For any finite family `F`, incidence signing `σ`, and subset size `t`,
`∑_{A ≠ B} ∑_{a ≤ t, a odd} C(l, a) C(y - l, t - a) = 2 ∑_{|T| = t} m^+(T) m^-(T)`. -/
theorem subset_parity_identity (F : Finset (Finset α)) (σ : Finset α → α → Bool) (t : ℕ) :
    ∑ A ∈ F, ∑ B ∈ F.erase A,
      ∑ a ∈ (Finset.range (t + 1)).filter Odd,
        (signConflicts σ A B).choose a * ((A ∩ B).card - signConflicts σ A B).choose (t - a) =
      2 * ∑ T ∈ (ground F).powersetCard t, posSignOwners F σ T * negSignOwners F σ T := by
  -- Both sides count ordered triples (A, B, T) with A ≠ B ∈ F, T ⊆ A ∩ B, |T| = t,
  -- and subsetSignParity σ A T ≠ subsetSignParity σ B T.
  have hLHS :
      ∑ A ∈ F, ∑ B ∈ F.erase A,
        ∑ a ∈ (Finset.range (t + 1)).filter Odd,
          (signConflicts σ A B).choose a * ((A ∩ B).card - signConflicts σ A B).choose (t - a) =
      ∑ A ∈ F, ∑ B ∈ F.erase A,
        ∑ T ∈ (ground F).powersetCard t,
          if T ⊆ A ∧ T ⊆ B ∧ subsetSignParity σ A T ≠ subsetSignParity σ B T then 1 else 0 := by
    apply Finset.sum_congr rfl; intro A hAF
    apply Finset.sum_congr rfl; intro B hBF_er
    have hBF : B ∈ F := Finset.mem_of_mem_erase hBF_er
    set S := A ∩ B
    set C := S.filter (fun x => σ A x ≠ σ B x)
    have hCS : C ⊆ S := Finset.filter_subset _ S
    have hSCcard : (S \ C).card = S.card - C.card := Finset.card_sdiff_of_subset hCS
    have hstep1 :
        (∑ a ∈ (Finset.range (t + 1)).filter Odd,
          (signConflicts σ A B).choose a * ((A ∩ B).card - signConflicts σ A B).choose (t - a)) =
        ∑ a ∈ (Finset.range (t + 1)).filter Odd,
          ((S.powersetCard t).filter (fun T => (T ∩ C).card = a)).card := by
      apply Finset.sum_congr rfl; intro a ha
      have hat : a ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      rw [card_powersetCard_inter_card_eq hCS hat, hSCcard]; rfl
    rw [hstep1]
    have hstep2 :
        (∑ a ∈ (Finset.range (t + 1)).filter Odd,
          ((S.powersetCard t).filter (fun T => (T ∩ C).card = a)).card) =
        ((S.powersetCard t).filter (fun T => Odd (T ∩ C).card)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun T => (T ∩ C).card)
        (t := (Finset.range (t + 1)).filter Odd)]
      · apply Finset.sum_congr rfl; intro a ha
        congr 1; ext T
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hT, hTa⟩
          exact ⟨⟨hT, hTa ▸ (Finset.mem_filter.mp ha).2⟩, hTa⟩
        · rintro ⟨⟨hT, _⟩, hTa⟩; exact ⟨hT, hTa⟩
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTpow, hTodd⟩
        have hle : (T ∩ C).card ≤ t :=
          (Finset.card_le_card Finset.inter_subset_left).trans (Finset.mem_powersetCard.mp hTpow).2.le
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hTodd⟩
    rw [hstep2, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hTS, hTt⟩, hTodd⟩
      have hTA : T ⊆ A := hTS.trans Finset.inter_subset_left
      have hTB : T ⊆ B := hTS.trans Finset.inter_subset_right
      refine ⟨⟨hTA.trans (subset_ground hAF), hTt⟩, hTA, hTB, ?_⟩
      rw [subsetSignParity_ne_iff]
      have hTC : T ∩ C = T.filter (fun x => σ A x ≠ σ B x) := by
        ext x; simp only [C, Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hTS h.1, h.2⟩⟩
      rwa [← hTC]
    · rintro ⟨⟨_, hTt⟩, hTA, hTB, hpar⟩
      have hTS : T ⊆ S := Finset.subset_inter hTA hTB
      refine ⟨⟨hTS, hTt⟩, ?_⟩
      rw [subsetSignParity_ne_iff] at hpar
      have hTC : T ∩ C = T.filter (fun x => σ A x ≠ σ B x) := by
        ext x; simp only [C, Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hTS h.1, h.2⟩⟩
      rwa [hTC]
  rw [hLHS]
  -- Swap sums to put T on the outside.
  have hswap :
      (∑ A ∈ F, ∑ B ∈ F.erase A, ∑ T ∈ (ground F).powersetCard t,
        if T ⊆ A ∧ T ⊆ B ∧ subsetSignParity σ A T ≠ subsetSignParity σ B T then 1 else 0) =
      ∑ T ∈ (ground F).powersetCard t, ∑ A ∈ F, ∑ B ∈ F.erase A,
        if T ⊆ A ∧ T ⊆ B ∧ subsetSignParity σ A T ≠ subsetSignParity σ B T then 1 else 0 := by
    trans (∑ A ∈ F, ∑ T ∈ (ground F).powersetCard t, ∑ B ∈ F.erase A,
      if T ⊆ A ∧ T ⊆ B ∧ subsetSignParity σ A T ≠ subsetSignParity σ B T then 1 else 0)
    · apply Finset.sum_congr rfl; intro A _; exact Finset.sum_comm
    · exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro T _
  -- For fixed T, each pair (A, B) with A ≠ B and opposite parities is either (+,-) or (-,+).
  have hinner :
      (∑ A ∈ F, ∑ B ∈ F.erase A,
        if T ⊆ A ∧ T ⊆ B ∧ subsetSignParity σ A T ≠ subsetSignParity σ B T then 1 else 0) =
      ∑ A ∈ F, ∑ B ∈ F,
        if T ⊆ A ∧ T ⊆ B ∧ subsetSignParity σ A T ≠ subsetSignParity σ B T then 1 else 0 := by
    apply Finset.sum_congr rfl; intro A hAF
    rw [← Finset.add_sum_erase F _ hAF]
    simp
  rw [hinner]
  have hsplit : ∀ A ∈ F, ∀ B ∈ F,
      (if T ⊆ A ∧ T ⊆ B ∧ subsetSignParity σ A T ≠ subsetSignParity σ B T then 1 else 0) =
      (if T ⊆ A ∧ subsetSignParity σ A T = false then 1 else 0) *
        (if T ⊆ B ∧ subsetSignParity σ B T = true then 1 else 0) +
      (if T ⊆ A ∧ subsetSignParity σ A T = true then 1 else 0) *
        (if T ⊆ B ∧ subsetSignParity σ B T = false then 1 else 0) := by
    intro A _ B _
    by_cases hA : T ⊆ A <;> by_cases hB : T ⊆ B <;>
      cases subsetSignParity σ A T <;> cases subsetSignParity σ B T <;> simp [hA, hB]
  calc ∑ A ∈ F, ∑ B ∈ F,
        (if T ⊆ A ∧ T ⊆ B ∧ subsetSignParity σ A T ≠ subsetSignParity σ B T then 1 else 0)
      = ∑ A ∈ F, ∑ B ∈ F,
          ((if T ⊆ A ∧ subsetSignParity σ A T = false then 1 else 0) *
            (if T ⊆ B ∧ subsetSignParity σ B T = true then 1 else 0) +
           (if T ⊆ A ∧ subsetSignParity σ A T = true then 1 else 0) *
            (if T ⊆ B ∧ subsetSignParity σ B T = false then 1 else 0)) :=
          Finset.sum_congr rfl (fun A hA => Finset.sum_congr rfl (fun B hB => hsplit A hA B hB))
    _ = (∑ A ∈ F, if T ⊆ A ∧ subsetSignParity σ A T = false then 1 else 0) *
          (∑ B ∈ F, if T ⊆ B ∧ subsetSignParity σ B T = true then 1 else 0) +
        (∑ A ∈ F, if T ⊆ A ∧ subsetSignParity σ A T = true then 1 else 0) *
          (∑ B ∈ F, if T ⊆ B ∧ subsetSignParity σ B T = false then 1 else 0) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = 2 * (posSignOwners F σ T * negSignOwners F σ T) := by
          simp only [posSignOwners, negSignOwners, Finset.sum_boole, Nat.cast_id]
          ring

/-- Pointwise sharp scalar inequality for `a, b : ℕ`:
`3 * (a * b) ≤ 2 * (a + b).choose 2 + (if a = 1 ∧ b = 1 then 1 else 0)`. -/
lemma three_mul_prod_le_two_choose_add_private (a b : ℕ) :
    3 * (a * b) ≤ 2 * (a + b).choose 2 + (if a = 1 ∧ b = 1 then 1 else 0) := by
  have h2c : 2 * (a + b).choose 2 = (a + b) * (a + b - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (a + b)).two_dvd]
  rw [h2c]
  by_cases h4 : 4 ≤ a + b
  · have h4ab : 4 * (a * b) ≤ (a + b) * (a + b) := by
      zify; nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
    have hdiff : 4 * ((a + b) * (a + b - 1)) = 3 * ((a + b) * (a + b)) + (a + b) * (a + b - 4) := by
      zify [show 1 ≤ a + b by omega, h4]; ring
    have h12 : 12 * (a * b) ≤ 4 * ((a + b) * (a + b - 1)) := by nlinarith
    omega
  · -- Finite check for `a + b ≤ 3`:
    have ha3 : a ≤ 3 := by omega
    have hb3 : b ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> decide

/-- **Headline Theorem (Sharp `m = 2` Private-Subset Scalar Bound):**
In any signed family `F` and any subset size `t`,
`3 S_odd ≤ 2 S_all + S_{priv, odd}`, i.e. the fraction of private (`m = 2`) odd-parity
collision slots is at least `3 p_odd - 2`. -/
theorem private_odd_subset_bound (F : Finset (Finset α)) (σ : Finset α → α → Bool) (t : ℕ) :
    3 * (∑ T ∈ (ground F).powersetCard t, posSignOwners F σ T * negSignOwners F σ T) ≤
      2 * (∑ T ∈ (ground F).powersetCard t,
            (posSignOwners F σ T + negSignOwners F σ T).choose 2) +
      (((ground F).powersetCard t).filter
        (fun T => posSignOwners F σ T = 1 ∧ negSignOwners F σ T = 1)).card := by
  calc 3 * (∑ T ∈ (ground F).powersetCard t, posSignOwners F σ T * negSignOwners F σ T)
      = ∑ T ∈ (ground F).powersetCard t, 3 * (posSignOwners F σ T * negSignOwners F σ T) :=
          Finset.mul_sum _ _ _
    _ ≤ ∑ T ∈ (ground F).powersetCard t,
          (2 * (posSignOwners F σ T + negSignOwners F σ T).choose 2 +
            (if posSignOwners F σ T = 1 ∧ negSignOwners F σ T = 1 then 1 else 0)) :=
          Finset.sum_le_sum (fun T _ => three_mul_prod_le_two_choose_add_private _ _)
    _ = 2 * (∑ T ∈ (ground F).powersetCard t,
              (posSignOwners F σ T + negSignOwners F σ T).choose 2) +
        (((ground F).powersetCard t).filter
          (fun T => posSignOwners F σ T = 1 ∧ negSignOwners F σ T = 1)).card := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]

/-- **Headline Theorem (Finite Signed Zero-Conflict Clique Inequality):**
For any signing `σ` of a family `F` of sets of size `≤ k`, if every subfamily `C ⊆ F` whose
distinct pairs all have `signConflicts σ A B = 0` has cardinality at most `ω`, then
`|F| ≤ 2^k * ω`. -/
theorem card_le_two_pow_mul_zeroConflict_clique {k ω : ℕ} {F : Finset (Finset α)}
    (hrank : RankLe k F) (σ : Finset α → α → Bool)
    (hω : ∀ C ⊆ F, (∀ A ∈ C, ∀ B ∈ C, A ≠ B → signConflicts σ A B = 0) → C.card ≤ ω) :
    F.card ≤ 2 ^ k * ω := by
  by_cases hFempty : F = ∅
  · subst hFempty; simp
  · have hFne : F.Nonempty := Finset.ne_empty_iff_nonempty.mp hFempty
    set U := ground F
    by_cases hkU : k ≤ U.card
    · -- Double count pairs `(τ : U → Bool, A ∈ F)` where `τ` agrees with `σ A` on `A`.
      let allTau : Finset (U → Bool) := Finset.univ
      have hcard_tau : allTau.card = 2 ^ U.card := by
        simp [allTau]
      -- For each A ∈ F, how many τ : U → Bool match σ A on A? Exactly 2^(|U| - |A|).
      have hmatch_A : ∀ A ∈ F,
          (allTau.filter (fun τ => ∀ x : U, x.1 ∈ A → τ x = σ A x.1)).card =
            2 ^ (U.card - A.card) := by
        intro A hAF
        let UA : Finset U := Finset.univ.filter (fun x : U => x.1 ∉ A)
        have hUA_card : UA.card = U.card - A.card := by
          have hsub : A ⊆ U := subset_ground hAF
          have hbij : UA.card = (U \ A).card := by
            refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
            · intro x hx
              exact Finset.mem_sdiff.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
            · intro x _ y _ hxy; exact Subtype.ext hxy
            · intro x hx
              rcases Finset.mem_sdiff.mp hx with ⟨hxU, hxA⟩
              exact ⟨⟨x, hxU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA⟩, rfl⟩
          rw [hbij, Finset.card_sdiff_of_subset hsub]
        have hbij_tau :
            (allTau.filter (fun τ => ∀ x : U, x.1 ∈ A → τ x = σ A x.1)).card =
              (Finset.univ : Finset (UA → Bool)).card := by
          refine Finset.card_bij
            (fun τ _ => fun x : UA => τ x.1) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro τ₁ hτ₁ τ₂ hτ₂ heq
            ext x
            by_cases hxA : x.1 ∈ A
            · rw [(Finset.mem_filter.mp hτ₁).2 x hxA, (Finset.mem_filter.mp hτ₂).2 x hxA]
            · have hxUA : x ∈ UA := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxA⟩
              exact congrFun heq ⟨x, hxUA⟩
          · intro f _
            let τ : U → Bool := fun x =>
              if hx : x.1 ∈ A then σ A x.1
              else f ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
            refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ τ, fun x hxA => ?_⟩, ?_⟩
            · simp [τ, hxA]
            · ext ⟨x, hxUA⟩
              have hxA : x.1 ∉ A := (Finset.mem_filter.mp hxUA).2
              simp [τ, hxA]
        rw [hbij_tau, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
          hUA_card]
      -- For each τ : U → Bool, matched rows form a zero-conflict clique, hence ≤ ω.
      have hmatch_tau : ∀ τ ∈ allTau,
          (F.filter (fun A => ∀ x : U, x.1 ∈ A → τ x = σ A x.1)).card ≤ ω := by
        intro τ _
        apply hω _ (Finset.filter_subset _ F)
        intro A hA B hB _
        have hAm := (Finset.mem_filter.mp hA).2
        have hBm := (Finset.mem_filter.mp hB).2
        unfold signConflicts
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hxAB
        have hxA : x ∈ A := (Finset.mem_inter.mp hxAB).1
        have hxB : x ∈ B := (Finset.mem_inter.mp hxAB).2
        have hxU : x ∈ U := subset_ground (Finset.mem_filter.mp hA).1 hxA
        rw [not_not, ← hAm ⟨x, hxU⟩ hxA, ← hBm ⟨x, hxU⟩ hxB]
      -- Double count!
      have hdc : F.card * 2 ^ (U.card - k) ≤ 2 ^ U.card * ω := by
        calc F.card * 2 ^ (U.card - k)
            = ∑ _A ∈ F, 2 ^ (U.card - k) := by simp
          _ ≤ ∑ A ∈ F, 2 ^ (U.card - A.card) := by
                apply Finset.sum_le_sum; intro A hAF
                exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (hrank A hAF) U.card)
          _ = ∑ A ∈ F, (allTau.filter (fun τ => ∀ x : U, x.1 ∈ A → τ x = σ A x.1)).card :=
                Finset.sum_congr rfl (fun A hAF => (hmatch_A A hAF).symm)
          _ = ∑ A ∈ F, ∑ τ ∈ allTau, if ∀ x : U, x.1 ∈ A → τ x = σ A x.1 then 1 else 0 := by
                apply Finset.sum_congr rfl; intro A _
                rw [Finset.sum_boole, Nat.cast_id]
          _ = ∑ τ ∈ allTau, ∑ A ∈ F, if ∀ x : U, x.1 ∈ A → τ x = σ A x.1 then 1 else 0 :=
                Finset.sum_comm
          _ = ∑ τ ∈ allTau, (F.filter (fun A => ∀ x : U, x.1 ∈ A → τ x = σ A x.1)).card := by
                apply Finset.sum_congr rfl; intro τ _
                rw [Finset.sum_boole, Nat.cast_id]
          _ ≤ ∑ _τ ∈ allTau, ω := Finset.sum_le_sum hmatch_tau
          _ = 2 ^ U.card * ω := by rw [Finset.sum_const, smul_eq_mul, hcard_tau]
      have hpow_split : 2 ^ U.card = 2 ^ k * 2 ^ (U.card - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkU]
      rw [hpow_split] at hdc
      have hpos : 0 < 2 ^ (U.card - k) := Nat.pow_pos (by decide)
      have hmul : F.card * 2 ^ (U.card - k) ≤ (2 ^ k * ω) * 2 ^ (U.card - k) := by
        calc F.card * 2 ^ (U.card - k) ≤ 2 ^ k * 2 ^ (U.card - k) * ω := hdc
          _ = (2 ^ k * ω) * 2 ^ (U.card - k) := by ring
      exact Nat.le_of_mul_le_mul_right hmul hpos
    · -- Case `U.card < k`: `F ⊆ U.powerset`, so `|F| ≤ 2^|U| ≤ 2^k ≤ 2^k * ω` since `ω ≥ 1`.
      have hω1 : 1 ≤ ω := by
        obtain ⟨A, hAF⟩ := hFne
        have := hω {A} (Finset.singleton_subset_iff.mpr hAF) (by simp)
        simpa using this
      have hFsub : F ⊆ U.powerset := fun A hAF => Finset.mem_powerset.mpr (subset_ground hAF)
      have hFle : F.card ≤ 2 ^ U.card := by
        calc F.card ≤ U.powerset.card := Finset.card_le_card hFsub
          _ = 2 ^ U.card := Finset.card_powerset U
      calc F.card ≤ 2 ^ U.card := hFle
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 ^ k * 1 := (mul_one _).symm
        _ ≤ 2 ^ k * ω := Nat.mul_le_mul_left _ hω1

end SignedCompatibility

end SunflowerCrownJewels.CapFourRigidity
