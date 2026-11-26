import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import SunflowerCrownJewels.Basic

/-!
# Tail-Free Overlap-Moment Criterion for Sunflowers

Formalizes the complete review note `overlap-moment-note/erdos20_review_note.tex`:
* **Weighted Turán bound** (elementary finite induction, no topology required).
* **Local intersection inequality** (Eq. 1): `e_H ≥ α^2 - c_r I_H` with `c_r = (2r-3)/(2r-2)`.
* **Exact covariance identity & restriction inequality** (Eqs. 2–4).
* **Theorem 1** (`frequent_point_three`): for `r = 3`, `M ≤ 1`, `V ≤ M` forces `max_x p_x > 1/288`.
* **Proposition 2** (`frequent_point_general`): for every `r ≥ 3`, `max_x p_x > q_r^*`.
* **Theorem 3** (`sunflower_bound_of_missing_theorem_E`): exact maximal-core reduction
  from Missing Theorem E to `|F| ≤ κ_r^k`.
-/

namespace SunflowerCrownJewels.OverlapMoment

open Finset BigOperators

variable {α : Type*} [DecidableEq α]

/-! ### Part 1: Elementary Cauchy–Schwarz and Weighted Turán Bound -/

/-- Weighted Cauchy–Schwarz inequality on finite sums. -/
lemma weighted_cauchy_schwarz {ι : Type*} (s : Finset ι) (w f g : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * f i * g i) ^ 2 ≤
      (∑ i ∈ s, w i * (f i) ^ 2) * (∑ i ∈ s, w i * (g i) ^ 2) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (fun j hj =>
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)))
  have hid : ∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i * g j - f j * g i) ^ 2 =
      2 * ((∑ i ∈ s, w i * (f i) ^ 2) * (∑ j ∈ s, w j * (g j) ^ 2) -
        (∑ i ∈ s, w i * f i * g i) ^ 2) := by
    have hpt : ∀ i ∈ s, ∑ j ∈ s, w i * w j * (f i * g j - f j * g i) ^ 2 =
        (w i * (f i) ^ 2) * (∑ j ∈ s, w j * (g j) ^ 2) -
        2 * (w i * f i * g i) * (∑ j ∈ s, w j * f j * g j) +
        (w i * (g i) ^ 2) * (∑ j ∈ s, w j * (f j) ^ 2) := by
      intro i _
      have hexp : ∀ j ∈ s, w i * w j * (f i * g j - f j * g i) ^ 2 =
          (w i * (f i) ^ 2) * (w j * (g j) ^ 2) -
          2 * (w i * f i * g i) * (w j * f j * g j) +
          (w i * (g i) ^ 2) * (w j * (f j) ^ 2) := fun j _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

/-- Two-term Cauchy–Schwarz with square roots: `a √x + b √y ≤ √((a^2 + b^2)(x + y))`. -/
lemma two_term_cs_sqrt {a b x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt ((a ^ 2 + b ^ 2) * (x + y)) := by
  apply Real.le_sqrt_of_sq_le
  have h1 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  have h2 : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy
  have hdiff : (a ^ 2 + b ^ 2) * (x + y) - (a * Real.sqrt x + b * Real.sqrt y) ^ 2 =
      (a * Real.sqrt y - b * Real.sqrt x) ^ 2 := by
    calc (a ^ 2 + b ^ 2) * (x + y) - (a * Real.sqrt x + b * Real.sqrt y) ^ 2
        = (a ^ 2 + b ^ 2) * ((Real.sqrt x) ^ 2 + (Real.sqrt y) ^ 2) -
          (a * Real.sqrt x + b * Real.sqrt y) ^ 2 := by rw [h1, h2]
      _ = (a * Real.sqrt y - b * Real.sqrt x) ^ 2 := by ring
  nlinarith [sq_nonneg (a * Real.sqrt y - b * Real.sqrt x)]

/-- **Weighted Turán Bound** (Motzkin–Straus via elementary induction on `|V|`):
In any `K_r`-free simple graph (`r ≥ 2`), nonnegative vertex weights of total mass `b`
have ordered edge mass at most `(1 - 1 / (r - 1)) * b^2`. -/
theorem weighted_turan {β : Type*} [DecidableEq β] {r : ℕ} (hr : 2 ≤ r)
    (V : Finset β) (adj : β → β → Prop) [DecidableRel adj]
    (hirrefl : ∀ x, ¬ adj x x) (hsymm : ∀ x y, adj x y → adj y x)
    (hKfree : ∀ S ⊆ V, S.card = r → ¬ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → adj x y)
    (v : β → ℝ) (hv : ∀ x ∈ V, 0 ≤ v x) :
    ∑ x ∈ V, ∑ y ∈ V, (if adj x y then v x * v y else 0) ≤
      (1 - 1 / ((r : ℝ) - 1)) * (∑ x ∈ V, v x) ^ 2 := by
  have hrpos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  suffices hmain : ∀ n : ℕ, ∀ W : Finset β, W.card = n →
      (∀ S ⊆ W, S.card = r → ¬ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → adj x y) →
      ∀ u : β → ℝ, (∀ x ∈ W, 0 ≤ u x) →
      ∑ x ∈ W, ∑ y ∈ W, (if adj x y then u x * u y else 0) ≤
        (1 - 1 / ((r : ℝ) - 1)) * (∑ x ∈ W, u x) ^ 2 from
    hmain V.card V rfl hKfree v hv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hWcard hWK u hu
    by_cases hclique : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → adj x y
    · -- W is a clique, so |W| ≤ r - 1
      have hWle : W.card ≤ r - 1 := by
        by_contra hlt
        have hge : r ≤ W.card := by omega
        obtain ⟨S, hSW, hScard⟩ := Finset.exists_subset_card_eq hge
        exact hWK S hSW hScard (fun x hx y hy hne => hclique x (hSW hx) y (hSW hy) hne)
      have hEdge : ∑ x ∈ W, ∑ y ∈ W, (if adj x y then u x * u y else 0) =
          (∑ x ∈ W, u x) ^ 2 - ∑ x ∈ W, (u x) ^ 2 := by
        have hpt : ∀ x ∈ W, ∑ y ∈ W, (if adj x y then u x * u y else 0) =
            u x * (∑ y ∈ W, u y) - (u x) ^ 2 := by
          intro x hx
          have h1 : ∑ y ∈ W, (if adj x y then u x * u y else 0) =
              ∑ y ∈ W, (if y = x then 0 else u x * u y) := by
            apply Finset.sum_congr rfl; intro y hy
            by_cases hyx : y = x
            · subst hyx; simp [hirrefl _]
            · have hne : x ≠ y := Ne.symm hyx
              simp [hyx, hclique x hx y hy hne]
          rw [h1]
          have h2 : ∑ y ∈ W, u x * u y =
              (u x) ^ 2 + ∑ y ∈ W.erase x, u x * u y := by
            rw [← Finset.add_sum_erase W (fun y => u x * u y) hx]; ring
          have h3 : ∑ y ∈ W, (if y = x then 0 else u x * u y) =
              ∑ y ∈ W.erase x, u x * u y := by
            rw [← Finset.add_sum_erase W (fun y => if y = x then 0 else u x * u y) hx]
            simp only [↓reduceIte, zero_add]
            apply Finset.sum_congr rfl; intro y hy
            simp [(Finset.mem_erase.mp hy).1]
          have h4 : u x * ∑ y ∈ W, u y = ∑ y ∈ W, u x * u y := Finset.mul_sum _ _ _
          rw [h3, h4, h2]; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
      have hcs := weighted_cauchy_schwarz W (fun _ => 1) (fun _ => 1) u (fun _ _ => zero_le_one)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hWleR : (W.card : ℝ) ≤ (r : ℝ) - 1 := by
        have : (W.card : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hWle
        have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := Nat.cast_sub (by omega)
        linarith
      have hsq_nonneg : 0 ≤ ∑ x ∈ W, (u x) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hbound : (∑ x ∈ W, u x) ^ 2 ≤ ((r : ℝ) - 1) * ∑ x ∈ W, (u x) ^ 2 := by
        calc (∑ x ∈ W, u x) ^ 2
            ≤ (W.card : ℝ) * ∑ x ∈ W, (u x) ^ 2 := hcs
          _ ≤ ((r : ℝ) - 1) * ∑ x ∈ W, (u x) ^ 2 :=
              mul_le_mul_of_nonneg_right hWleR hsq_nonneg
      have hdiv : (∑ x ∈ W, u x) ^ 2 / ((r : ℝ) - 1) ≤ ∑ x ∈ W, (u x) ^ 2 :=
        (div_le_iff₀ hrpos).mpr (by linarith)
      rw [hEdge]
      have hid : (1 - 1 / ((r : ℝ) - 1)) * (∑ x ∈ W, u x) ^ 2 =
          (∑ x ∈ W, u x) ^ 2 - (∑ x ∈ W, u x) ^ 2 / ((r : ℝ) - 1) := by ring
      linarith
    · -- Non-clique: find nonadjacent distinct vertices and shift weight
      push Not at hclique
      rcases hclique with ⟨x₀, hx₀, y₀, hy₀, hne₀, hnadj₀⟩
      let deg (z : β) : ℝ := ∑ w ∈ W, if adj z w then u w else 0
      obtain ⟨a, haW, b, hbW, hab, hnadj, hdeg⟩ :
          ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ ¬ adj a b ∧ deg b ≤ deg a := by
        rcases le_total (deg y₀) (deg x₀) with h | h
        · exact ⟨x₀, hx₀, y₀, hy₀, hne₀, hnadj₀, h⟩
        · exact ⟨y₀, hy₀, x₀, hx₀, hne₀.symm, fun hadj => hnadj₀ (hsymm _ _ hadj), h⟩
      let W' := W.erase b
      let u' (z : β) : ℝ := if z = a then u a + u b else u z
      have hW'lt : W'.card < n := by
        rw [← hWcard]; exact Finset.card_erase_lt_of_mem hbW
      have haW' : a ∈ W' := Finset.mem_erase.mpr ⟨hab, haW⟩
      have hu' : ∀ z ∈ W', 0 ≤ u' z := by
        intro z hz
        dsimp only [u']
        split_ifs
        · exact add_nonneg (hu a haW) (hu b hbW)
        · exact hu z (Finset.mem_of_mem_erase hz)
      have hWK' : ∀ S ⊆ W', S.card = r → ¬ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → adj x y :=
        fun S hS => hWK S (hS.trans (Finset.erase_subset b W))
      have hsum_eq : ∑ z ∈ W', u' z = ∑ z ∈ W, u z := by
        have h1 : ∑ z ∈ W', u' z = (u a + u b) + ∑ z ∈ W'.erase a, u z := by
          rw [← Finset.add_sum_erase W' u' haW']
          simp only [u', ↓reduceIte]
          congr 1
          apply Finset.sum_congr rfl; intro z hz
          simp [(Finset.mem_erase.mp hz).1]
        have h2 : ∑ z ∈ W, u z = u b + ∑ z ∈ W', u z :=
          (Finset.add_sum_erase W u hbW).symm
        have h3 : ∑ z ∈ W', u z = u a + ∑ z ∈ W'.erase a, u z :=
          (Finset.add_sum_erase W' u haW').symm
        linarith
      -- Compare edge weights: E(W', u') - E(W, u) = 2 * u b * (deg a - deg b) ≥ 0
      have hdeg_a : ∑ y ∈ W', (if adj a y then u y else 0) = deg a := by
        dsimp only [deg]
        rw [← Finset.add_sum_erase W (fun y => if adj a y then u y else 0) hbW]
        simp [hnadj, W']
      have hdeg_b : ∑ y ∈ W', (if adj b y then u y else 0) = deg b := by
        dsimp only [deg]
        rw [← Finset.add_sum_erase W (fun y => if adj b y then u y else 0) hbW]
        simp [hirrefl b, W']
      have hEW : ∑ x ∈ W, ∑ y ∈ W, (if adj x y then u x * u y else 0) =
          (∑ x ∈ W', ∑ y ∈ W', if adj x y then u x * u y else 0) + 2 * u b * deg b := by
        rw [← Finset.add_sum_erase W (fun x => ∑ y ∈ W, if adj x y then u x * u y else 0) hbW]
        have hb_row : ∑ y ∈ W, (if adj b y then u b * u y else 0) = u b * deg b := by
          dsimp only [deg]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _
          split_ifs <;> ring
        have hrest : ∑ x ∈ W', ∑ y ∈ W, (if adj x y then u x * u y else 0) =
            (∑ x ∈ W', ∑ y ∈ W', if adj x y then u x * u y else 0) + u b * deg b := by
          have hsplit : ∀ x ∈ W', ∑ y ∈ W, (if adj x y then u x * u y else 0) =
              (if adj x b then u x * u b else 0) + ∑ y ∈ W', (if adj x y then u x * u y else 0) :=
            fun x _ => (Finset.add_sum_erase W (fun y => if adj x y then u x * u y else 0) hbW).symm
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
          have hcol : ∑ x ∈ W', (if adj x b then u x * u b else 0) = u b * deg b := by
            rw [← hdeg_b, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x _
            have hsym : adj x b ↔ adj b x := ⟨hsymm x b, hsymm b x⟩
            by_cases h : adj b x
            · simp [hsym.mpr h, h, mul_comm]
            · have : ¬ adj x b := fun hx => h (hsym.mp hx)
              simp [this, h]
          linarith
        linarith
      have hEW' : ∑ x ∈ W', ∑ y ∈ W', (if adj x y then u' x * u' y else 0) =
          (∑ x ∈ W', ∑ y ∈ W', if adj x y then u x * u y else 0) + 2 * u b * deg a := by
        have hpt : ∀ x ∈ W', ∀ y ∈ W', (if adj x y then u' x * u' y else 0) =
            (if adj x y then u x * u y else 0) +
            (if x = a then (if adj a y then u b * u y else 0) else 0) +
            (if y = a then (if adj x a then u x * u b else 0) else 0) := by
          intro x _ y _
          by_cases hxa : x = a <;> by_cases hya : y = a
          · subst hxa; subst hya; simp [hirrefl _]
          · subst hxa; simp only [u', ↓reduceIte, hya]; split_ifs <;> ring
          · subst hya; simp only [u', hxa, ↓reduceIte]; split_ifs <;> ring
          · simp [u', hxa, hya]
        calc ∑ x ∈ W', ∑ y ∈ W', (if adj x y then u' x * u' y else 0)
            = ∑ x ∈ W', ∑ y ∈ W',
                ((if adj x y then u x * u y else 0) +
                (if x = a then (if adj a y then u b * u y else 0) else 0) +
                (if y = a then (if adj x a then u x * u b else 0) else 0)) :=
                Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => hpt x hx y hy))
          _ = (∑ x ∈ W', ∑ y ∈ W', if adj x y then u x * u y else 0) +
              (∑ x ∈ W', ∑ y ∈ W', if x = a then (if adj a y then u b * u y else 0) else 0) +
              (∑ x ∈ W', ∑ y ∈ W', if y = a then (if adj x a then u x * u b else 0) else 0) := by
                simp only [Finset.sum_add_distrib]
          _ = (∑ x ∈ W', ∑ y ∈ W', if adj x y then u x * u y else 0) + 2 * u b * deg a := by
                have hrow : ∑ x ∈ W', ∑ y ∈ W',
                    (if x = a then (if adj a y then u b * u y else 0) else 0) = u b * deg a := by
                  rw [Finset.sum_comm]
                  have : ∀ y ∈ W', (∑ x ∈ W', if x = a then (if adj a y then u b * u y else 0) else 0) =
                      if adj a y then u b * u y else 0 := fun y _ => by simp [haW']
                  rw [Finset.sum_congr rfl this, ← hdeg_a, Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
                have hcol : ∑ x ∈ W', ∑ y ∈ W',
                    (if y = a then (if adj x a then u x * u b else 0) else 0) = u b * deg a := by
                  have : ∀ x ∈ W', (∑ y ∈ W', if y = a then (if adj x a then u x * u b else 0) else 0) =
                      if adj x a then u x * u b else 0 := fun x _ => by simp [haW']
                  rw [Finset.sum_congr rfl this, ← hdeg_a, Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro x _
                  have hsym : adj x a ↔ adj a x := ⟨hsymm x a, hsymm a x⟩
                  by_cases h : adj a x
                  · simp [hsym.mpr h, h, mul_comm]
                  · have : ¬ adj x a := fun hx => h (hsym.mp hx)
                    simp [this, h]
                linarith
      have hIH := ih W'.card hW'lt W' rfl hWK' u' hu'
      rw [hsum_eq] at hIH
      have hgain : 0 ≤ 2 * u b * (deg a - deg b) :=
        mul_nonneg (mul_nonneg zero_le_two (hu b hbW)) (sub_nonneg.mpr hdeg)
      linarith

/-! ### Part 2: Definitions, Local Intersection Inequality, and Covariance Identity -/

/-- Ground universe of a family `F`. -/
def ground (F : Finset (Finset α)) : Finset α := F.biUnion id

lemma subset_ground {F : Finset (Finset α)} {A : Finset α} (hA : A ∈ F) :
    A ⊆ ground F :=
  Finset.subset_biUnion_of_mem id hA

/-- Single-point marginal probability `p_x = ∑_{A ∈ F, x ∈ A} w A`. -/
def probPoint (F : Finset (Finset α)) (w : Finset α → ℝ) (x : α) : ℝ :=
  ∑ A ∈ F, if x ∈ A then w A else 0

/-- Pair marginal probability `p_{xy} = ∑_{A ∈ F, x, y ∈ A} w A`. -/
def probPair (F : Finset (Finset α)) (w : Finset α → ℝ) (x y : α) : ℝ :=
  ∑ A ∈ F, if x ∈ A ∧ y ∈ A then w A else 0

/-- Subfamily mass `α = ∑_{A ∈ H} w A`. -/
def mass (H : Finset (Finset α)) (w : Finset α → ℝ) : ℝ :=
  ∑ A ∈ H, w A

/-- Subfamily expected overlap `I_H = ∑_{A, B ∈ H} w A * w B * |A ∩ B|`. -/
def interMass (H : Finset (Finset α)) (w : Finset α → ℝ) : ℝ :=
  ∑ A ∈ H, ∑ B ∈ H, w A * w B * ((A ∩ B).card : ℝ)

/-- Subfamily disjoint-pair mass `e_H = ∑_{A, B ∈ H, Disjoint A B} w A * w B`. -/
def disjMass (H : Finset (Finset α)) (w : Finset α → ℝ) : ℝ :=
  ∑ A ∈ H, ∑ B ∈ H, if Disjoint A B then w A * w B else 0

/-- Subfamily singleton-intersection mass `u_H = ∑_{A, B ∈ H, |A ∩ B| = 1} w A * w B`. -/
def unitMass (H : Finset (Finset α)) (w : Finset α → ℝ) : ℝ :=
  ∑ A ∈ H, ∑ B ∈ H, if (A ∩ B).card = 1 then w A * w B else 0

/-- Mean overlap `M = E[|A ∩ B|]`. -/
def meanOverlap (F : Finset (Finset α)) (w : Finset α → ℝ) : ℝ :=
  interMass F w

/-- Second overlap moment `E[|A ∩ B|^2]`. -/
def secondOverlap (F : Finset (Finset α)) (w : Finset α → ℝ) : ℝ :=
  ∑ A ∈ F, ∑ B ∈ F, w A * w B * (((A ∩ B).card : ℝ) ^ 2)

/-- Overlap variance `V = Var(|A ∩ B|) = E[J^2] - M^2`. -/
def varOverlap (F : Finset (Finset α)) (w : Finset α → ℝ) : ℝ :=
  secondOverlap F w - (meanOverlap F w) ^ 2

/-- Row weight `a(A) = ∑_{x ∈ U} 1_{x ∈ A} p_x`. -/
def rowScore (F : Finset (Finset α)) (w : Finset α → ℝ) (A : Finset α) : ℝ :=
  ∑ x ∈ ground F, if x ∈ A then probPoint F w x else 0

/-- Variance of row score `V_a = ∑_{A ∈ F} w A * (a(A) - M)^2`. -/
def varRowScore (F : Finset (Finset α)) (w : Finset α → ℝ) : ℝ :=
  ∑ A ∈ F, w A * (rowScore F w A - meanOverlap F w) ^ 2

/-- Half off-diagonal covariance Frobenius norm squared `G = (1/2) ∑_{x ≠ y} (p_{xy} - p_x p_y)^2`. -/
noncomputable def covEnergy (F : Finset (Finset α)) (w : Finset α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x ∈ ground F, ∑ y ∈ (ground F).erase x,
    (probPair F w x y - probPoint F w x * probPoint F w y) ^ 2

lemma interMass_eq_sum_sq {F H : Finset (Finset α)} (hHF : H ⊆ F) (w : Finset α → ℝ) :
    interMass H w = ∑ x ∈ ground F, (probPoint H w x) ^ 2 := by
  unfold interMass probPoint
  have h1 : ∀ A ∈ H, ∀ B ∈ H,
      w A * w B * ((A ∩ B).card : ℝ) =
        ∑ x ∈ ground F, (if x ∈ A then w A else 0) * (if x ∈ B then w B else 0) := by
    intro A hA B _
    have hsub : A ∩ B ⊆ ground F := Finset.inter_subset_left.trans (subset_ground (hHF hA))
    have hcard : ((A ∩ B).card : ℝ) = ∑ x ∈ ground F, if x ∈ A ∩ B then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]; simp
    rw [hcard, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
  calc ∑ A ∈ H, ∑ B ∈ H, w A * w B * ((A ∩ B).card : ℝ)
      = ∑ A ∈ H, ∑ B ∈ H, ∑ x ∈ ground F, (if x ∈ A then w A else 0) * (if x ∈ B then w B else 0) :=
          Finset.sum_congr rfl (fun A hA => Finset.sum_congr rfl (fun B hB => h1 A hA B hB))
    _ = ∑ A ∈ H, ∑ x ∈ ground F, ∑ B ∈ H, (if x ∈ A then w A else 0) * (if x ∈ B then w B else 0) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ x ∈ ground F, ∑ A ∈ H, ∑ B ∈ H, (if x ∈ A then w A else 0) * (if x ∈ B then w B else 0) :=
          Finset.sum_comm
    _ = ∑ x ∈ ground F, (∑ A ∈ H, if x ∈ A then w A else 0) ^ 2 := by
          apply Finset.sum_congr rfl; intro x _
          rw [sq, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro A _
          rw [Finset.mul_sum]

lemma secondOverlap_eq_sum (F : Finset (Finset α)) (w : Finset α → ℝ) :
    secondOverlap F w =
      meanOverlap F w +
        ∑ x ∈ ground F, ∑ y ∈ (ground F).erase x, (probPair F w x y) ^ 2 := by
  have h1 : ∀ A ∈ F, ∀ B ∈ F,
      w A * w B * (((A ∩ B).card : ℝ) ^ 2) =
        ∑ x ∈ ground F, ∑ y ∈ ground F,
          (if x ∈ A ∧ y ∈ A then w A else 0) * (if x ∈ B ∧ y ∈ B then w B else 0) := by
    intro A hA B _
    have hsub : A ∩ B ⊆ ground F := Finset.inter_subset_left.trans (subset_ground hA)
    have hcard : ((A ∩ B).card : ℝ) = ∑ x ∈ ground F, if x ∈ A ∩ B then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]; simp
    rw [hcard, sq, Finset.sum_mul]
    have hexp : (∑ x ∈ ground F, (if x ∈ A ∩ B then (1 : ℝ) else 0) *
          ∑ y ∈ ground F, if y ∈ A ∩ B then (1 : ℝ) else 0) =
        ∑ x ∈ ground F, ∑ y ∈ ground F, if x ∈ A ∩ B ∧ y ∈ A ∩ B then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      by_cases hx : x ∈ A ∩ B <;> by_cases hy : y ∈ A ∩ B <;> simp [hx, hy]
    rw [hexp, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
      by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B <;> simp [hxA, hxB, hyA, hyB]
  have htot : secondOverlap F w = ∑ x ∈ ground F, ∑ y ∈ ground F, (probPair F w x y) ^ 2 := by
    unfold secondOverlap probPair
    calc ∑ A ∈ F, ∑ B ∈ F, w A * w B * (((A ∩ B).card : ℝ) ^ 2)
        = ∑ A ∈ F, ∑ B ∈ F, ∑ x ∈ ground F, ∑ y ∈ ground F,
            (if x ∈ A ∧ y ∈ A then w A else 0) * (if x ∈ B ∧ y ∈ B then w B else 0) :=
            Finset.sum_congr rfl (fun A hA => Finset.sum_congr rfl (fun B hB => h1 A hA B hB))
      _ = ∑ x ∈ ground F, ∑ y ∈ ground F, ∑ A ∈ F, ∑ B ∈ F,
            (if x ∈ A ∧ y ∈ A then w A else 0) * (if x ∈ B ∧ y ∈ B then w B else 0) := by
            trans (∑ A ∈ F, ∑ x ∈ ground F, ∑ B ∈ F, ∑ y ∈ ground F,
              (if x ∈ A ∧ y ∈ A then w A else 0) * (if x ∈ B ∧ y ∈ B then w B else 0))
            · exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            trans (∑ x ∈ ground F, ∑ A ∈ F, ∑ B ∈ F, ∑ y ∈ ground F,
              (if x ∈ A ∧ y ∈ A then w A else 0) * (if x ∈ B ∧ y ∈ B then w B else 0))
            · exact Finset.sum_comm
            apply Finset.sum_congr rfl; intro x _
            trans (∑ A ∈ F, ∑ y ∈ ground F, ∑ B ∈ F,
              (if x ∈ A ∧ y ∈ A then w A else 0) * (if x ∈ B ∧ y ∈ B then w B else 0))
            · exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            exact Finset.sum_comm
      _ = ∑ x ∈ ground F, ∑ y ∈ ground F, (∑ A ∈ F, if x ∈ A ∧ y ∈ A then w A else 0) ^ 2 := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro y _
            rw [sq, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro A _
            rw [Finset.mul_sum]
  rw [htot, meanOverlap, interMass_eq_sum_sq (Finset.Subset.refl F), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x hx
  rw [← Finset.add_sum_erase (ground F) (fun y => (probPair F w x y) ^ 2) hx]
  congr 1
  have hxx : probPair F w x x = probPoint F w x := by
    unfold probPair probPoint; simp
  rw [hxx]

/-- Singleton-intersection bound from weighted Turán: `u_H ≤ ((r-2)/(r-1)) * I_H`. -/
lemma unitMass_le {r : ℕ} {F H : Finset (Finset α)} {w : Finset α → ℝ}
    (hr : 2 ≤ r) (hHF : H ⊆ F) (hw : ∀ A ∈ F, 0 ≤ w A)
    (hsize : ∀ A ∈ F, 2 ≤ A.card) (hsf : SmallCoreSunflowerFree r 1 F) :
    unitMass H w ≤ (1 - 1 / ((r : ℝ) - 1)) * interMass H w := by
  rw [interMass_eq_sum_sq hHF, Finset.mul_sum]
  have hpt : ∀ x ∈ ground F,
      (∑ A ∈ H, ∑ B ∈ H, if A ∩ B = {x} then w A * w B else 0) ≤
        (1 - 1 / ((r : ℝ) - 1)) * (probPoint H w x) ^ 2 := by
    intro x _
    let Hx := H.filter (fun A => x ∈ A)
    let adj (A B : Finset α) : Prop := A ∩ B = {x}
    have hirrefl : ∀ A, A ∈ Hx → ¬ adj A A := by
      intro A hA hadj
      have hAF : A ∈ F := hHF (Finset.mem_filter.mp hA).1
      have h2 := hsize A hAF
      dsimp only [adj] at hadj
      rw [Finset.inter_self] at hadj
      rw [hadj, Finset.card_singleton] at h2
      omega
    -- Use restricted adjacency `A ∈ Hx ∧ B ∈ Hx ∧ A ∩ B = {x}` so irreflexivity holds everywhere
    let adj' (A B : Finset α) : Prop := A ∈ Hx ∧ B ∈ Hx ∧ A ∩ B = {x}
    have hirr : ∀ A, ¬ adj' A A := fun A h => hirrefl A h.1 h.2.2
    have hsym : ∀ A B, adj' A B → adj' B A := fun A B h =>
      ⟨h.2.1, h.1, by rw [Finset.inter_comm]; exact h.2.2⟩
    have hKfree : ∀ S ⊆ Hx, S.card = r → ¬ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → adj' A B := by
      intro S hS hScard hcl
      apply hsf S (hS.trans ((Finset.filter_subset _ _).trans hHF)) hScard
      exact ⟨{x}, by simp, fun A hA B hB hne => (hcl A hA B hB hne).2.2⟩
    have hturan := weighted_turan hr Hx adj' hirr hsym hKfree w (fun A hA =>
      hw A (hHF (Finset.mem_filter.mp hA).1))
    have hsum_w : ∑ A ∈ Hx, w A = probPoint H w x := by
      unfold probPoint; simp [Hx, Finset.sum_filter]
    have hlhs : ∑ A ∈ H, ∑ B ∈ H, (if A ∩ B = {x} then w A * w B else 0) =
        ∑ A ∈ Hx, ∑ B ∈ Hx, (if adj' A B then w A * w B else 0) := by
      have hstep : ∀ A ∈ H, ∑ B ∈ H, (if A ∩ B = {x} then w A * w B else 0) =
          if x ∈ A then ∑ B ∈ Hx, (if adj' A B then w A * w B else 0) else 0 := by
        intro A hA
        by_cases hxA : x ∈ A
        · simp only [hxA, ↓reduceIte]
          have hAx : A ∈ Hx := Finset.mem_filter.mpr ⟨hA, hxA⟩
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro B hB
          by_cases hxB : x ∈ B
          · have hBx : B ∈ Hx := Finset.mem_filter.mpr ⟨hB, hxB⟩
            simp [hxB, adj', hAx, hBx]
          · have hne : A ∩ B ≠ {x} := fun heq => by
              have : x ∈ A ∩ B := by rw [heq]; simp
              exact hxB (Finset.mem_inter.mp this).2
            simp [hxB, hne]
        · simp only [hxA, ↓reduceIte]
          apply Finset.sum_eq_zero; intro B _
          have hne : A ∩ B ≠ {x} := fun heq => by
            have : x ∈ A ∩ B := by rw [heq]; simp
            exact hxA (Finset.mem_inter.mp this).1
          simp [hne]
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
    rw [hlhs, ← hsum_w]
    exact hturan
  have hunit : unitMass H w =
      ∑ x ∈ ground F, ∑ A ∈ H, ∑ B ∈ H, if A ∩ B = {x} then w A * w B else 0 := by
    unfold unitMass
    trans (∑ A ∈ H, ∑ x ∈ ground F, ∑ B ∈ H, if A ∩ B = {x} then w A * w B else 0)
    · apply Finset.sum_congr rfl; intro A hA
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro B _
      by_cases h1 : (A ∩ B).card = 1
      · simp only [h1, ↓reduceIte]
        obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp h1
        have hx₀mem : x₀ ∈ ground F :=
          subset_ground (hHF hA) (Finset.mem_inter.mp (by rw [hx₀]; simp)).1
        rw [hx₀]
        have : ∀ x ∈ ground F, (if ({x₀} : Finset α) = {x} then w A * w B else 0) =
            if x = x₀ then w A * w B else 0 := by
          intro x _
          by_cases hx : x = x₀
          · subst hx; simp
          · have hne : ({x₀} : Finset α) ≠ {x} := fun h => hx ((Finset.singleton_injective h).symm)
            simp [hx, hne]
        rw [Finset.sum_congr rfl this]
        simp [hx₀mem]
      · simp only [h1, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero; intro x _
        have hne : A ∩ B ≠ {x} := fun heq => h1 (by rw [heq, Finset.card_singleton])
        simp [hne]
    · exact Finset.sum_comm
  rw [hunit]
  exact Finset.sum_le_sum hpt

/-- **Equation (1) (Local intersection inequality):**
`e_H ≥ α^2 - ((2r - 3)/(2r - 2)) * I_H`. -/
lemma local_disjoint_lower_bound {r : ℕ} {F H : Finset (Finset α)} {w : Finset α → ℝ}
    (hr : 2 ≤ r) (hHF : H ⊆ F) (hw : ∀ A ∈ F, 0 ≤ w A)
    (hsize : ∀ A ∈ F, 2 ≤ A.card) (hsf : SmallCoreSunflowerFree r 1 F) :
    (mass H w) ^ 2 - ((2 * (r : ℝ) - 3) / (2 * (r : ℝ) - 2)) * interMass H w ≤ disjMass H w := by
  have hu := unitMass_le hr hHF hw hsize hsf
  have h2 : 2 * ((mass H w) ^ 2 - disjMass H w) - unitMass H w ≤ interMass H w := by
    have hmass2 : (mass H w) ^ 2 = ∑ A ∈ H, ∑ B ∈ H, w A * w B := by
      unfold mass; rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun A _ => Finset.mul_sum _ _ _)
    have hpt : ∀ A ∈ H, ∀ B ∈ H,
        2 * (w A * w B - (if Disjoint A B then w A * w B else 0)) -
          (if (A ∩ B).card = 1 then w A * w B else 0) ≤
        w A * w B * ((A ∩ B).card : ℝ) := by
      intro A hA B hB
      have hwab : 0 ≤ w A * w B := mul_nonneg (hw A (hHF hA)) (hw B (hHF hB))
      by_cases hd : Disjoint A B
      · have h0 : (A ∩ B).card = 0 := by rw [Finset.disjoint_iff_inter_eq_empty.mp hd]; simp
        simp [hd, h0]
      · have hpos : 1 ≤ (A ∩ B).card := by
          rw [Finset.not_disjoint_iff] at hd
          rcases hd with ⟨x, hxA, hxB⟩
          exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩
        by_cases h1 : (A ∩ B).card = 1
        · simp [hd, h1]; linarith
        · have hge2 : (2 : ℝ) ≤ ((A ∩ B).card : ℝ) := by
            have : 2 ≤ (A ∩ B).card := by omega
            exact_mod_cast this
          simp only [hd, h1, ↓reduceIte, sub_zero]
          nlinarith
    have hsum := Finset.sum_le_sum (fun A hA => Finset.sum_le_sum (fun B hB => hpt A hA B hB))
    unfold interMass disjMass unitMass
    rw [hmass2]
    have hlhs : ∑ A ∈ H, ∑ B ∈ H,
        (2 * (w A * w B - (if Disjoint A B then w A * w B else 0)) -
          (if (A ∩ B).card = 1 then w A * w B else 0)) =
        2 * ((∑ A ∈ H, ∑ B ∈ H, w A * w B) -
          ∑ A ∈ H, ∑ B ∈ H, if Disjoint A B then w A * w B else 0) -
        ∑ A ∈ H, ∑ B ∈ H, if (A ∩ B).card = 1 then w A * w B else 0 := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have hrpos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hrne : (r : ℝ) - 1 ≠ 0 := ne_of_gt hrpos
  have hid : (1 + (1 - 1 / ((r : ℝ) - 1))) / 2 = (2 * (r : ℝ) - 3) / (2 * (r : ℝ) - 2) := by
    have h2ne : 2 * (r : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hrne, h2ne]; ring
  have hcomb : 2 * ((mass H w) ^ 2 - disjMass H w) ≤
      (1 + (1 - 1 / ((r : ℝ) - 1))) * interMass H w := by linarith
  have hdiv : (mass H w) ^ 2 - disjMass H w ≤
      ((1 + (1 - 1 / ((r : ℝ) - 1))) / 2) * interMass H w := by linarith
  rw [hid] at hdiv
  linarith

/-- **Equation (2) (Exact covariance identity):**
`V_a + G = (V - M)/2 + ∑_x p_x^3 - (1/2) ∑_x p_x^4`. -/
lemma cov_identity {F : Finset (Finset α)} {w : Finset α → ℝ}
    (hw_sum : ∑ A ∈ F, w A = 1) :
    varRowScore F w + covEnergy F w =
      (varOverlap F w - meanOverlap F w) / 2 +
        (∑ x ∈ ground F, (probPoint F w x) ^ 3) -
        (1 / 2 : ℝ) * ∑ x ∈ ground F, (probPoint F w x) ^ 4 := by
  set U := ground F
  set M := meanOverlap F w
  have hM : M = ∑ x ∈ U, (probPoint F w x) ^ 2 := interMass_eq_sum_sq (Finset.Subset.refl F) w
  have hsum_a : ∑ A ∈ F, w A * rowScore F w A = M := by
    unfold rowScore
    have h1 : ∑ A ∈ F, w A * ∑ x ∈ U, (if x ∈ A then probPoint F w x else 0) =
        ∑ A ∈ F, ∑ x ∈ U, if x ∈ A then w A * probPoint F w x else 0 := by
      apply Finset.sum_congr rfl; intro A _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
    rw [h1, Finset.sum_comm, hM]
    apply Finset.sum_congr rfl; intro x _
    rw [sq, probPoint, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro A _; split_ifs <;> ring
  have hsum_a2 : ∑ A ∈ F, w A * (rowScore F w A) ^ 2 =
      (∑ x ∈ U, (probPoint F w x) ^ 3) +
      ∑ x ∈ U, ∑ y ∈ U.erase x, probPoint F w x * probPoint F w y * probPair F w x y := by
    have hexp : ∀ A ∈ F, w A * (rowScore F w A) ^ 2 =
        ∑ x ∈ U, ∑ y ∈ U, if x ∈ A ∧ y ∈ A then
          w A * (probPoint F w x * probPoint F w y) else 0 := by
      intro A _
      unfold rowScore
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]
    calc ∑ A ∈ F, w A * (rowScore F w A) ^ 2
        = ∑ A ∈ F, ∑ x ∈ U, ∑ y ∈ U,
            if x ∈ A ∧ y ∈ A then w A * (probPoint F w x * probPoint F w y) else 0 :=
            Finset.sum_congr rfl hexp
      _ = ∑ x ∈ U, ∑ y ∈ U, ∑ A ∈ F,
            if x ∈ A ∧ y ∈ A then w A * (probPoint F w x * probPoint F w y) else 0 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ x ∈ U, ∑ y ∈ U, probPoint F w x * probPoint F w y * probPair F w x y := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro y _
            unfold probPair
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro A _; split_ifs <;> ring
      _ = (∑ x ∈ U, (probPoint F w x) ^ 3) +
            ∑ x ∈ U, ∑ y ∈ U.erase x, probPoint F w x * probPoint F w y * probPair F w x y := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro x hx
            rw [← Finset.add_sum_erase U _ hx]
            congr 1
            have hxx : probPair F w x x = probPoint F w x := by unfold probPair probPoint; simp
            rw [hxx]; ring
  have hVa : varRowScore F w = (∑ x ∈ U, (probPoint F w x) ^ 3) +
      (∑ x ∈ U, ∑ y ∈ U.erase x, probPoint F w x * probPoint F w y * probPair F w x y) - M ^ 2 := by
    unfold varRowScore
    have hpt : ∀ A ∈ F, w A * (rowScore F w A - M) ^ 2 =
        w A * (rowScore F w A) ^ 2 - 2 * M * (w A * rowScore F w A) + M ^ 2 * w A :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hw_sum, hsum_a, hsum_a2]
    ring
  have hM2 : M ^ 2 = (∑ x ∈ U, (probPoint F w x) ^ 4) +
      ∑ x ∈ U, ∑ y ∈ U.erase x, (probPoint F w x) ^ 2 * (probPoint F w y) ^ 2 := by
    rw [hM, sq, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x hx
    rw [Finset.mul_sum, ← Finset.add_sum_erase U _ hx]
    congr 1; ring
  have hG : covEnergy F w =
      (1 / 2 : ℝ) * (∑ x ∈ U, ∑ y ∈ U.erase x, (probPair F w x y) ^ 2) -
      (∑ x ∈ U, ∑ y ∈ U.erase x, probPoint F w x * probPoint F w y * probPair F w x y) +
      (1 / 2 : ℝ) * (M ^ 2 - ∑ x ∈ U, (probPoint F w x) ^ 4) := by
    unfold covEnergy
    have hsq : ∀ x ∈ U, ∑ y ∈ U.erase x, (probPair F w x y - probPoint F w x * probPoint F w y) ^ 2 =
        (∑ y ∈ U.erase x, (probPair F w x y) ^ 2) -
        2 * (∑ y ∈ U.erase x, probPoint F w x * probPoint F w y * probPair F w x y) +
        ∑ y ∈ U.erase x, (probPoint F w x) ^ 2 * (probPoint F w y) ^ 2 := by
      intro x _
      have : ∀ y ∈ U.erase x, (probPair F w x y - probPoint F w x * probPoint F w y) ^ 2 =
          (probPair F w x y) ^ 2 - 2 * (probPoint F w x * probPoint F w y * probPair F w x y) +
          (probPoint F w x) ^ 2 * (probPoint F w y) ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have hV : varOverlap F w - M =
      (∑ x ∈ U, ∑ y ∈ U.erase x, (probPair F w x y) ^ 2) - M ^ 2 := by
    unfold varOverlap
    rw [secondOverlap_eq_sum F w]
    change M + (∑ x ∈ U, ∑ y ∈ U.erase x, (probPair F w x y) ^ 2) - M ^ 2 - M = _
    ring
  linarith

/-- Under `M ≤ 1` and `V ≤ M`, `D = V_a + G ≤ q`. -/
lemma cov_energy_le {F : Finset (Finset α)} {w : Finset α → ℝ} {q : ℝ}
    (hw_nonneg : ∀ A ∈ F, 0 ≤ w A) (hw_sum : ∑ A ∈ F, w A = 1)
    (hM : meanOverlap F w ≤ 1) (hV : varOverlap F w ≤ meanOverlap F w)
    (hq : ∀ x ∈ ground F, probPoint F w x ≤ q) (hq0 : 0 ≤ q) :
    varRowScore F w + covEnergy F w ≤ q := by
  rw [cov_identity hw_sum]
  have h1 : (varOverlap F w - meanOverlap F w) / 2 ≤ 0 := by linarith
  have h2 : 0 ≤ ∑ x ∈ ground F, (probPoint F w x) ^ 4 :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have h3 : ∑ x ∈ ground F, (probPoint F w x) ^ 3 ≤ q * meanOverlap F w := by
    rw [meanOverlap, interMass_eq_sum_sq (Finset.Subset.refl F), Finset.mul_sum]
    apply Finset.sum_le_sum; intro x hx
    have hpx0 : 0 ≤ probPoint F w x := by
      unfold probPoint; exact Finset.sum_nonneg (fun A hA => by split_ifs; exact hw_nonneg A hA; exact le_rfl)
    have hpxq := hq x hx
    nlinarith [sq_nonneg (probPoint F w x)]
  nlinarith

/-- **Equation (3) (Restriction inequality):**
For every `H ⊆ F` of mass `α`,
`I_H ≤ M α^2 + 2 α √(V_a α (1 - α)) + (q + √(2 G)) α (1 - α)`. -/
lemma restriction_bound {F H : Finset (Finset α)} {w : Finset α → ℝ} {q : ℝ}
    (hHF : H ⊆ F) (hw_nonneg : ∀ A ∈ F, 0 ≤ w A) (hw_sum : ∑ A ∈ F, w A = 1)
    (hq : ∀ x ∈ ground F, probPoint F w x ≤ q) (hq0 : 0 ≤ q) :
    interMass H w ≤
      meanOverlap F w * (mass H w) ^ 2 +
      2 * mass H w * Real.sqrt (varRowScore F w * mass H w * (1 - mass H w)) +
      (q + Real.sqrt (2 * covEnergy F w)) * mass H w * (1 - mass H w) := by
  set U := ground F
  set α_m := mass H w
  set M := meanOverlap F w
  have hα0 : 0 ≤ α_m := Finset.sum_nonneg (fun A hA => hw_nonneg A (hHF hA))
  have hα1 : α_m ≤ 1 := by
    rw [← hw_sum]; exact Finset.sum_le_sum_of_subset_of_nonneg hHF (fun A hA _ => hw_nonneg A hA)
  let f (A : Finset α) : ℝ := (if A ∈ H then (1 : ℝ) else 0) - α_m
  let h (x : α) : ℝ := probPoint H w x - α_m * probPoint F w x
  have hsum_f2 : ∑ A ∈ F, w A * (f A) ^ 2 = α_m * (1 - α_m) := by
    have hpt : ∀ A ∈ F, w A * (f A) ^ 2 =
        (if A ∈ H then w A * (1 - 2 * α_m) else 0) + α_m ^ 2 * w A := by
      intro A _
      dsimp only [f]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum]
    have hH : ∑ A ∈ F, (if A ∈ H then w A * (1 - 2 * α_m) else 0) = α_m * (1 - 2 * α_m) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hHF,
        ← Finset.sum_mul]
      rfl
    rw [hH]; ring
  have hh_rep : ∀ x, h x = ∑ A ∈ F, w A * f A * ((if x ∈ A then (1 : ℝ) else 0) - probPoint F w x) := by
    intro x
    have hpt : ∀ A ∈ F, w A * f A * ((if x ∈ A then (1 : ℝ) else 0) - probPoint F w x) =
        (if A ∈ H then (if x ∈ A then w A else 0) else 0) -
        α_m * (if x ∈ A then w A else 0) -
        probPoint F w x * (if A ∈ H then w A else 0) +
        α_m * probPoint F w x * w A := by
      intro A _; dsimp only [f]; by_cases hAH : A ∈ H <;> by_cases hxA : x ∈ A <;> simp [hAH, hxA] <;> ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hw_sum]
    have h1 : ∑ A ∈ F, (if A ∈ H then (if x ∈ A then w A else 0) else 0) = probPoint H w x := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hHF]; rfl
    have h2 : ∑ A ∈ F, (if A ∈ H then w A else 0) = α_m := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hHF]; rfl
    have h3 : ∑ A ∈ F, (if x ∈ A then w A else 0) = probPoint F w x := rfl
    rw [h1, h2, h3]; dsimp only [h]; ring
  -- Expand I_H = α^2 M + 2 α (p · h) + ∑ h^2
  have hIH : interMass H w =
      M * α_m ^ 2 + 2 * α_m * (∑ x ∈ U, probPoint F w x * h x) + ∑ x ∈ U, (h x) ^ 2 := by
    rw [interMass_eq_sum_sq hHF]
    have hpt : ∀ x ∈ U, (probPoint H w x) ^ 2 =
        (probPoint F w x) ^ 2 * α_m ^ 2 + 2 * α_m * (probPoint F w x * h x) + (h x) ^ 2 := by
      intro x _; dsimp only [h]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]
    have hM : ∑ x ∈ U, (probPoint F w x) ^ 2 = M := (interMass_eq_sum_sq (Finset.Subset.refl F) w).symm
    rw [hM]
  -- Bound p · h ≤ √(V_a * α * (1 - α))
  have hph_bound : ∑ x ∈ U, probPoint F w x * h x ≤
      Real.sqrt (varRowScore F w * α_m * (1 - α_m)) := by
    have hph_eq : ∑ x ∈ U, probPoint F w x * h x =
        ∑ A ∈ F, w A * f A * (rowScore F w A - M) := by
      have h1 : ∑ x ∈ U, probPoint F w x * h x =
          ∑ x ∈ U, ∑ A ∈ F, w A * f A * (probPoint F w x * ((if x ∈ A then (1 : ℝ) else 0) - probPoint F w x)) := by
        apply Finset.sum_congr rfl; intro x _
        rw [hh_rep x, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro A _; ring
      rw [h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro A _
      rw [← Finset.mul_sum]
      congr 1
      have hpt : ∀ x ∈ U, probPoint F w x * ((if x ∈ A then (1 : ℝ) else 0) - probPoint F w x) =
          (if x ∈ A then probPoint F w x else 0) - (probPoint F w x) ^ 2 := by
        intro x _; split_ifs <;> ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
      have hM : ∑ x ∈ U, (probPoint F w x) ^ 2 = M := (interMass_eq_sum_sq (Finset.Subset.refl F) w).symm
      rw [hM]; rfl
    rw [hph_eq]
    apply Real.le_sqrt_of_sq_le
    have hcs := weighted_cauchy_schwarz F w f (fun A => rowScore F w A - M) hw_nonneg
    rw [hsum_f2] at hcs
    have : varRowScore F w * α_m * (1 - α_m) = α_m * (1 - α_m) * varRowScore F w := by ring
    rw [this]
    exact hcs
  -- Bound ∑ h^2 ≤ α(1 - α)(q + √(2 G))
  set H2 : ℝ := ∑ x ∈ U, (h x) ^ 2
  have hH2_nonneg : 0 ≤ H2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hH2_bound : H2 ≤ (q + Real.sqrt (2 * covEnergy F w)) * α_m * (1 - α_m) := by
    have hH2_rep : H2 = ∑ A ∈ F, w A * f A *
        (∑ x ∈ U, h x * ((if x ∈ A then (1 : ℝ) else 0) - probPoint F w x)) := by
      dsimp only [H2]
      have h1 : ∑ x ∈ U, (h x) ^ 2 = ∑ x ∈ U, ∑ A ∈ F,
          w A * f A * (h x * ((if x ∈ A then (1 : ℝ) else 0) - probPoint F w x)) := by
        apply Finset.sum_congr rfl; intro x _
        rw [sq, hh_rep x, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro A _; ring
      rw [h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro A _
      rw [← Finset.mul_sum]
    have hcs := weighted_cauchy_schwarz F w f
      (fun A => ∑ x ∈ U, h x * ((if x ∈ A then (1 : ℝ) else 0) - probPoint F w x)) hw_nonneg
    rw [← hH2_rep, hsum_f2] at hcs
    -- Expand covariance quadratic form h^T C h
    have hquad : ∑ A ∈ F, w A * (∑ x ∈ U, h x * ((if x ∈ A then (1 : ℝ) else 0) - probPoint F w x)) ^ 2 =
        ∑ x ∈ U, ∑ y ∈ U, h x * h y * (probPair F w x y - probPoint F w x * probPoint F w y) := by
      have hexp : ∀ A ∈ F, w A * (∑ x ∈ U, h x * ((if x ∈ A then (1 : ℝ) else 0) - probPoint F w x)) ^ 2 =
          ∑ x ∈ U, ∑ y ∈ U, h x * h y *
            (w A * ((if x ∈ A then (1 : ℝ) else 0) - probPoint F w x) *
              ((if y ∈ A then (1 : ℝ) else 0) - probPoint F w y)) := by
        intro A _
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _; ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      trans (∑ x ∈ U, ∑ y ∈ U, ∑ A ∈ F, h x * h y *
          (w A * ((if x ∈ A then (1 : ℝ) else 0) - probPoint F w x) *
            ((if y ∈ A then (1 : ℝ) else 0) - probPoint F w y)))
      · exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      rw [← Finset.mul_sum]
      congr 1
      have hpt : ∀ A ∈ F, w A * ((if x ∈ A then (1 : ℝ) else 0) - probPoint F w x) *
          ((if y ∈ A then (1 : ℝ) else 0) - probPoint F w y) =
          (if x ∈ A ∧ y ∈ A then w A else 0) -
          probPoint F w y * (if x ∈ A then w A else 0) -
          probPoint F w x * (if y ∈ A then w A else 0) +
          (probPoint F w x * probPoint F w y) * w A := by
        intro A _; by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy] <;> ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hw_sum]
      change probPair F w x y - probPoint F w y * probPoint F w x -
        probPoint F w x * probPoint F w y + probPoint F w x * probPoint F w y * 1 = _
      ring
    -- Split h^T C h into diagonal + off-diagonal
    have hsplit : ∑ x ∈ U, ∑ y ∈ U, h x * h y * (probPair F w x y - probPoint F w x * probPoint F w y) =
        (∑ x ∈ U, (h x) ^ 2 * (probPoint F w x - (probPoint F w x) ^ 2)) +
        ∑ x ∈ U, ∑ y ∈ U.erase x, h x * h y * (probPair F w x y - probPoint F w x * probPoint F w y) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x hx
      rw [← Finset.add_sum_erase U _ hx]
      congr 1
      have hxx : probPair F w x x = probPoint F w x := by unfold probPair probPoint; simp
      rw [hxx]; ring
    have hdiag : ∑ x ∈ U, (h x) ^ 2 * (probPoint F w x - (probPoint F w x) ^ 2) ≤ q * H2 := by
      dsimp only [H2]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro x hx
      have hle : probPoint F w x - (probPoint F w x) ^ 2 ≤ q := by
        have := hq x hx; nlinarith [sq_nonneg (probPoint F w x)]
      nlinarith [sq_nonneg (h x)]
    have hoff : ∑ x ∈ U, ∑ y ∈ U.erase x,
        h x * h y * (probPair F w x y - probPoint F w x * probPoint F w y) ≤
        H2 * Real.sqrt (2 * covEnergy F w) := by
      let P := (U ×ˢ U).filter (fun p => p.1 ≠ p.2)
      have hPsum : ∀ g : α → α → ℝ,
          ∑ x ∈ U, ∑ y ∈ U.erase x, g x y = ∑ p ∈ P, g p.1 p.2 := by
        intro g
        have h1 : ∑ p ∈ P, g p.1 p.2 = ∑ x ∈ U, ∑ y ∈ U, if x ≠ y then g x y else 0 := by
          unfold P
          rw [Finset.sum_filter, Finset.sum_product]
        rw [h1]
        apply Finset.sum_congr rfl; intro x hx
        rw [← Finset.add_sum_erase U (fun y => if x ≠ y then g x y else 0) hx]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        apply Finset.sum_congr rfl; intro y hy
        simp [Ne.symm (Finset.mem_erase.mp hy).1]
      rw [hPsum]
      have hcsP := weighted_cauchy_schwarz P (fun _ => 1)
        (fun p => h p.1 * h p.2) (fun p => probPair F w p.1 p.2 - probPoint F w p.1 * probPoint F w p.2)
        (fun _ _ => zero_le_one)
      simp only [one_mul] at hcsP
      have h1 : ∑ p ∈ P, (h p.1 * h p.2) ^ 2 ≤ H2 ^ 2 := by
        have hsub : P ⊆ U ×ˢ U := Finset.filter_subset _ _
        calc ∑ p ∈ P, (h p.1 * h p.2) ^ 2
            ≤ ∑ p ∈ U ×ˢ U, (h p.1 * h p.2) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
          _ = H2 ^ 2 := by
                rw [Finset.sum_product, sq, Finset.sum_mul]
                apply Finset.sum_congr rfl; intro x _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro y _; ring
      have h2 : ∑ p ∈ P, (probPair F w p.1 p.2 - probPoint F w p.1 * probPoint F w p.2) ^ 2 =
          2 * covEnergy F w := by
        rw [← hPsum (fun x y => (probPair F w x y - probPoint F w x * probPoint F w y) ^ 2)]
        unfold covEnergy; ring
      have hG0 : 0 ≤ 2 * covEnergy F w := by
        rw [← h2]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hsq : (∑ p ∈ P, h p.1 * h p.2 *
          (probPair F w p.1 p.2 - probPoint F w p.1 * probPoint F w p.2)) ^ 2 ≤
          (H2 * Real.sqrt (2 * covEnergy F w)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hG0, ← h2]
        exact hcsP.trans (mul_le_mul_of_nonneg_right h1 (by rw [h2]; exact hG0))
      have hrhs0 : 0 ≤ H2 * Real.sqrt (2 * covEnergy F w) :=
        mul_nonneg hH2_nonneg (Real.sqrt_nonneg _)
      nlinarith
    have hH2_sq : H2 ^ 2 ≤ α_m * (1 - α_m) * (H2 * (q + Real.sqrt (2 * covEnergy F w))) := by
      rw [hquad, hsplit] at hcs
      have hle : (∑ x ∈ U, (h x) ^ 2 * (probPoint F w x - (probPoint F w x) ^ 2)) +
          (∑ x ∈ U, ∑ y ∈ U.erase x, h x * h y * (probPair F w x y - probPoint F w x * probPoint F w y)) ≤
          H2 * (q + Real.sqrt (2 * covEnergy F w)) := by linarith
      exact hcs.trans (mul_le_mul_of_nonneg_left hle (mul_nonneg hα0 (sub_nonneg.mpr hα1)))
    by_cases hH2_zero : H2 = 0
    · rw [hH2_zero]
      exact mul_nonneg (mul_nonneg (add_nonneg hq0 (Real.sqrt_nonneg _)) hα0) (sub_nonneg.mpr hα1)
    · have hH2_pos : 0 < H2 := lt_of_le_of_ne hH2_nonneg (Ne.symm hH2_zero)
      nlinarith
  nlinarith

/-- **Equation (4) (Coarse restriction inequality):**
Under `M ≤ 1` and `V ≤ M`, `I_H ≤ α^2 + α (q + √(2 q))`. -/
lemma restriction_bound_coarse {F H : Finset (Finset α)} {w : Finset α → ℝ} {q : ℝ}
    (hHF : H ⊆ F) (hw_nonneg : ∀ A ∈ F, 0 ≤ w A) (hw_sum : ∑ A ∈ F, w A = 1)
    (hM : meanOverlap F w ≤ 1) (hV : varOverlap F w ≤ meanOverlap F w)
    (hq : ∀ x ∈ ground F, probPoint F w x ≤ q) (hq0 : 0 ≤ q) :
    interMass H w ≤ (mass H w) ^ 2 + mass H w * (q + Real.sqrt (2 * q)) := by
  have hrest := restriction_bound hHF hw_nonneg hw_sum hq hq0
  have hD := cov_energy_le hw_nonneg hw_sum hM hV hq hq0
  set α_m := mass H w
  have hα0 : 0 ≤ α_m := Finset.sum_nonneg (fun A hA => hw_nonneg A (hHF hA))
  have hα1 : α_m ≤ 1 := by
    rw [← hw_sum]; exact Finset.sum_le_sum_of_subset_of_nonneg hHF (fun A hA _ => hw_nonneg A hA)
  have hVa0 : 0 ≤ varRowScore F w :=
    Finset.sum_nonneg (fun A hA => mul_nonneg (hw_nonneg A hA) (sq_nonneg _))
  have hG0 : 0 ≤ covEnergy F w := by
    unfold covEnergy
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hsqrt1 : 2 * α_m * Real.sqrt (varRowScore F w * α_m * (1 - α_m)) =
      (2 * α_m * Real.sqrt (α_m * (1 - α_m))) * Real.sqrt (varRowScore F w) := by
    have : varRowScore F w * α_m * (1 - α_m) = (α_m * (1 - α_m)) * varRowScore F w := by ring
    rw [this, Real.sqrt_mul (mul_nonneg hα0 (sub_nonneg.mpr hα1))]; ring
  have hsqrt2 : Real.sqrt (2 * covEnergy F w) * α_m * (1 - α_m) =
      (α_m * (1 - α_m) * Real.sqrt 2) * Real.sqrt (covEnergy F w) := by
    rw [Real.sqrt_mul zero_le_two]; ring
  have hcs := two_term_cs_sqrt
    (a := 2 * α_m * Real.sqrt (α_m * (1 - α_m)))
    (b := α_m * (1 - α_m) * Real.sqrt 2) hVa0 hG0
  have hcoeff : (2 * α_m * Real.sqrt (α_m * (1 - α_m))) ^ 2 +
      (α_m * (1 - α_m) * Real.sqrt 2) ^ 2 = 2 * α_m ^ 2 * (1 - α_m ^ 2) := by
    have h1 : (Real.sqrt (α_m * (1 - α_m))) ^ 2 = α_m * (1 - α_m) :=
      Real.sq_sqrt (mul_nonneg hα0 (sub_nonneg.mpr hα1))
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    calc (2 * α_m * Real.sqrt (α_m * (1 - α_m))) ^ 2 + (α_m * (1 - α_m) * Real.sqrt 2) ^ 2
        = 4 * α_m ^ 2 * (Real.sqrt (α_m * (1 - α_m))) ^ 2 +
          α_m ^ 2 * (1 - α_m) ^ 2 * (Real.sqrt 2) ^ 2 := by ring
      _ = 4 * α_m ^ 2 * (α_m * (1 - α_m)) + α_m ^ 2 * (1 - α_m) ^ 2 * 2 := by rw [h1, h2]
      _ = 2 * α_m ^ 2 * (1 - α_m ^ 2) := by ring
  have hroot_le : Real.sqrt (((2 * α_m * Real.sqrt (α_m * (1 - α_m))) ^ 2 +
      (α_m * (1 - α_m) * Real.sqrt 2) ^ 2) * (varRowScore F w + covEnergy F w)) ≤
      α_m * Real.sqrt (2 * q) := by
    rw [hcoeff]
    have hinside : 2 * α_m ^ 2 * (1 - α_m ^ 2) * (varRowScore F w + covEnergy F w) ≤
        α_m ^ 2 * (2 * q) := by
      have h1 : 2 * α_m ^ 2 * (1 - α_m ^ 2) ≤ 2 * α_m ^ 2 := by nlinarith [sq_nonneg α_m]
      have h2 : 0 ≤ 2 * α_m ^ 2 * (1 - α_m ^ 2) := by nlinarith [sq_nonneg α_m]
      nlinarith
    calc Real.sqrt (2 * α_m ^ 2 * (1 - α_m ^ 2) * (varRowScore F w + covEnergy F w))
        ≤ Real.sqrt (α_m ^ 2 * (2 * q)) := Real.sqrt_le_sqrt hinside
      _ = Real.sqrt (α_m ^ 2) * Real.sqrt (2 * q) := Real.sqrt_mul (sq_nonneg α_m) _
      _ = α_m * Real.sqrt (2 * q) := by rw [Real.sqrt_sq hα0]
  have hq_le : q * α_m * (1 - α_m) ≤ q * α_m := by nlinarith [mul_nonneg hq0 hα0]
  have hM_le : meanOverlap F w * α_m ^ 2 ≤ α_m ^ 2 := by nlinarith [sq_nonneg α_m]
  linarith

/-! ### Part 3: Main Theorems (Theorem 1, Proposition 2, Theorem 3) -/

/-- Threshold constant `q_r^*` from Proposition 2. -/
noncomputable def qStar (r : ℕ) : ℝ :=
  if r = 3 then 1 / 288 else (1 / (4 * ((r : ℝ) - 1))) ^ (2 * r - 2) / 8

omit [DecidableEq α] in
/-- Weighted averaging: if `∑_{A ∈ H} w A * g A ≥ t * ∑_{A ∈ H} w A` and `∑ w > 0`,
some `A ∈ H` satisfies `g A ≥ t`. -/
lemma exists_ge_of_weighted_avg {H : Finset (Finset α)} {w g : Finset α → ℝ} {t : ℝ}
    (hw : ∀ A ∈ H, 0 ≤ w A) (hpos : 0 < ∑ A ∈ H, w A)
    (hge : t * (∑ A ∈ H, w A) ≤ ∑ A ∈ H, w A * g A) :
    ∃ A ∈ H, t ≤ g A := by
  by_contra hall
  push Not at hall
  have hlt : ∑ A ∈ H, w A * g A < ∑ A ∈ H, w A * t := by
    obtain ⟨A₀, hA₀H, hwA₀⟩ : ∃ A₀ ∈ H, 0 < w A₀ := by
      have h0 : (∑ _A ∈ H, (0 : ℝ)) < ∑ A ∈ H, w A := by simpa using hpos
      exact Finset.exists_lt_of_sum_lt h0
    apply Finset.sum_lt_sum
    · intro A hA; exact mul_le_mul_of_nonneg_left (le_of_lt (hall A hA)) (hw A hA)
    · exact ⟨A₀, hA₀H, mul_lt_mul_of_pos_left (hall A₀ hA₀H) hwA₀⟩
  rw [← Finset.sum_mul] at hlt
  linarith

/-- **Theorem 1 (Three petals):**
If every member has size at least `2`, `F` has no `3`-sunflower of core size `≤ 1`,
`M ≤ 1`, and `V ≤ M`, then no uniform upper bound `q ≤ 1/288` on point probabilities can hold. -/
theorem frequent_point_three_bound {F : Finset (Finset α)} {w : Finset α → ℝ} {q : ℝ}
    (hw_nonneg : ∀ A ∈ F, 0 ≤ w A) (hw_sum : ∑ A ∈ F, w A = 1)
    (hsize : ∀ A ∈ F, 2 ≤ A.card) (hsf : SmallCoreSunflowerFree 3 1 F)
    (hM : meanOverlap F w ≤ 1) (hV : varOverlap F w ≤ meanOverlap F w)
    (hq : ∀ x ∈ ground F, probPoint F w x ≤ q) :
    (1 / 288 : ℝ) < q := by
  -- Ground set is nonempty, so q ≥ 0
  have hFne : F.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty; simp at hw_sum
  have hq0 : 0 ≤ q := by
    obtain ⟨A, hAF⟩ := hFne
    have hAne : A.Nonempty := Finset.card_pos.mp (by have := hsize A hAF; omega)
    obtain ⟨x, hxA⟩ := hAne
    have hxU : x ∈ ground F := subset_ground hAF hxA
    have hp0 : 0 ≤ probPoint F w x :=
      Finset.sum_nonneg (fun B hB => by split_ifs; exact hw_nonneg B hB; exact le_rfl)
    exact hp0.trans (hq x hxU)
  -- Disjointness mass on all of F is ≥ 1 - (3/4) M ≥ 1/4
  have hdisjF : (1 / 4 : ℝ) ≤ disjMass F w := by
    have hloc := local_disjoint_lower_bound (r := 3) (by omega) (Finset.Subset.refl F)
      hw_nonneg hsize hsf
    have hmassF : mass F w = 1 := hw_sum
    have hc3 : (2 * ((3 : ℕ) : ℝ) - 3) / (2 * ((3 : ℕ) : ℝ) - 2) = 3 / 4 := by norm_num
    rw [hmassF, hc3] at hloc
    change (1 / 4 : ℝ) ≤ disjMass F w
    have : meanOverlap F w = interMass F w := rfl
    linarith
  -- Pick A₀ ∈ F whose disjoint neighborhood H has mass α ≥ 1/4
  have hdisj_rewrite : disjMass F w =
      ∑ A ∈ F, w A * (∑ B ∈ F.filter (fun B => Disjoint A B), w B) := by
    unfold disjMass
    apply Finset.sum_congr rfl; intro A _
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro B _; split_ifs <;> ring
  obtain ⟨A₀, hA₀F, hα_ge⟩ := exists_ge_of_weighted_avg hw_nonneg (by rw [hw_sum]; norm_num)
    (show (1 / 4 : ℝ) * (∑ A ∈ F, w A) ≤
      ∑ A ∈ F, w A * (∑ B ∈ F.filter (fun B => Disjoint A B), w B) by
      rw [hw_sum, mul_one, ← hdisj_rewrite]; exact hdisjF)
  let H := F.filter (fun B => Disjoint A₀ B)
  have hHF : H ⊆ F := Finset.filter_subset _ _
  set α_m := mass H w
  have hα_ge' : (1 / 4 : ℝ) ≤ α_m := hα_ge
  have hα_pos : 0 < α_m := by linarith
  have hα_le1 : α_m ≤ 1 := by
    rw [← hw_sum]; exact Finset.sum_le_sum_of_subset_of_nonneg hHF (fun A hA _ => hw_nonneg A hA)
  -- H is intersecting (disjMass H w = 0)
  have hH_disj : disjMass H w = 0 := by
    unfold disjMass
    apply Finset.sum_eq_zero; intro A hA
    apply Finset.sum_eq_zero; intro B hB
    by_cases hAB : Disjoint A B
    · exfalso
      have hAF : A ∈ F := hHF hA
      have hBF : B ∈ F := hHF hB
      have hA0A : Disjoint A₀ A := (Finset.mem_filter.mp hA).2
      have hA0B : Disjoint A₀ B := (Finset.mem_filter.mp hB).2
      have hne0A : A₀ ≠ A := fun heq => by
        subst heq; have h2 := hsize A₀ hA₀F
        have h0 : A₀ = ∅ := by simpa using Finset.disjoint_iff_inter_eq_empty.mp hA0A
        rw [h0] at h2; simp at h2
      have hne0B : A₀ ≠ B := fun heq => by
        subst heq; have h2 := hsize A₀ hA₀F
        have h0 : A₀ = ∅ := by simpa using Finset.disjoint_iff_inter_eq_empty.mp hA0B
        rw [h0] at h2; simp at h2
      have hneAB : A ≠ B := fun heq => by
        subst heq; have h2 := hsize A hAF
        have h0 : A = ∅ := by simpa using Finset.disjoint_iff_inter_eq_empty.mp hAB
        rw [h0] at h2; simp at h2
      let S : Finset (Finset α) := {A₀, A, B}
      have hSF : S ⊆ F := by
        intro X hX
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl | rfl <;> assumption
      have hScard : S.card = 3 := by
        simp [S, hne0A, hne0B, hneAB]
      apply hsf S hSF hScard
      refine ⟨∅, by simp, fun X hX Y hY hXY => ?_⟩
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
      · exact absurd rfl hXY
      · exact Finset.disjoint_iff_inter_eq_empty.mp hA0A
      · exact Finset.disjoint_iff_inter_eq_empty.mp hA0B
      · exact Finset.disjoint_iff_inter_eq_empty.mp hA0A.symm
      · exact absurd rfl hXY
      · exact Finset.disjoint_iff_inter_eq_empty.mp hAB
      · exact Finset.disjoint_iff_inter_eq_empty.mp hA0B.symm
      · exact Finset.disjoint_iff_inter_eq_empty.mp hAB.symm
      · exact absurd rfl hXY
    · simp [hAB]
  -- Local inequality on H gives I_H ≥ (4/3) α^2
  have hIH_lb : (4 / 3 : ℝ) * α_m ^ 2 ≤ interMass H w := by
    have hloc := local_disjoint_lower_bound (r := 3) (by omega) hHF hw_nonneg hsize hsf
    have hc3 : (2 * ((3 : ℕ) : ℝ) - 3) / (2 * ((3 : ℕ) : ℝ) - 2) = 3 / 4 := by norm_num
    rw [hH_disj, hc3] at hloc
    linarith
  -- Restriction bound on H divided by α^2
  have hrest := restriction_bound hHF hw_nonneg hw_sum hq hq0
  have hD := cov_energy_le hw_nonneg hw_sum hM hV hq hq0
  have hVa0 : 0 ≤ varRowScore F w :=
    Finset.sum_nonneg (fun A hA => mul_nonneg (hw_nonneg A hA) (sq_nonneg _))
  have hG0 : 0 ≤ covEnergy F w := by
    unfold covEnergy
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hratio : (1 - α_m) / α_m ≤ 3 := by
    rw [div_le_iff₀ hα_pos]; linarith
  have h13 : (1 / 3 : ℝ) ≤ 3 * q + 2 * Real.sqrt (3 * varRowScore F w) + 3 * Real.sqrt (2 * covEnergy F w) := by
    have hdiv : (4 / 3 : ℝ) ≤ meanOverlap F w +
        2 * Real.sqrt (varRowScore F w * ((1 - α_m) / α_m)) +
        (q + Real.sqrt (2 * covEnergy F w)) * ((1 - α_m) / α_m) := by
      have hcomb : (4 / 3 : ℝ) * α_m ^ 2 ≤
          meanOverlap F w * α_m ^ 2 +
          2 * α_m * Real.sqrt (varRowScore F w * α_m * (1 - α_m)) +
          (q + Real.sqrt (2 * covEnergy F w)) * α_m * (1 - α_m) := hIH_lb.trans hrest
      have hαne : α_m ≠ 0 := ne_of_gt hα_pos
      have hsqrt_div : Real.sqrt (varRowScore F w * α_m * (1 - α_m)) / α_m =
          Real.sqrt (varRowScore F w * ((1 - α_m) / α_m)) := by
        have hnonneg : 0 ≤ varRowScore F w * α_m * (1 - α_m) :=
          mul_nonneg (mul_nonneg hVa0 (le_of_lt hα_pos)) (sub_nonneg.mpr hα_le1)
        have h1 : Real.sqrt (varRowScore F w * α_m * (1 - α_m)) / Real.sqrt (α_m ^ 2) =
            Real.sqrt (varRowScore F w * α_m * (1 - α_m) / α_m ^ 2) :=
          (Real.sqrt_div hnonneg (α_m ^ 2)).symm
        rw [Real.sqrt_sq (le_of_lt hα_pos)] at h1
        rw [h1]
        congr 1; field_simp [hαne]
      have hdiv2 := div_le_div_of_nonneg_right hcomb (sq_nonneg α_m)
      have hL : (4 / 3 : ℝ) * α_m ^ 2 / α_m ^ 2 = 4 / 3 := by field_simp [hαne]
      have hR : (meanOverlap F w * α_m ^ 2 +
          2 * α_m * Real.sqrt (varRowScore F w * α_m * (1 - α_m)) +
          (q + Real.sqrt (2 * covEnergy F w)) * α_m * (1 - α_m)) / α_m ^ 2 =
          meanOverlap F w + 2 * (Real.sqrt (varRowScore F w * α_m * (1 - α_m)) / α_m) +
          (q + Real.sqrt (2 * covEnergy F w)) * ((1 - α_m) / α_m) := by
        field_simp [hαne]
      rw [hL, hR, hsqrt_div] at hdiv2
      exact hdiv2
    have hs1 : Real.sqrt (varRowScore F w * ((1 - α_m) / α_m)) ≤ Real.sqrt (3 * varRowScore F w) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hs2 : (q + Real.sqrt (2 * covEnergy F w)) * ((1 - α_m) / α_m) ≤
        (q + Real.sqrt (2 * covEnergy F w)) * 3 :=
      mul_le_mul_of_nonneg_left hratio (add_nonneg hq0 (Real.sqrt_nonneg _))
    linarith
  have hcs30 : 2 * Real.sqrt (3 * varRowScore F w) + 3 * Real.sqrt (2 * covEnergy F w) ≤
      Real.sqrt (30 * q) := by
    have h1 : 2 * Real.sqrt (3 * varRowScore F w) = (2 * Real.sqrt 3) * Real.sqrt (varRowScore F w) := by
      rw [Real.sqrt_mul (by norm_num)]; ring
    have h2 : 3 * Real.sqrt (2 * covEnergy F w) = (3 * Real.sqrt 2) * Real.sqrt (covEnergy F w) := by
      rw [Real.sqrt_mul zero_le_two]; ring
    rw [h1, h2]
    have hcs := two_term_cs_sqrt (a := 2 * Real.sqrt 3) (b := 3 * Real.sqrt 2) hVa0 hG0
    have h30 : (2 * Real.sqrt 3) ^ 2 + (3 * Real.sqrt 2) ^ 2 = 30 := by
      have s3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have s2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (2 * Real.sqrt 3) ^ 2 + (3 * Real.sqrt 2) ^ 2
          = 4 * (Real.sqrt 3) ^ 2 + 9 * (Real.sqrt 2) ^ 2 := by ring
        _ = 4 * 3 + 9 * 2 := by rw [s3, s2]
        _ = 30 := by norm_num
    rw [h30] at hcs
    exact hcs.trans (Real.sqrt_le_sqrt (by linarith))
  -- Contradict q ≤ 1/288: (1/3 - 3/288)^2 = 8649/82944 > 8640/82944 = 30/288
  by_contra hqle
  push Not at hqle
  have hsub : (1 / 3 : ℝ) - 3 * q ≤ Real.sqrt (30 * q) := by linarith
  have hpos_lhs : (0 : ℝ) < (1 / 3 : ℝ) - 3 * q := by linarith
  have hsq : ((1 / 3 : ℝ) - 3 * q) ^ 2 ≤ 30 * q := by
    have := mul_self_le_mul_self (le_of_lt hpos_lhs) hsub
    rw [← sq, ← sq, Real.sq_sqrt (by linarith)] at this
    exact this
  nlinarith

/-- **Proposition 2 (Any fixed number of petals `r ≥ 3`):**
Under `M ≤ 1` and `V ≤ M`, every uniform upper bound `q` on point probabilities satisfies
`q > q_r^*`. -/
theorem frequent_point_general_bound {r : ℕ} {F : Finset (Finset α)} {w : Finset α → ℝ} {q : ℝ}
    (hr : 3 ≤ r) (hw_nonneg : ∀ A ∈ F, 0 ≤ w A) (hw_sum : ∑ A ∈ F, w A = 1)
    (hsize : ∀ A ∈ F, 2 ≤ A.card) (hsf : SmallCoreSunflowerFree r 1 F)
    (hM : meanOverlap F w ≤ 1) (hV : varOverlap F w ≤ meanOverlap F w)
    (hq : ∀ x ∈ ground F, probPoint F w x ≤ q) :
    qStar r < q := by
  by_cases hr3 : r = 3
  · subst hr3
    simp only [qStar, ↓reduceIte]
    exact frequent_point_three_bound hw_nonneg hw_sum hsize hsf hM hV hq
  · have hr4 : 4 ≤ r := by omega
    simp only [qStar, hr3, ↓reduceIte]
    have hFne : F.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty; simp at hw_sum
    have hq0 : 0 ≤ q := by
      obtain ⟨A, hAF⟩ := hFne
      have hAne : A.Nonempty := Finset.card_pos.mp (by have := hsize A hAF; omega)
      obtain ⟨x, hxA⟩ := hAne
      have hxU : x ∈ ground F := subset_ground hAF hxA
      have hp0 : 0 ≤ probPoint F w x :=
        Finset.sum_nonneg (fun B hB => by split_ifs; exact hw_nonneg B hB; exact le_rfl)
      exact hp0.trans (hq x hxU)
    set β : ℝ := 1 / (4 * ((r : ℝ) - 1))
    have hr1pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
      linarith
    have hβpos : 0 < β := by positivity
    have hβle1 : β ≤ 1 := by
      dsimp only [β]
      rw [div_le_one (by positivity)]
      have : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
      linarith
    by_contra hqle
    push Not at hqle
    -- Show η = q + √(2q) ≤ β^(r - 1)
    set η : ℝ := q + Real.sqrt (2 * q)
    have hη_le : η ≤ β ^ (r - 1) := by
      have hpow_le : β ^ (2 * r - 2) ≤ β ^ (r - 1) :=
        pow_le_pow_of_le_one (le_of_lt hβpos) hβle1 (by omega)
      have h2q : 2 * q ≤ (β ^ (r - 1) / 2) ^ 2 := by
        have h2exp : (β ^ (r - 1)) ^ 2 = β ^ (2 * r - 2) := by
          rw [← pow_mul]; congr 1; omega
        calc 2 * q ≤ 2 * (β ^ (2 * r - 2) / 8) := by linarith
          _ = β ^ (2 * r - 2) / 4 := by ring
          _ = (β ^ (r - 1)) ^ 2 / 4 := by rw [h2exp]
          _ = (β ^ (r - 1) / 2) ^ 2 := by ring
      have hsqrt : Real.sqrt (2 * q) ≤ β ^ (r - 1) / 2 := by
        calc Real.sqrt (2 * q) ≤ Real.sqrt ((β ^ (r - 1) / 2) ^ 2) := Real.sqrt_le_sqrt h2q
          _ = β ^ (r - 1) / 2 := Real.sqrt_sq (by positivity)
      have hβr0 : 0 ≤ β ^ (r - 1) := pow_nonneg (le_of_lt hβpos) _
      dsimp only [η]; linarith
    -- For any H ⊆ F with mass α ≥ β^(r - 2), e_H ≥ β * α^2
    have hr4R : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
    have hstep : ∀ H ⊆ F, β ^ (r - 2) ≤ mass H w → β * (mass H w) ^ 2 ≤ disjMass H w := by
      intro H hHF hαge
      have hloc := local_disjoint_lower_bound (by omega) hHF hw_nonneg hsize hsf
      have hcoarse := restriction_bound_coarse hHF hw_nonneg hw_sum hM hV hq hq0
      set cr : ℝ := (2 * (r : ℝ) - 3) / (2 * (r : ℝ) - 2)
      have hcr1 : cr ≤ 1 := by
        dsimp only [cr]; rw [div_le_one (by linarith)]; linarith
      have hcr0 : 0 ≤ cr := by
        dsimp only [cr]; exact div_nonneg (by linarith) (by linarith)
      have h1sub : 1 - cr = 2 * β := by
        dsimp only [cr, β]
        have h1 : 2 * (r : ℝ) - 2 ≠ 0 := by linarith
        have h2 : 4 * ((r : ℝ) - 1) ≠ 0 := by linarith
        field_simp [h1, h2]; ring
      have hα0 : 0 ≤ mass H w := Finset.sum_nonneg (fun A hA => hw_nonneg A (hHF hA))
      have hη0 : 0 ≤ η := add_nonneg hq0 (Real.sqrt_nonneg _)
      have hcr_IH : cr * interMass H w ≤ cr * (mass H w) ^ 2 + mass H w * η := by
        have hmul := mul_le_mul_of_nonneg_left hcoarse hcr0
        have : cr * (mass H w * η) ≤ 1 * (mass H w * η) :=
          mul_le_mul_of_nonneg_right hcr1 (mul_nonneg hα0 hη0)
        linarith
      have hη_le_βα : η ≤ β * mass H w := by
        have hpow : β ^ (r - 1) = β * β ^ (r - 2) := by
          have : r - 1 = (r - 2) + 1 := by omega
          rw [this, pow_succ, mul_comm]
        calc η ≤ β ^ (r - 1) := hη_le
          _ = β * β ^ (r - 2) := hpow
          _ ≤ β * mass H w := mul_le_mul_of_nonneg_left hαge (le_of_lt hβpos)
      have hη_mul : mass H w * η ≤ β * (mass H w) ^ 2 := by nlinarith
      have hkey : (mass H w) ^ 2 - cr * (mass H w) ^ 2 = 2 * β * (mass H w) ^ 2 := by
        rw [← h1sub]; ring
      linarith
    -- Inductively build j pairwise disjoint sets and a residual subfamily H of mass ≥ β^j
    have hind : ∀ j : ℕ, j ≤ r - 1 →
        ∃ (S H : Finset (Finset α)), S ⊆ F ∧ H ⊆ F ∧ S.card = j ∧
          (∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) ∧
          (∀ A ∈ S, ∀ B ∈ H, Disjoint A B) ∧
          β ^ j ≤ mass H w := by
      intro j
      induction j with
      | zero =>
          intro _
          refine ⟨∅, F, Finset.empty_subset _, Finset.Subset.refl _, rfl, by simp, by simp, ?_⟩
          simp [mass, hw_sum]
      | succ j ih =>
          intro hj
          obtain ⟨S, H, hSF, hHF, hScard, hSdisj, hSHdisj, hHmass⟩ := ih (by omega)
          have hβj_ge : β ^ (r - 2) ≤ β ^ j :=
            pow_le_pow_of_le_one (le_of_lt hβpos) hβle1 (by omega)
          have hαge : β ^ (r - 2) ≤ mass H w := hβj_ge.trans hHmass
          have heH := hstep H hHF hαge
          have hdisj_rw : disjMass H w =
              ∑ A ∈ H, w A * (∑ B ∈ H.filter (fun B => Disjoint A B), w B) := by
            unfold disjMass
            apply Finset.sum_congr rfl; intro A _
            rw [Finset.sum_filter, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro B _; split_ifs <;> ring
          have hHpos : 0 < mass H w := lt_of_lt_of_le (pow_pos hβpos _) hHmass
          have havg : (β * mass H w) * (∑ A ∈ H, w A) ≤
              ∑ A ∈ H, w A * (∑ B ∈ H.filter (fun B => Disjoint A B), w B) := by
            rw [← hdisj_rw]
            change β * mass H w * mass H w ≤ disjMass H w
            rw [mul_assoc, ← sq]; exact heH
          obtain ⟨A, hAH, hAnbr⟩ := exists_ge_of_weighted_avg
            (fun X hX => hw_nonneg X (hHF hX)) hHpos havg
          have hAnotS : A ∉ S := fun hAS => by
            have hd := hSHdisj A hAS A hAH
            have h2 := hsize A (hHF hAH)
            have h0 : A = ∅ := by simpa using Finset.disjoint_iff_inter_eq_empty.mp hd
            rw [h0] at h2; simp at h2
          let H' := H.filter (fun B => Disjoint A B)
          refine ⟨insert A S, H', Finset.insert_subset (hHF hAH) hSF,
            (Finset.filter_subset _ _).trans hHF, ?_, ?_, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hAnotS, hScard]
          · intro X hX Y hY hXY
            rcases Finset.mem_insert.mp hX with rfl | hXS
            · rcases Finset.mem_insert.mp hY with rfl | hYS
              · exact absurd rfl hXY
              · exact (hSHdisj Y hYS X hAH).symm
            · rcases Finset.mem_insert.mp hY with rfl | hYS
              · exact hSHdisj X hXS Y hAH
              · exact hSdisj X hXS Y hYS hXY
          · intro X hX B hB
            have hBH : B ∈ H := (Finset.mem_filter.mp hB).1
            rcases Finset.mem_insert.mp hX with rfl | hXS
            · exact (Finset.mem_filter.mp hB).2
            · exact hSHdisj X hXS B hBH
          · calc β ^ (j + 1) = β * β ^ j := by rw [pow_succ, mul_comm]
              _ ≤ β * mass H w := mul_le_mul_of_nonneg_left hHmass (le_of_lt hβpos)
              _ ≤ mass H' w := hAnbr
    -- Extract r pairwise disjoint sets, contradicting SmallCoreSunflowerFree r 1 F
    obtain ⟨S, H, hSF, hHF, hScard, hSdisj, hSHdisj, hHmass⟩ := hind (r - 1) le_rfl
    have hHne : H.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      have : β ^ (r - 1) ≤ 0 := by simpa [mass] using hHmass
      linarith [pow_pos hβpos (r - 1)]
    obtain ⟨A_r, hArH⟩ := hHne
    have hArnotS : A_r ∉ S := fun hArS => by
      have hd := hSHdisj A_r hArS A_r hArH
      have h2 := hsize A_r (hHF hArH)
      have h0 : A_r = ∅ := by simpa using Finset.disjoint_iff_inter_eq_empty.mp hd
      rw [h0] at h2; simp at h2
    apply hsf (insert A_r S) (Finset.insert_subset (hHF hArH) hSF)
    · rw [Finset.card_insert_of_notMem hArnotS, hScard]; omega
    · refine ⟨∅, by simp, fun X hX Y hY hXY => ?_⟩
      apply Finset.disjoint_iff_inter_eq_empty.mp
      rcases Finset.mem_insert.mp hX with rfl | hXS
      · rcases Finset.mem_insert.mp hY with rfl | hYS
        · exact absurd rfl hXY
        · exact (hSHdisj Y hYS X hArH).symm
      · rcases Finset.mem_insert.mp hY with rfl | hYS
        · exact hSHdisj X hXS Y hArH
        · exact hSdisj X hXS Y hYS hXY

/-- Existential form of Theorem 1: there is a ground point `x` with `p_x > 1/288`. -/
theorem exists_frequent_point_three {F : Finset (Finset α)} {w : Finset α → ℝ}
    (hw_nonneg : ∀ A ∈ F, 0 ≤ w A) (hw_sum : ∑ A ∈ F, w A = 1)
    (hsize : ∀ A ∈ F, 2 ≤ A.card) (hsf : SmallCoreSunflowerFree 3 1 F)
    (hM : meanOverlap F w ≤ 1) (hV : varOverlap F w ≤ meanOverlap F w) :
    ∃ x ∈ ground F, (1 / 288 : ℝ) < probPoint F w x := by
  by_contra hno
  push Not at hno
  have hlt := frequent_point_three_bound hw_nonneg hw_sum hsize hsf hM hV hno
  linarith

/-- Existential form of Proposition 2: for every `r ≥ 3`, there is a point `x` with `p_x > q_r^*`. -/
theorem exists_frequent_point_general {r : ℕ} {F : Finset (Finset α)} {w : Finset α → ℝ}
    (hr : 3 ≤ r) (hw_nonneg : ∀ A ∈ F, 0 ≤ w A) (hw_sum : ∑ A ∈ F, w A = 1)
    (hsize : ∀ A ∈ F, 2 ≤ A.card) (hsf : SmallCoreSunflowerFree r 1 F)
    (hM : meanOverlap F w ≤ 1) (hV : varOverlap F w ≤ meanOverlap F w) :
    ∃ x ∈ ground F, qStar r < probPoint F w x := by
  by_contra hno
  push Not at hno
  have hlt := frequent_point_general_bound hr hw_nonneg hw_sum hsize hsf hM hV hno
  linarith

/-! ### Part 4: Theorem 3 (Maximal-Core Reduction from Missing Theorem E) -/

/-- A family `G` has a `κ`-spread uniform law if `Pr(T ⊆ A) ≤ κ^{-|T|}` for every finite `T`. -/
def IsUniformSpread (κ : ℝ) (G : Finset (Finset α)) : Prop :=
  ∀ T : Finset α, ((G.filter (fun A => T ⊆ A)).card : ℝ) * κ ^ T.card ≤ (G.card : ℝ)

/-- **Theorem 3 (Exact consequence of Missing Theorem E):**
If for fixed `r ≥ 3` and constants `κ > r - 1`, `B ≥ 1` with `B / κ ≤ q_r^*`, every
`m`-uniform (`m ≥ 2`) `r`-sunflower-free `κ`-spread family `G` admits a probability law `ν ≤ B μ`
with `M(ν) ≤ 1` and `V(ν) ≤ M(ν)`, then every `k`-uniform (`k ≥ 1`) `r`-sunflower-free family `F`
satisfies `|F| ≤ κ^k`. -/
theorem sunflower_bound_of_missing_theorem_E {r k : ℕ} {κ B : ℝ} {F : Finset (Finset α)}
    (hr : 3 ≤ r) (_hk : 1 ≤ k)
    (hκ : ((r : ℝ) - 1) < κ) (hBK : B / κ ≤ qStar r)
    (hE : ∀ (m : ℕ), 2 ≤ m → ∀ (G : Finset (Finset α)),
      G.Nonempty → Uniform m G → SunflowerFree r G → IsUniformSpread κ G →
      ∃ ν : Finset α → ℝ,
        (∀ A ∈ G, 0 ≤ ν A) ∧ (∑ A ∈ G, ν A = 1) ∧
        (∀ A ∈ G, ν A ≤ B / (G.card : ℝ)) ∧
        meanOverlap G ν ≤ 1 ∧ varOverlap G ν ≤ meanOverlap G ν)
    (hunif : Uniform k F) (hsf : SunflowerFree r F) :
    (F.card : ℝ) ≤ κ ^ k := by
  have hκpos : 0 < κ := by
    have : (2 : ℝ) ≤ (r : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    linarith
  by_contra hgt
  push Not at hgt
  have hFne : F.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    have : (0 : ℝ) < κ ^ k := pow_pos hκpos k
    simp at hgt; linarith
  -- Maximize score(C) = |{A ∈ F | C ⊆ A}| * κ^|C| over feasible cores C
  let Cores := (ground F).powerset.filter (fun C => ∃ A ∈ F, C ⊆ A)
  have hempty_in : (∅ : Finset α) ∈ Cores := by
    obtain ⟨A, hAF⟩ := hFne
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ⟨A, hAF, Finset.empty_subset _⟩⟩
  let score (C : Finset α) : ℝ := ((F.filter (fun A => C ⊆ A)).card : ℝ) * κ ^ C.card
  obtain ⟨C₀, hC₀mem, hC₀max⟩ := Finset.exists_max_image Cores score ⟨∅, hempty_in⟩
  have hscore_empty : score ∅ = (F.card : ℝ) := by simp [score]
  have hscore_gt : κ ^ k < score C₀ := by
    calc κ ^ k < (F.card : ℝ) := hgt
      _ = score ∅ := hscore_empty.symm
      _ ≤ score C₀ := hC₀max ∅ hempty_in
  obtain ⟨A₀, hA₀F, hC₀A₀⟩ := (Finset.mem_filter.mp hC₀mem).2
  have hC₀le : C₀.card ≤ k := by
    calc C₀.card ≤ A₀.card := Finset.card_le_card hC₀A₀
      _ = k := hunif A₀ hA₀F
  have hC₀lt : C₀.card < k := by
    by_contra hge
    have heq : C₀.card = k := by omega
    have hfilt_le : (F.filter (fun A => C₀ ⊆ A)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro A₁ hA₁ A₂ hA₂
      simp only [Finset.mem_filter] at hA₁ hA₂
      have h1 : A₁ = C₀ := (Finset.eq_of_subset_of_card_le hA₁.2 (by rw [hunif A₁ hA₁.1, heq])).symm
      have h2 : A₂ = C₀ := (Finset.eq_of_subset_of_card_le hA₂.2 (by rw [hunif A₂ hA₂.1, heq])).symm
      rw [h1, h2]
    have hsc_le : score C₀ ≤ κ ^ k := by
      dsimp only [score]; rw [heq]
      have : ((F.filter (fun A => C₀ ⊆ A)).card : ℝ) ≤ 1 := by exact_mod_cast hfilt_le
      nlinarith [pow_pos hκpos k]
    linarith
  -- Construct residual link G = {A \ C₀ | A ∈ F, C₀ ⊆ A} of rank m = k - |C₀| ≥ 1
  let F₀ := F.filter (fun A => C₀ ⊆ A)
  let G := F₀.image (fun A => A \ C₀)
  set m : ℕ := k - C₀.card
  have hm1 : 1 ≤ m := by omega
  have hGcard : G.card = F₀.card := by
    apply Finset.card_image_of_injOn
    intro A₁ hA₁ A₂ hA₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, F₀, Finset.mem_filter] at hA₁ hA₂
    rw [← Finset.sdiff_union_of_subset hA₁.2, ← Finset.sdiff_union_of_subset hA₂.2, heq]
  have hGcard_gt : κ ^ m < (G.card : ℝ) := by
    have hpow : κ ^ k = κ ^ m * κ ^ C₀.card := by
      rw [← pow_add]; congr 1; omega
    have h1 : κ ^ m * κ ^ C₀.card < (G.card : ℝ) * κ ^ C₀.card := by
      rw [hGcard, ← hpow]; exact hscore_gt
    exact lt_of_mul_lt_mul_right h1 (le_of_lt (pow_pos hκpos C₀.card))
  have hGne : G.Nonempty := by
    apply Finset.card_pos.mp
    have : (0 : ℝ) < (G.card : ℝ) := (pow_pos hκpos m).trans hGcard_gt
    exact_mod_cast this
  have hGunif : Uniform m G := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨A, hAF₀, rfl⟩
    simp only [F₀, Finset.mem_filter] at hAF₀
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAF₀.2, hunif A hAF₀.1]
  have hGsf : SunflowerFree r G := by
    intro S hSG hScard ⟨K, hK⟩
    have hdisj : ∀ B ∈ S, Disjoint B C₀ := by
      intro B hBS
      rcases Finset.mem_image.mp (hSG hBS) with ⟨A, _, rfl⟩
      exact Finset.sdiff_disjoint
    let S' := S.image (fun B => B ∪ C₀)
    have hS'sub : S' ⊆ F := by
      intro A' hA'
      rcases Finset.mem_image.mp hA' with ⟨B, hBS, rfl⟩
      rcases Finset.mem_image.mp (hSG hBS) with ⟨A, hAF₀, rfl⟩
      simp only [F₀, Finset.mem_filter] at hAF₀
      rw [Finset.sdiff_union_of_subset hAF₀.2]
      exact hAF₀.1
    have hS'card : S'.card = r := by
      rw [← hScard]
      apply Finset.card_image_of_injOn
      intro B₁ hB₁ B₂ hB₂ heq
      dsimp only at heq
      have h1 := Finset.union_sdiff_cancel_right (hdisj B₁ hB₁)
      have h2 := Finset.union_sdiff_cancel_right (hdisj B₂ hB₂)
      rw [← h1, ← h2, heq]
    apply hsf S' hS'sub hS'card
    refine ⟨K ∪ C₀, fun A₁ hA₁ A₂ hA₂ hne => ?_⟩
    rcases Finset.mem_image.mp hA₁ with ⟨B₁, hB₁, rfl⟩
    rcases Finset.mem_image.mp hA₂ with ⟨B₂, hB₂, rfl⟩
    have hBne : B₁ ≠ B₂ := fun h => hne (by rw [h])
    have hint : (B₁ ∪ C₀) ∩ (B₂ ∪ C₀) = (B₁ ∩ B₂) ∪ C₀ := by
      ext z; simp; tauto
    rw [hint, hK B₁ hB₁ B₂ hB₂ hBne]
  have hGspread : IsUniformSpread κ G := by
    intro T
    by_cases hT0 : (G.filter (fun B => T ⊆ B)).card = 0
    · rw [hT0]; simp
    · obtain ⟨B₀, hB₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hT0)
      simp only [Finset.mem_filter] at hB₀
      rcases Finset.mem_image.mp hB₀.1 with ⟨A₁, hA₁F₀, rfl⟩
      simp only [F₀, Finset.mem_filter] at hA₁F₀
      have hdisjT : Disjoint T C₀ :=
        Finset.disjoint_of_subset_left hB₀.2 Finset.sdiff_disjoint
      have hCT_sub : C₀ ∪ T ⊆ A₁ :=
        Finset.union_subset hA₁F₀.2 (hB₀.2.trans Finset.sdiff_subset)
      have hCT_core : C₀ ∪ T ∈ Cores :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hCT_sub.trans (subset_ground hA₁F₀.1)),
          ⟨A₁, hA₁F₀.1, hCT_sub⟩⟩
      have hfilt_eq : (G.filter (fun B => T ⊆ B)).card = (F.filter (fun A => C₀ ∪ T ⊆ A)).card := by
        have himg : G.filter (fun B => T ⊆ B) = (F.filter (fun A => C₀ ∪ T ⊆ A)).image (fun A => A \ C₀) := by
          ext B
          simp only [G, F₀, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨A, ⟨hAF, hC₀A⟩, rfl⟩, hTB⟩
            exact ⟨A, ⟨hAF, Finset.union_subset hC₀A (hTB.trans Finset.sdiff_subset)⟩, rfl⟩
          · rintro ⟨A, ⟨hAF, hCTA⟩, rfl⟩
            have hC₀A : C₀ ⊆ A := Finset.subset_union_left.trans hCTA
            have hTA : T ⊆ A := Finset.subset_union_right.trans hCTA
            refine ⟨⟨A, ⟨hAF, hC₀A⟩, rfl⟩, ?_⟩
            intro x hxT
            exact Finset.mem_sdiff.mpr ⟨hTA hxT, Finset.disjoint_left.mp hdisjT hxT⟩
        rw [himg]
        apply Finset.card_image_of_injOn
        intro A₁' hA₁' A₂' hA₂' heq
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hA₁' hA₂'
        have h1 : C₀ ⊆ A₁' := Finset.subset_union_left.trans hA₁'.2
        have h2 : C₀ ⊆ A₂' := Finset.subset_union_left.trans hA₂'.2
        rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
      have hmax := hC₀max (C₀ ∪ T) hCT_core
      dsimp only [score] at hmax
      rw [Finset.card_union_of_disjoint hdisjT.symm, pow_add, ← hfilt_eq, ← hGcard] at hmax
      have hmul : ((G.filter (fun B => T ⊆ B)).card : ℝ) * κ ^ T.card * κ ^ C₀.card ≤
          (G.card : ℝ) * κ ^ C₀.card := by linarith
      exact le_of_mul_le_mul_right hmul (pow_pos hκpos C₀.card)
  -- Split on residual rank m = 1 vs m ≥ 2
  by_cases hm_one : m = 1
  · rw [hm_one] at hGcard_gt hGunif
    have hGr : r ≤ G.card := by
      have : ((r : ℝ) - 1) < (G.card : ℝ) := by
        calc ((r : ℝ) - 1) < κ := hκ
          _ = κ ^ 1 := (pow_one κ).symm
          _ < (G.card : ℝ) := hGcard_gt
      have h1 : ((r - 1 : ℕ) : ℝ) < (G.card : ℝ) := by
        rw [Nat.cast_sub (by omega)]; simpa using this
      have h2 : r - 1 < G.card := by exact_mod_cast h1
      omega
    obtain ⟨S, hSG, hScard⟩ := Finset.exists_subset_card_eq hGr
    apply hGsf S hSG hScard
    apply isSunflower_of_pairwiseDisjoint
    intro A hA B hB hAB
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hGunif A (hSG hA))
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (hGunif B (hSG hB))
    have hab : a ≠ b := fun h => hAB (by rw [h])
    simp [hab]
  · have hm2 : 2 ≤ m := by omega
    obtain ⟨ν, hν0, hν1, hνdom, hνM, hνV⟩ := hE m hm2 G hGne hGunif hGsf hGspread
    have hGsize : ∀ B ∈ G, 2 ≤ B.card := fun B hB => by rw [hGunif B hB]; exact hm2
    have hGscsf : SmallCoreSunflowerFree r 1 G :=
      fun S hS hScard ⟨K, _, hK⟩ => hGsf S hS hScard ⟨K, hK⟩
    obtain ⟨x, hxU, hxgt⟩ := exists_frequent_point_general hr hν0 hν1 hGsize hGscsf hνM hνV
    have hpx_le : probPoint G ν x ≤ qStar r := by
      have h1 : probPoint G ν x ≤ ((G.filter (fun B => x ∈ B)).card : ℝ) * (B / (G.card : ℝ)) := by
        unfold probPoint
        rw [← Finset.sum_filter]
        calc ∑ B ∈ G.filter (fun B => x ∈ B), ν B
            ≤ ∑ _B ∈ G.filter (fun B => x ∈ B), (B / (G.card : ℝ)) :=
                Finset.sum_le_sum (fun A hA => hνdom A (Finset.mem_filter.mp hA).1)
          _ = ((G.filter (fun B => x ∈ B)).card : ℝ) * (B / (G.card : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      have hsp := hGspread {x}
      have hfilt : G.filter (fun B => ({x} : Finset α) ⊆ B) = G.filter (fun B => x ∈ B) := by
        ext B; simp
      rw [hfilt, Finset.card_singleton, pow_one] at hsp
      have hGpos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hGne.card_pos
      have hB0 : 0 ≤ B := by
        obtain ⟨A, hAG⟩ := hGne
        have hsum_le : (1 : ℝ) ≤ (G.card : ℝ) * (B / (G.card : ℝ)) := by
          rw [← hν1]
          calc ∑ A ∈ G, ν A ≤ ∑ _A ∈ G, (B / (G.card : ℝ)) := Finset.sum_le_sum hνdom
            _ = (G.card : ℝ) * (B / (G.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        have hGne0 : (G.card : ℝ) ≠ 0 := ne_of_gt hGpos
        have : (G.card : ℝ) * (B / (G.card : ℝ)) = B := by field_simp [hGne0]
        linarith
      have h2 : ((G.filter (fun B => x ∈ B)).card : ℝ) * (B / (G.card : ℝ)) ≤ B / κ := by
        have hGne0 : (G.card : ℝ) ≠ 0 := ne_of_gt hGpos
        have hdiv : ((G.filter (fun B => x ∈ B)).card : ℝ) / (G.card : ℝ) ≤ 1 / κ := by
          rw [div_le_div_iff₀ hGpos hκpos]; linarith
        calc ((G.filter (fun B => x ∈ B)).card : ℝ) * (B / (G.card : ℝ))
            = (((G.filter (fun B => x ∈ B)).card : ℝ) / (G.card : ℝ)) * B := by ring
          _ ≤ (1 / κ) * B := mul_le_mul_of_nonneg_right hdiv hB0
          _ = B / κ := by ring
      linarith
    linarith

end SunflowerCrownJewels.OverlapMoment
