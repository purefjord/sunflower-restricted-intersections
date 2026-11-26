import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.Log
import Mathlib.Tactic
import SunflowerCrownJewels.Basic

/-!
# Explicit Cubic Cap-Eight Sunflower-Free Family (`M_3(k, 8) = Ω(k^3)`)

Formalizes the binary-field construction from `papers/erdos20_research_record.pdf`
(pp. 25–27, Eq. (18)):

For every finite field `F` of characteristic `2` with `q = |F| ≥ 4`, there is an explicit
`3`-sunflower-free `(6 q - 4)`-uniform family of `q^3` sets with all pairwise intersections
of size at most `8`.

Instantiating with `GaloisField 2 m` (`m ≥ 2`) and privately padding to any rank `k ≥ 20`
yields a `k`-uniform `3`-sunflower-free cap-`8` family of size strictly greater than
`((k + 4) / 12)^3`, i.e., `(k + 4)^3 < 12^3 * |F|`.
-/

namespace SunflowerCrownJewels.CubicCapEight

open Finset

/-- Ground universe for the binary-field cubic cap-8 construction. -/
inductive Ground (F : Type*)
  | lin (i : Fin 3) (x : F) (y : F)
  | quadFin (z : F) (y : F)
  | quadInf (y : F)
  | axisA (b c : F) (pair : Finset F)
  | axisC (a b : F) (pair : Finset F)
  deriving DecidableEq

/-- Row parameter `P = (a, b, c) ∈ F^3`. -/
abbrev Row (F : Type*) := F × F × F

/-! ### Part 1: Characteristic-2 finite field lemmas -/

section CharTwoField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

omit [Fintype F] [DecidableEq F] in
lemma two_eq_zero' : (2 : F) = 0 := CharP.cast_eq_zero F 2

omit [Fintype F] [DecidableEq F] in
lemma add_self' (x : F) : x + x = 0 := by
  have : x + x = (2 : F) * x := by ring
  rw [this, two_eq_zero', zero_mul]

omit [Fintype F] [DecidableEq F] in
lemma neg_eq_self' (x : F) : -x = x := by
  have h : -x + x = x + x := by rw [neg_add_cancel, add_self']
  exact add_right_cancel h

omit [Fintype F] [DecidableEq F] in
lemma sub_eq_add' (x y : F) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self']

omit [Fintype F] [DecidableEq F] in
lemma eq_iff_add_eq_zero (x y : F) : x = y ↔ x + y = 0 := by
  constructor
  · rintro rfl; exact add_self' x
  · intro h
    have : x = x + (y + y) := by rw [add_self', add_zero]
    rw [← add_assoc, h, zero_add] at this
    exact this

omit [Fintype F] [DecidableEq F] in
lemma add_sq' (x y : F) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have : (x + y) ^ 2 = x ^ 2 + (2 : F) * (x * y) + y ^ 2 := by ring
  rw [this, two_eq_zero', zero_mul, add_zero]

omit [Fintype F] [DecidableEq F] in
lemma sq_injective' : Function.Injective (fun x : F => x ^ 2) := by
  intro x y hxy
  dsimp only at hxy
  rw [eq_iff_add_eq_zero]
  have hsq : (x + y) ^ 2 = 0 := by
    rw [add_sq', hxy, add_self']
  exact (mul_eq_zero.mp (by rw [← sq]; exact hsq)).elim id id

omit [DecidableEq F] in
lemma sq_surjective' : Function.Surjective (fun x : F => x ^ 2) :=
  (Finite.injective_iff_bijective.mp sq_injective').2

omit [CharP F 2] in
/-- Any nonzero quadratic `p x^2 + q x + r = 0` over a field has at most `2` roots. -/
lemma card_roots_quadratic_le_two (p q r : F) (hne : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    ((Finset.univ : Finset F).filter (fun x => p * x ^ 2 + q * x + r = 0)).card ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ ((Finset.univ : Finset F).filter (fun x => p * x ^ 2 + q * x + r = 0)).card := by omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge3
  -- Extract 3 distinct roots x₁, x₂, x₃
  obtain ⟨x₁, hx₁S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hS1 : (S.erase x₁).card = 2 := by rw [Finset.card_erase_of_mem hx₁S, hScard]
  obtain ⟨x₂, hx₂S1⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase x₁).card)
  have hS2 : ((S.erase x₁).erase x₂).card = 1 := by rw [Finset.card_erase_of_mem hx₂S1, hS1]
  obtain ⟨x₃, hx₃S2⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase x₁).erase x₂).card)
  have hx₂₁ : x₂ ≠ x₁ := (Finset.mem_erase.mp hx₂S1).1
  have hx₂S : x₂ ∈ S := (Finset.mem_erase.mp hx₂S1).2
  have hx₃₂ : x₃ ≠ x₂ := (Finset.mem_erase.mp hx₃S2).1
  have hx₃S1 : x₃ ∈ S.erase x₁ := (Finset.mem_erase.mp hx₃S2).2
  have hx₃₁ : x₃ ≠ x₁ := (Finset.mem_erase.mp hx₃S1).1
  have hx₃S : x₃ ∈ S := (Finset.mem_erase.mp hx₃S1).2
  have hr1 : p * x₁ ^ 2 + q * x₁ + r = 0 := (Finset.mem_filter.mp (hSsub hx₁S)).2
  have hr2 : p * x₂ ^ 2 + q * x₂ + r = 0 := (Finset.mem_filter.mp (hSsub hx₂S)).2
  have hr3 : p * x₃ ^ 2 + q * x₃ + r = 0 := (Finset.mem_filter.mp (hSsub hx₃S)).2
  have hd12 : (x₁ - x₂) * (p * (x₁ + x₂) + q) = 0 := by
    calc (x₁ - x₂) * (p * (x₁ + x₂) + q)
        = (p * x₁ ^ 2 + q * x₁ + r) - (p * x₂ ^ 2 + q * x₂ + r) := by ring
      _ = 0 - 0 := by rw [hr1, hr2]
      _ = 0 := sub_self 0
  have hd13 : (x₁ - x₃) * (p * (x₁ + x₃) + q) = 0 := by
    calc (x₁ - x₃) * (p * (x₁ + x₃) + q)
        = (p * x₁ ^ 2 + q * x₁ + r) - (p * x₃ ^ 2 + q * x₃ + r) := by ring
      _ = 0 - 0 := by rw [hr1, hr3]
      _ = 0 := sub_self 0
  have h12 : p * (x₁ + x₂) + q = 0 :=
    (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr hx₂₁.symm)
  have h13 : p * (x₁ + x₃) + q = 0 :=
    (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr hx₃₁.symm)
  have hp0 : p = 0 := by
    have h23 : p * (x₂ - x₃) = 0 := by
      calc p * (x₂ - x₃) = (p * (x₁ + x₂) + q) - (p * (x₁ + x₃) + q) := by ring
        _ = 0 - 0 := by rw [h12, h13]
        _ = 0 := sub_self 0
    exact (mul_eq_zero.mp h23).resolve_right (sub_ne_zero.mpr hx₃₂.symm)
  have hq0 : q = 0 := by rw [hp0, zero_mul, zero_add] at h12; exact h12
  have hr0 : r = 0 := by rw [hp0, hq0] at hr1; simpa using hr1
  rcases hne with h | h | h
  · exact h hp0
  · exact h hq0
  · exact h hr0

omit [CharP F 2] in
/-- Any nonzero linear equation `q x + r = 0` (`q ≠ 0`) has at most `1` root. -/
lemma card_roots_linear_le_one (q r : F) (hq : q ≠ 0) :
    ((Finset.univ : Finset F).filter (fun x => q * x + r = 0)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x₁ hx₁ x₂ hx₂
  have h1 : q * x₁ + r = 0 := (Finset.mem_filter.mp hx₁).2
  have h2 : q * x₂ + r = 0 := (Finset.mem_filter.mp hx₂).2
  have hdiff : q * (x₁ - x₂) = 0 := by
    calc q * (x₁ - x₂) = (q * x₁ + r) - (q * x₂ + r) := by ring
      _ = 0 := by rw [h1, h2, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hq)

/-- Index-2 additive subgroup pigeonhole lemma in characteristic 2:
if `H` is closed under addition with `|F| ≤ 2 * |H|` and `x + y + z = 0`,
then at least one of `x, y, z` belongs to `H`. -/
lemma mem_of_sum_eq_zero_index_two (H : Finset F)
    (hadd : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H)
    (hidx : Fintype.card F ≤ 2 * H.card)
    {x y z : F} (hsum : x + y + z = 0) :
    x ∈ H ∨ y ∈ H ∨ z ∈ H := by
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hx, hy, hz⟩
  let xH := H.image (fun h => x + h)
  have hxH_card : xH.card = H.card :=
    Finset.card_image_of_injective H (fun a b hab => add_left_cancel hab)
  have hdisj : Disjoint H xH := by
    rw [Finset.disjoint_left]
    intro a haH haxH
    rcases Finset.mem_image.mp haxH with ⟨b, hbH, rfl⟩
    have hx_eq : x = (x + b) + b := by rw [add_assoc, add_self', add_zero]
    rw [hx_eq] at hx
    exact hx (hadd (x + b) haH b hbH)
  have hunion_eq : H ∪ xH = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hle : (H ∪ xH).card ≤ Fintype.card F := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hxH_card] at hle ⊢
    omega
  have hy_mem : y ∈ xH := by
    have : y ∈ H ∪ xH := by rw [hunion_eq]; exact Finset.mem_univ y
    exact (Finset.mem_union.mp this).resolve_left hy
  have hz_mem : z ∈ xH := by
    have : z ∈ H ∪ xH := by rw [hunion_eq]; exact Finset.mem_univ z
    exact (Finset.mem_union.mp this).resolve_left hz
  rcases Finset.mem_image.mp hy_mem with ⟨h₁, hh₁, rfl⟩
  rcases Finset.mem_image.mp hz_mem with ⟨h₂, hh₂, rfl⟩
  have hx_eq : x = h₁ + h₂ := by
    rw [eq_iff_add_eq_zero]
    calc x + (h₁ + h₂) = (x + x) + (x + (h₁ + h₂)) := by rw [add_self', zero_add]
      _ = x + (x + h₁) + (x + h₂) := by ring
      _ = 0 := hsum
  rw [hx_eq] at hx
  exact hx (hadd h₁ hh₁ h₂ hh₂)

/-- The Artin–Schreier image `H_α = {u + α u^2 | u ∈ F}` is an additive subgroup
of index at most `2` (`|F| ≤ 2 * |H_α|`). -/
lemma image_artinSchreier_props (α : F) :
    let H := (Finset.univ : Finset F).image (fun u => u + α * u ^ 2)
    (∀ a ∈ H, ∀ b ∈ H, a + b ∈ H) ∧ Fintype.card F ≤ 2 * H.card := by
  intro H
  have hadd : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H := by
    intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨v, _, rfl⟩
    refine Finset.mem_image.mpr ⟨u + v, Finset.mem_univ _, ?_⟩
    rw [add_sq']; ring
  have hidx : Fintype.card F ≤ 2 * H.card := by
    have hfib : ∀ y ∈ H, ((Finset.univ : Finset F).filter (fun u => u + α * u ^ 2 = y)).card ≤ 2 := by
      intro y _
      have hfilt : (Finset.univ : Finset F).filter (fun u => u + α * u ^ 2 = y) =
          (Finset.univ : Finset F).filter (fun u => α * u ^ 2 + 1 * u + y = 0) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [eq_iff_add_eq_zero]
        constructor <;> intro h <;> (convert h using 1; ring)
      rw [hfilt]
      exact card_roots_quadratic_le_two α 1 y (Or.inr (Or.inl one_ne_zero))
    have hpart : Fintype.card F =
        ∑ y ∈ H, ((Finset.univ : Finset F).filter (fun u => u + α * u ^ 2 = y)).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (fun u _ => Finset.mem_image_of_mem _ (Finset.mem_univ u))
    calc Fintype.card F
        = ∑ y ∈ H, ((Finset.univ : Finset F).filter (fun u => u + α * u ^ 2 = y)).card := hpart
      _ ≤ ∑ _y ∈ H, 2 := Finset.sum_le_sum hfib
      _ = 2 * H.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨hadd, hidx⟩

/-- Existence of three distinct nonzero scalars `t₀, t₁, t₂ ∈ F` summing to `0` when `|F| ≥ 4`. -/
lemma exists_three_scalars (hcard : 4 ≤ Fintype.card F) :
    ∃ t : Fin 3 → F, (∀ i, t i ≠ 0) ∧ Function.Injective t ∧ t 0 + t 1 + t 2 = 0 := by
  have hgt : 1 < ((Finset.univ : Finset F).erase 0).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]; omega
  obtain ⟨t0, ht0, t1, ht1, hne⟩ := Finset.one_lt_card.mp hgt
  have ht0_ne : t0 ≠ 0 := (Finset.mem_erase.mp ht0).1
  have ht1_ne : t1 ≠ 0 := (Finset.mem_erase.mp ht1).1
  have ht2_ne : t0 + t1 ≠ 0 := fun h => hne ((eq_iff_add_eq_zero t0 t1).mpr h)
  let t : Fin 3 → F := fun i => match i with
    | ⟨0, _⟩ => t0
    | ⟨1, _⟩ => t1
    | ⟨2, _⟩ => t0 + t1
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ht0_ne
    · exact ht1_ne
    · exact ht2_ne
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [t] at hij <;> try rfl
    · exact absurd hij hne
    · exfalso; apply ht1_ne
      have : t0 + t0 = t0 + (t0 + t1) := by rw [← hij]
      rw [add_self', ← add_assoc, add_self', zero_add] at this
      exact this.symm
    · exact absurd hij.symm hne
    · exfalso; apply ht0_ne
      have : t1 + t1 = t1 + (t0 + t1) := by rw [← hij]
      rw [add_self'] at this
      have hsimp : t1 + (t0 + t1) = t0 := by
        calc t1 + (t0 + t1) = t0 + (t1 + t1) := by ring
          _ = t0 := by rw [add_self', add_zero]
      rw [hsimp] at this; exact this.symm
    · exfalso; apply ht1_ne
      have : t0 + t0 = (t0 + t1) + t0 := by rw [hij]
      rw [add_self'] at this
      have hsimp : (t0 + t1) + t0 = t1 := by
        calc (t0 + t1) + t0 = t1 + (t0 + t0) := by ring
          _ = t1 := by rw [add_self', add_zero]
      rw [hsimp] at this; exact this.symm
    · exfalso; apply ht0_ne
      have : t1 + t1 = (t0 + t1) + t1 := by rw [hij]
      rw [add_self', add_assoc, add_self', add_zero] at this
      exact this.symm
  · change t0 + t1 + (t0 + t1) = 0
    exact add_self' (t0 + t1)

/-! ### Part 2: The Cubic Cap-Eight Family over `F` -/

/-- Linear block evaluation `t_i a x^2 + b x + c`. -/
def linEval (t : Fin 3 → F) (i : Fin 3) (P : Row F) (x : F) : F :=
  t i * P.1 * x ^ 2 + P.2.1 * x + P.2.2

/-- Quadratic block finite evaluation `(a + b^2) z^2 + b z + c^2`. -/
def quadEval (P : Row F) (z : F) : F :=
  (P.1 + P.2.1 ^ 2) * z ^ 2 + P.2.1 * z + P.2.2 ^ 2

/-- The `(6 q - 4)`-element set associated to parameter `P = (a, b, c) ∈ F^3`. -/
def rowSet (t : Fin 3 → F) (P : Row F) : Finset (Ground F) :=
  (((Finset.univ : Finset (Fin 3)) ×ˢ ((Finset.univ : Finset F).erase 0)).image
      (fun p => Ground.lin p.1 p.2 (linEval t p.1 P p.2))) ∪
  (((Finset.univ : Finset F).image (fun z => Ground.quadFin z (quadEval P z))) ∪
  ({Ground.quadInf (P.1 + P.2.1 ^ 2)} ∪
  ((((Finset.univ : Finset F).erase P.1).image
      (fun a' => Ground.axisA P.2.1 P.2.2 {P.1, a'})) ∪
  (((Finset.univ : Finset F).erase P.2.2).image
      (fun c' => Ground.axisC P.1 P.2.1 {P.2.2, c'})))))

/-- The cubic cap-8 family `{rowSet t P | P ∈ F^3}`. -/
def cubicFamily (t : Fin 3 → F) : Finset (Finset (Ground F)) :=
  (Finset.univ : Finset (Row F)).image (rowSet t)

omit [CharP F 2] in
lemma mem_rowSet_lin (t : Fin 3 → F) (P : Row F) (i : Fin 3) (x y : F) :
    Ground.lin i x y ∈ rowSet t P ↔ x ≠ 0 ∧ y = linEval t i P x := by
  simp only [rowSet, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    Finset.mem_erase, Finset.mem_singleton, true_and, and_true, Ground.lin.injEq,
    reduceCtorEq, and_false, exists_false, or_false]
  constructor
  · rintro ⟨⟨i', x'⟩, hx', rfl, rfl, rfl⟩
    exact ⟨hx', rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨i, x⟩, hx, rfl, rfl, rfl⟩

omit [CharP F 2] in
lemma mem_rowSet_quadFin (t : Fin 3 → F) (P : Row F) (z y : F) :
    Ground.quadFin z y ∈ rowSet t P ↔ y = quadEval P z := by
  simp only [rowSet, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    Finset.mem_erase, Finset.mem_singleton, true_and, and_true, Ground.quadFin.injEq,
    reduceCtorEq, and_false, exists_false, or_false, false_or]
  constructor
  · rintro ⟨z', rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨z, rfl, rfl⟩

omit [CharP F 2] in
lemma mem_rowSet_quadInf (t : Fin 3 → F) (P : Row F) (y : F) :
    Ground.quadInf y ∈ rowSet t P ↔ y = P.1 + P.2.1 ^ 2 := by
  simp only [rowSet, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    Finset.mem_erase, Finset.mem_singleton, Ground.quadInf.injEq,
    reduceCtorEq, and_false, exists_false, or_false, false_or]

omit [CharP F 2] in
lemma mem_rowSet_axisA (t : Fin 3 → F) (P : Row F) (b c : F) (s : Finset F) :
    Ground.axisA b c s ∈ rowSet t P ↔ b = P.2.1 ∧ c = P.2.2 ∧ ∃ a' ≠ P.1, s = {P.1, a'} := by
  simp only [rowSet, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    Finset.mem_erase, Finset.mem_singleton, and_true, Ground.axisA.injEq,
    reduceCtorEq, and_false, exists_false, or_false, false_or]
  constructor
  · rintro ⟨a', ha', rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, a', ha', rfl⟩
  · rintro ⟨rfl, rfl, a', ha', rfl⟩
    exact ⟨a', ha', rfl, rfl, rfl⟩

omit [CharP F 2] in
lemma mem_rowSet_axisC (t : Fin 3 → F) (P : Row F) (a b : F) (s : Finset F) :
    Ground.axisC a b s ∈ rowSet t P ↔ a = P.1 ∧ b = P.2.1 ∧ ∃ c' ≠ P.2.2, s = {P.2.2, c'} := by
  simp only [rowSet, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    Finset.mem_erase, Finset.mem_singleton, and_true, Ground.axisC.injEq,
    reduceCtorEq, and_false, exists_false, false_or]
  constructor
  · rintro ⟨c', hc', rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, c', hc', rfl⟩
  · rintro ⟨rfl, rfl, c', hc', rfl⟩
    exact ⟨c', hc', rfl, rfl, rfl⟩

omit [CharP F 2] in
lemma card_rowSet (t : Fin 3 → F) (P : Row F) :
    (rowSet t P).card = 6 * Fintype.card F - 4 := by
  let B1 : Finset (Ground F) :=
    ((Finset.univ : Finset (Fin 3)) ×ˢ ((Finset.univ : Finset F).erase 0)).image
      (fun p => Ground.lin p.1 p.2 (linEval t p.1 P p.2))
  let B2 : Finset (Ground F) :=
    (Finset.univ : Finset F).image (fun z => Ground.quadFin z (quadEval P z))
  let B3 : Finset (Ground F) := {Ground.quadInf (P.1 + P.2.1 ^ 2)}
  let B4 : Finset (Ground F) :=
    ((Finset.univ : Finset F).erase P.1).image (fun a' => Ground.axisA P.2.1 P.2.2 {P.1, a'})
  let B5 : Finset (Ground F) :=
    ((Finset.univ : Finset F).erase P.2.2).image (fun c' => Ground.axisC P.1 P.2.1 {P.2.2, c'})
  change (B1 ∪ (B2 ∪ (B3 ∪ (B4 ∪ B5)))).card = 6 * Fintype.card F - 4
  have hd1 : Disjoint B1 (B2 ∪ (B3 ∪ (B4 ∪ B5))) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
    simp [B2, B3, B4, B5, Finset.mem_union, Finset.mem_image] at hz2
  have hd2 : Disjoint B2 (B3 ∪ (B4 ∪ B5)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
    simp [B3, B4, B5, Finset.mem_union, Finset.mem_image] at hz2
  have hd3 : Disjoint B3 (B4 ∪ B5) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rw [Finset.mem_singleton.mp hz1] at hz2
    simp [B4, B5, Finset.mem_union, Finset.mem_image] at hz2
  have hd4 : Disjoint B4 B5 := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
    simp [B5, Finset.mem_image] at hz2
  rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd4]
  have hc1 : B1.card = 3 * (Fintype.card F - 1) := by
    dsimp only [B1]
    rw [Finset.card_image_of_injective _ (fun p₁ p₂ h => by
      injection h with h1 h2 _; exact Prod.ext h1 h2)]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have hc2 : B2.card = Fintype.card F := by
    dsimp only [B2]
    rw [Finset.card_image_of_injective _ (fun z₁ z₂ h => by injection h), Finset.card_univ]
  have hc3 : B3.card = 1 := Finset.card_singleton _
  have hc4 : B4.card = Fintype.card F - 1 := by
    dsimp only [B4]
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ P.1), Finset.card_univ]
    · intro a₁ ha₁ a₂ ha₂ heq
      dsimp only at heq
      injection heq with _ _ hpair
      have ha₁ne : a₁ ≠ P.1 := (Finset.mem_erase.mp (Finset.mem_coe.mp ha₁)).1
      have hmem : a₁ ∈ ({P.1, a₂} : Finset F) := by rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left ha₁ne
  have hc5 : B5.card = Fintype.card F - 1 := by
    dsimp only [B5]
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ P.2.2), Finset.card_univ]
    · intro c₁ hc₁ c₂ hc₂ heq
      dsimp only at heq
      injection heq with _ _ hpair
      have hc₁ne : c₁ ≠ P.2.2 := (Finset.mem_erase.mp (Finset.mem_coe.mp hc₁)).1
      have hmem : c₁ ∈ ({P.2.2, c₂} : Finset F) := by rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hc₁ne
  rw [hc1, hc2, hc3, hc4, hc5]
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  omega

lemma rowSet_injective (t : Fin 3 → F) : Function.Injective (rowSet t) := by
  intro P Q hPQ
  have hinf : P.1 + P.2.1 ^ 2 = Q.1 + Q.2.1 ^ 2 := by
    have hmem : Ground.quadInf (P.1 + P.2.1 ^ 2) ∈ rowSet t Q := by
      rw [← hPQ, mem_rowSet_quadInf]
    exact (mem_rowSet_quadInf t Q _).mp hmem
  have hq0 : quadEval P 0 = quadEval Q 0 := by
    have hmem : Ground.quadFin 0 (quadEval P 0) ∈ rowSet t Q := by
      rw [← hPQ, mem_rowSet_quadFin]
    exact (mem_rowSet_quadFin t Q _ _).mp hmem
  have hq1 : quadEval P 1 = quadEval Q 1 := by
    have hmem : Ground.quadFin 1 (quadEval P 1) ∈ rowSet t Q := by
      rw [← hPQ, mem_rowSet_quadFin]
    exact (mem_rowSet_quadFin t Q _ _).mp hmem
  have hc : P.2.2 = Q.2.2 := by
    unfold quadEval at hq0
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add] at hq0
    exact sq_injective' hq0
  have hb : P.2.1 = Q.2.1 := by
    unfold quadEval at hq1
    simp only [one_pow, mul_one] at hq1
    rw [hinf, hc] at hq1
    exact add_left_cancel (add_right_cancel hq1)
  have ha : P.1 = Q.1 := by
    rw [hb] at hinf
    exact add_right_cancel hinf
  exact Prod.ext ha (Prod.ext hb hc)

lemma card_cubicFamily (t : Fin 3 → F) :
    (cubicFamily t).card = (Fintype.card F) ^ 3 := by
  unfold cubicFamily
  rw [Finset.card_image_of_injective _ (rowSet_injective t), Finset.card_univ]
  simp [Row, Fintype.card_prod, pow_succ, mul_assoc]

omit [CharP F 2] in
lemma uniform_cubicFamily (t : Fin 3 → F) :
    Uniform (6 * Fintype.card F - 4) (cubicFamily t) := by
  intro S hS
  rcases Finset.mem_image.mp hS with ⟨P, _, rfl⟩
  exact card_rowSet t P

/-! ### Part 3: Pair Cap 8 Proof -/

/-- Every pair of distinct rows intersects in at most `8` ground points. -/
lemma pairCap_eight_cubicFamily {t : Fin 3 → F} (ht0 : ∀ i, t i ≠ 0) :
    PairCap 8 (cubicFamily t) := by
  intro S₁ hS₁ S₂ hS₂ hne
  rcases Finset.mem_image.mp hS₁ with ⟨P, _, rfl⟩
  rcases Finset.mem_image.mp hS₂ with ⟨Q, _, rfl⟩
  have hPQ : P ≠ Q := fun h => hne (by rw [h])
  set A : F := P.1 + Q.1
  set B : F := P.2.1 + Q.2.1
  set C : F := P.2.2 + Q.2.2
  have hABC : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 := by
    by_contra h0; push Not at h0
    apply hPQ
    exact Prod.ext ((eq_iff_add_eq_zero _ _).mpr h0.1)
      (Prod.ext ((eq_iff_add_eq_zero _ _).mpr h0.2.1) ((eq_iff_add_eq_zero _ _).mpr h0.2.2))
  -- Split rowSet t P ∩ rowSet t Q into its 5 constructor blocks
  let L_part := ((Finset.univ : Finset (Fin 3)) ×ˢ ((Finset.univ : Finset F).erase 0)).filter
    (fun p => linEval t p.1 P p.2 = linEval t p.1 Q p.2)
  let QF_part := (Finset.univ : Finset F).filter (fun z => quadEval P z = quadEval Q z)
  let QI_part := ({Ground.quadInf (P.1 + P.2.1 ^ 2)} : Finset (Ground F)).filter
    (fun _ => P.1 + P.2.1 ^ 2 = Q.1 + Q.2.1 ^ 2)
  let AA_part := ({Ground.axisA P.2.1 P.2.2 {P.1, Q.1}} : Finset (Ground F)).filter
    (fun _ => B = 0 ∧ C = 0)
  let AC_part := ({Ground.axisC P.1 P.2.1 {P.2.2, Q.2.2}} : Finset (Ground F)).filter
    (fun _ => A = 0 ∧ B = 0)
  have hcover : rowSet t P ∩ rowSet t Q ⊆
      (L_part.image (fun p => Ground.lin p.1 p.2 (linEval t p.1 P p.2))) ∪
      (QF_part.image (fun z => Ground.quadFin z (quadEval P z))) ∪
      QI_part ∪ AA_part ∪ AC_part := by
    intro g hg
    rw [Finset.mem_inter] at hg
    cases g with
    | lin i x y =>
        have hP := (mem_rowSet_lin t P i x y).mp hg.1
        have hQ := (mem_rowSet_lin t Q i x y).mp hg.2
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ ?_)))
        refine Finset.mem_image.mpr ⟨(i, x), Finset.mem_filter.mpr ⟨?_, hP.2.symm.trans hQ.2⟩, by rw [hP.2]⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_erase.mpr ⟨hP.1, Finset.mem_univ x⟩⟩
    | quadFin z y =>
        have hP := (mem_rowSet_quadFin t P z y).mp hg.1
        have hQ := (mem_rowSet_quadFin t Q z y).mp hg.2
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ ?_)))
        exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hP.symm.trans hQ⟩, by rw [hP]⟩
    | quadInf y =>
        have hP := (mem_rowSet_quadInf t P y).mp hg.1
        have hQ := (mem_rowSet_quadInf t Q y).mp hg.2
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        exact Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr (by rw [hP]), hP.symm.trans hQ⟩
    | axisA b c s =>
        have hP := (mem_rowSet_axisA t P b c s).mp hg.1
        have hQ := (mem_rowSet_axisA t Q b c s).mp hg.2
        rcases hP with ⟨rfl, rfl, a₁', ha₁', rfl⟩
        rcases hQ with ⟨hb, hc, a₂', ha₂', hsQ⟩
        have hB0 : B = 0 := (eq_iff_add_eq_zero _ _).mp hb
        have hC0 : C = 0 := (eq_iff_add_eq_zero _ _).mp hc
        have hP1Q1 : P.1 ≠ Q.1 := fun h => hPQ (Prod.ext h (Prod.ext hb hc))
        have hQ1in : Q.1 ∈ ({P.1, a₁'} : Finset F) := by rw [hsQ]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hQ1in
        have ha₁'_eq : a₁' = Q.1 := (hQ1in.resolve_left hP1Q1.symm).symm
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr (by rw [ha₁'_eq]), hB0, hC0⟩
    | axisC a b s =>
        have hP := (mem_rowSet_axisC t P a b s).mp hg.1
        have hQ := (mem_rowSet_axisC t Q a b s).mp hg.2
        rcases hP with ⟨rfl, rfl, c₁', hc₁', rfl⟩
        rcases hQ with ⟨ha, hb, c₂', hc₂', hsQ⟩
        have hA0 : A = 0 := (eq_iff_add_eq_zero _ _).mp ha
        have hB0 : B = 0 := (eq_iff_add_eq_zero _ _).mp hb
        have hP3Q3 : P.2.2 ≠ Q.2.2 := fun h => hPQ (Prod.ext ha (Prod.ext hb h))
        have hQ3in : Q.2.2 ∈ ({P.2.2, c₁'} : Finset F) := by rw [hsQ]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hQ3in
        have hc₁'_eq : c₁' = Q.2.2 := (hQ3in.resolve_left hP3Q3.symm).symm
        refine Finset.mem_union_right _ ?_
        exact Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr (by rw [hc₁'_eq]), hA0, hB0⟩
  have hcard_le : (rowSet t P ∩ rowSet t Q).card ≤
      L_part.card + QF_part.card + QI_part.card + AA_part.card + AC_part.card := by
    let LI := L_part.image (fun p => Ground.lin p.1 p.2 (linEval t p.1 P p.2))
    let QFI := QF_part.image (fun z => Ground.quadFin z (quadEval P z))
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (LI ∪ QFI ∪ QI_part ∪ AA_part) AC_part
    have h3 := Finset.card_union_le (LI ∪ QFI ∪ QI_part) AA_part
    have h4 := Finset.card_union_le (LI ∪ QFI) QI_part
    have h5 := Finset.card_union_le LI QFI
    have h6 : LI.card ≤ L_part.card := Finset.card_image_le
    have h7 : QFI.card ≤ QF_part.card := Finset.card_image_le
    change (rowSet t P ∩ rowSet t Q).card ≤ (LI ∪ QFI ∪ QI_part ∪ AA_part ∪ AC_part).card at h1
    omega
  -- Linear agreement equivalence
  have hlin_iff : ∀ i x, linEval t i P x = linEval t i Q x ↔ t i * A * x ^ 2 + B * x + C = 0 := by
    intro i x
    rw [eq_iff_add_eq_zero]
    unfold linEval
    have hid : (t i * P.1 * x ^ 2 + P.2.1 * x + P.2.2) + (t i * Q.1 * x ^ 2 + Q.2.1 * x + Q.2.2) =
        t i * A * x ^ 2 + B * x + C := by dsimp only [A, B, C]; ring
    rw [hid]
  -- Quadratic agreement equivalence
  have hquad_iff : ∀ z, quadEval P z = quadEval Q z ↔ (A + B ^ 2) * z ^ 2 + B * z + C ^ 2 = 0 := by
    intro z
    rw [eq_iff_add_eq_zero]
    unfold quadEval
    have hBsq : P.2.1 ^ 2 + Q.2.1 ^ 2 = B ^ 2 := by dsimp only [B]; rw [add_sq']
    have hCsq : P.2.2 ^ 2 + Q.2.2 ^ 2 = C ^ 2 := by dsimp only [C]; rw [add_sq']
    have hid : ((P.1 + P.2.1 ^ 2) * z ^ 2 + P.2.1 * z + P.2.2 ^ 2) +
        ((Q.1 + Q.2.1 ^ 2) * z ^ 2 + Q.2.1 * z + Q.2.2 ^ 2) =
        (A + B ^ 2) * z ^ 2 + B * z + C ^ 2 := by
      calc ((P.1 + P.2.1 ^ 2) * z ^ 2 + P.2.1 * z + P.2.2 ^ 2) +
            ((Q.1 + Q.2.1 ^ 2) * z ^ 2 + Q.2.1 * z + Q.2.2 ^ 2)
          = ((P.1 + Q.1) + (P.2.1 ^ 2 + Q.2.1 ^ 2)) * z ^ 2 +
            (P.2.1 + Q.2.1) * z + (P.2.2 ^ 2 + Q.2.2 ^ 2) := by ring
        _ = (A + B ^ 2) * z ^ 2 + B * z + C ^ 2 := by rw [hBsq, hCsq]
    rw [hid]
  have hinf_iff : P.1 + P.2.1 ^ 2 = Q.1 + Q.2.1 ^ 2 ↔ A + B ^ 2 = 0 := by
    rw [eq_iff_add_eq_zero]
    have hBsq : P.2.1 ^ 2 + Q.2.1 ^ 2 = B ^ 2 := by dsimp only [B]; rw [add_sq']
    have hid : (P.1 + P.2.1 ^ 2) + (Q.1 + Q.2.1 ^ 2) = A + B ^ 2 := by
      calc (P.1 + P.2.1 ^ 2) + (Q.1 + Q.2.1 ^ 2) = (P.1 + Q.1) + (P.2.1 ^ 2 + Q.2.1 ^ 2) := by ring
        _ = A + B ^ 2 := by rw [hBsq]
    rw [hid]
  -- Bound QF_part + QI_part ≤ 2
  have hQ_bound : QF_part.card + QI_part.card ≤ 2 := by
    by_cases hAB2 : A + B ^ 2 = 0
    · have hQI : QI_part.card ≤ 1 := (Finset.card_filter_le _ _).trans (by simp)
      have hQF : QF_part.card ≤ 1 := by
        by_cases hB0 : B = 0
        · have hA0 : A = 0 := by rw [hB0, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hAB2; exact hAB2
          have hCne : C ≠ 0 := by rcases hABC with h | h | h; exact absurd hA0 h; exact absurd hB0 h; exact h
          have hemp : QF_part = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro z hz
            have h := (hquad_iff z).mp (Finset.mem_filter.mp hz).2
            rw [hAB2, hB0] at h
            simp only [zero_mul, zero_add] at h
            exact hCne ((mul_eq_zero.mp (by rw [← sq]; exact h)).elim id id)
          rw [hemp]; simp
        · have hsub : QF_part = (Finset.univ : Finset F).filter (fun z => B * z + C ^ 2 = 0) := by
            ext z; simp only [QF_part, Finset.mem_filter, Finset.mem_univ, true_and, hquad_iff, hAB2,
              zero_mul, zero_add]
          rw [hsub]
          exact card_roots_linear_le_one B (C ^ 2) hB0
      omega
    · have hQI : QI_part.card = 0 := by
        have hemp : QI_part = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro g hg
          exact hAB2 (hinf_iff.mp (Finset.mem_filter.mp hg).2)
        rw [hemp]; simp
      have hQF : QF_part.card ≤ 2 := by
        have hsub : QF_part = (Finset.univ : Finset F).filter (fun z => (A + B ^ 2) * z ^ 2 + B * z + C ^ 2 = 0) := by
          ext z; simp only [QF_part, Finset.mem_filter, Finset.mem_univ, true_and, hquad_iff]
        rw [hsub]
        exact card_roots_quadratic_le_two (A + B ^ 2) B (C ^ 2) (Or.inl hAB2)
      omega
  -- Bound L_part ≤ 6 (and = 0 on the a-axis or c-axis)
  have hL_bound : L_part.card ≤ 6 := by
    have hpart : L_part = (Finset.univ : Finset (Fin 3)).biUnion (fun i =>
        (((Finset.univ : Finset F).erase 0).filter (fun x => linEval t i P x = linEval t i Q x)).image
          (fun x => (i, x))) := by
      ext ⟨i, x⟩
      simp only [L_part, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, Finset.mem_erase, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨hx, heq⟩; exact ⟨i, x, ⟨hx, heq⟩, rfl, rfl⟩
      · rintro ⟨i', x', ⟨hx', heq⟩, rfl, rfl⟩; exact ⟨hx', heq⟩
    calc L_part.card
        = _ := by rw [hpart]
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin 3)),
            ((((Finset.univ : Finset F).erase 0).filter
              (fun x => linEval t i P x = linEval t i Q x)).image (fun x => (i, x))).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin 3)), 2 := by
            apply Finset.sum_le_sum; intro i _
            calc _ ≤ (((Finset.univ : Finset F).erase 0).filter
                      (fun x => linEval t i P x = linEval t i Q x)).card := Finset.card_image_le
              _ ≤ ((Finset.univ : Finset F).filter (fun x => t i * A * x ^ 2 + B * x + C = 0)).card := by
                    apply Finset.card_le_card; intro x hx
                    rw [Finset.mem_filter] at hx ⊢
                    exact ⟨Finset.mem_univ x, (hlin_iff i x).mp hx.2⟩
              _ ≤ 2 := card_roots_quadratic_le_two (t i * A) B C (by
                    rcases hABC with hA | hB | hC
                    · exact Or.inl (mul_ne_zero (ht0 i) hA)
                    · exact Or.inr (Or.inl hB)
                    · exact Or.inr (Or.inr hC))
      _ = 6 := by simp
  -- Handle axis cases vs generic case
  by_cases haxisA : B = 0 ∧ C = 0
  · have hL0 : L_part.card = 0 := by
      have hemp : L_part = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ⟨i, x⟩ hp
        simp only [L_part, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          Finset.mem_erase, true_and, and_true, hlin_iff] at hp
        rw [haxisA.1, haxisA.2] at hp
        simp only [zero_mul, add_zero] at hp
        have hAne : A ≠ 0 := by
          rcases hABC with h | h | h; exact h; exact absurd haxisA.1 h; exact absurd haxisA.2 h
        exact absurd (mul_eq_zero.mp hp.2) (not_or.mpr ⟨mul_ne_zero (ht0 i) hAne, pow_ne_zero 2 hp.1⟩)
      rw [hemp]; simp
    have hAA : AA_part.card ≤ 1 := (Finset.card_filter_le _ _).trans (by simp)
    have hAC : AC_part.card ≤ 1 := (Finset.card_filter_le _ _).trans (by simp)
    omega
  · by_cases haxisC : A = 0 ∧ B = 0
    · have hL0 : L_part.card = 0 := by
        have hemp : L_part = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro ⟨i, x⟩ hp
          simp only [L_part, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            Finset.mem_erase, true_and, and_true, hlin_iff] at hp
          rw [haxisC.1, haxisC.2] at hp
          simp only [mul_zero, zero_mul, zero_add] at hp
          have hCne : C ≠ 0 := by
            rcases hABC with h | h | h; exact absurd haxisC.1 h; exact absurd haxisC.2 h; exact h
          exact hCne hp.2
        rw [hemp]; simp
      have hAA : AA_part.card ≤ 1 := (Finset.card_filter_le _ _).trans (by simp)
      have hAC : AC_part.card ≤ 1 := (Finset.card_filter_le _ _).trans (by simp)
      omega
    · have hAA0 : AA_part.card = 0 := by
        have hemp : AA_part = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro g hg
          exact haxisA (Finset.mem_filter.mp hg).2
        rw [hemp]; simp
      have hAC0 : AC_part.card = 0 := by
        have hemp : AC_part = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro g hg
          exact haxisC (Finset.mem_filter.mp hg).2
        rw [hemp]; simp
      omega

/-! ### Part 4: 3-Sunflower-Freeness Proof -/

/-- Step A helper: any difference `(A, B, C)` with at least two nonzero coordinates
has at least two distinct linear positions `(i₁, x₁) ≠ (i₂, x₂)` (`x₁, x₂ ≠ 0`)
where `t_i A x^2 + B x + C = 0`. -/
lemma exists_two_lin_roots {t : Fin 3 → F}
    (ht0 : ∀ i, t i ≠ 0) (htsum : t 0 + t 1 + t 2 = 0)
    {A B C : F} (h2 : (A ≠ 0 ∧ B ≠ 0) ∨ (A ≠ 0 ∧ C ≠ 0) ∨ (B ≠ 0 ∧ C ≠ 0)) :
    ∃ (i₁ i₂ : Fin 3) (x₁ x₂ : F),
      x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ (i₁, x₁) ≠ (i₂, x₂) ∧
      t i₁ * A * x₁ ^ 2 + B * x₁ + C = 0 ∧
      t i₂ * A * x₂ ^ 2 + B * x₂ + C = 0 := by
  by_cases hA : A = 0
  · -- A = 0, so B ≠ 0 and C ≠ 0
    have hB : B ≠ 0 := by rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [exact absurd hA h; exact absurd hA h; exact h]
    have hC : C ≠ 0 := by rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> [exact absurd hA h; exact absurd hA h; exact h]
    refine ⟨0, 1, C / B, C / B, div_ne_zero hC hB, div_ne_zero hC hB, by simp, ?_, ?_⟩ <;>
    · rw [hA, mul_zero, zero_mul, zero_add]
      have : B * (C / B) = C := mul_div_cancel₀ C hB
      rw [this]; exact add_self' C
  · by_cases hB : B = 0
    · -- A ≠ 0, B = 0, so C ≠ 0
      have hC : C ≠ 0 := by rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [exact absurd hB h; exact h; exact absurd hB h]
      obtain ⟨x₀, hx₀⟩ := sq_surjective' (C / (t 0 * A))
      obtain ⟨x₁, hx₁⟩ := sq_surjective' (C / (t 1 * A))
      dsimp only at hx₀ hx₁
      have hx₀ne : x₀ ≠ 0 := fun h => by
        rw [h, zero_pow (by norm_num : 2 ≠ 0)] at hx₀
        exact div_ne_zero hC (mul_ne_zero (ht0 0) hA) hx₀.symm
      have hx₁ne : x₁ ≠ 0 := fun h => by
        rw [h, zero_pow (by norm_num : 2 ≠ 0)] at hx₁
        exact div_ne_zero hC (mul_ne_zero (ht0 1) hA) hx₁.symm
      refine ⟨0, 1, x₀, x₁, hx₀ne, hx₁ne, by simp, ?_, ?_⟩
      · rw [hB, zero_mul, add_zero, hx₀, mul_div_cancel₀ C (mul_ne_zero (ht0 0) hA)]
        exact add_self' C
      · rw [hB, zero_mul, add_zero, hx₁, mul_div_cancel₀ C (mul_ne_zero (ht0 1) hA)]
        exact add_self' C
    · by_cases hC : C = 0
      · -- A ≠ 0, B ≠ 0, C = 0
        let x₀ := B / (t 0 * A)
        let x₁ := B / (t 1 * A)
        refine ⟨0, 1, x₀, x₁, div_ne_zero hB (mul_ne_zero (ht0 0) hA),
          div_ne_zero hB (mul_ne_zero (ht0 1) hA), by simp, ?_, ?_⟩
        · rw [hC, add_zero]
          have h1 : t 0 * A * x₀ ^ 2 = B * x₀ := by
            dsimp only [x₀]; field_simp [ht0 0, hA]
          rw [h1]; exact add_self' _
        · rw [hC, add_zero]
          have h1 : t 1 * A * x₁ ^ 2 = B * x₁ := by
            dsimp only [x₁]; field_simp [ht0 1, hA]
          rw [h1]; exact add_self' _
      · -- Generic case: A ≠ 0, B ≠ 0, C ≠ 0 — use index-2 subgroup H_1 = {u + u^2}
        obtain ⟨hadd, hidx⟩ := image_artinSchreier_props (F := F) 1
        set H := (Finset.univ : Finset F).image (fun u => u + 1 * u ^ 2)
        have hsum0 : t 0 * A * C / B ^ 2 + t 1 * A * C / B ^ 2 + t 2 * A * C / B ^ 2 = 0 := by
          have : t 0 * A * C / B ^ 2 + t 1 * A * C / B ^ 2 + t 2 * A * C / B ^ 2 =
              (t 0 + t 1 + t 2) * (A * C / B ^ 2) := by ring
          rw [this, htsum, zero_mul]
        have hmem := mem_of_sum_eq_zero_index_two H hadd hidx hsum0
        obtain ⟨i, hiH⟩ : ∃ i : Fin 3, t i * A * C / B ^ 2 ∈ H := by
          rcases hmem with h0 | h1 | h2
          · exact ⟨0, h0⟩
          · exact ⟨1, h1⟩
          · exact ⟨2, h2⟩
        rcases Finset.mem_image.mp hiH with ⟨u, _, hu⟩
        rw [one_mul] at hu
        have hval_ne : t i * A * C / B ^ 2 ≠ 0 :=
          div_ne_zero (mul_ne_zero (mul_ne_zero (ht0 i) hA) hC) (pow_ne_zero 2 hB)
        have hu0 : u ≠ 0 := fun h => by rw [h] at hu; simp at hu; exact hval_ne hu.symm
        have hu1 : u + 1 ≠ 0 := fun h => by
          have hu_eq : u = 1 := (eq_iff_add_eq_zero u 1).mpr h
          rw [hu_eq, one_pow, add_self'] at hu
          exact hval_ne hu.symm
        let x₁ := B * u / (t i * A)
        let x₂ := B * (u + 1) / (t i * A)
        have hx₁_ne : x₁ ≠ 0 := div_ne_zero (mul_ne_zero hB hu0) (mul_ne_zero (ht0 i) hA)
        have hx₂_ne : x₂ ≠ 0 := div_ne_zero (mul_ne_zero hB hu1) (mul_ne_zero (ht0 i) hA)
        have hx12 : x₁ ≠ x₂ := by
          intro heq
          have hmul : B * u = B * (u + 1) := by
            have := congrArg (· * (t i * A)) heq
            simpa [x₁, x₂, div_mul_cancel₀ _ (mul_ne_zero (ht0 i) hA)] using this
          have hu_eq : u = u + 1 := mul_left_cancel₀ hB hmul
          have h10 : (1 : F) = 0 := by
            have : u + u = u + (u + 1) := by rw [← hu_eq]
            rw [add_self', ← add_assoc, add_self', zero_add] at this
            exact this.symm
          exact one_ne_zero h10
        have hroot : ∀ v : F, v + v ^ 2 = t i * A * C / B ^ 2 →
            t i * A * (B * v / (t i * A)) ^ 2 + B * (B * v / (t i * A)) + C = 0 := by
          intro v hv
          have htiA : t i * A ≠ 0 := mul_ne_zero (ht0 i) hA
          have hB2 : B ^ 2 ≠ 0 := pow_ne_zero 2 hB
          have h1 : t i * A * (B * v / (t i * A)) ^ 2 + B * (B * v / (t i * A)) =
              (B ^ 2 / (t i * A)) * (v + v ^ 2) := by
            field_simp [htiA]; ring
          rw [h1, hv]
          have h2 : B ^ 2 / (t i * A) * (t i * A * C / B ^ 2) = C := by
            field_simp [ht0 i, hA, hB]
          rw [h2]; exact add_self' C
        have hu1_eq : (u + 1) + (u + 1) ^ 2 = t i * A * C / B ^ 2 := by
          rw [add_sq', one_pow]
          calc (u + 1) + (u ^ 2 + 1) = (u + u ^ 2) + (1 + 1) := by ring
            _ = u + u ^ 2 := by rw [add_self', add_zero]
            _ = t i * A * C / B ^ 2 := hu
        exact ⟨i, i, x₁, x₂, hx₁_ne, hx₂_ne, fun h => hx12 (congrArg Prod.snd h),
          hroot u hu, hroot (u + 1) hu1_eq⟩

/-- Step B: No three collinear distinct rows can form a `3`-sunflower. -/
lemma not_sunflower_collinear {t : Fin 3 → F}
    {P₀ : Row F} {A B C : F} (hABC : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0)
    {r₁ r₂ r₃ : F} (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃) :
    let P (r : F) : Row F := (P₀.1 + r * A, P₀.2.1 + r * B, P₀.2.2 + r * C)
    ¬ (rowSet t (P r₁) ∩ rowSet t (P r₂) = rowSet t (P r₁) ∩ rowSet t (P r₃) ∧
       rowSet t (P r₁) ∩ rowSet t (P r₂) = rowSet t (P r₂) ∩ rowSet t (P r₃)) := by
  intro P ⟨h12_13, h12_23⟩
  -- Helper: show a point in row(P r_i) ∩ row(P r_j) \ row(P r_k) gives a contradiction
  have hcontra : ∀ (i j k : F), (i = r₁ ∧ j = r₂ ∧ k = r₃) ∨ (i = r₁ ∧ j = r₃ ∧ k = r₂) ∨
      (i = r₂ ∧ j = r₃ ∧ k = r₁) →
      ∀ g : Ground F, g ∈ rowSet t (P i) → g ∈ rowSet t (P j) → g ∉ rowSet t (P k) → False := by
    intro i j k hperm g hi hj hk
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have : g ∈ rowSet t (P i) ∩ rowSet t (P k) := by
        rw [← h12_13]; exact Finset.mem_inter.mpr ⟨hi, hj⟩
      exact hk (Finset.mem_inter.mp this).2
    · have : g ∈ rowSet t (P i) ∩ rowSet t (P k) := by
        rw [h12_13]; exact Finset.mem_inter.mpr ⟨hi, hj⟩
      exact hk (Finset.mem_inter.mp this).2
    · have : g ∈ rowSet t (P k) ∩ rowSet t (P i) := by
        rw [h12_23]; exact Finset.mem_inter.mpr ⟨hi, hj⟩
      exact hk (Finset.mem_inter.mp this).1
  -- Helper: quadEval difference for collinear points
  have hquad_col : ∀ r s z,
      quadEval (P r) z = quadEval (P s) z ↔
        (r + s) * ((A * z ^ 2 + B * z) + (r + s) * (B * z + C) ^ 2) = 0 := by
    intro r s z
    rw [eq_iff_add_eq_zero]
    unfold quadEval
    dsimp only [P]
    have h1 : (P₀.2.1 + r * B) ^ 2 + (P₀.2.1 + s * B) ^ 2 = (r + s) ^ 2 * B ^ 2 := by
      rw [add_sq', add_sq']
      calc (P₀.2.1 ^ 2 + (r * B) ^ 2) + (P₀.2.1 ^ 2 + (s * B) ^ 2)
          = (P₀.2.1 ^ 2 + P₀.2.1 ^ 2) + (r ^ 2 + s ^ 2) * B ^ 2 := by ring
        _ = (r ^ 2 + s ^ 2) * B ^ 2 := by rw [add_self', zero_add]
        _ = (r + s) ^ 2 * B ^ 2 := by rw [add_sq']
    have h2 : (P₀.2.2 + r * C) ^ 2 + (P₀.2.2 + s * C) ^ 2 = (r + s) ^ 2 * C ^ 2 := by
      rw [add_sq', add_sq']
      calc (P₀.2.2 ^ 2 + (r * C) ^ 2) + (P₀.2.2 ^ 2 + (s * C) ^ 2)
          = (P₀.2.2 ^ 2 + P₀.2.2 ^ 2) + (r ^ 2 + s ^ 2) * C ^ 2 := by ring
        _ = (r ^ 2 + s ^ 2) * C ^ 2 := by rw [add_self', zero_add]
        _ = (r + s) ^ 2 * C ^ 2 := by rw [add_sq']
    have h3 : (B * z + C) ^ 2 = B ^ 2 * z ^ 2 + C ^ 2 := by rw [add_sq']; ring
    have hid :
        ((P₀.1 + r * A + (P₀.2.1 + r * B) ^ 2) * z ^ 2 + (P₀.2.1 + r * B) * z + (P₀.2.2 + r * C) ^ 2) +
        ((P₀.1 + s * A + (P₀.2.1 + s * B) ^ 2) * z ^ 2 + (P₀.2.1 + s * B) * z + (P₀.2.2 + s * C) ^ 2) =
        (r + s) * ((A * z ^ 2 + B * z) + (r + s) * (B * z + C) ^ 2) := by
      calc _ = ((P₀.1 + P₀.1) + (r + s) * A + ((P₀.2.1 + r * B) ^ 2 + (P₀.2.1 + s * B) ^ 2)) * z ^ 2 +
                ((P₀.2.1 + P₀.2.1) + (r + s) * B) * z +
                ((P₀.2.2 + r * C) ^ 2 + (P₀.2.2 + s * C) ^ 2) := by ring
        _ = ((r + s) * A + (r + s) ^ 2 * B ^ 2) * z ^ 2 + (r + s) * B * z + (r + s) ^ 2 * C ^ 2 := by
              rw [add_self', add_self', zero_add, zero_add, h1, h2]
        _ = (r + s) * ((A * z ^ 2 + B * z) + (r + s) * (B ^ 2 * z ^ 2 + C ^ 2)) := by ring
        _ = (r + s) * ((A * z ^ 2 + B * z) + (r + s) * (B * z + C) ^ 2) := by rw [h3]
    rw [hid]
  have hinf_col : ∀ r s,
      (P r).1 + (P r).2.1 ^ 2 = (P s).1 + (P s).2.1 ^ 2 ↔ (r + s) * (A + (r + s) * B ^ 2) = 0 := by
    intro r s
    rw [eq_iff_add_eq_zero]
    dsimp only [P]
    have h1 : (P₀.2.1 + r * B) ^ 2 + (P₀.2.1 + s * B) ^ 2 = (r + s) ^ 2 * B ^ 2 := by
      rw [add_sq', add_sq']
      calc (P₀.2.1 ^ 2 + (r * B) ^ 2) + (P₀.2.1 ^ 2 + (s * B) ^ 2)
          = (P₀.2.1 ^ 2 + P₀.2.1 ^ 2) + (r ^ 2 + s ^ 2) * B ^ 2 := by ring
        _ = (r + s) ^ 2 * B ^ 2 := by rw [add_self', zero_add, add_sq']
    have hid : (P₀.1 + r * A + (P₀.2.1 + r * B) ^ 2) + (P₀.1 + s * A + (P₀.2.1 + s * B) ^ 2) =
        (r + s) * (A + (r + s) * B ^ 2) := by
      calc _ = (P₀.1 + P₀.1) + (r + s) * A + ((P₀.2.1 + r * B) ^ 2 + (P₀.2.1 + s * B) ^ 2) := by ring
        _ = (r + s) * A + (r + s) ^ 2 * B ^ 2 := by rw [add_self', zero_add, h1]
        _ = (r + s) * (A + (r + s) * B ^ 2) := by ring
    rw [hid]
  by_cases hB : B = 0
  · by_cases hC : C = 0
    · -- a-axis: B = C = 0, A ≠ 0; use axisA point
      have hA : A ≠ 0 := by rcases hABC with h | h | h; exact h; exact absurd hB h; exact absurd hC h
      have ha12 : (P r₁).1 ≠ (P r₂).1 := fun h => h12 (by
        dsimp only [P] at h; exact mul_right_cancel₀ hA (add_left_cancel h))
      have ha13 : (P r₁).1 ≠ (P r₃).1 := fun h => h13 (by
        dsimp only [P] at h; exact mul_right_cancel₀ hA (add_left_cancel h))
      have ha23 : (P r₂).1 ≠ (P r₃).1 := fun h => h23 (by
        dsimp only [P] at h; exact mul_right_cancel₀ hA (add_left_cancel h))
      let g := Ground.axisA P₀.2.1 P₀.2.2 {(P r₁).1, (P r₂).1}
      apply hcontra r₁ r₂ r₃ (Or.inl ⟨rfl, rfl, rfl⟩) g
      · rw [mem_rowSet_axisA]; exact ⟨by simp [P, hB], by simp [P, hC], (P r₂).1, ha12.symm, rfl⟩
      · rw [mem_rowSet_axisA]; exact ⟨by simp [P, hB], by simp [P, hC], (P r₁).1, ha12, Finset.pair_comm _ _⟩
      · intro hmem
        rcases (mem_rowSet_axisA t (P r₃) _ _ _).mp hmem with ⟨_, _, a', _, heq⟩
        have h3in : (P r₃).1 ∈ ({(P r₁).1, (P r₂).1} : Finset F) := by rw [heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h3in
        rcases h3in with h | h
        · exact ha13 h.symm
        · exact ha23 h.symm
    · by_cases hA : A = 0
      · -- c-axis: A = B = 0, C ≠ 0; use axisC point
        have hc12 : (P r₁).2.2 ≠ (P r₂).2.2 := fun h => h12 (by
          dsimp only [P] at h; exact mul_right_cancel₀ hC (add_left_cancel h))
        have hc13 : (P r₁).2.2 ≠ (P r₃).2.2 := fun h => h13 (by
          dsimp only [P] at h; exact mul_right_cancel₀ hC (add_left_cancel h))
        have hc23 : (P r₂).2.2 ≠ (P r₃).2.2 := fun h => h23 (by
          dsimp only [P] at h; exact mul_right_cancel₀ hC (add_left_cancel h))
        let g := Ground.axisC P₀.1 P₀.2.1 {(P r₁).2.2, (P r₂).2.2}
        apply hcontra r₁ r₂ r₃ (Or.inl ⟨rfl, rfl, rfl⟩) g
        · rw [mem_rowSet_axisC]; exact ⟨by simp [P, hA], by simp [P, hB], (P r₂).2.2, hc12.symm, rfl⟩
        · rw [mem_rowSet_axisC]; exact ⟨by simp [P, hA], by simp [P, hB], (P r₁).2.2, hc12, Finset.pair_comm _ _⟩
        · intro hmem
          rcases (mem_rowSet_axisC t (P r₃) _ _ _).mp hmem with ⟨_, _, c', _, heq⟩
          have h3in : (P r₃).2.2 ∈ ({(P r₁).2.2, (P r₂).2.2} : Finset F) := by rw [heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h3in
          rcases h3in with h | h
          · exact hc13 h.symm
          · exact hc23 h.symm
      · -- B = 0, A ≠ 0, C ≠ 0: pick z with z^2 = (r₁ + r₂) * C^2 / A
        obtain ⟨z, hz⟩ := sq_surjective' ((r₁ + r₂) * C ^ 2 / A)
        dsimp only at hz
        have hAz2 : A * z ^ 2 = (r₁ + r₂) * C ^ 2 := by
          rw [hz]; exact mul_div_cancel₀ _ hA
        have heq12 : quadEval (P r₁) z = quadEval (P r₂) z := by
          rw [hquad_col, hB, zero_mul, add_zero, zero_add, hAz2, add_self', mul_zero]
        have hne13 : quadEval (P r₁) z ≠ quadEval (P r₃) z := by
          rw [ne_eq, hquad_col, hB, zero_mul, add_zero, zero_add, hAz2]
          have hr13_ne : r₁ + r₃ ≠ 0 := fun h => h13 ((eq_iff_add_eq_zero _ _).mpr h)
          have hr23_ne : r₂ + r₃ ≠ 0 := fun h => h23 ((eq_iff_add_eq_zero _ _).mpr h)
          have hsum_ne : (r₁ + r₂) * C ^ 2 + (r₁ + r₃) * C ^ 2 ≠ 0 := by
            have hid : (r₁ + r₂) * C ^ 2 + (r₁ + r₃) * C ^ 2 = (r₂ + r₃) * C ^ 2 := by
              calc _ = ((r₁ + r₁) + (r₂ + r₃)) * C ^ 2 := by ring
                _ = (r₂ + r₃) * C ^ 2 := by rw [add_self', zero_add]
            rw [hid]
            exact mul_ne_zero hr23_ne (pow_ne_zero 2 hC)
          exact mul_ne_zero hr13_ne hsum_ne
        let g := Ground.quadFin z (quadEval (P r₁) z)
        apply hcontra r₁ r₂ r₃ (Or.inl ⟨rfl, rfl, rfl⟩) g
        · rw [mem_rowSet_quadFin]
        · rw [mem_rowSet_quadFin, heq12]
        · intro hmem; exact hne13 ((mem_rowSet_quadFin t (P r₃) z _).mp hmem)
  · -- Generic collinear case B ≠ 0: map f(u) = A / B^2 + u + (A C^2 / B^2 + C) u^2
    let α : F := A * C ^ 2 / B ^ 2 + C
    let φ (u : F) : F := u + α * u ^ 2
    let f (u : F) : F := A / B ^ 2 + φ u
    -- Show one of r₁+r₂, r₁+r₃, r₂+r₃ lies in img(f)
    have hhit : ∃ (i j k : F),
        ((i = r₁ ∧ j = r₂ ∧ k = r₃) ∨ (i = r₁ ∧ j = r₃ ∧ k = r₂) ∨ (i = r₂ ∧ j = r₃ ∧ k = r₁)) ∧
        i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ u : F, i + j = f u := by
      by_cases hC0 : C = 0
      · -- When C = 0, α = 0, so f(u) = A / B^2 + u is surjective!
        refine ⟨r₁, r₂, r₃, Or.inl ⟨rfl, rfl, rfl⟩, h12, h13, h23, r₁ + r₂ + A / B ^ 2, ?_⟩
        dsimp only [f, φ, α]
        rw [hC0]
        simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, add_zero, zero_mul]
        calc r₁ + r₂ = (A / B ^ 2 + A / B ^ 2) + (r₁ + r₂) := by rw [add_self', zero_add]
          _ = A / B ^ 2 + (r₁ + r₂ + A / B ^ 2) := by ring
      · -- When C ≠ 0, φ(C⁻¹) = A / B^2, so img(f) = img(φ) = H is an index-2 subgroup
        obtain ⟨hadd, hidx⟩ := image_artinSchreier_props α
        set H := (Finset.univ : Finset F).image (fun u => u + α * u ^ 2)
        have hsum0 : (r₁ + r₂) + (r₁ + r₃) + (r₂ + r₃) = 0 := by
          calc (r₁ + r₂) + (r₁ + r₃) + (r₂ + r₃)
              = (r₁ + r₁) + (r₂ + r₂) + (r₃ + r₃) := by ring
            _ = 0 := by simp [add_self']
        have hmem := mem_of_sum_eq_zero_index_two H hadd hidx hsum0
        have hAB2_mem : A / B ^ 2 ∈ H := by
          refine Finset.mem_image.mpr ⟨C⁻¹, Finset.mem_univ _, ?_⟩
          have hC2 : C ^ 2 ≠ 0 := pow_ne_zero 2 hC0
          have hB2 : B ^ 2 ≠ 0 := pow_ne_zero 2 hB
          dsimp only [α]
          have h1 : (A * C ^ 2 / B ^ 2 + C) * (C⁻¹) ^ 2 = A / B ^ 2 + C⁻¹ := by
            field_simp [hC0, hB2]
          rw [h1]
          calc C⁻¹ + (A / B ^ 2 + C⁻¹) = A / B ^ 2 + (C⁻¹ + C⁻¹) := by ring
            _ = A / B ^ 2 := by rw [add_self', add_zero]
        have himg : ∀ s ∈ H, ∃ u : F, s = f u := by
          intro s hs
          have hsum_in : s + A / B ^ 2 ∈ H := hadd s hs (A / B ^ 2) hAB2_mem
          rcases Finset.mem_image.mp hsum_in with ⟨u, _, hu⟩
          refine ⟨u, ?_⟩
          dsimp only [f, φ]
          rw [hu]
          calc s = (A / B ^ 2 + A / B ^ 2) + s := by rw [add_self', zero_add]
            _ = A / B ^ 2 + (s + A / B ^ 2) := by ring
        rcases hmem with h1 | h2 | h3
        · obtain ⟨u, hu⟩ := himg _ h1
          exact ⟨r₁, r₂, r₃, Or.inl ⟨rfl, rfl, rfl⟩, h12, h13, h23, u, hu⟩
        · obtain ⟨u, hu⟩ := himg _ h2
          exact ⟨r₁, r₃, r₂, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), h13, h12, h23.symm, u, hu⟩
        · obtain ⟨u, hu⟩ := himg _ h3
          exact ⟨r₂, r₃, r₁, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), h23, h12.symm, h13.symm, u, hu⟩
    obtain ⟨i, j, k, hperm, hij, hik, hjk, u, hu⟩ := hhit
    by_cases hu0 : u = 0
    · -- Witness via quadInf
      have hij_eq : i + j = A / B ^ 2 := by
        rw [hu, hu0]; dsimp only [f, φ]; simp
      have hB2 : B ^ 2 ≠ 0 := pow_ne_zero 2 hB
      have heq_ij : (P i).1 + (P i).2.1 ^ 2 = (P j).1 + (P j).2.1 ^ 2 := by
        rw [hinf_col, hij_eq, div_mul_cancel₀ A hB2, add_self', mul_zero]
      have hne_ik : (P i).1 + (P i).2.1 ^ 2 ≠ (P k).1 + (P k).2.1 ^ 2 := by
        rw [ne_eq, hinf_col]
        have hik_ne : i + k ≠ 0 := fun h => hik ((eq_iff_add_eq_zero _ _).mpr h)
        have hjk_ne : j + k ≠ 0 := fun h => hjk ((eq_iff_add_eq_zero _ _).mpr h)
        have h2ne : A + (i + k) * B ^ 2 ≠ 0 := by
          have hAeq : A = (i + j) * B ^ 2 := by rw [hij_eq, div_mul_cancel₀ A hB2]
          rw [hAeq]
          have hid : (i + j) * B ^ 2 + (i + k) * B ^ 2 = (j + k) * B ^ 2 := by
            calc _ = ((i + i) + (j + k)) * B ^ 2 := by ring
              _ = (j + k) * B ^ 2 := by rw [add_self', zero_add]
          rw [hid]; exact mul_ne_zero hjk_ne hB2
        exact mul_ne_zero hik_ne h2ne
      let g := Ground.quadInf ((P i).1 + (P i).2.1 ^ 2)
      apply hcontra i j k hperm g
      · rw [mem_rowSet_quadInf]
      · rw [mem_rowSet_quadInf, heq_ij]
      · intro hmem; exact hne_ik ((mem_rowSet_quadInf t (P k) _).mp hmem)
    · -- Witness via quadFin at z = (u⁻¹ + C) / B
      let z : F := (u⁻¹ + C) / B
      have hBzC : B * z + C = u⁻¹ := by
        dsimp only [z]
        rw [mul_div_cancel₀ _ hB]
        calc u⁻¹ + C + C = u⁻¹ + (C + C) := by ring
          _ = u⁻¹ := by rw [add_self', add_zero]
      have hBzC_ne : B * z + C ≠ 0 := by rw [hBzC]; exact inv_ne_zero hu0
      have hratio : A * z ^ 2 + B * z = f u * (B * z + C) ^ 2 := by
        rw [hBzC]
        have hB2 : B ^ 2 ≠ 0 := pow_ne_zero 2 hB
        have hAz2 : A * z ^ 2 = A * ((u⁻¹) ^ 2 + C ^ 2) / B ^ 2 := by
          dsimp only [z]; rw [div_pow, add_sq']; ring
        have hBz : B * z = u⁻¹ + C := mul_div_cancel₀ _ hB
        rw [hAz2, hBz]
        dsimp only [f, φ, α]
        field_simp [hB2, hu0]
        ring
      have heq_ij : quadEval (P i) z = quadEval (P j) z := by
        rw [hquad_col, hratio, ← hu, add_self', mul_zero]
      have hne_ik : quadEval (P i) z ≠ quadEval (P k) z := by
        rw [ne_eq, hquad_col, hratio, ← hu]
        have hik_ne : i + k ≠ 0 := fun h => hik ((eq_iff_add_eq_zero _ _).mpr h)
        have hjk_ne : j + k ≠ 0 := fun h => hjk ((eq_iff_add_eq_zero _ _).mpr h)
        have h2ne : (i + j) * (B * z + C) ^ 2 + (i + k) * (B * z + C) ^ 2 ≠ 0 := by
          have hid : (i + j) * (B * z + C) ^ 2 + (i + k) * (B * z + C) ^ 2 =
              (j + k) * (B * z + C) ^ 2 := by
            calc _ = ((i + i) + (j + k)) * (B * z + C) ^ 2 := by ring
              _ = (j + k) * (B * z + C) ^ 2 := by rw [add_self', zero_add]
          rw [hid]
          exact mul_ne_zero hjk_ne (pow_ne_zero 2 hBzC_ne)
        exact mul_ne_zero hik_ne h2ne
      let g := Ground.quadFin z (quadEval (P i) z)
      apply hcontra i j k hperm g
      · rw [mem_rowSet_quadFin]
      · rw [mem_rowSet_quadFin, heq_ij]
      · intro hmem; exact hne_ik ((mem_rowSet_quadFin t (P k) z _).mp hmem)

/-- **Main Structural Theorem:** `cubicFamily t` is `3`-sunflower-free. -/
lemma sunflowerFree_three_cubicFamily {t : Fin 3 → F}
    (ht0 : ∀ i, t i ≠ 0) (htinj : Function.Injective t) (htsum : t 0 + t 1 + t 2 = 0) :
    SunflowerFree 3 (cubicFamily t) := by
  intro S hS hScard ⟨K, hK⟩
  -- Extract 3 distinct sets in S, hence 3 distinct rows P₁, P₂, P₃
  obtain ⟨S₁, hS₁S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hcard1 : (S.erase S₁).card = 2 := by rw [Finset.card_erase_of_mem hS₁S, hScard]
  obtain ⟨S₂, hS₂S1⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase S₁).card)
  have hcard2 : ((S.erase S₁).erase S₂).card = 1 := by rw [Finset.card_erase_of_mem hS₂S1, hcard1]
  obtain ⟨S₃, hS₃S2⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase S₁).erase S₂).card)
  have hS₂₁ : S₂ ≠ S₁ := (Finset.mem_erase.mp hS₂S1).1
  have hS₂S : S₂ ∈ S := (Finset.mem_erase.mp hS₂S1).2
  have hS₃₂ : S₃ ≠ S₂ := (Finset.mem_erase.mp hS₃S2).1
  have hS₃S1 : S₃ ∈ S.erase S₁ := (Finset.mem_erase.mp hS₃S2).2
  have hS₃₁ : S₃ ≠ S₁ := (Finset.mem_erase.mp hS₃S1).1
  have hS₃S : S₃ ∈ S := (Finset.mem_erase.mp hS₃S1).2
  rcases Finset.mem_image.mp (hS hS₁S) with ⟨P₁, _, rfl⟩
  rcases Finset.mem_image.mp (hS hS₂S) with ⟨P₂, _, rfl⟩
  rcases Finset.mem_image.mp (hS hS₃S) with ⟨P₃, _, rfl⟩
  have h12 : P₁ ≠ P₂ := fun h => hS₂₁ (by rw [h])
  have h13 : P₁ ≠ P₃ := fun h => hS₃₁ (by rw [h])
  have h23 : P₂ ≠ P₃ := fun h => hS₃₂ (by rw [h])
  have hK12 : rowSet t P₁ ∩ rowSet t P₂ = K := hK _ hS₁S _ hS₂S hS₂₁.symm
  have hK13 : rowSet t P₁ ∩ rowSet t P₃ = K := hK _ hS₁S _ hS₃S hS₃₁.symm
  have hK23 : rowSet t P₂ ∩ rowSet t P₃ = K := hK _ hS₂S _ hS₃S hS₃₂.symm
  -- Helper: given a pair Q₁, Q₂ with difference having ≥ 2 nonzero coords and third point Q₃,
  -- deduce collinearity and contradict not_sunflower_collinear
  have hkill_two_nz : ∀ (Q₁ Q₂ Q₃ : Row F), Q₁ ≠ Q₂ → Q₁ ≠ Q₃ → Q₂ ≠ Q₃ →
      rowSet t Q₁ ∩ rowSet t Q₂ = rowSet t Q₁ ∩ rowSet t Q₃ →
      rowSet t Q₁ ∩ rowSet t Q₂ = rowSet t Q₂ ∩ rowSet t Q₃ →
      ((Q₁.1 + Q₂.1 ≠ 0 ∧ Q₁.2.1 + Q₂.2.1 ≠ 0) ∨
       (Q₁.1 + Q₂.1 ≠ 0 ∧ Q₁.2.2 + Q₂.2.2 ≠ 0) ∨
       (Q₁.2.1 + Q₂.2.1 ≠ 0 ∧ Q₁.2.2 + Q₂.2.2 ≠ 0)) → False := by
    intro Q₁ Q₂ Q₃ hq12 hq13 hq23 heq1 heq2 h2nz
    set A := Q₁.1 + Q₂.1
    set B := Q₁.2.1 + Q₂.2.1
    set C := Q₁.2.2 + Q₂.2.2
    set A' := Q₁.1 + Q₃.1
    set B' := Q₁.2.1 + Q₃.2.1
    set C' := Q₁.2.2 + Q₃.2.2
    obtain ⟨i₁, i₂, x₁, x₂, hx₁, hx₂, hix, hroot1, hroot2⟩ :=
      exists_two_lin_roots ht0 htsum h2nz
    -- Both linear positions lie in row(Q₁) ∩ row(Q₂) = row(Q₁) ∩ row(Q₃), so they annihilate (A', B', C')
    have hlin_ann : ∀ (i : Fin 3) (x : F), x ≠ 0 →
        t i * A * x ^ 2 + B * x + C = 0 → t i * A' * x ^ 2 + B' * x + C' = 0 := by
      intro i x hx hD
      have heq12 : linEval t i Q₁ x = linEval t i Q₂ x := by
        rw [eq_iff_add_eq_zero]
        unfold linEval
        have hid : (t i * Q₁.1 * x ^ 2 + Q₁.2.1 * x + Q₁.2.2) +
            (t i * Q₂.1 * x ^ 2 + Q₂.2.1 * x + Q₂.2.2) = t i * A * x ^ 2 + B * x + C := by
          dsimp only [A, B, C]; ring
        rw [hid]; exact hD
      have hmem12 : Ground.lin i x (linEval t i Q₁ x) ∈ rowSet t Q₁ ∩ rowSet t Q₂ :=
        Finset.mem_inter.mpr ⟨(mem_rowSet_lin t Q₁ i x _).mpr ⟨hx, rfl⟩,
          (mem_rowSet_lin t Q₂ i x _).mpr ⟨hx, heq12⟩⟩
      rw [heq1] at hmem12
      have heq13 : linEval t i Q₁ x = linEval t i Q₃ x :=
        ((mem_rowSet_lin t Q₃ i x _).mp (Finset.mem_inter.mp hmem12).2).2
      rw [eq_iff_add_eq_zero] at heq13
      unfold linEval at heq13
      have hid : (t i * Q₁.1 * x ^ 2 + Q₁.2.1 * x + Q₁.2.2) +
          (t i * Q₃.1 * x ^ 2 + Q₃.2.1 * x + Q₃.2.2) = t i * A' * x ^ 2 + B' * x + C' := by
        dsimp only [A', B', C']; ring
      rw [← hid]; exact heq13
    have hroot1' := hlin_ann i₁ x₁ hx₁ hroot1
    have hroot2' := hlin_ann i₂ x₂ hx₂ hroot2
    set u₁ := t i₁ * x₁ ^ 2
    set u₂ := t i₂ * x₂ ^ 2
    have huv_ne : u₁ + u₂ ≠ 0 ∨ x₁ + x₂ ≠ 0 := by
      by_contra h0; push Not at h0
      have hx_eq : x₁ = x₂ := (eq_iff_add_eq_zero x₁ x₂).mpr h0.2
      have hu_eq : u₁ = u₂ := (eq_iff_add_eq_zero u₁ u₂).mpr h0.1
      dsimp only [u₁, u₂] at hu_eq
      rw [hx_eq] at hu_eq
      have hi_eq : i₁ = i₂ := htinj (mul_right_cancel₀ (pow_ne_zero 2 hx₂) hu_eq)
      exact hix (Prod.ext hi_eq hx_eq)
    have hdiff : (u₁ + u₂) * A + (x₁ + x₂) * B = 0 := by
      calc (u₁ + u₂) * A + (x₁ + x₂) * B
          = (u₁ + u₂) * A + (x₁ + x₂) * B + (C + C) := by rw [add_self', add_zero]
        _ = (t i₁ * A * x₁ ^ 2 + B * x₁ + C) + (t i₂ * A * x₂ ^ 2 + B * x₂ + C) := by
              dsimp only [u₁, u₂]; ring
        _ = 0 := by rw [hroot1, hroot2, add_zero]
    have hdiff' : (u₁ + u₂) * A' + (x₁ + x₂) * B' = 0 := by
      calc (u₁ + u₂) * A' + (x₁ + x₂) * B'
          = (u₁ + u₂) * A' + (x₁ + x₂) * B' + (C' + C') := by rw [add_self', add_zero]
        _ = (t i₁ * A' * x₁ ^ 2 + B' * x₁ + C') + (t i₂ * A' * x₂ ^ 2 + B' * x₂ + C') := by
              dsimp only [u₁, u₂]; ring
        _ = 0 := by rw [hroot1', hroot2', add_zero]
    have hABC_ne : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 := by
      rcases h2nz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    -- Obtain scalar r with (A', B', C') = r • (A, B, C)
    obtain ⟨r, hrA, hrB, hrC⟩ : ∃ r : F, A' = r * A ∧ B' = r * B ∧ C' = r * C := by
      rcases huv_ne with hu_ne | hx_ne
      · have hB_ne : B ≠ 0 := by
          intro hB0
          have hA0 : A = 0 := by
            rw [hB0, mul_zero, add_zero] at hdiff
            exact (mul_eq_zero.mp hdiff).resolve_left hu_ne
          have hC0 : C = 0 := by rw [hA0, hB0] at hroot1; simpa using hroot1
          rcases hABC_ne with h | h | h <;> contradiction
        refine ⟨B' / B, ?_, (div_mul_cancel₀ B' hB_ne).symm, ?_⟩
        · have hA_eq : A = (x₁ + x₂) / (u₁ + u₂) * B := by
            have := (eq_iff_add_eq_zero _ _).mpr hdiff
            field_simp [hu_ne]; rw [mul_comm]; exact this
          have hA'_eq : A' = (x₁ + x₂) / (u₁ + u₂) * B' := by
            have := (eq_iff_add_eq_zero _ _).mpr hdiff'
            field_simp [hu_ne]; rw [mul_comm]; exact this
          rw [hA_eq, hA'_eq]; field_simp [hB_ne]
        · have hA_eq : A = (x₁ + x₂) / (u₁ + u₂) * B := by
            have := (eq_iff_add_eq_zero _ _).mpr hdiff
            field_simp [hu_ne]; rw [mul_comm]; exact this
          have hA'_eq : A' = (x₁ + x₂) / (u₁ + u₂) * B' := by
            have := (eq_iff_add_eq_zero _ _).mpr hdiff'
            field_simp [hu_ne]; rw [mul_comm]; exact this
          have hC_eq : C = u₁ * A + x₁ * B := by
            have := (eq_iff_add_eq_zero _ _).mpr hroot1
            dsimp only [u₁]; rw [← this]; ring
          have hC'_eq : C' = u₁ * A' + x₁ * B' := by
            have := (eq_iff_add_eq_zero _ _).mpr hroot1'
            dsimp only [u₁]; rw [← this]; ring
          rw [hC_eq, hC'_eq, hA_eq, hA'_eq]; field_simp [hB_ne]
      · have hA_ne : A ≠ 0 := by
          intro hA0
          have hB0 : B = 0 := by
            rw [hA0, mul_zero, zero_add] at hdiff
            exact (mul_eq_zero.mp hdiff).resolve_left hx_ne
          have hC0 : C = 0 := by rw [hA0, hB0] at hroot1; simpa using hroot1
          rcases hABC_ne with h | h | h <;> contradiction
        refine ⟨A' / A, (div_mul_cancel₀ A' hA_ne).symm, ?_, ?_⟩
        · have hB_eq : B = (u₁ + u₂) / (x₁ + x₂) * A := by
            have := (eq_iff_add_eq_zero _ _).mpr hdiff
            field_simp [hx_ne]; rw [mul_comm]; exact this.symm
          have hB'_eq : B' = (u₁ + u₂) / (x₁ + x₂) * A' := by
            have := (eq_iff_add_eq_zero _ _).mpr hdiff'
            field_simp [hx_ne]; rw [mul_comm]; exact this.symm
          rw [hB_eq, hB'_eq]; field_simp [hA_ne]
        · have hB_eq : B = (u₁ + u₂) / (x₁ + x₂) * A := by
            have := (eq_iff_add_eq_zero _ _).mpr hdiff
            field_simp [hx_ne]; rw [mul_comm]; exact this.symm
          have hB'_eq : B' = (u₁ + u₂) / (x₁ + x₂) * A' := by
            have := (eq_iff_add_eq_zero _ _).mpr hdiff'
            field_simp [hx_ne]; rw [mul_comm]; exact this.symm
          have hC_eq : C = u₁ * A + x₁ * B := by
            have := (eq_iff_add_eq_zero _ _).mpr hroot1
            dsimp only [u₁]; rw [← this]; ring
          have hC'_eq : C' = u₁ * A' + x₁ * B' := by
            have := (eq_iff_add_eq_zero _ _).mpr hroot1'
            dsimp only [u₁]; rw [← this]; ring
          rw [hC_eq, hC'_eq, hB_eq, hB'_eq]; field_simp [hA_ne]
    have hr0 : r ≠ 0 := by
      intro h; subst h
      simp only [zero_mul] at hrA hrB hrC
      exact hq13 (Prod.ext ((eq_iff_add_eq_zero _ _).mpr hrA)
        (Prod.ext ((eq_iff_add_eq_zero _ _).mpr hrB) ((eq_iff_add_eq_zero _ _).mpr hrC)))
    have hr1 : r ≠ 1 := by
      intro h; subst h
      simp only [one_mul] at hrA hrB hrC
      have h23a : Q₂.1 = Q₃.1 := add_left_cancel hrA.symm
      have h23b : Q₂.2.1 = Q₃.2.1 := add_left_cancel hrB.symm
      have h23c : Q₂.2.2 = Q₃.2.2 := add_left_cancel hrC.symm
      exact hq23 (Prod.ext h23a (Prod.ext h23b h23c))
    have hP0 : (Q₁.1 + (0 : F) * A, Q₁.2.1 + 0 * B, Q₁.2.2 + 0 * C) = Q₁ := by simp
    have hP1 : (Q₁.1 + (1 : F) * A, Q₁.2.1 + 1 * B, Q₁.2.2 + 1 * C) = Q₂ := by
      ext <;> dsimp only [A, B, C] <;> simp only [one_mul, ← add_assoc, add_self', zero_add]
    have hPr : (Q₁.1 + r * A, Q₁.2.1 + r * B, Q₁.2.2 + r * C) = Q₃ := by
      rw [← hrA, ← hrB, ← hrC]
      ext <;> dsimp only [A', B', C'] <;> simp only [← add_assoc, add_self', zero_add]
    have hnot := not_sunflower_collinear (t := t) (P₀ := Q₁) hABC_ne
      (zero_ne_one) hr0.symm hr1.symm
    dsimp only at hnot
    rw [hP0, hP1, hPr] at hnot
    exact hnot ⟨heq1, heq2⟩
  -- Check whether any of the three pairwise differences has ≥ 2 nonzero coordinates
  by_cases h12_2 : (P₁.1 + P₂.1 ≠ 0 ∧ P₁.2.1 + P₂.2.1 ≠ 0) ∨
      (P₁.1 + P₂.1 ≠ 0 ∧ P₁.2.2 + P₂.2.2 ≠ 0) ∨
      (P₁.2.1 + P₂.2.1 ≠ 0 ∧ P₁.2.2 + P₂.2.2 ≠ 0)
  · exact hkill_two_nz P₁ P₂ P₃ h12 h13 h23 (hK12.trans hK13.symm) (hK12.trans hK23.symm) h12_2
  · by_cases h13_2 : (P₁.1 + P₃.1 ≠ 0 ∧ P₁.2.1 + P₃.2.1 ≠ 0) ∨
        (P₁.1 + P₃.1 ≠ 0 ∧ P₁.2.2 + P₃.2.2 ≠ 0) ∨
        (P₁.2.1 + P₃.2.1 ≠ 0 ∧ P₁.2.2 + P₃.2.2 ≠ 0)
    · exact hkill_two_nz P₁ P₃ P₂ h13 h12 h23.symm (hK13.trans hK12.symm)
        (hK13.trans (by rw [Finset.inter_comm]; exact hK23.symm)) h13_2
    · by_cases h23_2 : (P₂.1 + P₃.1 ≠ 0 ∧ P₂.2.1 + P₃.2.1 ≠ 0) ∨
          (P₂.1 + P₃.1 ≠ 0 ∧ P₂.2.2 + P₃.2.2 ≠ 0) ∨
          (P₂.2.1 + P₃.2.1 ≠ 0 ∧ P₂.2.2 + P₃.2.2 ≠ 0)
      · exact hkill_two_nz P₂ P₃ P₁ h23 h12.symm h13.symm
          (hK23.trans (by rw [Finset.inter_comm]; exact hK12.symm))
          (hK23.trans (by rw [Finset.inter_comm]; exact hK13.symm)) h23_2
      · -- All three pairwise differences have at most one nonzero coordinate, so all 3 lie on one axis!
        push Not at h12_2 h13_2 h23_2
        set A := P₁.1 + P₂.1; set B := P₁.2.1 + P₂.2.1; set C := P₁.2.2 + P₂.2.2
        set A' := P₁.1 + P₃.1; set B' := P₁.2.1 + P₃.2.1; set C' := P₁.2.2 + P₃.2.2
        have hsumA : P₂.1 + P₃.1 = A + A' := by
          dsimp only [A, A']; calc P₂.1 + P₃.1 = (P₁.1 + P₁.1) + (P₂.1 + P₃.1) := by rw [add_self', zero_add]
            _ = (P₁.1 + P₂.1) + (P₁.1 + P₃.1) := by ring
        have hsumB : P₂.2.1 + P₃.2.1 = B + B' := by
          dsimp only [B, B']; calc P₂.2.1 + P₃.2.1 = (P₁.2.1 + P₁.2.1) + (P₂.2.1 + P₃.2.1) := by rw [add_self', zero_add]
            _ = (P₁.2.1 + P₂.2.1) + (P₁.2.1 + P₃.2.1) := by ring
        have hsumC : P₂.2.2 + P₃.2.2 = C + C' := by
          dsimp only [C, C']; calc P₂.2.2 + P₃.2.2 = (P₁.2.2 + P₁.2.2) + (P₂.2.2 + P₃.2.2) := by rw [add_self', zero_add]
            _ = (P₁.2.2 + P₂.2.2) + (P₁.2.2 + P₃.2.2) := by ring
        have hD12 : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 := by
          by_contra h0; push Not at h0
          exact h12 (Prod.ext ((eq_iff_add_eq_zero _ _).mpr h0.1)
            (Prod.ext ((eq_iff_add_eq_zero _ _).mpr h0.2.1) ((eq_iff_add_eq_zero _ _).mpr h0.2.2)))
        have hD13 : A' ≠ 0 ∨ B' ≠ 0 ∨ C' ≠ 0 := by
          by_contra h0; push Not at h0
          exact h13 (Prod.ext ((eq_iff_add_eq_zero _ _).mpr h0.1)
            (Prod.ext ((eq_iff_add_eq_zero _ _).mpr h0.2.1) ((eq_iff_add_eq_zero _ _).mpr h0.2.2)))
        obtain ⟨r, hrA, hrB, hrC⟩ : ∃ r : F, A' = r * A ∧ B' = r * B ∧ C' = r * C := by
          rcases hD12 with hA | hB | hC
          · have hB0 : B = 0 := h12_2.1 hA
            have hC0 : C = 0 := h12_2.2.1 hA
            have hB'0 : B' = 0 := by
              by_contra hB'
              have hA'0 : A' = 0 := by by_contra hA'; exact hB' (h13_2.1 hA')
              have h23a : P₂.1 + P₃.1 ≠ 0 := by rw [hsumA, hA'0, add_zero]; exact hA
              have h23b : P₂.2.1 + P₃.2.1 ≠ 0 := by rw [hsumB, hB0, zero_add]; exact hB'
              exact h23b (h23_2.1 h23a)
            have hC'0 : C' = 0 := by
              by_contra hC'
              have hA'0 : A' = 0 := by by_contra hA'; exact hC' (h13_2.2.1 hA')
              have h23a : P₂.1 + P₃.1 ≠ 0 := by rw [hsumA, hA'0, add_zero]; exact hA
              have h23c : P₂.2.2 + P₃.2.2 ≠ 0 := by rw [hsumC, hC0, zero_add]; exact hC'
              exact h23c (h23_2.2.1 h23a)
            exact ⟨A' / A, (div_mul_cancel₀ A' hA).symm, by simp [hB0, hB'0], by simp [hC0, hC'0]⟩
          · have hA0 : A = 0 := by by_contra hA; exact hB (h12_2.1 hA)
            have hC0 : C = 0 := h12_2.2.2 hB
            have hA'0 : A' = 0 := by
              by_contra hA'
              have hB'0 : B' = 0 := h13_2.1 hA'
              have h23a : P₂.1 + P₃.1 ≠ 0 := by rw [hsumA, hA0, zero_add]; exact hA'
              have h23b : P₂.2.1 + P₃.2.1 ≠ 0 := by rw [hsumB, hB'0, add_zero]; exact hB
              exact h23b (h23_2.1 h23a)
            have hC'0 : C' = 0 := by
              by_contra hC'
              have hB'0 : B' = 0 := by by_contra hB'; exact hC' (h13_2.2.2 hB')
              have h23b : P₂.2.1 + P₃.2.1 ≠ 0 := by rw [hsumB, hB'0, add_zero]; exact hB
              have h23c : P₂.2.2 + P₃.2.2 ≠ 0 := by rw [hsumC, hC0, zero_add]; exact hC'
              exact h23c (h23_2.2.2 h23b)
            exact ⟨B' / B, by simp [hA0, hA'0], (div_mul_cancel₀ B' hB).symm, by simp [hC0, hC'0]⟩
          · have hA0 : A = 0 := by by_contra hA; exact hC (h12_2.2.1 hA)
            have hB0 : B = 0 := by by_contra hB; exact hC (h12_2.2.2 hB)
            have hA'0 : A' = 0 := by
              by_contra hA'
              have hC'0 : C' = 0 := h13_2.2.1 hA'
              have h23a : P₂.1 + P₃.1 ≠ 0 := by rw [hsumA, hA0, zero_add]; exact hA'
              have h23c : P₂.2.2 + P₃.2.2 ≠ 0 := by rw [hsumC, hC'0, add_zero]; exact hC
              exact h23c (h23_2.2.1 h23a)
            have hB'0 : B' = 0 := by
              by_contra hB'
              have hC'0 : C' = 0 := h13_2.2.2 hB'
              have h23b : P₂.2.1 + P₃.2.1 ≠ 0 := by rw [hsumB, hB0, zero_add]; exact hB'
              have h23c : P₂.2.2 + P₃.2.2 ≠ 0 := by rw [hsumC, hC'0, add_zero]; exact hC
              exact h23c (h23_2.2.2 h23b)
            exact ⟨C' / C, by simp [hA0, hA'0], by simp [hB0, hB'0], (div_mul_cancel₀ C' hC).symm⟩
        have hr0 : r ≠ 0 := by
          intro h; subst h; simp only [zero_mul] at hrA hrB hrC
          rcases hD13 with h | h | h <;> contradiction
        have hr1 : r ≠ 1 := by
          intro h; subst h; simp only [one_mul] at hrA hrB hrC
          exact h23 (Prod.ext (add_left_cancel hrA.symm)
            (Prod.ext (add_left_cancel hrB.symm) (add_left_cancel hrC.symm)))
        have hP0 : (P₁.1 + (0 : F) * A, P₁.2.1 + 0 * B, P₁.2.2 + 0 * C) = P₁ := by simp
        have hP1 : (P₁.1 + (1 : F) * A, P₁.2.1 + 1 * B, P₁.2.2 + 1 * C) = P₂ := by
          ext <;> dsimp only [A, B, C] <;> simp only [one_mul, ← add_assoc, add_self', zero_add]
        have hPr : (P₁.1 + r * A, P₁.2.1 + r * B, P₁.2.2 + r * C) = P₃ := by
          rw [← hrA, ← hrB, ← hrC]
          ext <;> dsimp only [A', B', C'] <;> simp only [← add_assoc, add_self', zero_add]
        have hnot := not_sunflower_collinear (t := t) (P₀ := P₁) hD12 zero_ne_one hr0.symm hr1.symm
        dsimp only at hnot
        rw [hP0, hP1, hPr] at hnot
        exact hnot ⟨hK12.trans hK13.symm, hK12.trans hK23.symm⟩

/-- **Main Finite-Field Theorem (Eq. 18):**
For any finite field `F` of characteristic `2` with `q = |F| ≥ 4`, there exists a
`(6 q - 4)`-uniform, cap-`8`, `3`-sunflower-free family of cardinality `q^3`. -/
theorem exists_cubic_cap_eight_field (hcard : 4 ≤ Fintype.card F) :
    ∃ G : Finset (Finset (Ground F)),
      Uniform (6 * Fintype.card F - 4) G ∧
      PairCap 8 G ∧
      SunflowerFree 3 G ∧
      G.card = (Fintype.card F) ^ 3 := by
  obtain ⟨t, ht0, htinj, htsum⟩ := exists_three_scalars (F := F) hcard
  exact ⟨cubicFamily t, uniform_cubicFamily t, pairCap_eight_cubicFamily ht0,
    sunflowerFree_three_cubicFamily ht0 htinj htsum, card_cubicFamily t⟩

end CharTwoField

/-! ### Part 5: Instantiation on `𝔽_{2^m}` and Padded Corollary for All `k ≥ 20` -/

/-- Instantiation for every binary field `𝔽_{2^m}` with `m ≥ 2`:
gives a `(6 * 2^m - 4)`-uniform, cap-`8`, `3`-sunflower-free family of size `(2^m)^3`. -/
theorem exists_cubic_cap_eight_pow_two (m : ℕ) (hm : 2 ≤ m) :
    ∃ (α : Type) (_ : DecidableEq α) (G : Finset (Finset α)),
      Uniform (6 * 2 ^ m - 4) G ∧
      PairCap 8 G ∧
      SunflowerFree 3 G ∧
      G.card = (2 ^ m) ^ 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  have : Fintype (GaloisField 2 m) := Fintype.ofFinite (GaloisField 2 m)
  have hcard : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 m (by omega)
  have hge4 : 4 ≤ Fintype.card (GaloisField 2 m) := by
    rw [hcard]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  obtain ⟨G, hunif, hcap, hsf, hGcard⟩ := exists_cubic_cap_eight_field (F := GaloisField 2 m) hge4
  rw [hcard] at hunif hGcard
  exact ⟨Ground (GaloisField 2 m), inferInstance, G, hunif, hcap, hsf, hGcard⟩

/-- **Universal Cubic Cap-Eight Lower Bound (`M_3(k, 8) = Ω(k^3)`):**
For every rank `k ≥ 20`, there exists a `k`-uniform, cap-`8`, `3`-sunflower-free family `F`
with `12^3 * |F| > (k + 4)^3`, i.e., `|F| > ((k + 4) / 12)^3`. -/
theorem exists_cubic_cap_eight_all_ranks (k : ℕ) (hk : 20 ≤ k) :
    ∃ (α : Type) (_ : DecidableEq α) (F : Finset (Finset α)),
      Uniform k F ∧
      PairCap 8 F ∧
      SunflowerFree 3 F ∧
      (k + 4) ^ 3 < 12 ^ 3 * F.card := by
  let m := Nat.log 2 ((k + 4) / 6)
  have hdiv4 : 4 ≤ (k + 4) / 6 := by omega
  have hm : 2 ≤ m := by
    have : Nat.log 2 4 ≤ m := Nat.log_mono_right hdiv4
    have hlog4 : Nat.log 2 4 = 2 := by decide
    omega
  have hq_le : 2 ^ m ≤ (k + 4) / 6 := Nat.pow_log_le_self 2 (by omega)
  have hq_gt : (k + 4) / 6 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hwidth_le : 6 * 2 ^ m - 4 ≤ k := by omega
  have h12q : k + 4 < 12 * 2 ^ m := by
    have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
    omega
  obtain ⟨α, hdec, G, hunif, hcap, hsf, hGcard⟩ := exists_cubic_cap_eight_pow_two m hm
  let _ : DecidableEq α := hdec
  -- Privately pad each set A ∈ G with `d = k - (6 * 2^m - 4)` private elements
  let d := k - (6 * 2 ^ m - 4)
  let pad (A : Finset α) : Finset (α ⊕ (Finset α × Fin d)) :=
    A.image Sum.inl ∪ (Finset.univ : Finset (Fin d)).image (fun i => Sum.inr (A, i))
  have hpad_inj : Function.Injective pad := by
    intro A₁ A₂ heq
    ext x
    have : (Sum.inl x : α ⊕ (Finset α × Fin d)) ∈ pad A₁ ↔ Sum.inl x ∈ pad A₂ := by rw [heq]
    simp only [pad, Finset.mem_union, Finset.mem_image, Sum.inl.injEq,
      exists_eq_right, reduceCtorEq, and_false, exists_false, or_false] at this
    exact this
  have hpad_inter : ∀ A₁ A₂, A₁ ≠ A₂ → pad A₁ ∩ pad A₂ = (A₁ ∩ A₂).image Sum.inl := by
    intro A₁ A₂ hne
    ext z
    simp only [pad, Finset.mem_inter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx1, rfl⟩ | ⟨i, _, rfl⟩, ⟨y, hy2, hxy⟩ | ⟨j, _, hij⟩⟩
      · cases hxy; exact ⟨x, ⟨hx1, hy2⟩, rfl⟩
      · cases hij
      · cases hxy
      · cases hij; exact absurd rfl hne
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Or.inl ⟨x, hx.1, rfl⟩, Or.inl ⟨x, hx.2, rfl⟩⟩
  let F := G.image pad
  refine ⟨α ⊕ (Finset α × Fin d), inferInstance, F, ?_, ?_, ?_, ?_⟩
  · -- Uniform k F
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨A, hAG, rfl⟩
    have hdisj : Disjoint (A.image Sum.inl)
        ((Finset.univ : Finset (Fin d)).image (fun i => Sum.inr (A, i))) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨_, _, h⟩
      cases h
    dsimp only [pad]
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ (fun i j h => by cases h; rfl),
      Finset.card_univ, Fintype.card_fin, hunif A hAG]
    omega
  · -- PairCap 8 F
    intro B₁ hB₁ B₂ hB₂ hne
    rcases Finset.mem_image.mp hB₁ with ⟨A₁, hA₁, rfl⟩
    rcases Finset.mem_image.mp hB₂ with ⟨A₂, hA₂, rfl⟩
    have hAne : A₁ ≠ A₂ := fun h => hne (by rw [h])
    rw [hpad_inter A₁ A₂ hAne, Finset.card_image_of_injective _ Sum.inl_injective]
    exact hcap A₁ hA₁ A₂ hA₂ hAne
  · -- SunflowerFree 3 F
    intro S hSF hScard ⟨K, hK⟩
    let R := G.filter (fun A => pad A ∈ S)
    have hRS : R.image pad = S := by
      ext B
      simp only [R, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨A, ⟨_, hAS⟩, rfl⟩; exact hAS
      · intro hBS
        rcases Finset.mem_image.mp (hSF hBS) with ⟨A, hAG, rfl⟩
        exact ⟨A, ⟨hAG, hBS⟩, rfl⟩
    have hRcard : R.card = 3 := by
      rw [← hScard, ← hRS, Finset.card_image_of_injective R hpad_inj]
    let K0 := (G.biUnion id).filter (fun x => Sum.inl x ∈ K)
    apply hsf R (Finset.filter_subset _ _) hRcard
    refine ⟨K0, fun A₁ hA₁ A₂ hA₂ hAne => ?_⟩
    have hS1 : pad A₁ ∈ S := (Finset.mem_filter.mp hA₁).2
    have hS2 : pad A₂ ∈ S := (Finset.mem_filter.mp hA₂).2
    have hKeq : (A₁ ∩ A₂).image Sum.inl = K := by
      rw [← hpad_inter A₁ A₂ hAne]
      exact hK (pad A₁) hS1 (pad A₂) hS2 (fun h => hAne (hpad_inj h))
    ext x
    simp only [K0, Finset.mem_filter, Finset.mem_biUnion, id_eq]
    constructor
    · intro hx
      refine ⟨⟨A₁, (Finset.mem_filter.mp hA₁).1, (Finset.mem_inter.mp hx).1⟩, ?_⟩
      rw [← hKeq]; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    · rintro ⟨_, hxK⟩
      rw [← hKeq] at hxK
      rcases Finset.mem_image.mp hxK with ⟨y, hy, hyx⟩
      cases hyx; exact hy
  · -- (k + 4)^3 < 12^3 * F.card
    have hFcard : F.card = (2 ^ m) ^ 3 := by
      rw [Finset.card_image_of_injective G hpad_inj, hGcard]
    rw [hFcard, ← mul_pow]
    exact Nat.pow_lt_pow_left h12q (by norm_num)

end SunflowerCrownJewels.CubicCapEight
