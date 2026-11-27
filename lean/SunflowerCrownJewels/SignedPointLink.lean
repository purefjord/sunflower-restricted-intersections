import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic
import SunflowerCrownJewels.Basic
import SunflowerCrownJewels.CapFourRigidity

/-!
# Signed Two-Sided Cap-Four Point-Link Construction

Machine-checked Lean 4 formalization of the explicit finite-field construction
(Theorem 5.8 in the cap-four rigidity paper):

* Over any finite field `F` of characteristic `3` (cardinality `q = 3^e`) and any finite field `G`
  of characteristic `2` (cardinality `Q = 2^b ≥ q`), together with an injection `ι : F ↪ G` and a
  nontrivial `𝔽_2`-linear functional `tr : G →+ ZMod 2` (`tr lam = 1`), we construct a unified
  signed family of `(2q + 2Q + 2)`-uniform sets indexed by color `∈ Bool`, side `∈ Bool`,
  slope `b ∈ S_color` (`S_0 ⊆ nzSquares`, `S_1 ⊆ nzNonSquares`), and intercept `c ∈ F`.
* **Single-root family (`S_1 = ∅`):** `2 * q * s` rows (`s = |S_0|`), all containing the root
  `x = root false`, with exact `{1, 4}` pairwise intersections, exact `1` sign conflict per distinct
  pair (hence `SunflowerFree 3`), exact `(q / 3) * s` cross-side `4`-partners per row, and exact
  `q * s` grid private triples through `x` per row (saturating all `q.choose 2 = Θ(k^2)` grid
  pairs when `s = (q - 1) / 2`).
* **Two-root family (`S_0 = nzSquares`, `S_1 = nzNonSquares`):** `2 * q * (q - 1)` rows of width
  `2q + 2Q + 2`, `SunflowerFree 3`, exact `{1, 4}` intersections, exact `1` sign conflict per pair,
  regular `1`-degree `2n / 3` and `4`-degree `n / 3 - 1` (hitting exact global pair densities
  `2/3` and `1/3 - 1/n`), and `≥ q.choose 2` private triples per row through its root.

Headline theorems:
1. `exists_signed_point_link_field`
2. `exists_signed_point_link_pow_three`
3. `exists_two_root_signed_point_link_pow_three`
-/

namespace SunflowerCrownJewels.SignedPointLink

open Finset BigOperators
open SunflowerCrownJewels
open SunflowerCrownJewels.CapFourRigidity

set_option linter.unusedSectionVars false

/-! ### Part 1: Finite-Field Characteristic 2 and Characteristic 3 Primitives -/

section Char2Primitives

variable {G : Type*} [Field G] [Fintype G] [DecidableEq G] [CharP G 2]

lemma two_eq_zero_char2 : (2 : G) = 0 := by
  exact_mod_cast CharP.cast_eq_zero G 2

lemma add_self_char2 (x : G) : x + x = 0 := by
  rw [← two_mul, two_eq_zero_char2, zero_mul]

lemma neg_eq_self_char2 (x : G) : -x = x := by
  exact neg_eq_of_add_eq_zero_left (add_self_char2 x)

lemma sub_eq_add_char2 (x y : G) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self_char2]

lemma add_sq_char2 (x y : G) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2 : (2 : G) = 0 := two_eq_zero_char2
  calc (x + y) ^ 2 = x ^ 2 + (2 : G) * (x * y) + y ^ 2 := by ring
    _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, add_zero]

lemma sq_injective_char2 : Function.Injective (fun x : G => x ^ 2) := by
  intro x y hxy
  dsimp only at hxy
  have h0 : (x + y) ^ 2 = 0 := by
    rw [add_sq_char2, hxy, add_self_char2]
  have hxy0 : x + y = 0 := sq_eq_zero_iff.mp h0
  calc x = x + (y + y) := by rw [add_self_char2, add_zero]
    _ = (x + y) + y := by ring
    _ = y := by rw [hxy0, zero_add]

lemma sq_bijective_char2 : Function.Bijective (fun x : G => x ^ 2) :=
  Finite.injective_iff_bijective.mp sq_injective_char2

/-- Frobenius square-root bijection on a finite field of characteristic `2`. -/
noncomputable def sqrt2 : G ≃ G :=
  (Equiv.ofBijective (fun x : G => x ^ 2) sq_bijective_char2).symm

lemma sqrt2_sq (x : G) : (sqrt2 x) ^ 2 = x :=
  (Equiv.ofBijective (fun x : G => x ^ 2) sq_bijective_char2).apply_symm_apply x

lemma sqrt2_add (x y : G) : sqrt2 (x + y) = sqrt2 x + sqrt2 y := by
  apply sq_injective_char2
  dsimp only
  rw [add_sq_char2, sqrt2_sq, sqrt2_sq, sqrt2_sq]

lemma zmod2_decide_ne_iff_add_eq_one (a b : ZMod 2) :
    (decide (a = 1) ≠ decide (b = 1)) ↔ a + b = 1 := by
  fin_cases a <;> fin_cases b <;> decide

end Char2Primitives

section Char3Primitives

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 3]

lemma three_eq_zero_char3 : (3 : F) = 0 := by
  exact_mod_cast CharP.cast_eq_zero F 3

lemma two_ne_zero_char3 : (2 : F) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : F) = 0 := by simpa using h
  have hdvd : 3 ∣ 2 := (CharP.cast_eq_zero_iff F 3 2).mp h2
  omega

lemma one_ne_neg_one_char3 : (1 : F) ≠ -1 := by
  intro h
  apply two_ne_zero_char3 (F := F)
  calc (2 : F) = 1 + 1 := by norm_num
    _ = 1 + (-1) := by nth_rw 2 [h]
    _ = 0 := by ring

lemma add_cube_char3 (x y : F) : (x + y) ^ 3 = x ^ 3 + y ^ 3 := by
  have h3 : (3 : F) = 0 := three_eq_zero_char3
  calc (x + y) ^ 3 = x ^ 3 + (3 : F) * (x ^ 2 * y + x * y ^ 2) + y ^ 3 := by ring
    _ = x ^ 3 + y ^ 3 := by rw [h3, zero_mul, add_zero]

lemma sub_cube_char3 (x y : F) : (x - y) ^ 3 = x ^ 3 - y ^ 3 := by
  have h3 : (3 : F) = 0 := three_eq_zero_char3
  calc (x - y) ^ 3 = x ^ 3 - (3 : F) * (x ^ 2 * y - x * y ^ 2) - y ^ 3 := by ring
    _ = x ^ 3 - y ^ 3 := by rw [h3, zero_mul, sub_zero]

lemma cube_injective_char3 : Function.Injective (fun x : F => x ^ 3) := by
  intro x y hxy
  dsimp only at hxy
  have h0 : (x - y) ^ 3 = 0 := by
    rw [sub_cube_char3, hxy, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)

lemma cube_bijective_char3 : Function.Bijective (fun x : F => x ^ 3) :=
  Finite.injective_iff_bijective.mp cube_injective_char3

/-- Artin–Schreier map `r ↦ r^3 - r` in characteristic `3`. -/
def asMap (r : F) : F := r ^ 3 - r

lemma asMap_sub (r s : F) : asMap (r - s) = asMap r - asMap s := by
  unfold asMap
  rw [sub_cube_char3]
  ring

lemma asMap_eq_zero_iff (r : F) : asMap r = 0 ↔ r = 0 ∨ r = 1 ∨ r = -1 := by
  have hfac : asMap r = r * (r - 1) * (r + 1) := by unfold asMap; ring
  rw [hfac, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))
  · rintro (rfl | rfl | rfl) <;> simp

lemma asMap_eq_iff (r s : F) : asMap r = asMap s ↔ r = s ∨ r = s + 1 ∨ r = s - 1 := by
  rw [← sub_eq_zero, ← asMap_sub, asMap_eq_zero_iff]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (Or.inl (eq_add_of_sub_eq' h))
    · right; right; linear_combination h
  · rintro (h | h | h)
    · subst h; exact Or.inl (sub_self _)
    · subst h; exact Or.inr (Or.inl (by ring))
    · subst h; exact Or.inr (Or.inr (by ring))

lemma card_asMap_fiber (y : F) :
    (Finset.univ.filter (fun r : F => asMap r = y)).card =
      if y ∈ Finset.univ.image (asMap (F := F)) then 3 else 0 := by
  by_cases hy : y ∈ Finset.univ.image (asMap (F := F))
  · simp only [hy, ↓reduceIte]
    rcases Finset.mem_image.mp hy with ⟨r₀, _, rfl⟩
    have hset : Finset.univ.filter (fun r : F => asMap r = asMap r₀) = {r₀, r₀ + 1, r₀ - 1} := by
      ext r
      simp [asMap_eq_iff]
    rw [hset]
    have h1 : r₀ ≠ r₀ + 1 := by
      intro h; apply one_ne_zero (α := F); linear_combination -h
    have h2 : r₀ ≠ r₀ - 1 := by
      intro h; apply one_ne_zero (α := F); linear_combination h
    have h3 : r₀ + 1 ≠ r₀ - 1 := by
      intro h
      apply one_ne_neg_one_char3 (F := F)
      linear_combination h
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h3]
    · simp [h1, h2]
  · simp only [hy, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hr
    exact hy (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)

lemma three_mul_card_asMap_image :
    3 * (Finset.univ.image (asMap (F := F))).card = Fintype.card F := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset F))
    (t := Finset.univ.image (asMap (F := F))) (f := asMap)
    (fun r hr => Finset.mem_image.mpr ⟨r, hr, rfl⟩)
  rw [Finset.card_univ] at h
  have hsum : (∑ y ∈ Finset.univ.image (asMap (F := F)),
      (Finset.univ.filter (fun r : F => asMap r = y)).card) =
      3 * (Finset.univ.image (asMap (F := F))).card := by
    calc ∑ y ∈ Finset.univ.image (asMap (F := F)),
          (Finset.univ.filter (fun r : F => asMap r = y)).card
        = ∑ _y ∈ Finset.univ.image (asMap (F := F)), 3 := by
            apply Finset.sum_congr rfl; intro y hy
            simp [card_asMap_fiber, hy]
      _ = 3 * (Finset.univ.image (asMap (F := F))).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
  linarith

lemma card_asMap_image :
    (Finset.univ.image (asMap (F := F))).card = Fintype.card F / 3 := by
  have h := three_mul_card_asMap_image (F := F)
  omega

/-- Nonzero squares in `F`. -/
noncomputable def nzSquares (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset F := by
  classical exact Finset.univ.filter (fun x : F => x ≠ 0 ∧ IsSquare x)

/-- Nonzero nonsquares in `F`. -/
noncomputable def nzNonSquares (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset F := by
  classical exact Finset.univ.filter (fun x : F => x ≠ 0 ∧ ¬ IsSquare x)

lemma mem_nzSquares {x : F} : x ∈ nzSquares F ↔ x ≠ 0 ∧ IsSquare x := by
  classical simp [nzSquares]

lemma mem_nzNonSquares {x : F} : x ∈ nzNonSquares F ↔ x ≠ 0 ∧ ¬ IsSquare x := by
  classical simp [nzNonSquares]

lemma two_mul_card_nzSquares : 2 * (nzSquares F).card = Fintype.card F - 1 := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset F).erase 0)
    (t := nzSquares F) (f := fun u : F => u ^ 2) (by
      intro u hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      exact mem_nzSquares.mpr ⟨pow_ne_zero 2 hu0, ⟨u, by ring⟩⟩)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h
  have hsum : (∑ b ∈ nzSquares F,
      (((Finset.univ : Finset F).erase 0).filter (fun u => u ^ 2 = b)).card) =
      2 * (nzSquares F).card := by
    calc ∑ b ∈ nzSquares F,
          (((Finset.univ : Finset F).erase 0).filter (fun u => u ^ 2 = b)).card
        = ∑ _b ∈ nzSquares F, 2 := by
            apply Finset.sum_congr rfl; intro b hb
            rcases mem_nzSquares.mp hb with ⟨hb0, ⟨u, hu⟩⟩
            have hu_sq : u ^ 2 = b := by rw [sq, ← hu]
            have hu0 : u ≠ 0 := by
              intro h0; subst h0; simp at hu_sq; exact hb0 hu_sq.symm
            have hset : ((Finset.univ : Finset F).erase 0).filter (fun v => v ^ 2 = b) = {u, -u} := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
                Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨_, hv⟩
                have hsq : v ^ 2 = u ^ 2 := hv.trans hu_sq.symm
                exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
              · rintro (rfl | rfl)
                · exact ⟨hu0, hu_sq⟩
                · exact ⟨neg_ne_zero.mpr hu0, by rw [neg_sq, hu_sq]⟩
            rw [hset, Finset.card_pair]
            intro heq
            apply one_ne_neg_one_char3 (F := F)
            have : u * 1 = u * (-1) := by simpa using heq
            exact mul_left_cancel₀ hu0 this
      _ = 2 * (nzSquares F).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  linarith

lemma card_nzSquares_add_nzNonSquares :
    (nzSquares F).card + (nzNonSquares F).card = Fintype.card F - 1 := by
  have hdisj : Disjoint (nzSquares F) (nzNonSquares F) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (mem_nzNonSquares.mp hx2).2 (mem_nzSquares.mp hx1).2
  have hunion : nzSquares F ∪ nzNonSquares F = (Finset.univ : Finset F).erase 0 := by
    ext x
    simp only [Finset.mem_union, mem_nzSquares, mem_nzNonSquares, Finset.mem_erase,
      Finset.mem_univ, and_true]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

lemma card_nzNonSquares_eq_card_nzSquares :
    (nzNonSquares F).card = (nzSquares F).card := by
  have h1 := two_mul_card_nzSquares (F := F)
  have h2 := card_nzSquares_add_nzNonSquares (F := F)
  omega

lemma card_nzSquares : (nzSquares F).card = (Fintype.card F - 1) / 2 := by
  have h := two_mul_card_nzSquares (F := F); omega

lemma card_nzNonSquares : (nzNonSquares F).card = (Fintype.card F - 1) / 2 := by
  rw [card_nzNonSquares_eq_card_nzSquares, card_nzSquares]

lemma isSquare_div_of_isSquare {b d : F} (hd : d ≠ 0) (hb : IsSquare b) (hd_sq : IsSquare d) :
    IsSquare (b / d) := by
  rcases hb with ⟨u, rfl⟩
  rcases hd_sq with ⟨v, rfl⟩
  exact ⟨u / v, by field_simp⟩

lemma isSquare_div_of_not_isSquare {b d : F} (hb : b ≠ 0) (hd : d ≠ 0)
    (hbn : ¬ IsSquare b) (hdn : ¬ IsSquare d) : IsSquare (b / d) := by
  have himg_sub : (nzSquares F).image (fun s => d * s) ⊆ nzNonSquares F := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    rcases mem_nzSquares.mp hs with ⟨hs0, ⟨u, rfl⟩⟩
    refine mem_nzNonSquares.mpr ⟨mul_ne_zero hd hs0, ?_⟩
    rintro ⟨v, hv⟩
    apply hdn
    have hu0 : u ≠ 0 := by intro h0; subst h0; simp at hs0
    refine ⟨v / u, ?_⟩
    field_simp
    linear_combination hv
  have himg_card : ((nzSquares F).image (fun s => d * s)).card = (nzNonSquares F).card := by
    rw [Finset.card_image_of_injective _ (mul_right_injective₀ hd),
      card_nzNonSquares_eq_card_nzSquares]
  have himg_eq : (nzSquares F).image (fun s => d * s) = nzNonSquares F :=
    Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
  have hbmem : b ∈ (nzSquares F).image (fun s => d * s) :=
    himg_eq ▸ mem_nzNonSquares.mpr ⟨hb, hbn⟩
  rcases Finset.mem_image.mp hbmem with ⟨s, hs, hds⟩
  have : b / d = s := by rw [← hds, mul_div_cancel_left₀ s hd]
  rw [this]
  exact (mem_nzSquares.mp hs).2

lemma not_isSquare_div_of_isSquare_not {b d : F} (hb : b ≠ 0) (hd : d ≠ 0)
    (hbs : IsSquare b) (hdn : ¬ IsSquare d) : ¬ IsSquare (b / d) := by
  rintro ⟨w, hw⟩
  rcases hbs with ⟨u, rfl⟩
  have hw0 : w ≠ 0 := by
    intro h0; subst h0; rw [zero_mul] at hw
    exact div_ne_zero hb hd hw
  apply hdn
  refine ⟨u / w, ?_⟩
  have hbd : u * u = (w * w) * d := by
    calc u * u = (u * u / d) * d := (div_mul_cancel₀ _ hd).symm
      _ = (w * w) * d := by rw [hw]
  field_simp
  linear_combination -hbd

lemma not_isSquare_div_of_not_isSquare {b d : F} (hd : d ≠ 0)
    (hbn : ¬ IsSquare b) (hds : IsSquare d) : ¬ IsSquare (b / d) := by
  rintro ⟨w, hw⟩
  rcases hds with ⟨v, rfl⟩
  apply hbn
  refine ⟨v * w, ?_⟩
  calc b = (b / (v * v)) * (v * v) := (div_mul_cancel₀ _ hd).symm
    _ = (w * w) * (v * v) := by rw [hw]
    _ = (v * w) * (v * w) := by ring

/-- Exact solution count of `d * t^3 - b * t = a` when `b / d = w^2` (`w ≠ 0`). -/
lemma card_cubic_minus_linear_same_class {b d w a : F}
    (hd : d ≠ 0) (hw : w ≠ 0) (hbd : b = d * w ^ 2) :
    (Finset.univ.filter (fun t : F => d * t ^ 3 - b * t = a)).card =
      if (d * w ^ 3)⁻¹ * a ∈ Finset.univ.image (asMap (F := F)) then 3 else 0 := by
  have hdw0 : d * w ^ 3 ≠ 0 := mul_ne_zero hd (pow_ne_zero 3 hw)
  have hbij :
      (Finset.univ.filter (fun t : F => d * t ^ 3 - b * t = a)).card =
      (Finset.univ.filter (fun r : F => asMap r = (d * w ^ 3)⁻¹ * a)).card := by
    refine Finset.card_bij (fun t _ => w⁻¹ * t) ?_ ?_ ?_
    · intro t ht
      have hteq : d * t ^ 3 - b * t = a := (Finset.mem_filter.mp ht).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold asMap
      have hmul : (d * w ^ 3) * ((w⁻¹ * t) ^ 3 - w⁻¹ * t) = d * t ^ 3 - b * t := by
        rw [hbd]; field_simp
      rw [← hteq, ← hmul, inv_mul_cancel_left₀ hdw0]
    · intro t₁ _ t₂ _ heq
      exact mul_left_cancel₀ (inv_ne_zero hw) heq
    · intro r hr
      have hreq : asMap r = (d * w ^ 3)⁻¹ * a := (Finset.mem_filter.mp hr).2
      refine ⟨w * r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_mul_cancel_left₀ hw r⟩
      have hmul : d * (w * r) ^ 3 - b * (w * r) = (d * w ^ 3) * asMap r := by
        unfold asMap; rw [hbd]; ring
      rw [hmul, hreq, mul_inv_cancel_left₀ hdw0]
  rw [hbij, card_asMap_fiber]

/-- When `b / d` is a nonsquare, `t ↦ d * t^3 - b * t` is bijective on `F`, so every fiber has
cardinality `1`. -/
lemma card_cubic_minus_linear_opp_class {b d a : F}
    (hd : d ≠ 0) (hnsq : ¬ IsSquare (b / d)) :
    (Finset.univ.filter (fun t : F => d * t ^ 3 - b * t = a)).card = 1 := by
  have hinj : Function.Injective (fun t : F => d * t ^ 3 - b * t) := by
    intro t₁ t₂ heq
    have hdiff : d * (t₁ - t₂) ^ 3 - b * (t₁ - t₂) = 0 := by
      rw [sub_cube_char3]
      linear_combination heq
    have hfac : (t₁ - t₂) * (d * (t₁ - t₂) ^ 2 - b) = 0 := by linear_combination hdiff
    rcases mul_eq_zero.mp hfac with h0 | hsq
    · exact sub_eq_zero.mp h0
    · exfalso
      apply hnsq
      refine ⟨t₁ - t₂, ?_⟩
      have h1 : d * (t₁ - t₂) ^ 2 = b := sub_eq_zero.mp hsq
      rw [← h1, mul_div_cancel_left₀ _ hd, sq]
  have hbij := Finite.injective_iff_bijective.mp hinj
  rcases hbij.2 a with ⟨t₀, ht₀⟩
  have hset : Finset.univ.filter (fun t : F => d * t ^ 3 - b * t = a) = {t₀} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ht => hinj (ht.trans ht₀.symm), fun h => h ▸ ht₀⟩
  rw [hset, Finset.card_singleton]

end Char3Primitives

/-! ### Part 2: Unified Ground Set, Rows, and Signings -/

/-- Ground elements for the signed two-sided cap-four point-link construction. -/
inductive PointLinkGround (F G : Type*)
  | root (color : Bool)
  | grid (t y : F)
  | aux (color side h : Bool) (t y : G)
  | dir (color side : Bool) (b : F) (tag : Bool)
  | pair (color side : Bool) (b : F) (S : Finset F)
  deriving DecidableEq

/-- Row index `(color, side, slope, intercept)`. -/
structure RowIdx (F : Type*) where
  color : Bool
  side : Bool
  slope : F
  intercept : F
  deriving DecidableEq

section Construction

variable {F G : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 3]
variable [Field G] [Fintype G] [DecidableEq G] [CharP G 2]

/-- Public grid polynomial: linear `b*t + c` on side `false`, cubic `b*t^3 + c` on side `true`. -/
def gridEval (side : Bool) (b c t : F) : F :=
  if side then b * t ^ 3 + c else b * t + c

/-- Auxiliary characteristic-2 line with square-root shift on channel `h = true`. -/
noncomputable def auxEval (ι : F ↪ G) (b c : F) (h : Bool) (t : G) : G :=
  ι c + ι b * t + if h then sqrt2 (ι b) else 0

/-- Root block `{root r.color}` (size `1`). -/
def rootBlock (r : RowIdx F) : Finset (PointLinkGround F G) :=
  {PointLinkGround.root r.color}

/-- Public grid block `{(t, gridEval r.side r.slope r.intercept t) | t ∈ F}` (size `q`). -/
def gridBlock (r : RowIdx F) : Finset (PointLinkGround F G) :=
  Finset.univ.image (fun t : F => PointLinkGround.grid t (gridEval r.side r.slope r.intercept t))

/-- Characteristic-2 auxiliary block (size `2 * Q`). -/
noncomputable def auxBlock (ι : F ↪ G) (r : RowIdx F) : Finset (PointLinkGround F G) :=
  (Finset.univ ×ˢ Finset.univ : Finset (Bool × G)).image
    (fun p => PointLinkGround.aux r.color r.side p.1 p.2
      (auxEval ι r.slope r.intercept p.1 p.2))

/-- Constant-sign direction markers (size `2`). -/
def dirBlock (r : RowIdx F) : Finset (PointLinkGround F G) :=
  Finset.univ.image (fun tag : Bool => PointLinkGround.dir r.color r.side r.slope tag)

/-- Private opposite-signed intercept-pair markers (size `q - 1`). -/
def pairBlock (r : RowIdx F) : Finset (PointLinkGround F G) :=
  (Finset.univ.erase r.intercept).image
    (fun d : F => PointLinkGround.pair r.color r.side r.slope ({r.intercept, d} : Finset F))

/-- Full row `V_r` of width `2 * q + 2 * Q + 2`. -/
noncomputable def pointLinkRow (ι : F ↪ G) (r : RowIdx F) : Finset (PointLinkGround F G) :=
  rootBlock r ∪ gridBlock r ∪ auxBlock ι r ∪ dirBlock r ∪ pairBlock r

/-- Explicit row-level incidence signing `rowSign` taking values in `Bool`. -/
noncomputable def rowSign (e : F ≃ Fin (Fintype.card F)) (ι : F ↪ G)
    (tr : G →+ ZMod 2) (lam : G) (r : RowIdx F) : PointLinkGround F G → Bool
  | .root _ => r.side
  | .grid _ _ => r.color
  | .aux _ _ _ t _ => decide (tr (lam * ι r.slope * t ^ 2) = 1)
  | .dir _ _ _ _ => false
  | .pair _ _ _ S =>
      letI : Decidable (∃ d ∈ S, d ≠ r.intercept ∧ e r.intercept < e d) := Classical.propDecidable _
      decide (∃ d ∈ S, d ≠ r.intercept ∧ e r.intercept < e d)

/-! #### Block Cardinalities, Disjointness, and Row Injectivity -/

lemma card_rootBlock (r : RowIdx F) : (rootBlock (G := G) r).card = 1 :=
  Finset.card_singleton _

lemma card_gridBlock (r : RowIdx F) : (gridBlock (G := G) r).card = Fintype.card F := by
  unfold gridBlock
  rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => by injection h), Finset.card_univ]

lemma card_auxBlock (ι : F ↪ G) (r : RowIdx F) :
    (auxBlock ι r).card = 2 * Fintype.card G := by
  unfold auxBlock
  rw [Finset.card_image_of_injective]
  · simp [Finset.card_product]
  · rintro ⟨h₁, t₁⟩ ⟨h₂, t₂⟩ h
    injection h with _ _ hh ht _
    exact Prod.ext hh ht

lemma card_dirBlock (r : RowIdx F) : (dirBlock (G := G) r).card = 2 := by
  unfold dirBlock
  rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => by injection h)]
  simp

lemma card_pairBlock (r : RowIdx F) : (pairBlock (G := G) r).card = Fintype.card F - 1 := by
  unfold pairBlock
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  · intro d₁ hd₁ d₂ hd₂ heq
    have hS : ({r.intercept, d₁} : Finset F) = {r.intercept, d₂} := by injection heq
    have hd₁_ne : d₁ ≠ r.intercept := (Finset.mem_erase.mp hd₁).1
    have hmem : d₁ ∈ ({r.intercept, d₂} : Finset F) := hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hmem with h | h
    · exact (hd₁_ne h).elim
    · exact Finset.mem_singleton.mp h

lemma mem_rootBlock_iff {r : RowIdx F} {x : PointLinkGround F G} :
    x ∈ rootBlock r ↔ x = PointLinkGround.root r.color :=
  Finset.mem_singleton

lemma mem_gridBlock_iff {r : RowIdx F} {x : PointLinkGround F G} :
    x ∈ gridBlock r ↔ ∃ t : F, x = PointLinkGround.grid t (gridEval r.side r.slope r.intercept t) := by
  simp [gridBlock, eq_comm]

lemma mem_auxBlock_iff {ι : F ↪ G} {r : RowIdx F} {x : PointLinkGround F G} :
    x ∈ auxBlock ι r ↔
      ∃ h : Bool, ∃ t : G,
        x = PointLinkGround.aux r.color r.side h t (auxEval ι r.slope r.intercept h t) := by
  unfold auxBlock
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_self, true_and, Prod.exists]
  exact ⟨fun ⟨h, t, heq⟩ => ⟨h, t, heq.symm⟩, fun ⟨h, t, heq⟩ => ⟨h, t, heq.symm⟩⟩

lemma mem_dirBlock_iff {r : RowIdx F} {x : PointLinkGround F G} :
    x ∈ dirBlock r ↔ ∃ tag : Bool, x = PointLinkGround.dir r.color r.side r.slope tag := by
  unfold dirBlock
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨tag, heq⟩ => ⟨tag, heq.symm⟩, fun ⟨tag, heq⟩ => ⟨tag, heq.symm⟩⟩

lemma mem_pairBlock_iff {r : RowIdx F} {x : PointLinkGround F G} :
    x ∈ pairBlock r ↔
      ∃ d : F, d ≠ r.intercept ∧
        x = PointLinkGround.pair r.color r.side r.slope ({r.intercept, d} : Finset F) := by
  unfold pairBlock
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun ⟨d, hd, heq⟩ => ⟨d, hd, heq.symm⟩, fun ⟨d, hd, heq⟩ => ⟨d, hd, heq.symm⟩⟩

lemma mem_pointLinkRow_root {ι : F ↪ G} {r : RowIdx F} {c : Bool} :
    PointLinkGround.root c ∈ pointLinkRow ι r ↔ c = r.color := by
  simp [pointLinkRow, mem_rootBlock_iff, mem_gridBlock_iff, mem_auxBlock_iff, mem_dirBlock_iff,
    mem_pairBlock_iff]

lemma mem_pointLinkRow_grid {ι : F ↪ G} {r : RowIdx F} {t y : F} :
    PointLinkGround.grid t y ∈ pointLinkRow ι r ↔ y = gridEval r.side r.slope r.intercept t := by
  simp [pointLinkRow, mem_rootBlock_iff, mem_gridBlock_iff, mem_auxBlock_iff, mem_dirBlock_iff,
    mem_pairBlock_iff]

lemma mem_pointLinkRow_aux {ι : F ↪ G} {r : RowIdx F} {col side h : Bool} {t y : G} :
    PointLinkGround.aux col side h t y ∈ pointLinkRow ι r ↔
      col = r.color ∧ side = r.side ∧ y = auxEval ι r.slope r.intercept h t := by
  simp [pointLinkRow, mem_rootBlock_iff, mem_gridBlock_iff, mem_auxBlock_iff, mem_dirBlock_iff,
    mem_pairBlock_iff]

lemma mem_pointLinkRow_dir {ι : F ↪ G} {r : RowIdx F} {col side : Bool} {b : F} {tag : Bool} :
    PointLinkGround.dir col side b tag ∈ pointLinkRow ι r ↔
      col = r.color ∧ side = r.side ∧ b = r.slope := by
  simp [pointLinkRow, mem_rootBlock_iff, mem_gridBlock_iff, mem_auxBlock_iff, mem_dirBlock_iff,
    mem_pairBlock_iff]

lemma mem_pointLinkRow_pair {ι : F ↪ G} {r : RowIdx F} {col side : Bool} {b : F} {S : Finset F} :
    PointLinkGround.pair col side b S ∈ pointLinkRow ι r ↔
      col = r.color ∧ side = r.side ∧ b = r.slope ∧
        ∃ d : F, d ≠ r.intercept ∧ S = {r.intercept, d} := by
  simp only [pointLinkRow, Finset.mem_union, mem_rootBlock_iff, mem_gridBlock_iff, mem_auxBlock_iff,
    mem_dirBlock_iff, mem_pairBlock_iff, reduceCtorEq, exists_false, or_false, false_or,
    PointLinkGround.pair.injEq]
  constructor
  · rintro ⟨d, hd, h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, d, hd, h4⟩
  · rintro ⟨h1, h2, h3, d, hd, h4⟩; exact ⟨d, hd, h1, h2, h3, h4⟩

lemma card_pointLinkRow (ι : F ↪ G) (r : RowIdx F) :
    (pointLinkRow ι r).card = 2 * Fintype.card F + 2 * Fintype.card G + 2 := by
  have h1 : Disjoint (rootBlock (G := G) r) (gridBlock r) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [mem_rootBlock_iff] at hx1; rw [mem_gridBlock_iff] at hx2
    rcases hx2 with ⟨_, h⟩; rw [hx1] at h; cases h
  have h2 : Disjoint (rootBlock (G := G) r ∪ gridBlock r) (auxBlock ι r) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [mem_auxBlock_iff] at hx2; rcases hx2 with ⟨_, _, hx⟩
    rw [hx] at hx1
    simp [mem_rootBlock_iff, mem_gridBlock_iff] at hx1
  have h3 : Disjoint (rootBlock (G := G) r ∪ gridBlock r ∪ auxBlock ι r) (dirBlock r) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [mem_dirBlock_iff] at hx2; rcases hx2 with ⟨_, hx⟩
    rw [hx] at hx1
    simp [mem_rootBlock_iff, mem_gridBlock_iff, mem_auxBlock_iff] at hx1
  have h4 : Disjoint (rootBlock (G := G) r ∪ gridBlock r ∪ auxBlock ι r ∪ dirBlock r) (pairBlock r) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [mem_pairBlock_iff] at hx2; rcases hx2 with ⟨_, _, hx⟩
    rw [hx] at hx1
    simp [mem_rootBlock_iff, mem_gridBlock_iff, mem_auxBlock_iff, mem_dirBlock_iff] at hx1
  unfold pointLinkRow
  rw [Finset.card_union_of_disjoint h4, Finset.card_union_of_disjoint h3,
    Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1,
    card_rootBlock, card_gridBlock, card_auxBlock, card_dirBlock, card_pairBlock]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  omega

lemma pointLinkRow_injective (ι : F ↪ G) : Function.Injective (pointLinkRow (F := F) ι) := by
  intro r₁ r₂ heq
  have hcol : r₁.color = r₂.color := by
    have hmem : PointLinkGround.root r₁.color ∈ pointLinkRow ι r₂ :=
      heq ▸ mem_pointLinkRow_root.mpr rfl
    exact mem_pointLinkRow_root.mp hmem
  have hdir : r₁.side = r₂.side ∧ r₁.slope = r₂.slope := by
    have hmem : PointLinkGround.dir r₁.color r₁.side r₁.slope false ∈ pointLinkRow ι r₂ :=
      heq ▸ mem_pointLinkRow_dir.mpr ⟨rfl, rfl, rfl⟩
    rcases mem_pointLinkRow_dir.mp hmem with ⟨_, hs, hb⟩
    exact ⟨hs, hb⟩
  have hint : r₁.intercept = r₂.intercept := by
    have hg0 : ∀ s b c, gridEval (F := F) s b c 0 = c := by
      intro s b c; cases s <;> simp [gridEval]
    have hmem : PointLinkGround.grid (G := G) 0 r₁.intercept ∈ pointLinkRow ι r₂ := by
      rw [← heq, mem_pointLinkRow_grid, hg0]
    simpa [hg0] using (mem_pointLinkRow_grid.mp hmem)
  cases r₁; cases r₂
  simp only at hcol hdir hint
  subst hcol; subst hint; rcases hdir with ⟨rfl, rfl⟩; rfl

/-- Lifted family-level incidence signing `Finset (PointLinkGround F G) → PointLinkGround F G → Bool`. -/
noncomputable def pointLinkSign (e : F ≃ Fin (Fintype.card F)) (ι : F ↪ G)
    (tr : G →+ ZMod 2) (lam : G) (A : Finset (PointLinkGround F G))
    (x : PointLinkGround F G) : Bool := by
  classical
  exact if h : ∃ r : RowIdx F, pointLinkRow ι r = A then
    rowSign e ι tr lam (Classical.choose h) x
  else false

lemma pointLinkSign_row (e : F ≃ Fin (Fintype.card F)) (ι : F ↪ G)
    (tr : G →+ ZMod 2) (lam : G) (r : RowIdx F) (x : PointLinkGround F G) :
    pointLinkSign e ι tr lam (pointLinkRow ι r) x = rowSign e ι tr lam r x := by
  classical
  unfold pointLinkSign
  have hex : ∃ r' : RowIdx F, pointLinkRow ι r' = pointLinkRow ι r := ⟨r, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hchoose : Classical.choose hex = r := pointLinkRow_injective ι (Classical.choose_spec hex)
  rw [hchoose]

/-! #### Block-by-Block Intersection Decomposition & Conflict Counts -/

lemma inter_decomp (ι : F ↪ G) (r₁ r₂ : RowIdx F) :
    pointLinkRow ι r₁ ∩ pointLinkRow ι r₂ =
      (rootBlock r₁ ∩ rootBlock r₂) ∪
      (gridBlock r₁ ∩ gridBlock r₂) ∪
      (auxBlock ι r₁ ∩ auxBlock ι r₂) ∪
      (dirBlock r₁ ∩ dirBlock r₂) ∪
      (pairBlock r₁ ∩ pairBlock r₂) := by
  ext x
  cases x with
  | root c =>
    simp [mem_pointLinkRow_root, mem_rootBlock_iff, mem_gridBlock_iff, mem_auxBlock_iff,
      mem_dirBlock_iff, mem_pairBlock_iff]
  | grid t y =>
    simp [mem_pointLinkRow_grid, mem_rootBlock_iff, mem_gridBlock_iff, mem_auxBlock_iff,
      mem_dirBlock_iff, mem_pairBlock_iff]
  | aux col side h t y =>
    simp [mem_pointLinkRow_aux, mem_rootBlock_iff, mem_gridBlock_iff, mem_auxBlock_iff,
      mem_dirBlock_iff, mem_pairBlock_iff]
  | dir col side b tag =>
    simp [mem_pointLinkRow_dir, mem_rootBlock_iff, mem_gridBlock_iff, mem_auxBlock_iff,
      mem_dirBlock_iff, mem_pairBlock_iff]
  | pair col side b S =>
    simp only [Finset.mem_inter, Finset.mem_union, mem_pointLinkRow_pair, mem_rootBlock_iff,
      mem_gridBlock_iff, mem_auxBlock_iff, mem_dirBlock_iff, mem_pairBlock_iff, reduceCtorEq,
      exists_false, and_false, or_false, false_or, PointLinkGround.pair.injEq]
    constructor
    · rintro ⟨⟨h1, h2, h3, d1, hd1, hS1⟩, ⟨h1', h2', h3', d2, hd2, hS2⟩⟩
      exact ⟨⟨d1, hd1, h1, h2, h3, hS1⟩, ⟨d2, hd2, h1', h2', h3', hS2⟩⟩
    · rintro ⟨⟨d1, hd1, h1, h2, h3, hS1⟩, ⟨d2, hd2, h1', h2', h3', hS2⟩⟩
      exact ⟨⟨h1, h2, h3, d1, hd1, hS1⟩, ⟨h1', h2', h3', d2, hd2, hS2⟩⟩

lemma card_inter_decomp (ι : F ↪ G) (r₁ r₂ : RowIdx F) :
    (pointLinkRow ι r₁ ∩ pointLinkRow ι r₂).card =
      (rootBlock (G := G) r₁ ∩ rootBlock r₂).card +
      (gridBlock (G := G) r₁ ∩ gridBlock r₂).card +
      (auxBlock ι r₁ ∩ auxBlock ι r₂).card +
      (dirBlock (G := G) r₁ ∩ dirBlock r₂).card +
      (pairBlock (G := G) r₁ ∩ pairBlock r₂).card := by
  rw [inter_decomp]
  have hd1 : Disjoint (rootBlock (G := G) r₁ ∩ rootBlock r₂) (gridBlock r₁ ∩ gridBlock r₂) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := mem_rootBlock_iff.mp (Finset.mem_inter.mp hx1).1
    have h2 := mem_gridBlock_iff.mp (Finset.mem_inter.mp hx2).1
    rcases h2 with ⟨_, h2⟩; rw [h1] at h2; cases h2
  have hd2 : Disjoint ((rootBlock (G := G) r₁ ∩ rootBlock r₂) ∪ (gridBlock r₁ ∩ gridBlock r₂))
      (auxBlock ι r₁ ∩ auxBlock ι r₂) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases mem_auxBlock_iff.mp (Finset.mem_inter.mp hx2).1 with ⟨_, _, hx⟩
    rw [hx] at hx1
    simp [mem_rootBlock_iff, mem_gridBlock_iff] at hx1
  have hd3 : Disjoint ((rootBlock (G := G) r₁ ∩ rootBlock r₂) ∪ (gridBlock r₁ ∩ gridBlock r₂) ∪
      (auxBlock ι r₁ ∩ auxBlock ι r₂)) (dirBlock r₁ ∩ dirBlock r₂) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases mem_dirBlock_iff.mp (Finset.mem_inter.mp hx2).1 with ⟨_, hx⟩
    rw [hx] at hx1
    simp [mem_rootBlock_iff, mem_gridBlock_iff, mem_auxBlock_iff] at hx1
  have hd4 : Disjoint ((rootBlock (G := G) r₁ ∩ rootBlock r₂) ∪ (gridBlock r₁ ∩ gridBlock r₂) ∪
      (auxBlock ι r₁ ∩ auxBlock ι r₂) ∪ (dirBlock r₁ ∩ dirBlock r₂))
      (pairBlock r₁ ∩ pairBlock r₂) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases mem_pairBlock_iff.mp (Finset.mem_inter.mp hx2).1 with ⟨_, _, hx⟩
    rw [hx] at hx1
    simp [mem_rootBlock_iff, mem_gridBlock_iff, mem_auxBlock_iff, mem_dirBlock_iff] at hx1
  rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
    Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

lemma signConflicts_decomp (e : F ≃ Fin (Fintype.card F)) (ι : F ↪ G)
    (tr : G →+ ZMod 2) (lam : G) (r₁ r₂ : RowIdx F) :
    signConflicts (pointLinkSign e ι tr lam) (pointLinkRow ι r₁) (pointLinkRow ι r₂) =
      ((rootBlock (G := G) r₁ ∩ rootBlock r₂).filter
          (fun x => rowSign e ι tr lam r₁ x ≠ rowSign e ι tr lam r₂ x)).card +
      ((gridBlock (G := G) r₁ ∩ gridBlock r₂).filter
          (fun x => rowSign e ι tr lam r₁ x ≠ rowSign e ι tr lam r₂ x)).card +
      ((auxBlock ι r₁ ∩ auxBlock ι r₂).filter
          (fun x => rowSign e ι tr lam r₁ x ≠ rowSign e ι tr lam r₂ x)).card +
      ((dirBlock (G := G) r₁ ∩ dirBlock r₂).filter
          (fun x => rowSign e ι tr lam r₁ x ≠ rowSign e ι tr lam r₂ x)).card +
      ((pairBlock (G := G) r₁ ∩ pairBlock r₂).filter
          (fun x => rowSign e ι tr lam r₁ x ≠ rowSign e ι tr lam r₂ x)).card := by
  unfold signConflicts
  have hcongr :
      ((pointLinkRow ι r₁ ∩ pointLinkRow ι r₂).filter
        (fun x => pointLinkSign e ι tr lam (pointLinkRow ι r₁) x ≠
          pointLinkSign e ι tr lam (pointLinkRow ι r₂) x)) =
      ((pointLinkRow ι r₁ ∩ pointLinkRow ι r₂).filter
        (fun x => rowSign e ι tr lam r₁ x ≠ rowSign e ι tr lam r₂ x)) := by
    apply Finset.filter_congr
    intro x _; simp [pointLinkSign_row]
  rw [hcongr, inter_decomp]
  set P : PointLinkGround F G → Prop := fun x => rowSign e ι tr lam r₁ x ≠ rowSign e ι tr lam r₂ x
  have hfilt : ∀ s t : Finset (PointLinkGround F G), Disjoint s t →
      ((s ∪ t).filter P).card = (s.filter P).card + (t.filter P).card := by
    intro s t hdisj
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hd1 : Disjoint (rootBlock (G := G) r₁ ∩ rootBlock r₂) (gridBlock r₁ ∩ gridBlock r₂) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := mem_rootBlock_iff.mp (Finset.mem_inter.mp hx1).1
    have h2 := mem_gridBlock_iff.mp (Finset.mem_inter.mp hx2).1
    rcases h2 with ⟨_, h2⟩; rw [h1] at h2; cases h2
  have hd2 : Disjoint ((rootBlock (G := G) r₁ ∩ rootBlock r₂) ∪ (gridBlock r₁ ∩ gridBlock r₂))
      (auxBlock ι r₁ ∩ auxBlock ι r₂) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases mem_auxBlock_iff.mp (Finset.mem_inter.mp hx2).1 with ⟨_, _, hx⟩
    rw [hx] at hx1; simp [mem_rootBlock_iff, mem_gridBlock_iff] at hx1
  have hd3 : Disjoint ((rootBlock (G := G) r₁ ∩ rootBlock r₂) ∪ (gridBlock r₁ ∩ gridBlock r₂) ∪
      (auxBlock ι r₁ ∩ auxBlock ι r₂)) (dirBlock r₁ ∩ dirBlock r₂) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases mem_dirBlock_iff.mp (Finset.mem_inter.mp hx2).1 with ⟨_, hx⟩
    rw [hx] at hx1; simp [mem_rootBlock_iff, mem_gridBlock_iff, mem_auxBlock_iff] at hx1
  have hd4 : Disjoint ((rootBlock (G := G) r₁ ∩ rootBlock r₂) ∪ (gridBlock r₁ ∩ gridBlock r₂) ∪
      (auxBlock ι r₁ ∩ auxBlock ι r₂) ∪ (dirBlock r₁ ∩ dirBlock r₂))
      (pairBlock r₁ ∩ pairBlock r₂) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases mem_pairBlock_iff.mp (Finset.mem_inter.mp hx2).1 with ⟨_, _, hx⟩
    rw [hx] at hx1; simp [mem_rootBlock_iff, mem_gridBlock_iff, mem_auxBlock_iff, mem_dirBlock_iff] at hx1
  rw [hfilt _ _ hd4, hfilt _ _ hd3, hfilt _ _ hd2, hfilt _ _ hd1]

/-! #### Exact Intersection & Conflict Formulas for Each of the 5 Blocks -/

lemma card_rootBlock_inter (r₁ r₂ : RowIdx F) :
    (rootBlock (G := G) r₁ ∩ rootBlock r₂).card = if r₁.color = r₂.color then 1 else 0 := by
  by_cases hc : r₁.color = r₂.color
  · simp [rootBlock, hc]
  · have h : rootBlock (G := G) r₁ ∩ rootBlock r₂ = ∅ := by
      ext x; simp [rootBlock, hc]
    simp [h, hc]

lemma conflicts_rootBlock (e : F ≃ Fin (Fintype.card F)) (ι : F ↪ G)
    (tr : G →+ ZMod 2) (lam : G) (r₁ r₂ : RowIdx F) :
    ((rootBlock (G := G) r₁ ∩ rootBlock r₂).filter
        (fun x => rowSign e ι tr lam r₁ x ≠ rowSign e ι tr lam r₂ x)).card =
      if r₁.color = r₂.color ∧ r₁.side ≠ r₂.side then 1 else 0 := by
  by_cases hc : r₁.color = r₂.color
  · have hinter : rootBlock (G := G) r₁ ∩ rootBlock r₂ = {PointLinkGround.root r₁.color} := by
      ext x; simp [rootBlock, hc]
    rw [hinter]
    by_cases hs : r₁.side = r₂.side
    · simp [hc, hs, rowSign]
    · simp [hc, hs, rowSign, Finset.filter_singleton]
  · have hinter : rootBlock (G := G) r₁ ∩ rootBlock r₂ = ∅ := by
      ext x; simp [rootBlock, hc]
    simp [hinter, hc]

lemma card_gridBlock_inter (r₁ r₂ : RowIdx F) :
    (gridBlock (G := G) r₁ ∩ gridBlock r₂).card =
      (Finset.univ.filter (fun t : F =>
        gridEval r₁.side r₁.slope r₁.intercept t =
          gridEval r₂.side r₂.slope r₂.intercept t)).card := by
  refine Finset.card_bij (fun x _ => match x with | .grid t _ => t | _ => 0) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
    rcases mem_gridBlock_iff.mp hx1 with ⟨t₁, rfl⟩
    rcases mem_gridBlock_iff.mp hx2 with ⟨t₂, h2⟩
    injection h2 with ht hy
    subst ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases mem_gridBlock_iff.mp (Finset.mem_inter.mp hx₁).1 with ⟨t₁, rfl⟩
    rcases mem_gridBlock_iff.mp (Finset.mem_inter.mp hx₂).1 with ⟨t₂, rfl⟩
    dsimp at heq
    subst heq; rfl
  · intro t ht
    have hteq := (Finset.mem_filter.mp ht).2
    refine ⟨PointLinkGround.grid t (gridEval r₁.side r₁.slope r₁.intercept t), ?_, rfl⟩
    exact Finset.mem_inter.mpr
      ⟨mem_gridBlock_iff.mpr ⟨t, rfl⟩, mem_gridBlock_iff.mpr ⟨t, by rw [hteq]⟩⟩

lemma conflicts_gridBlock (e : F ≃ Fin (Fintype.card F)) (ι : F ↪ G)
    (tr : G →+ ZMod 2) (lam : G) (r₁ r₂ : RowIdx F) :
    ((gridBlock (G := G) r₁ ∩ gridBlock r₂).filter
        (fun x => rowSign e ι tr lam r₁ x ≠ rowSign e ι tr lam r₂ x)).card =
      if r₁.color = r₂.color then 0 else (gridBlock (G := G) r₁ ∩ gridBlock r₂).card := by
  by_cases hc : r₁.color = r₂.color
  · simp only [hc, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    rcases mem_gridBlock_iff.mp (Finset.mem_inter.mp hx).1 with ⟨t, rfl⟩
    simp [rowSign, hc]
  · simp only [hc, ↓reduceIte]
    have hfilt :
        (gridBlock (G := G) r₁ ∩ gridBlock r₂).filter
          (fun x => rowSign e ι tr lam r₁ x ≠ rowSign e ι tr lam r₂ x) =
        gridBlock (G := G) r₁ ∩ gridBlock r₂ := by
      apply Finset.filter_true_of_mem
      intro x hx
      rcases mem_gridBlock_iff.mp (Finset.mem_inter.mp hx).1 with ⟨t, rfl⟩
      simpa [rowSign] using hc
    rw [hfilt]

lemma gridBlock_inter_same_side_same_slope {r₁ r₂ : RowIdx F}
    (hs : r₁.side = r₂.side) (hb : r₁.slope = r₂.slope) (hc : r₁.intercept ≠ r₂.intercept) :
    (gridBlock (G := G) r₁ ∩ gridBlock r₂).card = 0 := by
  rw [card_gridBlock_inter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _ h
  cases hside : r₁.side
  · simp only [← hs, hside, hb, gridEval, Bool.false_eq_true, ↓reduceIte] at h
    exact hc (add_left_cancel h)
  · simp only [← hs, hside, hb, gridEval, ↓reduceIte] at h
    exact hc (add_left_cancel h)

lemma gridBlock_inter_same_side_diff_slope {r₁ r₂ : RowIdx F}
    (hs : r₁.side = r₂.side) (hb : r₁.slope ≠ r₂.slope) :
    (gridBlock (G := G) r₁ ∩ gridBlock r₂).card = 1 := by
  rw [card_gridBlock_inter]
  have hsub0 : r₁.slope - r₂.slope ≠ 0 := sub_ne_zero.mpr hb
  cases hside : r₁.side
  · have h2 : r₂.side = false := hs.symm.trans hside
    set t₀ : F := (r₁.slope - r₂.slope)⁻¹ * (r₂.intercept - r₁.intercept)
    have hset : Finset.univ.filter (fun t : F =>
        gridEval false r₁.slope r₁.intercept t =
          gridEval r₂.side r₂.slope r₂.intercept t) = {t₀} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        h2, gridEval, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        have hlin : (r₁.slope - r₂.slope) * t = r₂.intercept - r₁.intercept := by linear_combination h
        calc t = (r₁.slope - r₂.slope)⁻¹ * ((r₁.slope - r₂.slope) * t) := (inv_mul_cancel_left₀ hsub0 t).symm
          _ = t₀ := by rw [hlin]
      · rintro rfl
        have hmul : (r₁.slope - r₂.slope) * t₀ = r₂.intercept - r₁.intercept :=
          mul_inv_cancel_left₀ hsub0 _
        linear_combination hmul
    rw [hset, Finset.card_singleton]
  · have h2 : r₂.side = true := hs.symm.trans hside
    rcases cube_bijective_char3.2 ((r₁.slope - r₂.slope)⁻¹ * (r₂.intercept - r₁.intercept)) with ⟨t₀, ht₀⟩
    dsimp only at ht₀
    have hset : Finset.univ.filter (fun t : F =>
        gridEval true r₁.slope r₁.intercept t =
          gridEval r₂.side r₂.slope r₂.intercept t) = {t₀} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        h2, gridEval, ↓reduceIte]
      constructor
      · intro h
        have hlin : (r₁.slope - r₂.slope) * t ^ 3 = r₂.intercept - r₁.intercept := by linear_combination h
        apply cube_injective_char3
        dsimp only
        calc t ^ 3 = (r₁.slope - r₂.slope)⁻¹ * ((r₁.slope - r₂.slope) * t ^ 3) :=
              (inv_mul_cancel_left₀ hsub0 (t ^ 3)).symm
          _ = t₀ ^ 3 := by rw [hlin, ht₀]
      · intro ht
        rw [ht]
        have hmul : (r₁.slope - r₂.slope) * t₀ ^ 3 = r₂.intercept - r₁.intercept := by
          rw [ht₀, mul_inv_cancel_left₀ hsub0]
        linear_combination hmul
    rw [hset, Finset.card_singleton]

lemma auxBlock_inter_empty_of_ne_color_or_side (ι : F ↪ G) {r₁ r₂ : RowIdx F}
    (h : r₁.color ≠ r₂.color ∨ r₁.side ≠ r₂.side) :
    auxBlock ι r₁ ∩ auxBlock ι r₂ = ∅ := by
  ext x
  simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro hx1 hx2
  rcases mem_auxBlock_iff.mp hx1 with ⟨h₁, t₁, rfl⟩
  rcases mem_auxBlock_iff.mp hx2 with ⟨h₂, t₂, heq⟩
  injection heq with hc hs _ _ _
  rcases h with h | h <;> exact h (by assumption)

lemma auxBlock_inter_empty_of_same_slope (ι : F ↪ G) {r₁ r₂ : RowIdx F}
    (hb : r₁.slope = r₂.slope) (hc : r₁.intercept ≠ r₂.intercept) :
    auxBlock ι r₁ ∩ auxBlock ι r₂ = ∅ := by
  ext x
  simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro hx1 hx2
  rcases mem_auxBlock_iff.mp hx1 with ⟨h₁, t₁, rfl⟩
  rcases mem_auxBlock_iff.mp hx2 with ⟨h₂, t₂, heq⟩
  injection heq with _ _ hh ht hy
  subst hh; subst ht
  unfold auxEval at hy
  rw [hb] at hy
  have hic : ι r₁.intercept = ι r₂.intercept := by
    have := add_right_cancel hy
    exact add_right_cancel this
  exact hc (ι.injective hic)

lemma auxBlock_inter_same_side_diff_slope (e : F ≃ Fin (Fintype.card F)) (ι : F ↪ G)
    (tr : G →+ ZMod 2) (lam : G) (hlam : tr lam = 1) {r₁ r₂ : RowIdx F}
    (hcol : r₁.color = r₂.color) (hside : r₁.side = r₂.side) (hb : r₁.slope ≠ r₂.slope) :
    (auxBlock ι r₁ ∩ auxBlock ι r₂).card = 2 ∧
    ((auxBlock ι r₁ ∩ auxBlock ι r₂).filter
        (fun x => rowSign e ι tr lam r₁ x ≠ rowSign e ι tr lam r₂ x)).card = 1 := by
  set dB : G := ι r₁.slope + ι r₂.slope
  have hdB0 : dB ≠ 0 := by
    intro h0
    have heq : ι r₁.slope = ι r₂.slope := by
      calc ι r₁.slope = ι r₁.slope + (ι r₂.slope + ι r₂.slope) := by rw [add_self_char2, add_zero]
        _ = dB + ι r₂.slope := by ring
        _ = ι r₂.slope := by rw [h0, zero_add]
    exact hb (ι.injective heq)
  set t₀ : G := dB⁻¹ * (ι r₁.intercept + ι r₂.intercept)
  set t₁ : G := dB⁻¹ * (ι r₁.intercept + ι r₂.intercept + sqrt2 dB)
  set x₀ : PointLinkGround F G :=
    PointLinkGround.aux r₁.color r₁.side false t₀ (auxEval ι r₁.slope r₁.intercept false t₀)
  set x₁ : PointLinkGround F G :=
    PointLinkGround.aux r₁.color r₁.side true t₁ (auxEval ι r₁.slope r₁.intercept true t₁)
  have ht_solve : ∀ h : Bool, ∀ t : G,
      auxEval ι r₁.slope r₁.intercept h t = auxEval ι r₂.slope r₂.intercept h t ↔
        t = if h then t₁ else t₀ := by
    intro h t
    unfold auxEval
    constructor
    · intro hy
      have hlin : dB * t =
          (ι r₁.intercept + ι r₂.intercept) + if h then sqrt2 dB else 0 := by
        cases h
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hy ⊢
          calc dB * t = (ι r₁.slope * t + ι r₂.slope * t) := by ring
            _ = (ι r₁.intercept + ι r₁.slope * t) + (ι r₂.intercept + ι r₂.slope * t) +
                (ι r₁.intercept + ι r₂.intercept) := by
                  have h1 := add_self_char2 (ι r₁.intercept)
                  have h2 := add_self_char2 (ι r₂.intercept)
                  linear_combination -h1 - h2
            _ = ι r₁.intercept + ι r₂.intercept := by rw [hy, add_self_char2, zero_add]
        · simp only [↓reduceIte] at hy ⊢
          have hsq : sqrt2 (ι r₁.slope) + sqrt2 (ι r₂.slope) = sqrt2 dB := (sqrt2_add _ _).symm
          calc dB * t = ι r₁.slope * t + ι r₂.slope * t := by ring
            _ = (ι r₁.intercept + ι r₁.slope * t + sqrt2 (ι r₁.slope)) +
                (ι r₂.intercept + ι r₂.slope * t + sqrt2 (ι r₂.slope)) +
                (ι r₁.intercept + ι r₂.intercept + (sqrt2 (ι r₁.slope) + sqrt2 (ι r₂.slope))) := by
                  have h1 := add_self_char2 (ι r₁.intercept)
                  have h2 := add_self_char2 (ι r₂.intercept)
                  have h3 := add_self_char2 (sqrt2 (ι r₁.slope))
                  have h4 := add_self_char2 (sqrt2 (ι r₂.slope))
                  linear_combination -h1 - h2 - h3 - h4
            _ = ι r₁.intercept + ι r₂.intercept + sqrt2 dB := by
                  rw [hy, add_self_char2, zero_add, hsq]
      calc t = dB⁻¹ * (dB * t) := (inv_mul_cancel_left₀ hdB0 t).symm
        _ = if h then t₁ else t₀ := by rw [hlin]; cases h <;> simp [t₀, t₁]
    · rintro rfl
      have hmul : ∀ z : G, dB * (dB⁻¹ * z) = z := fun z => mul_inv_cancel_left₀ hdB0 z
      cases h
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have h0 := hmul (ι r₁.intercept + ι r₂.intercept)
        have hzero : (ι r₁.intercept + ι r₁.slope * t₀) + (ι r₂.intercept + ι r₂.slope * t₀) = 0 := by
          calc (ι r₁.intercept + ι r₁.slope * t₀) + (ι r₂.intercept + ι r₂.slope * t₀)
              = (ι r₁.intercept + ι r₂.intercept) + dB * t₀ := by ring
            _ = (ι r₁.intercept + ι r₂.intercept) + (ι r₁.intercept + ι r₂.intercept) := by rw [h0]
            _ = 0 := add_self_char2 _
        calc ι r₁.intercept + ι r₁.slope * t₀
            = (ι r₁.intercept + ι r₁.slope * t₀) +
              ((ι r₂.intercept + ι r₂.slope * t₀) + (ι r₂.intercept + ι r₂.slope * t₀)) := by
                rw [add_self_char2, add_zero]
          _ = ((ι r₁.intercept + ι r₁.slope * t₀) + (ι r₂.intercept + ι r₂.slope * t₀)) +
              (ι r₂.intercept + ι r₂.slope * t₀) := by ring
          _ = ι r₂.intercept + ι r₂.slope * t₀ := by rw [hzero, zero_add]
      · simp only [↓reduceIte]
        have h1 := hmul (ι r₁.intercept + ι r₂.intercept + sqrt2 dB)
        have hsq : sqrt2 (ι r₁.slope) + sqrt2 (ι r₂.slope) = sqrt2 dB := (sqrt2_add _ _).symm
        have hzero :
            (ι r₁.intercept + ι r₁.slope * t₁ + sqrt2 (ι r₁.slope)) +
            (ι r₂.intercept + ι r₂.slope * t₁ + sqrt2 (ι r₂.slope)) = 0 := by
          calc (ι r₁.intercept + ι r₁.slope * t₁ + sqrt2 (ι r₁.slope)) +
               (ι r₂.intercept + ι r₂.slope * t₁ + sqrt2 (ι r₂.slope))
              = (ι r₁.intercept + ι r₂.intercept + (sqrt2 (ι r₁.slope) + sqrt2 (ι r₂.slope))) +
                dB * t₁ := by ring
            _ = (ι r₁.intercept + ι r₂.intercept + sqrt2 dB) +
                (ι r₁.intercept + ι r₂.intercept + sqrt2 dB) := by rw [hsq, h1]
            _ = 0 := add_self_char2 _
        calc ι r₁.intercept + ι r₁.slope * t₁ + sqrt2 (ι r₁.slope)
            = (ι r₁.intercept + ι r₁.slope * t₁ + sqrt2 (ι r₁.slope)) +
              ((ι r₂.intercept + ι r₂.slope * t₁ + sqrt2 (ι r₂.slope)) +
               (ι r₂.intercept + ι r₂.slope * t₁ + sqrt2 (ι r₂.slope))) := by
                rw [add_self_char2, add_zero]
          _ = ((ι r₁.intercept + ι r₁.slope * t₁ + sqrt2 (ι r₁.slope)) +
               (ι r₂.intercept + ι r₂.slope * t₁ + sqrt2 (ι r₂.slope))) +
              (ι r₂.intercept + ι r₂.slope * t₁ + sqrt2 (ι r₂.slope)) := by ring
          _ = ι r₂.intercept + ι r₂.slope * t₁ + sqrt2 (ι r₂.slope) := by rw [hzero, zero_add]
  have hinter : auxBlock ι r₁ ∩ auxBlock ι r₂ = {x₀, x₁} := by
    ext x
    simp only [Finset.mem_inter, mem_auxBlock_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h₁, t, rfl⟩, ⟨h₂, t', heq⟩⟩
      injection heq with _ _ hh ht hy
      subst hh; subst ht
      have hsol := (ht_solve h₁ t).mp hy
      cases h₁
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsol; subst hsol; exact Or.inl rfl
      · simp only [↓reduceIte] at hsol; subst hsol; exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨false, t₀, rfl⟩,
          ⟨false, t₀, by dsimp only [x₀]; rw [hcol, hside, (ht_solve false t₀).mpr rfl]⟩⟩
      · exact ⟨⟨true, t₁, rfl⟩,
          ⟨true, t₁, by dsimp only [x₁]; rw [hcol, hside, (ht_solve true t₁).mpr rfl]⟩⟩
  have hx01 : x₀ ≠ x₁ := by
    intro h; dsimp only [x₀, x₁] at h; cases h
  rw [hinter]
  refine ⟨Finset.card_pair hx01, ?_⟩
  -- Compute sum of conflict indicators in `ZMod 2`:
  have hsum_t : t₀ + t₁ = dB⁻¹ * sqrt2 dB := by
    calc t₀ + t₁ = dB⁻¹ * ((ι r₁.intercept + ι r₂.intercept) + (ι r₁.intercept + ι r₂.intercept) + sqrt2 dB) := by
            simp only [t₀, t₁]; ring
      _ = dB⁻¹ * sqrt2 dB := by rw [add_self_char2, zero_add]
  have hprod_sq : dB * (t₀ ^ 2 + t₁ ^ 2) = 1 := by
    rw [← add_sq_char2, hsum_t, mul_pow, sqrt2_sq]
    field_simp
  have htr_sum :
      tr (lam * dB * t₀ ^ 2) + tr (lam * dB * t₁ ^ 2) = 1 := by
    rw [← map_add]
    have heq : lam * dB * t₀ ^ 2 + lam * dB * t₁ ^ 2 = lam := by
      calc lam * dB * t₀ ^ 2 + lam * dB * t₁ ^ 2
          = lam * (dB * (t₀ ^ 2 + t₁ ^ 2)) := by ring
        _ = lam * 1 := by rw [hprod_sq]
        _ = lam := mul_one lam
    rw [heq, hlam]
  have hconf0 : (rowSign e ι tr lam r₁ x₀ ≠ rowSign e ι tr lam r₂ x₀) ↔
      tr (lam * dB * t₀ ^ 2) = 1 := by
    simp only [x₀, rowSign, zmod2_decide_ne_iff_add_eq_one, ← map_add]
    have : lam * ι r₁.slope * t₀ ^ 2 + lam * ι r₂.slope * t₀ ^ 2 = lam * dB * t₀ ^ 2 := by
      simp only [dB]; ring
    rw [this]
  have hconf1 : (rowSign e ι tr lam r₁ x₁ ≠ rowSign e ι tr lam r₂ x₁) ↔
      tr (lam * dB * t₁ ^ 2) = 1 := by
    simp only [x₁, rowSign, zmod2_decide_ne_iff_add_eq_one, ← map_add]
    have : lam * ι r₁.slope * t₁ ^ 2 + lam * ι r₂.slope * t₁ ^ 2 = lam * dB * t₁ ^ 2 := by
      simp only [dB]; ring
    rw [this]
  have htr_cases : (tr (lam * dB * t₀ ^ 2) = 0 ∧ tr (lam * dB * t₁ ^ 2) = 1) ∨
      (tr (lam * dB * t₀ ^ 2) = 1 ∧ tr (lam * dB * t₁ ^ 2) = 0) := by
    generalize tr (lam * dB * t₀ ^ 2) = u₀ at htr_sum ⊢
    generalize tr (lam * dB * t₁ ^ 2) = u₁ at htr_sum ⊢
    fin_cases u₀ <;> fin_cases u₁
    · exact absurd htr_sum (by decide)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd htr_sum (by decide)
  rcases htr_cases with ⟨hu0, hu1⟩ | ⟨hu0, hu1⟩
  · have h0 : ¬ (rowSign e ι tr lam r₁ x₀ ≠ rowSign e ι tr lam r₂ x₀) := by
      rw [hconf0, hu0]; decide
    have h1 : rowSign e ι tr lam r₁ x₁ ≠ rowSign e ι tr lam r₂ x₁ := by
      rw [hconf1, hu1]
    rw [Finset.filter_insert, ite_eq_right_iff.mpr (fun hp => (h0 hp).elim),
      Finset.filter_singleton, ite_eq_left_iff.mpr (fun hn => (hn h1).elim),
      Finset.card_singleton]
  · have h0 : rowSign e ι tr lam r₁ x₀ ≠ rowSign e ι tr lam r₂ x₀ := by
      rw [hconf0, hu0]
    have h1 : ¬ (rowSign e ι tr lam r₁ x₁ ≠ rowSign e ι tr lam r₂ x₁) := by
      rw [hconf1, hu1]; decide
    rw [Finset.filter_insert, ite_eq_left_iff.mpr (fun hn => (hn h0).elim),
      Finset.filter_singleton, ite_eq_right_iff.mpr (fun hp => (h1 hp).elim)]
    simp

lemma card_dirBlock_inter (r₁ r₂ : RowIdx F) :
    (dirBlock (G := G) r₁ ∩ dirBlock r₂).card =
      if r₁.color = r₂.color ∧ r₁.side = r₂.side ∧ r₁.slope = r₂.slope then 2 else 0 := by
  by_cases h : r₁.color = r₂.color ∧ r₁.side = r₂.side ∧ r₁.slope = r₂.slope
  · rcases h with ⟨hc, hs, hb⟩
    have heq : dirBlock (G := G) r₁ = dirBlock r₂ := by
      unfold dirBlock; rw [hc, hs, hb]
    simp [heq, card_dirBlock, hc, hs, hb]
  · simp only [h, ↓reduceIte, Finset.card_eq_zero]
    ext x
    simp only [Finset.mem_inter, mem_dirBlock_iff, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨tag₁, rfl⟩ ⟨tag₂, heq⟩
    injection heq with hc hs hb _
    exact h ⟨hc, hs, hb⟩

lemma conflicts_dirBlock (e : F ≃ Fin (Fintype.card F)) (ι : F ↪ G)
    (tr : G →+ ZMod 2) (lam : G) (r₁ r₂ : RowIdx F) :
    ((dirBlock (G := G) r₁ ∩ dirBlock r₂).filter
        (fun x => rowSign e ι tr lam r₁ x ≠ rowSign e ι tr lam r₂ x)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx
  rcases mem_dirBlock_iff.mp (Finset.mem_inter.mp hx).1 with ⟨_, rfl⟩
  simp [rowSign]

lemma pairBlock_inter_ne {r₁ r₂ : RowIdx F} (hne : r₁ ≠ r₂) :
    pairBlock (G := G) r₁ ∩ pairBlock r₂ =
      if r₁.color = r₂.color ∧ r₁.side = r₂.side ∧ r₁.slope = r₂.slope then
        {PointLinkGround.pair r₁.color r₁.side r₁.slope ({r₁.intercept, r₂.intercept} : Finset F)}
      else ∅ := by
  by_cases h : r₁.color = r₂.color ∧ r₁.side = r₂.side ∧ r₁.slope = r₂.slope
  · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim)]
    rcases h with ⟨hcol, hside, hb⟩
    have hint : r₁.intercept ≠ r₂.intercept := by
      intro hc
      apply hne
      cases r₁; cases r₂; simp only at hcol hside hb hc
      subst hcol; subst hside; subst hb; subst hc; rfl
    ext x
    simp only [Finset.mem_inter, mem_pairBlock_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨d₁, hd₁, rfl⟩, ⟨d₂, hd₂, heq⟩⟩
      injection heq with _ _ _ hS
      have hmem : r₂.intercept ∈ ({r₁.intercept, d₁} : Finset F) :=
        hS ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact (hint h1.symm).elim
      · have hd1 : d₁ = r₂.intercept := (Finset.mem_singleton.mp h2).symm
        subst hd1; rfl
    · rintro rfl
      refine ⟨⟨r₂.intercept, hint.symm, rfl⟩, ⟨r₁.intercept, hint, ?_⟩⟩
      rw [hcol, hside, hb, Finset.pair_comm]
  · rw [ite_eq_right_iff.mpr (fun hp => (h hp).elim)]
    ext x
    simp only [Finset.mem_inter, mem_pairBlock_iff, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨d₁, _, rfl⟩ ⟨d₂, _, heq⟩
    injection heq with hcol hside hb _
    exact h ⟨hcol, hside, hb⟩

lemma conflicts_pairBlock (e : F ≃ Fin (Fintype.card F)) (ι : F ↪ G)
    (tr : G →+ ZMod 2) (lam : G) {r₁ r₂ : RowIdx F} (hne : r₁ ≠ r₂) :
    ((pairBlock (G := G) r₁ ∩ pairBlock r₂).filter
        (fun x => rowSign e ι tr lam r₁ x ≠ rowSign e ι tr lam r₂ x)).card =
      if r₁.color = r₂.color ∧ r₁.side = r₂.side ∧ r₁.slope = r₂.slope then 1 else 0 := by
  rw [pairBlock_inter_ne hne]
  by_cases h : r₁.color = r₂.color ∧ r₁.side = r₂.side ∧ r₁.slope = r₂.slope
  · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim), ite_eq_left_iff.mpr (fun hn => (hn h).elim),
      Finset.filter_singleton]
    rcases h with ⟨hcol, hside, hb⟩
    have hint : r₁.intercept ≠ r₂.intercept := by
      intro hc
      apply hne
      cases r₁; cases r₂; simp only at hcol hside hb hc
      subst hcol; subst hside; subst hb; subst hc; rfl
    have hconf : rowSign e ι tr lam r₁
        (PointLinkGround.pair r₁.color r₁.side r₁.slope ({r₁.intercept, r₂.intercept} : Finset F)) ≠
        rowSign e ι tr lam r₂
        (PointLinkGround.pair r₁.color r₁.side r₁.slope ({r₁.intercept, r₂.intercept} : Finset F)) := by
      have hS1 : (∃ d ∈ ({r₁.intercept, r₂.intercept} : Finset F),
          d ≠ r₁.intercept ∧ e r₁.intercept < e d) ↔ e r₁.intercept < e r₂.intercept := by
        constructor
        · rintro ⟨d, hd, hdn, hlt⟩
          rcases Finset.mem_insert.mp hd with rfl | hd2
          · exact (hdn rfl).elim
          · rw [Finset.mem_singleton.mp hd2] at hlt; exact hlt
        · intro hlt
          exact ⟨r₂.intercept, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hint.symm, hlt⟩
      have hS2 : (∃ d ∈ ({r₁.intercept, r₂.intercept} : Finset F),
          d ≠ r₂.intercept ∧ e r₂.intercept < e d) ↔ e r₂.intercept < e r₁.intercept := by
        constructor
        · rintro ⟨d, hd, hdn, hlt⟩
          rcases Finset.mem_insert.mp hd with rfl | hd2
          · exact hlt
          · exact (hdn (Finset.mem_singleton.mp hd2)).elim
        · intro hlt
          exact ⟨r₁.intercept, Finset.mem_insert_self _ _, hint, hlt⟩
      have hne_e : e r₁.intercept ≠ e r₂.intercept := fun he => hint (e.injective he)
      simp only [rowSign, ne_eq, decide_eq_decide, hS1, hS2]
      rcases lt_or_gt_of_ne hne_e with hlt | hgt
      · intro hiff; exact lt_asymm hlt (hiff.mp hlt)
      · intro hiff; exact lt_asymm hgt (hiff.mpr hgt)
    rw [ite_eq_left_iff.mpr (fun hn => (hn hconf).elim), Finset.card_singleton]
  · rw [ite_eq_right_iff.mpr (fun hp => (h hp).elim), ite_eq_right_iff.mpr (fun hp => (h hp).elim)]
    simp

/-! ### Part 3: Family Assembly & Exact Pairwise Properties -/

/-- Valid row indices for slope sets `S₀ ⊆ nzSquares F` (color `false`) and
`S₁ ⊆ nzNonSquares F` (color `true`). -/
def validIdx (S₀ S₁ : Finset F) : Finset (RowIdx F) :=
  (Finset.univ ×ˢ (S₀ ×ˢ Finset.univ)).image (fun p => ⟨false, p.1, p.2.1, p.2.2⟩) ∪
  (Finset.univ ×ˢ (S₁ ×ˢ Finset.univ)).image (fun p => ⟨true, p.1, p.2.1, p.2.2⟩)

lemma mem_validIdx {S₀ S₁ : Finset F} {r : RowIdx F} :
    r ∈ validIdx S₀ S₁ ↔ r.slope ∈ if r.color then S₁ else S₀ := by
  unfold validIdx
  cases r with
  | mk col side b c =>
    cases col <;> simp

lemma card_validIdx (S₀ S₁ : Finset F) :
    (validIdx S₀ S₁).card = 2 * Fintype.card F * (S₀.card + S₁.card) := by
  unfold validIdx
  have hdisj : Disjoint
      ((Finset.univ ×ˢ (S₀ ×ˢ Finset.univ)).image (fun p : Bool × F × F => RowIdx.mk false p.1 p.2.1 p.2.2))
      ((Finset.univ ×ˢ (S₁ ×ˢ Finset.univ)).image (fun p : Bool × F × F => RowIdx.mk true p.1 p.2.1 p.2.2)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rcases Finset.mem_image.mp hr1 with ⟨⟨_, _, _⟩, _, rfl⟩
    rcases Finset.mem_image.mp hr2 with ⟨⟨_, _, _⟩, _, h⟩
    cases h
  rw [Finset.card_union_of_disjoint hdisj]
  have h0 :
      ((Finset.univ ×ˢ (S₀ ×ˢ Finset.univ)).image
        (fun p : Bool × F × F => RowIdx.mk false p.1 p.2.1 p.2.2)).card =
      2 * Fintype.card F * S₀.card := by
    rw [Finset.card_image_of_injective]
    · simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool]; ring
    · rintro ⟨s₁, b₁, c₁⟩ ⟨s₂, b₂, c₂⟩ h; cases h; rfl
  have h1 :
      ((Finset.univ ×ˢ (S₁ ×ˢ Finset.univ)).image
        (fun p : Bool × F × F => RowIdx.mk true p.1 p.2.1 p.2.2)).card =
      2 * Fintype.card F * S₁.card := by
    rw [Finset.card_image_of_injective]
    · simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool]; ring
    · rintro ⟨s₁, b₁, c₁⟩ ⟨s₂, b₂, c₂⟩ h; cases h; rfl
  rw [h0, h1]; ring

/-- The assembled signed point-link family `ℱ(S₀, S₁)`. -/
noncomputable def pointLinkFamily (ι : F ↪ G) (S₀ S₁ : Finset F) :
    Finset (Finset (PointLinkGround F G)) :=
  (validIdx S₀ S₁).image (pointLinkRow ι)

lemma card_pointLinkFamily (ι : F ↪ G) (S₀ S₁ : Finset F) :
    (pointLinkFamily ι S₀ S₁).card = 2 * Fintype.card F * (S₀.card + S₁.card) := by
  unfold pointLinkFamily
  rw [Finset.card_image_of_injective _ (pointLinkRow_injective ι), card_validIdx]

/-- Two valid rows of the same color on opposite sides share either `0` or `3` public grid points. -/
lemma gridBlock_inter_cross_side_zero_or_three
    {S₀ S₁ : Finset F} (hS₀ : S₀ ⊆ nzSquares F) (hS₁ : S₁ ⊆ nzNonSquares F)
    {r₁ r₂ : RowIdx F} (hr₁ : r₁ ∈ validIdx S₀ S₁) (hr₂ : r₂ ∈ validIdx S₀ S₁)
    (hcol : r₁.color = r₂.color) (hside : r₁.side ≠ r₂.side) :
    (gridBlock (G := G) r₁ ∩ gridBlock r₂).card = 0 ∨
    (gridBlock (G := G) r₁ ∩ gridBlock r₂).card = 3 := by
  have hslope_class : ∀ r ∈ validIdx S₀ S₁,
      r.slope ≠ 0 ∧ (r.color = false → IsSquare r.slope) ∧ (r.color = true → ¬ IsSquare r.slope) := by
    intro r hr
    have hmem := mem_validIdx.mp hr
    cases hc : r.color
    · rw [hc] at hmem; simp only [Bool.false_eq_true, ↓reduceIte] at hmem
      rcases mem_nzSquares.mp (hS₀ hmem) with ⟨h0, hsq⟩
      exact ⟨h0, (fun _ => hsq), (fun h => by cases h)⟩
    · rw [hc] at hmem; simp only [↓reduceIte] at hmem
      rcases mem_nzNonSquares.mp (hS₁ hmem) with ⟨h0, hnsq⟩
      exact ⟨h0, (fun h => by cases h), (fun _ => hnsq)⟩
  rcases hslope_class r₁ hr₁ with ⟨hb₁0, hb₁s, hb₁n⟩
  rcases hslope_class r₂ hr₂ with ⟨hb₂0, hb₂s, hb₂n⟩
  have hdiv_sq : ∀ x y : F, x ≠ 0 → y ≠ 0 →
      ((r₁.color = false → IsSquare x ∧ IsSquare y) ∧
       (r₁.color = true → ¬ IsSquare x ∧ ¬ IsSquare y)) →
      ∃ w : F, w ≠ 0 ∧ x = y * w ^ 2 := by
    intro x y hx0 hy0 hcl
    have hsq : IsSquare (x / y) := by
      cases hc : r₁.color
      · exact isSquare_div_of_isSquare hy0 (hcl.1 hc).1 (hcl.1 hc).2
      · exact isSquare_div_of_not_isSquare hx0 hy0 (hcl.2 hc).1 (hcl.2 hc).2
    rcases hsq with ⟨w, hw⟩
    have hw0 : w ≠ 0 := by
      intro h0; subst h0; rw [zero_mul] at hw; exact div_ne_zero hx0 hy0 hw
    refine ⟨w, hw0, ?_⟩
    calc x = (x / y) * y := (div_mul_cancel₀ _ hy0).symm
      _ = (w * w) * y := by rw [hw]
      _ = y * w ^ 2 := by ring
  rw [card_gridBlock_inter]
  cases hs1 : r₁.side <;> cases hs2 : r₂.side
  · exact (hside (hs1.trans hs2.symm)).elim
  · rcases hdiv_sq r₁.slope r₂.slope hb₁0 hb₂0
      ⟨fun hc => ⟨hb₁s hc, hb₂s (hcol ▸ hc)⟩, fun hc => ⟨hb₁n hc, hb₂n (hcol ▸ hc)⟩⟩
      with ⟨w, hw0, hbd⟩
    have heq_f : Finset.univ.filter (fun t : F =>
        gridEval false r₁.slope r₁.intercept t =
          gridEval true r₂.slope r₂.intercept t) =
        Finset.univ.filter (fun t : F =>
          r₂.slope * t ^ 3 - r₁.slope * t = r₁.intercept - r₂.intercept) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, gridEval,
        Bool.false_eq_true, ↓reduceIte]
      constructor <;> intro h <;> linear_combination -h
    rw [heq_f, card_cubic_minus_linear_same_class hb₂0 hw0 hbd]
    split_ifs <;> simp
  · rcases hdiv_sq r₂.slope r₁.slope hb₂0 hb₁0
      ⟨fun hc => ⟨hb₂s (hcol ▸ hc), hb₁s hc⟩, fun hc => ⟨hb₂n (hcol ▸ hc), hb₁n hc⟩⟩
      with ⟨w, hw0, hbd⟩
    have heq_f : Finset.univ.filter (fun t : F =>
        gridEval true r₁.slope r₁.intercept t =
          gridEval false r₂.slope r₂.intercept t) =
        Finset.univ.filter (fun t : F =>
          r₁.slope * t ^ 3 - r₂.slope * t = r₂.intercept - r₁.intercept) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, gridEval,
        Bool.false_eq_true, ↓reduceIte]
      constructor <;> intro h <;> linear_combination h
    rw [heq_f, card_cubic_minus_linear_same_class hb₁0 hw0 hbd]
    split_ifs <;> simp
  · exact (hside (hs1.trans hs2.symm)).elim

/-- Master pairwise intersection and sign-conflict theorem for ANY two distinct valid rows
`r₁, r₂ ∈ validIdx S₀ S₁` when `S₀ ⊆ nzSquares F` and `S₁ ⊆ nzNonSquares F`. -/
lemma pair_inter_and_conflict (e : F ≃ Fin (Fintype.card F)) (ι : F ↪ G)
    (tr : G →+ ZMod 2) (lam : G) (hlam : tr lam = 1)
    {S₀ S₁ : Finset F} (hS₀ : S₀ ⊆ nzSquares F) (hS₁ : S₁ ⊆ nzNonSquares F)
    {r₁ r₂ : RowIdx F} (hr₁ : r₁ ∈ validIdx S₀ S₁) (hr₂ : r₂ ∈ validIdx S₀ S₁)
    (hne : r₁ ≠ r₂) :
    ((pointLinkRow ι r₁ ∩ pointLinkRow ι r₂).card = 1 ∨
     (pointLinkRow ι r₁ ∩ pointLinkRow ι r₂).card = 4) ∧
    signConflicts (pointLinkSign e ι tr lam) (pointLinkRow ι r₁) (pointLinkRow ι r₂) = 1 := by
  have hslope_class : ∀ r ∈ validIdx S₀ S₁,
      r.slope ≠ 0 ∧ (r.color = false → IsSquare r.slope) ∧ (r.color = true → ¬ IsSquare r.slope) := by
    intro r hr
    have hmem := mem_validIdx.mp hr
    cases hcol : r.color
    · rw [hcol] at hmem; simp only [Bool.false_eq_true, ↓reduceIte] at hmem
      rcases mem_nzSquares.mp (hS₀ hmem) with ⟨h0, hsq⟩
      exact ⟨h0, (fun _ => hsq), (fun h => by cases h)⟩
    · rw [hcol] at hmem; simp only [↓reduceIte] at hmem
      rcases mem_nzNonSquares.mp (hS₁ hmem) with ⟨h0, hnsq⟩
      exact ⟨h0, (fun h => by cases h), (fun _ => hnsq)⟩
  rcases hslope_class r₁ hr₁ with ⟨hb₁0, hb₁s, hb₁n⟩
  rcases hslope_class r₂ hr₂ with ⟨hb₂0, hb₂s, hb₂n⟩
  by_cases hcol : r₁.color = r₂.color
  · by_cases hside : r₁.side = r₂.side
    · by_cases hb : r₁.slope = r₂.slope
      · -- Case A: same color, same side, same slope, distinct intercept -> size 4, 1 conflict (at pair)
        have hint : r₁.intercept ≠ r₂.intercept := by
          intro hc; apply hne
          cases r₁; cases r₂; simp only at hcol hside hb hc
          subst hcol; subst hside; subst hb; subst hc; rfl
        have hroot_c := card_rootBlock_inter (G := G) r₁ r₂
        have hgrid_c := gridBlock_inter_same_side_same_slope (G := G) hside hb hint
        have haux_e := auxBlock_inter_empty_of_same_slope ι hb hint
        have hdir_c := card_dirBlock_inter (G := G) r₁ r₂
        have hpair_e := pairBlock_inter_ne (G := G) hne
        have hcard : (pointLinkRow ι r₁ ∩ pointLinkRow ι r₂).card = 4 := by
          rw [card_inter_decomp, hroot_c, hgrid_c, haux_e, Finset.card_empty, hdir_c, hpair_e]
          simp [hcol, hside, hb]
        have hconf : signConflicts (pointLinkSign e ι tr lam) (pointLinkRow ι r₁) (pointLinkRow ι r₂) = 1 := by
          rw [signConflicts_decomp, conflicts_rootBlock, conflicts_gridBlock, haux_e,
            Finset.filter_empty, Finset.card_empty, conflicts_dirBlock, conflicts_pairBlock _ _ _ _ hne]
          simp [hcol, hside, hb]
        exact ⟨Or.inr hcard, hconf⟩
      · -- Case B: same color, same side, distinct slope -> size 4, 1 conflict (at aux)
        have hroot_c := card_rootBlock_inter (G := G) r₁ r₂
        have hgrid_c := gridBlock_inter_same_side_diff_slope (G := G) hside hb
        rcases auxBlock_inter_same_side_diff_slope e ι tr lam hlam hcol hside hb with ⟨haux_c, haux_cf⟩
        have hdir_c := card_dirBlock_inter (G := G) r₁ r₂
        have hpair_e := pairBlock_inter_ne (G := G) hne
        have hcard : (pointLinkRow ι r₁ ∩ pointLinkRow ι r₂).card = 4 := by
          rw [card_inter_decomp, hroot_c, hgrid_c, haux_c, hdir_c, hpair_e]
          simp [hcol, hb]
        have hconf : signConflicts (pointLinkSign e ι tr lam) (pointLinkRow ι r₁) (pointLinkRow ι r₂) = 1 := by
          rw [signConflicts_decomp, conflicts_rootBlock, conflicts_gridBlock, haux_cf,
            conflicts_dirBlock, conflicts_pairBlock _ _ _ _ hne]
          simp [hcol, hside, hb]
        exact ⟨Or.inr hcard, hconf⟩
    · -- Case C: same color, cross side -> size 1 or 4, 1 conflict (at root)
      have hroot_c := card_rootBlock_inter (G := G) r₁ r₂
      have haux_e := auxBlock_inter_empty_of_ne_color_or_side ι (Or.inr hside)
      have hdir_c := card_dirBlock_inter (G := G) r₁ r₂
      have hpair_e := pairBlock_inter_ne (G := G) hne
      have hgrid_03 := gridBlock_inter_cross_side_zero_or_three (G := G) hS₀ hS₁ hr₁ hr₂ hcol hside
      have hcard : (pointLinkRow ι r₁ ∩ pointLinkRow ι r₂).card = 1 ∨
          (pointLinkRow ι r₁ ∩ pointLinkRow ι r₂).card = 4 := by
        rw [card_inter_decomp, hroot_c, haux_e, Finset.card_empty, hdir_c, hpair_e]
        simp only [hcol, hside, ↓reduceIte, false_and, and_false, Finset.card_empty, add_zero]
        rcases hgrid_03 with h0 | h3
        · left; omega
        · right; omega
      have hconf : signConflicts (pointLinkSign e ι tr lam) (pointLinkRow ι r₁) (pointLinkRow ι r₂) = 1 := by
        rw [signConflicts_decomp, conflicts_rootBlock, conflicts_gridBlock, haux_e,
          Finset.filter_empty, Finset.card_empty, conflicts_dirBlock, conflicts_pairBlock _ _ _ _ hne]
        simp [hcol, hside]
      exact ⟨hcard, hconf⟩
  · -- Case D: cross color -> exact 1 grid intersection, 1 conflict (at grid)
    have hroot_c := card_rootBlock_inter (G := G) r₁ r₂
    have haux_e := auxBlock_inter_empty_of_ne_color_or_side ι (Or.inl hcol)
    have hdir_c := card_dirBlock_inter (G := G) r₁ r₂
    have hpair_e := pairBlock_inter_ne (G := G) hne
    have hgrid_1 : (gridBlock (G := G) r₁ ∩ gridBlock r₂).card = 1 := by
      by_cases hside : r₁.side = r₂.side
      · have hb : r₁.slope ≠ r₂.slope := by
          intro hbeq
          cases hc1 : r₁.color <;> cases hc2 : r₂.color
          · exact hcol (hc1.trans hc2.symm)
          · exact (hb₂n hc2) (hbeq ▸ hb₁s hc1)
          · exact (hb₁n hc1) (hbeq.symm ▸ hb₂s hc2)
          · exact hcol (hc1.trans hc2.symm)
        exact gridBlock_inter_same_side_diff_slope hside hb
      · rw [card_gridBlock_inter]
        cases hs1 : r₁.side <;> cases hs2 : r₂.side
        · exact (hside (hs1.trans hs2.symm)).elim
        · have hnsq : ¬ IsSquare (r₁.slope / r₂.slope) := by
            cases hc1 : r₁.color <;> cases hc2 : r₂.color
            · exact (hcol (hc1.trans hc2.symm)).elim
            · exact not_isSquare_div_of_isSquare_not hb₁0 hb₂0 (hb₁s hc1) (hb₂n hc2)
            · exact not_isSquare_div_of_not_isSquare hb₂0 (hb₁n hc1) (hb₂s hc2)
            · exact (hcol (hc1.trans hc2.symm)).elim
          have heq_f : Finset.univ.filter (fun t : F =>
              gridEval false r₁.slope r₁.intercept t =
                gridEval true r₂.slope r₂.intercept t) =
              Finset.univ.filter (fun t : F =>
                r₂.slope * t ^ 3 - r₁.slope * t = r₁.intercept - r₂.intercept) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, gridEval,
              Bool.false_eq_true, ↓reduceIte]
            constructor <;> intro h <;> linear_combination -h
          rw [heq_f, card_cubic_minus_linear_opp_class hb₂0 hnsq]
        · have hnsq : ¬ IsSquare (r₂.slope / r₁.slope) := by
            cases hc1 : r₁.color <;> cases hc2 : r₂.color
            · exact (hcol (hc1.trans hc2.symm)).elim
            · exact not_isSquare_div_of_not_isSquare hb₁0 (hb₂n hc2) (hb₁s hc1)
            · exact not_isSquare_div_of_isSquare_not hb₂0 hb₁0 (hb₂s hc2) (hb₁n hc1)
            · exact (hcol (hc1.trans hc2.symm)).elim
          have heq_f : Finset.univ.filter (fun t : F =>
              gridEval true r₁.slope r₁.intercept t =
                gridEval false r₂.slope r₂.intercept t) =
              Finset.univ.filter (fun t : F =>
                r₁.slope * t ^ 3 - r₂.slope * t = r₂.intercept - r₁.intercept) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, gridEval,
              Bool.false_eq_true, ↓reduceIte]
            constructor <;> intro h <;> linear_combination h
          rw [heq_f, card_cubic_minus_linear_opp_class hb₁0 hnsq]
        · exact (hside (hs1.trans hs2.symm)).elim
    have hcard : (pointLinkRow ι r₁ ∩ pointLinkRow ι r₂).card = 1 := by
      rw [card_inter_decomp, hroot_c, hgrid_1, haux_e, Finset.card_empty, hdir_c, hpair_e]
      simp [hcol]
    have hconf : signConflicts (pointLinkSign e ι tr lam) (pointLinkRow ι r₁) (pointLinkRow ι r₂) = 1 := by
      rw [signConflicts_decomp, conflicts_rootBlock, conflicts_gridBlock, hgrid_1, haux_e,
        Finset.filter_empty, Finset.card_empty, conflicts_dirBlock, conflicts_pairBlock _ _ _ _ hne]
      simp [hcol]
    exact ⟨Or.inl hcard, hconf⟩

/-! ### Part 4: Exact Cross-Side Degree, Regularity, and Grid Private Triples -/

/-- Exact number of cross-side `4`-partners of a valid row `r` inside `validIdx S₀ S₁`. -/
lemma card_cross_side_four_partners (_ι : F ↪ G)
    {S₀ S₁ : Finset F} (hS₀ : S₀ ⊆ nzSquares F) (hS₁ : S₁ ⊆ nzNonSquares F)
    {r : RowIdx F} (hr : r ∈ validIdx S₀ S₁) :
    ((validIdx S₀ S₁).filter (fun r' =>
      r'.color = r.color ∧ r'.side ≠ r.side ∧
        (gridBlock (G := G) r ∩ gridBlock r').card = 3)).card =
      (Fintype.card F / 3) * (if r.color then S₁ else S₀).card := by
  set S : Finset F := if r.color then S₁ else S₀
  have hr_slope : r.slope ∈ S := mem_validIdx.mp hr
  have hclass : ∀ b ∈ S, b ≠ 0 ∧ (r.color = false → IsSquare b) ∧ (r.color = true → ¬ IsSquare b) := by
    intro b hb
    cases hc : r.color
    · simp only [S, hc, Bool.false_eq_true, ↓reduceIte] at hb
      rcases mem_nzSquares.mp (hS₀ hb) with ⟨h0, hsq⟩
      exact ⟨h0, (fun _ => hsq), (fun h => by cases h)⟩
    · simp only [S, hc, ↓reduceIte] at hb
      rcases mem_nzNonSquares.mp (hS₁ hb) with ⟨h0, hnsq⟩
      exact ⟨h0, (fun h => by cases h), (fun _ => hnsq)⟩
  -- Bijection onto pairs `(d ∈ S, c' ∈ F)` giving 3 grid intersections:
  have hbij :
      ((validIdx S₀ S₁).filter (fun r' =>
        r'.color = r.color ∧ r'.side ≠ r.side ∧
          (gridBlock (G := G) r ∩ gridBlock r').card = 3)).card =
      ∑ d ∈ S, (Finset.univ.filter (fun c' : F =>
        (gridBlock (G := G) r ∩ gridBlock ⟨r.color, !r.side, d, c'⟩).card = 3)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun r' _ => ⟨r'.slope, r'.intercept⟩) ?_ ?_ ?_
    · intro r' hr'
      rcases Finset.mem_filter.mp hr' with ⟨hr'v, hcol, hside, h3⟩
      have hs' : r'.side = !r.side := by cases h1 : r.side <;> cases h2 : r'.side <;> simp_all
      have hdS : r'.slope ∈ S := by
        have := mem_validIdx.mp hr'v; rwa [hcol] at this
      refine Finset.mem_sigma.mpr ⟨hdS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hr'_eq : (⟨r.color, !r.side, r'.slope, r'.intercept⟩ : RowIdx F) = r' := by
        cases r'; simp only at hcol hs'; subst hcol; subst hs'; rfl
      rwa [hr'_eq]
    · intro r₁ hr₁ r₂ hr₂ heq
      rcases Finset.mem_filter.mp hr₁ with ⟨_, hc1, hs1, _⟩
      rcases Finset.mem_filter.mp hr₂ with ⟨_, hc2, hs2, _⟩
      have h1 : r₁.side = !r.side := by cases h : r.side <;> cases h' : r₁.side <;> simp_all
      have h2 : r₂.side = !r.side := by cases h : r.side <;> cases h' : r₂.side <;> simp_all
      have hb : r₁.slope = r₂.slope := congrArg Sigma.fst heq
      have hint : r₁.intercept = r₂.intercept := by
        simpa using congrArg Sigma.snd heq
      cases r₁; cases r₂; simp only at hc1 hc2 h1 h2 hb hint
      subst hc1; subst hc2; subst h1; subst h2; subst hb; subst hint; rfl
    · rintro ⟨d, c'⟩ hdc
      rcases Finset.mem_sigma.mp hdc with ⟨hdS, hc'⟩
      have h3 := (Finset.mem_filter.mp hc').2
      refine ⟨⟨r.color, !r.side, d, c'⟩, ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨mem_validIdx.mpr hdS, rfl, ?_, h3⟩
      cases h : r.side <;> simp
  rw [hbij]
  have heach : ∀ d ∈ S,
      (Finset.univ.filter (fun c' : F =>
        (gridBlock (G := G) r ∩ gridBlock ⟨r.color, !r.side, d, c'⟩).card = 3)).card =
      Fintype.card F / 3 := by
    intro d hd
    rcases hclass r.slope hr_slope with ⟨hb0, hbs, hbn⟩
    rcases hclass d hd with ⟨hd0, hds, hdn⟩
    have hget_w : ∀ x y : F, x ≠ 0 → y ≠ 0 →
        ((r.color = false → IsSquare x ∧ IsSquare y) ∧
         (r.color = true → ¬ IsSquare x ∧ ¬ IsSquare y)) →
        ∃ w : F, w ≠ 0 ∧ x = y * w ^ 2 := by
      intro x y hx0 hy0 hcl
      have hsq : IsSquare (x / y) := by
        cases hc : r.color
        · exact isSquare_div_of_isSquare hy0 (hcl.1 hc).1 (hcl.1 hc).2
        · exact isSquare_div_of_not_isSquare hx0 hy0 (hcl.2 hc).1 (hcl.2 hc).2
      rcases hsq with ⟨w, hw⟩
      have hw0 : w ≠ 0 := by intro h0; subst h0; rw [zero_mul] at hw; exact div_ne_zero hx0 hy0 hw
      refine ⟨w, hw0, ?_⟩
      calc x = (x / y) * y := (div_mul_cancel₀ _ hy0).symm
        _ = (w * w) * y := by rw [hw]
        _ = y * w ^ 2 := by ring
    -- In either side case, `c' ↦ scale * (r.intercept - c')` is a bijection onto `F`,
    -- pulling back `Finset.univ.image asMap` (size `q / 3`).
    cases hs : r.side
    · rcases hget_w r.slope d hb0 hd0 ⟨fun hc => ⟨hbs hc, hds hc⟩, fun hc => ⟨hbn hc, hdn hc⟩⟩
        with ⟨w, hw0, hbd⟩
      have hscale0 : (d * w ^ 3)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hd0 (pow_ne_zero 3 hw0))
      rw [← card_asMap_image (F := F)]
      refine Finset.card_bij (fun c' _ => (d * w ^ 3)⁻¹ * (r.intercept - c')) ?_ ?_ ?_
      · intro c' hc'
        have h3 := (Finset.mem_filter.mp hc').2
        rw [card_gridBlock_inter] at h3
        have heq_f : Finset.univ.filter (fun t : F =>
            gridEval r.side r.slope r.intercept t =
              gridEval (⟨r.color, !false, d, c'⟩ : RowIdx F).side d c' t) =
            Finset.univ.filter (fun t : F => d * t ^ 3 - r.slope * t = r.intercept - c') := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs, gridEval,
            Bool.false_eq_true, Bool.not_false, ↓reduceIte]
          constructor <;> intro h <;> linear_combination -h
        rw [heq_f, card_cubic_minus_linear_same_class hd0 hw0 hbd] at h3
        by_contra hnot
        simp only [hnot, ↓reduceIte] at h3; omega
      · intro c₁ _ c₂ _ heq
        have hsub := mul_left_cancel₀ hscale0 heq
        linear_combination -hsub
      · intro z hz
        refine ⟨r.intercept - (d * w ^ 3) * z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [card_gridBlock_inter]
          have heq_f : Finset.univ.filter (fun t : F =>
              gridEval r.side r.slope r.intercept t =
                gridEval (⟨r.color, !false, d, r.intercept - d * w ^ 3 * z⟩ : RowIdx F).side
                  d (r.intercept - d * w ^ 3 * z) t) =
              Finset.univ.filter (fun t : F =>
                d * t ^ 3 - r.slope * t = r.intercept - (r.intercept - d * w ^ 3 * z)) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs, gridEval,
              Bool.false_eq_true, Bool.not_false, ↓reduceIte]
            constructor <;> intro h <;> linear_combination -h
          rw [heq_f, card_cubic_minus_linear_same_class hd0 hw0 hbd]
          have hsimp : (d * w ^ 3)⁻¹ * (r.intercept - (r.intercept - d * w ^ 3 * z)) = z := by
            have : r.intercept - (r.intercept - d * w ^ 3 * z) = (d * w ^ 3) * z := by ring
            rw [this, inv_mul_cancel_left₀ (mul_ne_zero hd0 (pow_ne_zero 3 hw0))]
          rw [hsimp]; simp only [hz, ↓reduceIte]
        · have : r.intercept - (r.intercept - d * w ^ 3 * z) = (d * w ^ 3) * z := by ring
          rw [this, inv_mul_cancel_left₀ (mul_ne_zero hd0 (pow_ne_zero 3 hw0))]
    · rcases hget_w d r.slope hd0 hb0 ⟨fun hc => ⟨hds hc, hbs hc⟩, fun hc => ⟨hdn hc, hbn hc⟩⟩
        with ⟨w, hw0, hbd⟩
      have hscale0 : (r.slope * w ^ 3)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hb0 (pow_ne_zero 3 hw0))
      rw [← card_asMap_image (F := F)]
      refine Finset.card_bij (fun c' _ => (r.slope * w ^ 3)⁻¹ * (c' - r.intercept)) ?_ ?_ ?_
      · intro c' hc'
        have h3 := (Finset.mem_filter.mp hc').2
        rw [card_gridBlock_inter] at h3
        have heq_f : Finset.univ.filter (fun t : F =>
            gridEval r.side r.slope r.intercept t =
              gridEval (⟨r.color, !true, d, c'⟩ : RowIdx F).side d c' t) =
            Finset.univ.filter (fun t : F => r.slope * t ^ 3 - d * t = c' - r.intercept) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs, gridEval,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          constructor <;> intro h <;> linear_combination h
        rw [heq_f, card_cubic_minus_linear_same_class hb0 hw0 hbd] at h3
        by_contra hnot
        simp only [hnot, ↓reduceIte] at h3; omega
      · intro c₁ _ c₂ _ heq
        have hsub := mul_left_cancel₀ hscale0 heq
        linear_combination hsub
      · intro z hz
        refine ⟨r.intercept + (r.slope * w ^ 3) * z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [card_gridBlock_inter]
          have heq_f : Finset.univ.filter (fun t : F =>
              gridEval r.side r.slope r.intercept t =
                gridEval (⟨r.color, !true, d, r.intercept + r.slope * w ^ 3 * z⟩ : RowIdx F).side
                  d (r.intercept + r.slope * w ^ 3 * z) t) =
              Finset.univ.filter (fun t : F =>
                r.slope * t ^ 3 - d * t = (r.intercept + r.slope * w ^ 3 * z) - r.intercept) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs, gridEval,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            constructor <;> intro h <;> linear_combination h
          rw [heq_f, card_cubic_minus_linear_same_class hb0 hw0 hbd]
          have hsimp : (r.slope * w ^ 3)⁻¹ * ((r.intercept + r.slope * w ^ 3 * z) - r.intercept) = z := by
            have : (r.intercept + r.slope * w ^ 3 * z) - r.intercept = (r.slope * w ^ 3) * z := by ring
            rw [this, inv_mul_cancel_left₀ (mul_ne_zero hb0 (pow_ne_zero 3 hw0))]
          rw [hsimp]; simp only [hz, ↓reduceIte]
        · have : (r.intercept + r.slope * w ^ 3 * z) - r.intercept = (r.slope * w ^ 3) * z := by ring
          rw [this, inv_mul_cancel_left₀ (mul_ne_zero hb0 (pow_ne_zero 3 hw0))]
  calc ∑ d ∈ S, (Finset.univ.filter (fun c' : F =>
          (gridBlock (G := G) r ∩ gridBlock ⟨r.color, !r.side, d, c'⟩).card = 3)).card
      = ∑ _d ∈ S, (Fintype.card F / 3) := Finset.sum_congr rfl heach
    _ = (Fintype.card F / 3) * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Two rows on the same side sharing at least `2` grid points must be identical. -/
lemma eq_of_two_grid_same_side {r₁ r₂ : RowIdx F} (hcol : r₁.color = r₂.color)
    (hside : r₁.side = r₂.side) (h2 : 2 ≤ (gridBlock (G := G) r₁ ∩ gridBlock r₂).card) :
    r₁ = r₂ := by
  by_contra hne
  by_cases hb : r₁.slope = r₂.slope
  · have hint : r₁.intercept ≠ r₂.intercept := by
      intro hc; apply hne
      cases r₁; cases r₂; simp only at hcol hside hb hc
      subst hcol; subst hside; subst hb; subst hc; rfl
    have h0 := gridBlock_inter_same_side_same_slope (G := G) hside hb hint
    omega
  · have h1 := gridBlock_inter_same_side_diff_slope (G := G) hside hb
    omega

/-- **Exact Grid Private Triples Through the Root:** Every valid row `r` owns exact
`q * |S_{r.color}|` private triples of the form `{root r.color, g₁, g₂}` (consisting of the root
and two public grid points), and therefore at least `q * |S_{r.color}|` private triples containing
`root r.color`. -/
lemma card_grid_private_triples (ι : F ↪ G)
    {S₀ S₁ : Finset F} (hS₀ : S₀ ⊆ nzSquares F) (hS₁ : S₁ ⊆ nzNonSquares F)
    {r : RowIdx F} (hr : r ∈ validIdx S₀ S₁) :
    (((pointLinkRow ι r).powersetCard 3).filter (fun T =>
      PointLinkGround.root r.color ∈ T ∧
      T.erase (PointLinkGround.root r.color) ⊆ gridBlock r ∧
      ((pointLinkFamily ι S₀ S₁).filter (fun B => T ⊆ B)).card = 2)).card =
      Fintype.card F * (if r.color then S₁ else S₀).card := by
  set fam := pointLinkFamily ι S₀ S₁
  set A := pointLinkRow ι r
  set x := PointLinkGround.root (F := F) (G := G) r.color
  set partners : Finset (RowIdx F) := (validIdx S₀ S₁).filter (fun r' =>
    r'.color = r.color ∧ r'.side ≠ r.side ∧ (gridBlock (G := G) r ∩ gridBlock r').card = 3)
  set f : RowIdx F → Finset (Finset (PointLinkGround F G)) := fun r' =>
    ((gridBlock (G := G) r ∩ gridBlock r').powersetCard 2).image (insert x)
  have hx_not_grid : ∀ r' : RowIdx F, x ∉ gridBlock (G := G) r' := by
    intro r' h; rcases mem_gridBlock_iff.mp h with ⟨_, heq⟩; dsimp only [x] at heq; cases heq
  -- Each triple in `f r'` is a grid private triple of `A` through `x`, and conversely:
  have hset_eq :
      ((A.powersetCard 3).filter (fun T =>
        x ∈ T ∧ T.erase x ⊆ gridBlock r ∧ (fam.filter (fun B => T ⊆ B)).card = 2)) =
      partners.biUnion f := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨hTA, hT3⟩, hxT, hTg, hown2⟩
      -- Since `A` is one owner of `T` and there are 2 owners, pick the other owner `B ≠ A`.
      have hAown : A ∈ fam.filter (fun B => T ⊆ B) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r, hr, rfl⟩, hTA⟩
      have hexB : ∃ B ∈ fam.filter (fun B => T ⊆ B), B ≠ A := by
        have hpos : 0 < ((fam.filter (fun B => T ⊆ B)).erase A).card := by
          rw [Finset.card_erase_of_mem hAown, hown2]; omega
        rcases Finset.card_pos.mp hpos with ⟨B, hB⟩
        exact ⟨B, Finset.mem_of_mem_erase hB, (Finset.mem_erase.mp hB).1⟩
      rcases hexB with ⟨B, hBown, hBA⟩
      rcases Finset.mem_filter.mp hBown with ⟨hBfam, hTB⟩
      rcases Finset.mem_image.mp hBfam with ⟨r', hr'v, rfl⟩
      have hrr' : r ≠ r' := fun h => hBA (by simp [A, h])
      have hcol' : r'.color = r.color := (mem_pointLinkRow_root.mp (hTB hxT)).symm
      have hP_sub_r' : T.erase x ⊆ gridBlock r' := by
        intro g hg
        have hg_grid : g ∈ gridBlock r := hTg hg
        rcases mem_gridBlock_iff.mp hg_grid with ⟨t, rfl⟩
        have hgB : PointLinkGround.grid t (gridEval r.side r.slope r.intercept t) ∈ pointLinkRow ι r' :=
          hTB (Finset.mem_of_mem_erase hg)
        exact mem_gridBlock_iff.mpr ⟨t, by rw [mem_pointLinkRow_grid.mp hgB]⟩
      have hP_sub : T.erase x ⊆ gridBlock (G := G) r ∩ gridBlock r' :=
        Finset.subset_inter hTg hP_sub_r'
      have hP_card : (T.erase x).card = 2 := by
        rw [Finset.card_erase_of_mem hxT, hT3]
      have hside' : r'.side ≠ r.side := by
        intro hs
        have h2 : 2 ≤ (gridBlock (G := G) r ∩ gridBlock r').card :=
          hP_card ▸ Finset.card_le_card hP_sub
        exact hrr' (eq_of_two_grid_same_side hcol'.symm hs.symm h2)
      -- Since `r, r'` are same-color cross-side with `≥ 2` shared grid points, they have `3`!
      have h3 : (gridBlock (G := G) r ∩ gridBlock r').card = 3 := by
        have h03 := gridBlock_inter_cross_side_zero_or_three (G := G) hS₀ hS₁ hr hr'v hcol'.symm hside'.symm
        have h2 : 2 ≤ (gridBlock (G := G) r ∩ gridBlock r').card :=
          hP_card ▸ Finset.card_le_card hP_sub
        omega
      refine ⟨r', Finset.mem_filter.mpr ⟨hr'v, hcol', hside', h3⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨T.erase x, Finset.mem_powersetCard.mpr ⟨hP_sub, hP_card⟩,
        Finset.insert_erase hxT⟩
    · rintro ⟨r', hr'p, hTf⟩
      rcases Finset.mem_filter.mp hr'p with ⟨hr'v, hcol', hside', h3⟩
      rcases Finset.mem_image.mp hTf with ⟨P, hP, rfl⟩
      rcases Finset.mem_powersetCard.mp hP with ⟨hPsub, hP2⟩
      have hxP : x ∉ P := fun h => hx_not_grid r (Finset.mem_inter.mp (hPsub h)).1
      have hTA : insert x P ⊆ A := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzP
        · exact mem_pointLinkRow_root.mpr rfl
        · have hzg : z ∈ gridBlock r := (Finset.mem_inter.mp (hPsub hzP)).1
          rcases mem_gridBlock_iff.mp hzg with ⟨t, rfl⟩
          exact mem_pointLinkRow_grid.mpr rfl
      have hTr' : insert x P ⊆ pointLinkRow ι r' := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzP
        · exact mem_pointLinkRow_root.mpr hcol'.symm
        · have hzg : z ∈ gridBlock r' := (Finset.mem_inter.mp (hPsub hzP)).2
          rcases mem_gridBlock_iff.mp hzg with ⟨t, rfl⟩
          exact mem_pointLinkRow_grid.mpr rfl
      have hown : fam.filter (fun B => insert x P ⊆ B) = {A, pointLinkRow ι r'} := by
        ext B
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hBfam, hTB⟩
          rcases Finset.mem_image.mp hBfam with ⟨r'', hr''v, rfl⟩
          have hcol'' : r''.color = r.color := (mem_pointLinkRow_root.mp (hTB (Finset.mem_insert_self _ _))).symm
          have hP_r'' : P ⊆ gridBlock r'' := by
            intro g hg
            rcases mem_gridBlock_iff.mp (Finset.mem_inter.mp (hPsub hg)).1 with ⟨t, rfl⟩
            have hgB := hTB (Finset.mem_insert_of_mem hg)
            exact mem_gridBlock_iff.mpr ⟨t, by rw [mem_pointLinkRow_grid.mp hgB]⟩
          by_cases hs'' : r''.side = r.side
          · left
            have h2 : 2 ≤ (gridBlock (G := G) r'' ∩ gridBlock r).card :=
              hP2 ▸ Finset.card_le_card (Finset.subset_inter hP_r'' (hPsub.trans Finset.inter_subset_left))
            rw [eq_of_two_grid_same_side hcol'' hs'' h2]
          · right
            have hs''' : r''.side = r'.side := by
              cases h1 : r.side <;> cases h2 : r'.side <;> cases h3 : r''.side <;> simp_all
            have h2 : 2 ≤ (gridBlock (G := G) r'' ∩ gridBlock r').card :=
              hP2 ▸ Finset.card_le_card (Finset.subset_inter hP_r'' (hPsub.trans Finset.inter_subset_right))
            rw [eq_of_two_grid_same_side (hcol''.trans hcol'.symm) hs''' h2]
        · rintro (rfl | rfl)
          · exact ⟨Finset.mem_image.mpr ⟨r, hr, rfl⟩, hTA⟩
          · exact ⟨Finset.mem_image.mpr ⟨r', hr'v, rfl⟩, hTr'⟩
      have hne_AB : A ≠ pointLinkRow ι r' := fun h => hside' (congrArg RowIdx.side (pointLinkRow_injective ι h)).symm
      refine ⟨⟨hTA, by rw [Finset.card_insert_of_notMem hxP, hP2]⟩,
        Finset.mem_insert_self _ _, ?_, ?_⟩
      · rw [Finset.erase_insert hxP]
        exact hPsub.trans Finset.inter_subset_left
      · rw [hown, Finset.card_pair hne_AB]
  -- Pairwise disjointness of `f r'` across distinct `r' ∈ partners`:
  have hdisj : Set.PairwiseDisjoint (partners : Set (RowIdx F)) f := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint (f r₁) (f r₂)
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp hT1 with ⟨P₁, hP₁, rfl⟩
    rcases Finset.mem_image.mp hT2 with ⟨P₂, hP₂, hTeq⟩
    rcases Finset.mem_powersetCard.mp hP₁ with ⟨hP₁sub, hP₁card⟩
    rcases Finset.mem_powersetCard.mp hP₂ with ⟨hP₂sub, _⟩
    have hxP₁ : x ∉ P₁ := fun h => hx_not_grid r (Finset.mem_inter.mp (hP₁sub h)).1
    have hxP₂ : x ∉ P₂ := fun h => hx_not_grid r (Finset.mem_inter.mp (hP₂sub h)).1
    have hPeq : P₁ = P₂ := by
      have := congrArg (fun S => S.erase x) hTeq
      simpa [Finset.erase_insert hxP₁, Finset.erase_insert hxP₂] using this.symm
    subst hPeq
    rcases Finset.mem_filter.mp hr₁ with ⟨_, hc1, hs1, _⟩
    rcases Finset.mem_filter.mp hr₂ with ⟨_, hc2, hs2, _⟩
    have hs12 : r₁.side = r₂.side := by
      cases h : r.side <;> cases h1 : r₁.side <;> cases h2 : r₂.side <;> simp_all
    have h2 : 2 ≤ (gridBlock (G := G) r₁ ∩ gridBlock r₂).card :=
      hP₁card ▸ Finset.card_le_card
        (Finset.subset_inter (hP₁sub.trans Finset.inter_subset_right) (hP₂sub.trans Finset.inter_subset_right))
    exact hne (eq_of_two_grid_same_side (hc1.trans hc2.symm) hs12 h2)
  rw [hset_eq, Finset.card_biUnion hdisj]
  have hfcard : ∀ r' ∈ partners, (f r').card = 3 := by
    intro r' hr'
    have h3 := (Finset.mem_filter.mp hr').2.2.2
    unfold f
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, h3]; decide
    · intro P₁ hP₁ P₂ hP₂ heq
      have hx₁ : x ∉ P₁ := fun h => hx_not_grid r (Finset.mem_inter.mp ((Finset.mem_powersetCard.mp hP₁).1 h)).1
      have hx₂ : x ∉ P₂ := fun h => hx_not_grid r (Finset.mem_inter.mp ((Finset.mem_powersetCard.mp hP₂).1 h)).1
      have := congrArg (fun S => S.erase x) heq
      simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using this
  calc ∑ r' ∈ partners, (f r').card
      = ∑ _r' ∈ partners, 3 := Finset.sum_congr rfl hfcard
    _ = 3 * partners.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = 3 * ((Fintype.card F / 3) * (if r.color then S₁ else S₀).card) := by
          rw [card_cross_side_four_partners ι hS₀ hS₁ hr]
    _ = (3 * (Fintype.card F / 3)) * (if r.color then S₁ else S₀).card := by ring
    _ = Fintype.card F * (if r.color then S₁ else S₀).card := by
          have hdiv := three_mul_card_asMap_image (F := F)
          have hq : 3 * (Fintype.card F / 3) = Fintype.card F := by omega
          rw [hq]

/-- Exact characterization of when two distinct valid rows intersect in `4` points:
either same color & same side, or same color & opposite side with `3` shared grid points. -/
lemma inter_eq_four_iff (e : F ≃ Fin (Fintype.card F)) (ι : F ↪ G)
    (tr : G →+ ZMod 2) (lam : G) (hlam : tr lam = 1)
    {S₀ S₁ : Finset F} (hS₀ : S₀ ⊆ nzSquares F) (hS₁ : S₁ ⊆ nzNonSquares F)
    {r₁ r₂ : RowIdx F} (hr₁ : r₁ ∈ validIdx S₀ S₁) (hr₂ : r₂ ∈ validIdx S₀ S₁)
    (hne : r₁ ≠ r₂) :
    (pointLinkRow ι r₁ ∩ pointLinkRow ι r₂).card = 4 ↔
      r₁.color = r₂.color ∧
        (r₁.side = r₂.side ∨ (r₁.side ≠ r₂.side ∧ (gridBlock (G := G) r₁ ∩ gridBlock r₂).card = 3)) := by
  by_cases hcol : r₁.color = r₂.color
  · by_cases hside : r₁.side = r₂.side
    · simp only [hcol, hside, true_and, true_or, iff_true]
      by_cases hb : r₁.slope = r₂.slope
      · have hint : r₁.intercept ≠ r₂.intercept := by
          intro hc; apply hne
          cases r₁; cases r₂; simp only at hcol hside hb hc
          subst hcol; subst hside; subst hb; subst hc; rfl
        rw [card_inter_decomp, card_rootBlock_inter,
          gridBlock_inter_same_side_same_slope (G := G) hside hb hint,
          auxBlock_inter_empty_of_same_slope ι hb hint, Finset.card_empty,
          card_dirBlock_inter, pairBlock_inter_ne (G := G) hne]
        simp [hcol, hside, hb]
      · rcases auxBlock_inter_same_side_diff_slope e ι tr lam hlam hcol hside hb with ⟨haux_c, _⟩
        rw [card_inter_decomp, card_rootBlock_inter,
          gridBlock_inter_same_side_diff_slope (G := G) hside hb, haux_c,
          card_dirBlock_inter, pairBlock_inter_ne (G := G) hne]
        simp [hcol, hb]
    · simp only [hcol, hside, true_and, false_or]
      rw [card_inter_decomp, card_rootBlock_inter,
        auxBlock_inter_empty_of_ne_color_or_side ι (Or.inr hside), Finset.card_empty,
        card_dirBlock_inter, pairBlock_inter_ne (G := G) hne]
      simp [hcol, hside]
      omega
  · simp only [hcol, false_and, iff_false]
    have haux_e := auxBlock_inter_empty_of_ne_color_or_side ι (Or.inl hcol)
    have hgrid_1 : (gridBlock (G := G) r₁ ∩ gridBlock r₂).card = 1 := by
      have hslope_class : ∀ r ∈ validIdx S₀ S₁,
          r.slope ≠ 0 ∧ (r.color = false → IsSquare r.slope) ∧ (r.color = true → ¬ IsSquare r.slope) := by
        intro r hr
        have hmem := mem_validIdx.mp hr
        cases hc : r.color
        · rw [hc] at hmem; simp only [Bool.false_eq_true, ↓reduceIte] at hmem
          rcases mem_nzSquares.mp (hS₀ hmem) with ⟨h0, hsq⟩
          exact ⟨h0, (fun _ => hsq), (fun h => by cases h)⟩
        · rw [hc] at hmem; simp only [↓reduceIte] at hmem
          rcases mem_nzNonSquares.mp (hS₁ hmem) with ⟨h0, hnsq⟩
          exact ⟨h0, (fun h => by cases h), (fun _ => hnsq)⟩
      rcases hslope_class r₁ hr₁ with ⟨hb₁0, hb₁s, hb₁n⟩
      rcases hslope_class r₂ hr₂ with ⟨hb₂0, hb₂s, hb₂n⟩
      by_cases hside : r₁.side = r₂.side
      · have hb : r₁.slope ≠ r₂.slope := by
          intro hbeq
          cases hc1 : r₁.color <;> cases hc2 : r₂.color
          · exact hcol (hc1.trans hc2.symm)
          · exact (hb₂n hc2) (hbeq ▸ hb₁s hc1)
          · exact (hb₁n hc1) (hbeq.symm ▸ hb₂s hc2)
          · exact hcol (hc1.trans hc2.symm)
        exact gridBlock_inter_same_side_diff_slope hside hb
      · rw [card_gridBlock_inter]
        cases hs1 : r₁.side <;> cases hs2 : r₂.side
        · exact (hside (hs1.trans hs2.symm)).elim
        · have hnsq : ¬ IsSquare (r₁.slope / r₂.slope) := by
            cases hc1 : r₁.color <;> cases hc2 : r₂.color
            · exact (hcol (hc1.trans hc2.symm)).elim
            · exact not_isSquare_div_of_isSquare_not hb₁0 hb₂0 (hb₁s hc1) (hb₂n hc2)
            · exact not_isSquare_div_of_not_isSquare hb₂0 (hb₁n hc1) (hb₂s hc2)
            · exact (hcol (hc1.trans hc2.symm)).elim
          have heq_f : Finset.univ.filter (fun t : F =>
              gridEval false r₁.slope r₁.intercept t =
                gridEval true r₂.slope r₂.intercept t) =
              Finset.univ.filter (fun t : F =>
                r₂.slope * t ^ 3 - r₁.slope * t = r₁.intercept - r₂.intercept) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, gridEval,
              Bool.false_eq_true, ↓reduceIte]
            constructor <;> intro h <;> linear_combination -h
          rw [heq_f, card_cubic_minus_linear_opp_class hb₂0 hnsq]
        · have hnsq : ¬ IsSquare (r₂.slope / r₁.slope) := by
            cases hc1 : r₁.color <;> cases hc2 : r₂.color
            · exact (hcol (hc1.trans hc2.symm)).elim
            · exact not_isSquare_div_of_not_isSquare hb₁0 (hb₂n hc2) (hb₁s hc1)
            · exact not_isSquare_div_of_isSquare_not hb₂0 hb₁0 (hb₂s hc2) (hb₁n hc1)
            · exact (hcol (hc1.trans hc2.symm)).elim
          have heq_f : Finset.univ.filter (fun t : F =>
              gridEval true r₁.slope r₁.intercept t =
                gridEval false r₂.slope r₂.intercept t) =
              Finset.univ.filter (fun t : F =>
                r₁.slope * t ^ 3 - r₂.slope * t = r₂.intercept - r₁.intercept) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, gridEval,
              Bool.false_eq_true, ↓reduceIte]
            constructor <;> intro h <;> linear_combination h
          rw [heq_f, card_cubic_minus_linear_opp_class hb₁0 hnsq]
        · exact (hside (hs1.trans hs2.symm)).elim
    rw [card_inter_decomp, card_rootBlock_inter, hgrid_1, haux_e, Finset.card_empty,
      card_dirBlock_inter, pairBlock_inter_ne (G := G) hne]
    simp [hcol]

/-- Exact `4`-degree of any row `A = pointLinkRow ι r` in `pointLinkFamily ι S₀ S₁`:
`Fintype.card F * s - 1 + (Fintype.card F / 3) * s` where `s = |S_{r.color}|`. -/
lemma card_four_partners_row (e : F ≃ Fin (Fintype.card F)) (ι : F ↪ G)
    (tr : G →+ ZMod 2) (lam : G) (hlam : tr lam = 1)
    {S₀ S₁ : Finset F} (hS₀ : S₀ ⊆ nzSquares F) (hS₁ : S₁ ⊆ nzNonSquares F)
    {r : RowIdx F} (hr : r ∈ validIdx S₀ S₁) :
    ((pointLinkFamily ι S₀ S₁).filter
      (fun B => B ≠ pointLinkRow ι r ∧ (pointLinkRow ι r ∩ B).card = 4)).card =
      Fintype.card F * (if r.color then S₁ else S₀).card - 1 +
        (Fintype.card F / 3) * (if r.color then S₁ else S₀).card := by
  set S := if r.color then S₁ else S₀
  set sameSide := (validIdx S₀ S₁).filter (fun r' => r' ≠ r ∧ r'.color = r.color ∧ r'.side = r.side)
  set crossFour := (validIdx S₀ S₁).filter (fun r' =>
    r'.color = r.color ∧ r'.side ≠ r.side ∧ (gridBlock (G := G) r ∩ gridBlock r').card = 3)
  have hbij :
      ((pointLinkFamily ι S₀ S₁).filter
        (fun B => B ≠ pointLinkRow ι r ∧ (pointLinkRow ι r ∩ B).card = 4)).card =
      (sameSide ∪ crossFour).card := by
    refine Finset.card_bij (fun B _ => Classical.choose
      (Finset.mem_image.mp (Finset.mem_filter.mp ‹_›).1)) ?_ ?_ ?_
    · intro B hB
      have hBim := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
      set r' := Classical.choose hBim
      have hr'spec := Classical.choose_spec hBim
      have hr'v : r' ∈ validIdx S₀ S₁ := hr'spec.1
      have hBeq : pointLinkRow ι r' = B := hr'spec.2
      have hBne : B ≠ pointLinkRow ι r := (Finset.mem_filter.mp hB).2.1
      have hB4 : (pointLinkRow ι r ∩ B).card = 4 := (Finset.mem_filter.mp hB).2.2
      have hne : r ≠ r' := fun h => hBne (by rw [← hBeq, h])
      rw [← hBeq] at hB4
      have hiff := (inter_eq_four_iff e ι tr lam hlam hS₀ hS₁ hr hr'v hne).mp hB4
      rw [Finset.mem_union]
      rcases hiff with ⟨hcol, hs | ⟨hsn, h3⟩⟩
      · left; exact Finset.mem_filter.mpr ⟨hr'v, hne.symm, hcol.symm, hs.symm⟩
      · right; exact Finset.mem_filter.mpr ⟨hr'v, hcol.symm, hsn.symm, h3⟩
    · intro B₁ hB₁ B₂ hB₂ heq
      have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hB₁).1)).2
      have h2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hB₂).1)).2
      rw [← h1, ← h2, heq]
    · intro r' hr'
      have hmem : r' ∈ validIdx S₀ S₁ ∧ r' ≠ r ∧
          (pointLinkRow ι r ∩ pointLinkRow ι r').card = 4 := by
        rcases Finset.mem_union.mp hr' with h1 | h2
        · rcases Finset.mem_filter.mp h1 with ⟨hr'v, hne, hcol, hside⟩
          refine ⟨hr'v, hne, (inter_eq_four_iff e ι tr lam hlam hS₀ hS₁ hr hr'v hne.symm).mpr
            ⟨hcol.symm, Or.inl hside.symm⟩⟩
        · rcases Finset.mem_filter.mp h2 with ⟨hr'v, hcol, hside, h3⟩
          have hne : r' ≠ r := fun h => hside (by rw [h])
          refine ⟨hr'v, hne, (inter_eq_four_iff e ι tr lam hlam hS₀ hS₁ hr hr'v hne.symm).mpr
            ⟨hcol.symm, Or.inr ⟨hside.symm, h3⟩⟩⟩
      rcases hmem with ⟨hr'v, hne, h4⟩
      have hBin : pointLinkRow ι r' ∈ (pointLinkFamily ι S₀ S₁).filter
          (fun B => B ≠ pointLinkRow ι r ∧ (pointLinkRow ι r ∩ B).card = 4) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r', hr'v, rfl⟩,
          fun h => hne (pointLinkRow_injective ι h), h4⟩
      refine ⟨pointLinkRow ι r', hBin, ?_⟩
      have hspec := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hBin).1)).2
      exact pointLinkRow_injective ι hspec
  have hdisj : Disjoint sameSide crossFour := by
    rw [Finset.disjoint_left]
    intro r' h1 h2
    exact (Finset.mem_filter.mp h2).2.2.1 (Finset.mem_filter.mp h1).2.2.2
  have hsame_card : sameSide.card = Fintype.card F * S.card - 1 := by
    have hall : ((validIdx S₀ S₁).filter (fun r' => r'.color = r.color ∧ r'.side = r.side)).card =
        Fintype.card F * S.card := by
      have hbij2 : ((validIdx S₀ S₁).filter (fun r' => r'.color = r.color ∧ r'.side = r.side)).card =
          (S ×ˢ (Finset.univ : Finset F)).card := by
        refine Finset.card_bij (fun r' _ => (r'.slope, r'.intercept)) ?_ ?_ ?_
        · intro r' hr'
          rcases Finset.mem_filter.mp hr' with ⟨hr'v, hcol, _⟩
          have hm := mem_validIdx.mp hr'v; rw [hcol] at hm
          exact Finset.mem_product.mpr ⟨hm, Finset.mem_univ _⟩
        · intro r₁ hr₁ r₂ hr₂ heq
          rcases Finset.mem_filter.mp hr₁ with ⟨_, hc1, hs1⟩
          rcases Finset.mem_filter.mp hr₂ with ⟨_, hc2, hs2⟩
          have hb : r₁.slope = r₂.slope := congrArg Prod.fst heq
          have hint : r₁.intercept = r₂.intercept := congrArg Prod.snd heq
          cases r₁; cases r₂; simp only at hc1 hc2 hs1 hs2 hb hint
          subst hc1; subst hc2; subst hs1; subst hs2; subst hb; subst hint; rfl
        · rintro ⟨b, c⟩ hbc
          rcases Finset.mem_product.mp hbc with ⟨hbS, _⟩
          refine ⟨⟨r.color, r.side, b, c⟩, Finset.mem_filter.mpr ⟨mem_validIdx.mpr hbS, rfl, rfl⟩, rfl⟩
      rw [hbij2, Finset.card_product, Finset.card_univ, mul_comm]
    have hserase : sameSide =
        ((validIdx S₀ S₁).filter (fun r' => r'.color = r.color ∧ r'.side = r.side)).erase r := by
      ext r'
      simp only [sameSide, Finset.mem_filter, Finset.mem_erase]
      tauto
    have hrmem : r ∈ (validIdx S₀ S₁).filter (fun r' => r'.color = r.color ∧ r'.side = r.side) :=
      Finset.mem_filter.mpr ⟨hr, rfl, rfl⟩
    rw [hserase, Finset.card_erase_of_mem hrmem, hall]
  rw [hbij, Finset.card_union_of_disjoint hdisj, hsame_card,
    card_cross_side_four_partners ι hS₀ hS₁ hr]

/-! ### Part 5: Headline Theorems (Theorem 5.8 — Single-Root & Two-Root Families) -/

/-- **Headline Theorem 1 (Signed Two-Sided Cap-Four Point-Link Construction — General Field Form):**
For any finite field `F` of characteristic `3` (order `q`), finite field `G` of characteristic `2`
(order `Q`), injection `ι : F ↪ G`, nontrivial `𝔽_2`-linear functional `tr : G →+ ZMod 2` with
`tr lam = 1`, and any nonempty set `S₀` of `s` nonzero squares in `F`, there exists a
`(2q + 2Q + 2)`-uniform `3`-sunflower-free family `ℱ` of `2 * q * s` sets with signing `σ` and
distinguished root `x` such that:
1. Every row contains `x`.
2. Every distinct pair meets in `1` or `4` elements and has `signConflicts σ A B = 1`.
3. Every row has exact `(q / 3) * s` cross-side `4`-partners (and `q * s - 1` same-side `4`-partners).
4. Every row owns at least `q * s` private triples `T ⊆ A` (`|T| = 3`, `x ∈ T`, exactly `2` owners
   in `ℱ`) — indeed, exact `q * s` grid private triples through `x`. -/
theorem exists_signed_point_link_field
    (F G : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 3]
    [Field G] [Fintype G] [DecidableEq G] [CharP G 2]
    (ι : F ↪ G) (tr : G →+ ZMod 2) (lam : G) (hlam : tr lam = 1)
    (S₀ : Finset F) (hS₀ : S₀ ⊆ nzSquares F) :
    ∃ (ℱ : Finset (Finset (PointLinkGround F G)))
      (σ : Finset (PointLinkGround F G) → PointLinkGround F G → Bool)
      (x : PointLinkGround F G),
      ℱ.card = 2 * Fintype.card F * S₀.card ∧
      (∀ A ∈ ℱ, A.card = 2 * Fintype.card F + 2 * Fintype.card G + 2) ∧
      (∀ A ∈ ℱ, x ∈ A) ∧
      (∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B →
        ((A ∩ B).card = 1 ∨ (A ∩ B).card = 4) ∧ signConflicts σ A B = 1) ∧
      SunflowerFree 3 ℱ ∧
      (∀ A ∈ ℱ,
        (ℱ.filter (fun B => B ≠ A ∧ (A ∩ B).card = 4)).card =
          Fintype.card F * S₀.card - 1 + (Fintype.card F / 3) * S₀.card) ∧
      (∀ A ∈ ℱ,
        Fintype.card F * S₀.card ≤
          ((A.powersetCard 3).filter (fun T =>
            x ∈ T ∧ (ℱ.filter (fun B => T ⊆ B)).card = 2)).card) := by
  let e : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let ℱ := pointLinkFamily ι S₀ ∅
  let σ := pointLinkSign e ι tr lam
  let x : PointLinkGround F G := PointLinkGround.root false
  have hS₁ : (∅ : Finset F) ⊆ nzNonSquares F := Finset.empty_subset _
  have hcol_false : ∀ r ∈ validIdx S₀ (∅ : Finset F), r.color = false := by
    intro r hr
    have hm := mem_validIdx.mp hr
    cases hc : r.color
    · rfl
    · rw [hc] at hm; simp at hm
  have hpair : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B →
      ((A ∩ B).card = 1 ∨ (A ∩ B).card = 4) ∧ signConflicts σ A B = 1 := by
    intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨r₂, hr₂, rfl⟩
    have hne : r₁ ≠ r₂ := fun h => hAB (by rw [h])
    exact pair_inter_and_conflict e ι tr lam hlam hS₀ hS₁ hr₁ hr₂ hne
  refine ⟨ℱ, σ, x, ?_, ?_, ?_, hpair, ?_, ?_, ?_⟩
  · simp [ℱ, card_pointLinkFamily]
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨r, _, rfl⟩
    exact card_pointLinkRow ι r
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨r, hr, rfl⟩
    exact mem_pointLinkRow_root.mpr (hcol_false r hr).symm
  · apply sunflowerFree_of_odd_sign_conflicts σ
    intro A hA B hB hAB
    rw [(hpair A hA B hB hAB).2]
    exact odd_one
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨r, hr, rfl⟩
    have h4 := card_four_partners_row e ι tr lam hlam hS₀ hS₁ hr
    simpa [ℱ, hcol_false r hr] using h4
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨r, hr, rfl⟩
    have hcol : r.color = false := hcol_false r hr
    have hgrid := card_grid_private_triples ι hS₀ hS₁ hr
    rw [hcol] at hgrid
    simp only [Bool.false_eq_true, ↓reduceIte] at hgrid
    rw [← hgrid]
    apply Finset.card_le_card
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTpow, hxT, _, h2⟩
    exact Finset.mem_filter.mpr ⟨hTpow, hxT, h2⟩

/-- **Headline Theorem 2 (Single-Root Signed Point-Link Construction for All Prime Powers `q = 3^e`):**
For every `e ≥ 1` and `b` with `3 ^ e ≤ 2 ^ b`, setting `q = 3 ^ e`, `Q = 2 ^ b`, and taking all
`(q - 1) / 2` nonzero square slopes yields a `(2q + 2Q + 2)`-uniform `3`-sunflower-free family `ℱ`
of `q * (q - 1)` sets all containing a root `x`, with `{1, 4}` intersections, exact `1` sign
conflict per distinct pair, and at least `q.choose 2` private triples through `x` in every row. -/
theorem exists_signed_point_link_pow_three (e b : ℕ) (he : 1 ≤ e) (hQ : 3 ^ e ≤ 2 ^ b) :
    ∃ (α : Type) (_ : DecidableEq α) (ℱ : Finset (Finset α))
      (σ : Finset α → α → Bool) (x : α),
      ℱ.card = 3 ^ e * (3 ^ e - 1) ∧
      (∀ A ∈ ℱ, A.card = 2 * 3 ^ e + 2 * 2 ^ b + 2) ∧
      (∀ A ∈ ℱ, x ∈ A) ∧
      (∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B →
        ((A ∩ B).card = 1 ∨ (A ∩ B).card = 4) ∧ signConflicts σ A B = 1) ∧
      SunflowerFree 3 ℱ ∧
      (∀ A ∈ ℱ,
        (3 ^ e).choose 2 ≤
          ((A.powersetCard 3).filter (fun T =>
            x ∈ T ∧ (ℱ.filter (fun B => T ⊆ B)).card = 2)).card) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have he0 : e ≠ 0 := by omega
  have hb0 : b ≠ 0 := by
    intro h0; subst h0
    have h3 : 3 ≤ 3 ^ e := by
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) he
    omega
  let F := GaloisField 3 e
  let G := GaloisField 2 b
  let _ : Fintype F := Fintype.ofFinite F
  let _ : DecidableEq F := Classical.decEq F
  let _ : Fintype G := Fintype.ofFinite G
  let _ : DecidableEq G := Classical.decEq G
  have hcardF : Fintype.card F = 3 ^ e := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 e he0
  have hcardG : Fintype.card G = 2 ^ b := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 b hb0
  have hleFG : Fintype.card F ≤ Fintype.card G := by rw [hcardF, hcardG]; exact hQ
  let ι : F ↪ G :=
    (Fintype.equivFin F).toEmbedding.trans
      ((Fin.castLEEmb hleFG).trans (Fintype.equivFin G).symm.toEmbedding)
  rcases Algebra.trace_surjective (ZMod 2) G 1 with ⟨lam, hlam⟩
  let tr : G →+ ZMod 2 := (Algebra.trace (ZMod 2) G).toAddMonoidHom
  rcases exists_signed_point_link_field F G ι tr lam hlam (nzSquares F) (Finset.Subset.refl _) with
    ⟨ℱ, σ, x, hcard, hunif, hroot, hpair, hsf, _, hpriv⟩
  have h2s : 2 * (nzSquares F).card = 3 ^ e - 1 := by
    rw [two_mul_card_nzSquares, hcardF]
  have hchoose : 3 ^ e * (nzSquares F).card = (3 ^ e).choose 2 := by
    have h2c : 2 * (3 ^ e).choose 2 = 3 ^ e * (3 ^ e - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (3 ^ e)).two_dvd]
    have h2lhs : 2 * (3 ^ e * (nzSquares F).card) = 3 ^ e * (3 ^ e - 1) := by
      calc 2 * (3 ^ e * (nzSquares F).card) = 3 ^ e * (2 * (nzSquares F).card) := by ring
        _ = 3 ^ e * (3 ^ e - 1) := by rw [h2s]
    omega
  refine ⟨PointLinkGround F G, inferInstance, ℱ, σ, x, ?_, ?_, hroot, hpair, hsf, ?_⟩
  · rw [hcard, hcardF]
    calc 2 * 3 ^ e * (nzSquares F).card = 3 ^ e * (2 * (nzSquares F).card) := by ring
      _ = 3 ^ e * (3 ^ e - 1) := by rw [h2s]
  · intro A hA
    rw [hunif A hA, hcardF, hcardG]
  · intro A hA
    have hp := hpriv A hA
    rwa [hcardF, hchoose] at hp

/-- **Headline Theorem 3 (Two-Root Signed Point-Link Construction with Exact `(2/3, 1/3)` Pair Densities):**
Adjoining the second copy on the same grid with root `x'` and all `(q - 1) / 2` nonsquare slopes
yields a `(2q + 2Q + 2)`-uniform `3`-sunflower-free family `ℱ` of `n = 2 * q * (q - 1)` sets
equipped with incidence signs `σ` such that:
1. Every distinct pair intersects in `1` or `4` elements and has `signConflicts σ A B = 1`.
2. Every row has exact `4`-degree `n / 3 - 1` and exact `1`-degree `2 * n / 3`, giving exact
   global ordered pair counts:
   `3 * |{(A, B) : A ≠ B, |A ∩ B| = 1}| = 2 * n^2` and
   `3 * |{(A, B) : A ≠ B, |A ∩ B| = 4}| + 3 * n = n^2`.
3. Every row contains a root `x ∈ A` through which it owns at least `q.choose 2` private triples. -/
theorem exists_two_root_signed_point_link_pow_three (e b : ℕ) (he : 1 ≤ e) (hQ : 3 ^ e ≤ 2 ^ b) :
    ∃ (α : Type) (_ : DecidableEq α) (ℱ : Finset (Finset α))
      (σ : Finset α → α → Bool),
      ℱ.card = 2 * 3 ^ e * (3 ^ e - 1) ∧
      (∀ A ∈ ℱ, A.card = 2 * 3 ^ e + 2 * 2 ^ b + 2) ∧
      (∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B →
        ((A ∩ B).card = 1 ∨ (A ∩ B).card = 4) ∧ signConflicts σ A B = 1) ∧
      SunflowerFree 3 ℱ ∧
      3 * ((ℱ ×ˢ ℱ).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 1)).card = 2 * ℱ.card ^ 2 ∧
      3 * ((ℱ ×ˢ ℱ).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 4)).card + 3 * ℱ.card = ℱ.card ^ 2 ∧
      (∀ A ∈ ℱ, ∃ x ∈ A,
        (3 ^ e).choose 2 ≤
          ((A.powersetCard 3).filter (fun T =>
            x ∈ T ∧ (ℱ.filter (fun B => T ⊆ B)).card = 2)).card) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have he0 : e ≠ 0 := by omega
  have hb0 : b ≠ 0 := by
    intro h0; subst h0
    have h3 : 3 ≤ 3 ^ e := by
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) he
    omega
  let F := GaloisField 3 e
  let G := GaloisField 2 b
  let _ : Fintype F := Fintype.ofFinite F
  let _ : DecidableEq F := Classical.decEq F
  let _ : Fintype G := Fintype.ofFinite G
  let _ : DecidableEq G := Classical.decEq G
  have hcardF : Fintype.card F = 3 ^ e := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 e he0
  have hcardG : Fintype.card G = 2 ^ b := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 b hb0
  have hleFG : Fintype.card F ≤ Fintype.card G := by rw [hcardF, hcardG]; exact hQ
  let ι : F ↪ G :=
    (Fintype.equivFin F).toEmbedding.trans
      ((Fin.castLEEmb hleFG).trans (Fintype.equivFin G).symm.toEmbedding)
  rcases Algebra.trace_surjective (ZMod 2) G 1 with ⟨lam, hlam⟩
  let tr : G →+ ZMod 2 := (Algebra.trace (ZMod 2) G).toAddMonoidHom
  let eF : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let ℱ := pointLinkFamily ι (nzSquares F) (nzNonSquares F)
  let σ := pointLinkSign eF ι tr lam
  have hS₀ : nzSquares F ⊆ nzSquares F := Finset.Subset.refl _
  have hS₁ : nzNonSquares F ⊆ nzNonSquares F := Finset.Subset.refl _
  have hpair : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B →
      ((A ∩ B).card = 1 ∨ (A ∩ B).card = 4) ∧ signConflicts σ A B = 1 := by
    intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨r₂, hr₂, rfl⟩
    exact pair_inter_and_conflict eF ι tr lam hlam hS₀ hS₁ hr₁ hr₂ (fun h => hAB (by rw [h]))
  have hsf : SunflowerFree 3 ℱ := by
    apply sunflowerFree_of_odd_sign_conflicts σ
    intro A hA B hB hAB
    rw [(hpair A hA B hB hAB).2]
    exact odd_one
  have hcard_fam : ℱ.card = 2 * 3 ^ e * (3 ^ e - 1) := by
    rw [card_pointLinkFamily, card_nzSquares_add_nzNonSquares, hcardF]
  have h2s : 2 * (nzSquares F).card = 3 ^ e - 1 := by
    rw [two_mul_card_nzSquares, hcardF]
  have h3q : 3 * (Fintype.card F / 3) = 3 ^ e := by
    have := three_mul_card_asMap_image (F := F)
    rw [hcardF] at this ⊢; omega
  have hdeg4 : ∀ A ∈ ℱ, 3 * (ℱ.filter (fun B => B ≠ A ∧ (A ∩ B).card = 4)).card + 3 = ℱ.card := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨r, hr, rfl⟩
    have h4 := card_four_partners_row eF ι tr lam hlam hS₀ hS₁ hr
    have hScard : (if r.color then nzNonSquares F else nzSquares F).card = (nzSquares F).card := by
      cases r.color <;> simp [card_nzNonSquares_eq_card_nzSquares]
    rw [hScard] at h4
    have hq_pos : 1 ≤ Fintype.card F * (nzSquares F).card := by
      have hq3 : 3 ≤ 3 ^ e := by
        calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) he
      have hs1 : 1 ≤ (nzSquares F).card := by omega
      rw [hcardF]
      exact Nat.mul_pos (by omega) hs1
    rw [h4, hcard_fam]
    set q3 := Fintype.card F / 3
    zify [hq_pos]
    have h3qZ : (3 : ℤ) * (q3 : ℤ) = (3 ^ e : ℤ) := by exact_mod_cast h3q
    have h2sZ : (2 : ℤ) * ((nzSquares F).card : ℤ) = ((3 ^ e - 1 : ℕ) : ℤ) := by exact_mod_cast h2s
    have hFZ : (Fintype.card F : ℤ) = (3 ^ e : ℤ) := by exact_mod_cast hcardF
    rw [hFZ]
    nlinarith
  have hdeg1 : ∀ A ∈ ℱ, 3 * (ℱ.filter (fun B => B ≠ A ∧ (A ∩ B).card = 1)).card = 2 * ℱ.card := by
    intro A hA
    have hdisj : Disjoint (ℱ.filter (fun B => B ≠ A ∧ (A ∩ B).card = 1))
        (ℱ.filter (fun B => B ≠ A ∧ (A ∩ B).card = 4)) := by
      rw [Finset.disjoint_left]; intro B h1 h4
      have hc1 := (Finset.mem_filter.mp h1).2.2
      have hc4 := (Finset.mem_filter.mp h4).2.2
      omega
    have hunion : ℱ.filter (fun B => B ≠ A ∧ (A ∩ B).card = 1) ∪
        ℱ.filter (fun B => B ≠ A ∧ (A ∩ B).card = 4) = ℱ.erase A := by
      ext B
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hB, hne, _⟩ | ⟨hB, hne, _⟩) <;> exact ⟨hne, hB⟩
      · rintro ⟨hne, hB⟩
        rcases (hpair A hA B hB hne.symm).1 with h1 | h4
        · exact Or.inl ⟨hB, hne, h1⟩
        · exact Or.inr ⟨hB, hne, h4⟩
    have hsum : (ℱ.filter (fun B => B ≠ A ∧ (A ∩ B).card = 1)).card +
        (ℱ.filter (fun B => B ≠ A ∧ (A ∩ B).card = 4)).card = ℱ.card - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hA]
    have h4 := hdeg4 A hA
    have hF1 : 1 ≤ ℱ.card := Finset.card_pos.mpr ⟨A, hA⟩
    omega
  have hsum_pairs : ∀ k : ℕ,
      ((ℱ ×ˢ ℱ).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = k)).card =
        ∑ A ∈ ℱ, (ℱ.filter (fun B => B ≠ A ∧ (A ∩ B).card = k)).card := by
    intro k
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · rintro ⟨A, B⟩ hAB
      rcases Finset.mem_filter.mp hAB with ⟨hprod, hne, hk⟩
      rcases Finset.mem_product.mp hprod with ⟨hA, hB⟩
      exact Finset.mem_sigma.mpr ⟨hA, Finset.mem_filter.mpr ⟨hB, hne.symm, hk⟩⟩
    · rintro ⟨A₁, B₁⟩ _ ⟨A₂, B₂⟩ _ h
      have h1 : A₁ = A₂ := congrArg Sigma.fst h
      have h2 : B₁ = B₂ := by simpa using congrArg Sigma.snd h
      exact Prod.ext h1 h2
    · rintro ⟨A, B⟩ hAB
      rcases Finset.mem_sigma.mp hAB with ⟨hA, hBf⟩
      rcases Finset.mem_filter.mp hBf with ⟨hB, hne, hk⟩
      exact ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA, hB⟩, hne.symm, hk⟩, rfl⟩
  have hglobal1 :
      3 * ((ℱ ×ˢ ℱ).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 1)).card = 2 * ℱ.card ^ 2 := by
    rw [hsum_pairs 1, Finset.mul_sum]
    calc ∑ A ∈ ℱ, 3 * (ℱ.filter (fun B => B ≠ A ∧ (A ∩ B).card = 1)).card
        = ∑ _A ∈ ℱ, (2 * ℱ.card) := Finset.sum_congr rfl hdeg1
      _ = 2 * ℱ.card ^ 2 := by rw [Finset.sum_const, smul_eq_mul]; ring
  have hglobal4 :
      3 * ((ℱ ×ˢ ℱ).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 4)).card + 3 * ℱ.card =
        ℱ.card ^ 2 := by
    rw [hsum_pairs 4, Finset.mul_sum]
    calc ∑ A ∈ ℱ, 3 * (ℱ.filter (fun B => B ≠ A ∧ (A ∩ B).card = 4)).card + 3 * ℱ.card
        = ∑ A ∈ ℱ, (3 * (ℱ.filter (fun B => B ≠ A ∧ (A ∩ B).card = 4)).card + 3) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm ℱ.card 3]
      _ = ∑ _A ∈ ℱ, ℱ.card := Finset.sum_congr rfl hdeg4
      _ = ℱ.card ^ 2 := by rw [Finset.sum_const, smul_eq_mul, sq]
  have hchoose : 3 ^ e * (nzSquares F).card = (3 ^ e).choose 2 := by
    have h2c : 2 * (3 ^ e).choose 2 = 3 ^ e * (3 ^ e - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (3 ^ e)).two_dvd]
    have h2lhs : 2 * (3 ^ e * (nzSquares F).card) = 3 ^ e * (3 ^ e - 1) := by
      calc 2 * (3 ^ e * (nzSquares F).card) = 3 ^ e * (2 * (nzSquares F).card) := by ring
        _ = 3 ^ e * (3 ^ e - 1) := by rw [h2s]
    omega
  refine ⟨PointLinkGround F G, inferInstance, ℱ, σ, hcard_fam, ?_, hpair, hsf, hglobal1, hglobal4, ?_⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨r, _, rfl⟩
    rw [card_pointLinkRow ι r, hcardF, hcardG]
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨r, hr, rfl⟩
    refine ⟨PointLinkGround.root r.color, mem_pointLinkRow_root.mpr rfl, ?_⟩
    have hgrid := card_grid_private_triples ι hS₀ hS₁ hr
    have hScard : (if r.color then nzNonSquares F else nzSquares F).card = (nzSquares F).card := by
      cases r.color <;> simp [card_nzNonSquares_eq_card_nzSquares]
    rw [hScard, hcardF, hchoose] at hgrid
    rw [← hgrid]
    apply Finset.card_le_card
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTpow, hxT, _, h2⟩
    exact Finset.mem_filter.mpr ⟨hTpow, hxT, h2⟩

end Construction

end SunflowerCrownJewels.SignedPointLink
