import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
import SunflowerCrownJewels.Basic

/-!
# Quadratic Cap-Three Bound for All Petal Counts

Formalizes the quadratic ceiling at pair cap three for all petal counts `r ≥ 3` and ranks `k ≥ 1`:
every `r`-sunflower-free family `F` of distinct sets of size at most `k` with pairwise
intersections of size at most `3` satisfies
$$9 \cdot |F| \le 4 (4^{r - 1} - 1) \bigl(4(r-1)^3 + 1\bigr) k^2.$$
Using greedy neighborhood restriction inside the hereditary disjointness graph improves the
`r`-dependence from `4^{C(r,2)}` to `4^{r-1}` (and tightens the `r = 3` constant nearly `10x`,
from `2112 k^2` to `220 k^2`).
-/

namespace SunflowerCrownJewels.CapThree

open Finset BigOperators

variable {α : Type*} [DecidableEq α]

/-! ### Part 1: Hitting-set bounds for caps 0, 1, 2 -/

/-- At pair cap 0, all distinct sets are pairwise disjoint, so `|F| ≤ r - 1`. -/
lemma card_le_of_pairCap_zero {r : ℕ} {F : Finset (Finset α)}
    (hr : 1 ≤ r) (hsf : SunflowerFree r F) (hcap : PairCap 0 F) :
    F.card ≤ r - 1 := by
  by_contra hlt
  have hge : r ≤ F.card := by omega
  obtain ⟨S, hSF, hScard⟩ := Finset.exists_subset_card_eq hge
  apply hsf S hSF hScard
  refine ⟨∅, fun A hA B hB hne => ?_⟩
  have h0 : (A ∩ B).card ≤ 0 := hcap A (hSF hA) B (hSF hB) hne
  exact Finset.card_eq_zero.mp (Nat.le_zero.mp h0)

/-- The point link of `F` at `x`: sets containing `x`, with `x` removed. -/
def pointLink (F : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  (F.filter (fun A => x ∈ A)).image (fun A => A.erase x)

lemma card_pointLink (F : Finset (Finset α)) (x : α) :
    (pointLink F x).card = (F.filter (fun A => x ∈ A)).card := by
  unfold pointLink
  apply Finset.card_image_of_injOn
  intro A hA B hB heq
  dsimp only at heq
  simp only [Finset.mem_coe, Finset.mem_filter] at hA hB
  rw [← Finset.insert_erase hA.2, ← Finset.insert_erase hB.2, heq]

lemma sunflowerFree_pointLink {r : ℕ} {F : Finset (Finset α)} (x : α)
    (hsf : SunflowerFree r F) : SunflowerFree r (pointLink F x) := by
  intro S hS hScard hsun
  rcases hsun with ⟨K, hK⟩
  have hxnot : ∀ B ∈ S, x ∉ B := by
    intro B hB
    have hBp : B ∈ pointLink F x := hS hB
    unfold pointLink at hBp
    rcases Finset.mem_image.mp hBp with ⟨A, _, rfl⟩
    exact Finset.notMem_erase x A
  let S' := S.image (insert x)
  have hS'sub : S' ⊆ F := by
    intro A' hA'
    rcases Finset.mem_image.mp hA' with ⟨B, hBS, rfl⟩
    have hBp : B ∈ pointLink F x := hS hBS
    unfold pointLink at hBp
    rcases Finset.mem_image.mp hBp with ⟨A, hAF, rfl⟩
    simp only [Finset.mem_filter] at hAF
    rw [Finset.insert_erase hAF.2]
    exact hAF.1
  have hS'card : S'.card = r := by
    rw [← hScard]
    apply Finset.card_image_of_injOn
    intro B₁ hB₁ B₂ hB₂ heq
    have h1 := hxnot B₁ hB₁
    have h2 := hxnot B₂ hB₂
    have := congrArg (fun T => T.erase x) heq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  apply hsf S' hS'sub hS'card
  refine ⟨insert x K, fun A₁ hA₁ A₂ hA₂ hne => ?_⟩
  rcases Finset.mem_image.mp hA₁ with ⟨B₁, hB₁, rfl⟩
  rcases Finset.mem_image.mp hA₂ with ⟨B₂, hB₂, rfl⟩
  have hBne : B₁ ≠ B₂ := fun h => hne (by rw [h])
  have hint : insert x B₁ ∩ insert x B₂ = insert x (B₁ ∩ B₂) := by
    ext z; simp; tauto
  rw [hint, hK B₁ hB₁ B₂ hB₂ hBne]

lemma pairCap_pointLink {d : ℕ} {F : Finset (Finset α)} (x : α)
    (hcap : PairCap (d + 1) F) : PairCap d (pointLink F x) := by
  intro B₁ hB₁ B₂ hB₂ hne
  unfold pointLink at hB₁ hB₂
  rcases Finset.mem_image.mp hB₁ with ⟨A₁, hA₁, rfl⟩
  rcases Finset.mem_image.mp hB₂ with ⟨A₂, hA₂, rfl⟩
  simp only [Finset.mem_filter] at hA₁ hA₂
  have hAne : A₁ ≠ A₂ := fun h => hne (by rw [h])
  have hinter : A₁.erase x ∩ A₂.erase x = (A₁ ∩ A₂).erase x := by
    ext z; simp [and_left_comm]
  rw [hinter, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hA₁.2, hA₂.2⟩)]
  have hle := hcap A₁ hA₁.1 A₂ hA₂.1 hAne
  omega

lemma rankLe_pointLink {k : ℕ} {F : Finset (Finset α)} (x : α)
    (hrank : RankLe k F) : RankLe k (pointLink F x) := by
  intro B hB
  unfold pointLink at hB
  rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
  simp only [Finset.mem_filter] at hA
  exact (Finset.card_erase_le).trans (hrank A hA.1)

/-- Hitting-set bound via a maximal pairwise-disjoint subfamily. -/
lemma card_le_hitting_set {r k M : ℕ} {F : Finset (Finset α)}
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hsf : SunflowerFree r F) (hrank : RankLe k F)
    (hdeg : ∀ x, (F.filter (fun A => x ∈ A)).card ≤ M) :
    F.card ≤ (r - 1) * k * M := by
  let P := F.powerset.filter (fun S => ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
  have hPne : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨S, hSP, hSmax⟩ := Finset.exists_max_image P Finset.card hPne
  have hSF : S ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hSP).1
  have hSdisj : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B := (Finset.mem_filter.mp hSP).2
  have hScard : S.card ≤ r - 1 := by
    by_contra hlt
    have hge : r ≤ S.card := by omega
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hge
    exact hsf T (hTS.trans hSF) hTcard
      (isSunflower_of_pairwiseDisjoint (fun A hA B hB hne => hSdisj A (hTS hA) B (hTS hB) hne))
  let H := S.biUnion id
  have hcover : ∀ A ∈ F, A.Nonempty → ∃ x ∈ H, x ∈ A := by
    intro A hAF hAne
    by_cases hAS : A ∈ S
    · rcases hAne with ⟨x, hxA⟩
      exact ⟨x, Finset.mem_biUnion.mpr ⟨A, hAS, hxA⟩, hxA⟩
    · have hnotP : insert A S ∉ P := by
        intro hmem
        have hle := hSmax (insert A S) hmem
        rw [Finset.card_insert_of_notMem hAS] at hle
        omega
      have hnotdisj : ¬ (∀ X ∈ insert A S, ∀ Y ∈ insert A S, X ≠ Y → Disjoint X Y) := by
        intro hd
        apply hnotP
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hAF hSF), hd⟩
      push Not at hnotdisj
      rcases hnotdisj with ⟨X, hX, Y, hY, hXY, hnd⟩
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨x, hxX, hxY⟩
      rcases Finset.mem_insert.mp hX with rfl | hXS
      · rcases Finset.mem_insert.mp hY with rfl | hYS
        · exact absurd rfl hXY
        · exact ⟨x, Finset.mem_biUnion.mpr ⟨Y, hYS, hxY⟩, hxX⟩
      · rcases Finset.mem_insert.mp hY with rfl | hYS
        · exact ⟨x, Finset.mem_biUnion.mpr ⟨X, hXS, hxX⟩, hxY⟩
        · exact absurd (hSdisj X hXS Y hYS hXY) (Finset.not_disjoint_iff.mpr ⟨x, hxX, hxY⟩)
  by_cases hempty : (∅ : Finset α) ∈ F
  · have hemptyS : (∅ : Finset α) ∈ S := by
      by_contra hnot
      have hinP : insert ∅ S ∈ P := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hempty hSF), ?_⟩
        intro X hX Y hY hXY
        rcases Finset.mem_insert.mp hX with rfl | hXS
        · exact Finset.disjoint_empty_left Y
        · rcases Finset.mem_insert.mp hY with rfl | hYS
          · exact Finset.disjoint_empty_right X
          · exact hSdisj X hXS Y hYS hXY
      have hle := hSmax (insert ∅ S) hinP
      rw [Finset.card_insert_of_notMem hnot] at hle
      omega
    have hHcard : H.card ≤ (r - 2) * k := by
      have hHeq : H = (S.erase ∅).biUnion id := by
        ext x; simp only [H, Finset.mem_biUnion, id_eq, Finset.mem_erase]
        constructor
        · rintro ⟨A, hAS, hxA⟩
          exact ⟨A, ⟨fun h => by subst h; simp at hxA, hAS⟩, hxA⟩
        · rintro ⟨A, ⟨_, hAS⟩, hxA⟩
          exact ⟨A, hAS, hxA⟩
      rw [hHeq]
      calc ((S.erase ∅).biUnion id).card
          ≤ ∑ A ∈ S.erase ∅, A.card := Finset.card_biUnion_le
        _ ≤ ∑ _A ∈ S.erase ∅, k := Finset.sum_le_sum (fun A hA => hrank A (hSF (Finset.mem_of_mem_erase hA)))
        _ = (S.erase ∅).card * k := by simp
        _ ≤ (r - 2) * k := by
            apply Nat.mul_le_mul_right
            rw [Finset.card_erase_of_mem hemptyS]
            omega
    have hsub : F.erase ∅ ⊆ H.biUnion (fun x => F.filter (fun A => x ∈ A)) := by
      intro A hA
      rw [Finset.mem_erase] at hA
      obtain ⟨x, hxH, hxA⟩ := hcover A hA.2 (Finset.ne_empty_iff_nonempty.mp hA.1)
      exact Finset.mem_biUnion.mpr ⟨x, hxH, Finset.mem_filter.mpr ⟨hA.2, hxA⟩⟩
    have hFerase : (F.erase ∅).card ≤ H.card * M := by
      calc (F.erase ∅).card
          ≤ (H.biUnion (fun x => F.filter (fun A => x ∈ A))).card := Finset.card_le_card hsub
        _ ≤ ∑ x ∈ H, (F.filter (fun A => x ∈ A)).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ H, M := Finset.sum_le_sum (fun x _ => hdeg x)
        _ = H.card * M := by simp
    have h1 : F.card = (F.erase ∅).card + 1 := (Finset.card_erase_add_one hempty).symm
    have hkm : 1 ≤ k * M := Nat.mul_pos hk hM
    calc F.card
        = (F.erase ∅).card + 1 := h1
      _ ≤ (r - 2) * k * M + 1 := by
          have := Nat.mul_le_mul_right M hHcard
          omega
      _ ≤ (r - 2) * (k * M) + k * M := by
          rw [Nat.mul_assoc]; omega
      _ = (r - 2 + 1) * (k * M) := by ring
      _ = (r - 1) * k * M := by
          have hr2 : r - 2 + 1 = r - 1 := by omega
          rw [hr2, Nat.mul_assoc]
  · have hHcard : H.card ≤ (r - 1) * k := by
      calc H.card
          ≤ ∑ A ∈ S, A.card := Finset.card_biUnion_le
        _ ≤ ∑ _A ∈ S, k := Finset.sum_le_sum (fun A hA => hrank A (hSF hA))
        _ = S.card * k := by simp
        _ ≤ (r - 1) * k := Nat.mul_le_mul_right k hScard
    have hsub : F ⊆ H.biUnion (fun x => F.filter (fun A => x ∈ A)) := by
      intro A hA
      have hAne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp (fun h => hempty (h ▸ hA))
      obtain ⟨x, hxH, hxA⟩ := hcover A hA hAne
      exact Finset.mem_biUnion.mpr ⟨x, hxH, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
    calc F.card
        ≤ (H.biUnion (fun x => F.filter (fun A => x ∈ A))).card := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ H, (F.filter (fun A => x ∈ A)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ H, M := Finset.sum_le_sum (fun x _ => hdeg x)
      _ = H.card * M := by simp
      _ ≤ (r - 1) * k * M := Nat.mul_le_mul_right M hHcard

/-- At pair cap 1: `M_r(k, 1) ≤ (r - 1)^2 * k`. -/
lemma card_le_of_pairCap_one {r k : ℕ} {F : Finset (Finset α)}
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hsf : SunflowerFree r F)
    (hcap : PairCap 1 F) (hrank : RankLe k F) :
    F.card ≤ (r - 1) ^ 2 * k := by
  have h := card_le_hitting_set (M := r - 1) hr hk (by omega) hsf hrank (fun x => by
    rw [← card_pointLink]
    exact card_le_of_pairCap_zero (by omega) (sunflowerFree_pointLink x hsf)
      (pairCap_pointLink x hcap))
  calc F.card ≤ (r - 1) * k * (r - 1) := h
    _ = (r - 1) ^ 2 * k := by ring

/-- At pair cap 2: `M_r(k, 2) ≤ (r - 1)^3 * k^2`. -/
theorem card_le_of_pairCap_two {r k : ℕ} {F : Finset (Finset α)}
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hsf : SunflowerFree r F)
    (hcap : PairCap 2 F) (hrank : RankLe k F) :
    F.card ≤ (r - 1) ^ 3 * k ^ 2 := by
  have hM : 1 ≤ (r - 1) ^ 2 * k := by
    have : 1 ≤ r - 1 := by omega
    nlinarith
  have h := card_le_hitting_set (M := (r - 1) ^ 2 * k) hr hk hM hsf hrank (fun x => by
    rw [← card_pointLink]
    exact card_le_of_pairCap_one hr hk (sunflowerFree_pointLink x hsf)
      (pairCap_pointLink x hcap) (rankLe_pointLink x hrank))
  calc F.card ≤ (r - 1) * k * ((r - 1) ^ 2 * k) := h
    _ = (r - 1) ^ 3 * k ^ 2 := by ring

/-! ### Part 2: Covariance inequality (Eq. 1) and disjoint-pair bound (Eq. 2) -/

/-- Ground universe of a family `F`. -/
def ground (F : Finset (Finset α)) : Finset α := F.biUnion id

lemma subset_ground {F : Finset (Finset α)} {A : Finset α} (hA : A ∈ F) :
    A ⊆ ground F :=
  Finset.subset_biUnion_of_mem id hA

/-- Single-point marginal probability `p_x = Pr(x ∈ A)` on `F`. -/
noncomputable def marg (F : Finset (Finset α)) (x : α) : ℝ :=
  ((F.filter (fun A => x ∈ A)).card : ℝ) / (F.card : ℝ)

/-- Pair marginal probability `p_{xy} = Pr(x, y ∈ A)` on `F`. -/
noncomputable def pairMarg (F : Finset (Finset α)) (x y : α) : ℝ :=
  ((F.filter (fun A => x ∈ A ∧ y ∈ A)).card : ℝ) / (F.card : ℝ)

/-- Mean intersection size `λ = ∑ p_x^2`. -/
noncomputable def meanInter (F : Finset (Finset α)) : ℝ :=
  ∑ x ∈ ground F, (marg F x) ^ 2

lemma sum_inter_card_eq (F : Finset (Finset α)) :
    ∑ A ∈ F, ∑ B ∈ F, ((A ∩ B).card : ℝ) =
      ∑ x ∈ ground F, ((F.filter (fun A => x ∈ A)).card : ℝ) ^ 2 := by
  have h1 : ∀ A ∈ F, ∀ B ∈ F,
      ((A ∩ B).card : ℝ) = ∑ x ∈ ground F, (if x ∈ A then (1 : ℝ) else 0) * (if x ∈ B then 1 else 0) := by
    intro A hA B _
    have hsub : A ∩ B ⊆ ground F := Finset.inter_subset_left.trans (subset_ground hA)
    have : ∑ x ∈ ground F, (if x ∈ A then (1 : ℝ) else 0) * (if x ∈ B then 1 else 0) =
        ∑ x ∈ ground F, if x ∈ A ∩ B then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
    rw [this, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
    simp
  calc ∑ A ∈ F, ∑ B ∈ F, ((A ∩ B).card : ℝ)
      = ∑ A ∈ F, ∑ B ∈ F, ∑ x ∈ ground F, (if x ∈ A then (1 : ℝ) else 0) * (if x ∈ B then 1 else 0) := by
          apply Finset.sum_congr rfl; intro A hA
          apply Finset.sum_congr rfl; intro B hB
          exact h1 A hA B hB
    _ = ∑ A ∈ F, ∑ x ∈ ground F, ∑ B ∈ F, (if x ∈ A then (1 : ℝ) else 0) * (if x ∈ B then 1 else 0) := by
          apply Finset.sum_congr rfl; intro A _; exact Finset.sum_comm
    _ = ∑ x ∈ ground F, ∑ A ∈ F, ∑ B ∈ F, (if x ∈ A then (1 : ℝ) else 0) * (if x ∈ B then 1 else 0) :=
          Finset.sum_comm
    _ = ∑ x ∈ ground F, ((F.filter (fun A => x ∈ A)).card : ℝ) ^ 2 := by
          apply Finset.sum_congr rfl; intro x _
          have hfx : (∑ A ∈ F, if x ∈ A then (1 : ℝ) else 0) = ((F.filter (fun A => x ∈ A)).card : ℝ) := by
            rw [Finset.sum_boole]
          rw [sq, ← hfx, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro A _
          rw [Finset.mul_sum]

lemma sum_inter_falling_eq (F : Finset (Finset α)) :
    ∑ A ∈ F, ∑ B ∈ F, ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1) =
      ∑ x ∈ ground F, ∑ y ∈ (ground F).erase x,
        ((F.filter (fun A => x ∈ A ∧ y ∈ A)).card : ℝ) ^ 2 := by
  have h1 : ∀ A ∈ F, ∀ B ∈ F,
      ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1) =
        ∑ x ∈ ground F, ∑ y ∈ (ground F).erase x,
          (if x ∈ A ∧ y ∈ A then (1 : ℝ) else 0) * (if x ∈ B ∧ y ∈ B then 1 else 0) := by
    intro A hA B _
    let S := A ∩ B
    have hsub : S ⊆ ground F := Finset.inter_subset_left.trans (subset_ground hA)
    have hinner : ∀ x ∈ ground F,
        (∑ y ∈ (ground F).erase x,
          (if x ∈ A ∧ y ∈ A then (1 : ℝ) else 0) * (if x ∈ B ∧ y ∈ B then 1 else 0)) =
        if x ∈ S then ((S.card : ℝ) - 1) else 0 := by
      intro x _
      by_cases hx : x ∈ S
      · simp only [hx, ↓reduceIte]
        have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
        have hxB : x ∈ B := (Finset.mem_inter.mp hx).2
        have hstep : (∑ y ∈ (ground F).erase x,
            (if x ∈ A ∧ y ∈ A then (1 : ℝ) else 0) * (if x ∈ B ∧ y ∈ B then 1 else 0)) =
            ∑ y ∈ (ground F).erase x, if y ∈ S.erase x then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl; intro y hy
          have hyne : y ≠ x := (Finset.mem_erase.mp hy).1
          by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B <;> simp [S, hxA, hxB, hyA, hyB, hyne]
        rw [hstep, Finset.sum_ite_mem,
          Finset.inter_eq_right.mpr (Finset.erase_subset_erase x hsub)]
        simp [Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.card_pos.mpr ⟨x, hx⟩)]
      · simp only [hx, ↓reduceIte]
        apply Finset.sum_eq_zero; intro y _
        have : ¬ (x ∈ A ∧ x ∈ B) := fun h => hx (Finset.mem_inter.mpr h)
        by_cases hxA : x ∈ A
        · have hxB : x ∉ B := fun h => this ⟨hxA, h⟩
          simp [hxB]
        · simp [hxA]
    calc ((S.card : ℝ) * ((S.card : ℝ) - 1))
        = ∑ _x ∈ S, ((S.card : ℝ) - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ x ∈ ground F, if x ∈ S then ((S.card : ℝ) - 1) else 0 := by
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
      _ = ∑ x ∈ ground F, ∑ y ∈ (ground F).erase x,
            (if x ∈ A ∧ y ∈ A then (1 : ℝ) else 0) * (if x ∈ B ∧ y ∈ B then 1 else 0) := by
          apply Finset.sum_congr rfl; intro x hx; exact (hinner x hx).symm
  calc ∑ A ∈ F, ∑ B ∈ F, ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1)
      = ∑ A ∈ F, ∑ B ∈ F, ∑ x ∈ ground F, ∑ y ∈ (ground F).erase x,
          (if x ∈ A ∧ y ∈ A then (1 : ℝ) else 0) * (if x ∈ B ∧ y ∈ B then 1 else 0) := by
          apply Finset.sum_congr rfl; intro A hA
          apply Finset.sum_congr rfl; intro B hB
          exact h1 A hA B hB
    _ = ∑ x ∈ ground F, ∑ y ∈ (ground F).erase x,
          ∑ A ∈ F, ∑ B ∈ F,
            (if x ∈ A ∧ y ∈ A then (1 : ℝ) else 0) * (if x ∈ B ∧ y ∈ B then 1 else 0) := by
          trans (∑ A ∈ F, ∑ x ∈ ground F, ∑ B ∈ F, ∑ y ∈ (ground F).erase x,
            (if x ∈ A ∧ y ∈ A then (1 : ℝ) else 0) * (if x ∈ B ∧ y ∈ B then 1 else 0))
          · apply Finset.sum_congr rfl; intro A _; exact Finset.sum_comm
          trans (∑ x ∈ ground F, ∑ A ∈ F, ∑ B ∈ F, ∑ y ∈ (ground F).erase x,
            (if x ∈ A ∧ y ∈ A then (1 : ℝ) else 0) * (if x ∈ B ∧ y ∈ B then 1 else 0))
          · exact Finset.sum_comm
          apply Finset.sum_congr rfl; intro x _
          trans (∑ A ∈ F, ∑ y ∈ (ground F).erase x, ∑ B ∈ F,
            (if x ∈ A ∧ y ∈ A then (1 : ℝ) else 0) * (if x ∈ B ∧ y ∈ B then 1 else 0))
          · apply Finset.sum_congr rfl; intro A _; exact Finset.sum_comm
          exact Finset.sum_comm
    _ = ∑ x ∈ ground F, ∑ y ∈ (ground F).erase x,
          ((F.filter (fun A => x ∈ A ∧ y ∈ A)).card : ℝ) ^ 2 := by
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro y _
          have hxy : (∑ A ∈ F, if x ∈ A ∧ y ∈ A then (1 : ℝ) else 0) =
              ((F.filter (fun A => x ∈ A ∧ y ∈ A)).card : ℝ) := by
            rw [Finset.sum_boole]
          rw [sq, ← hxy, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro A _
          rw [Finset.mul_sum]

/-- Equation (1): Covariance lower bound `E[(X)_2] ≥ λ^2 - 2uλ`. -/
lemma covariance_ineq {F : Finset (Finset α)} {u : ℝ}
    (hFne : F.Nonempty) (hu : ∀ x ∈ ground F, marg F x ≤ u) :
    (meanInter F) ^ 2 - 2 * u * meanInter F ≤
      (∑ A ∈ F, ∑ B ∈ F, ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1)) / (F.card : ℝ) ^ 2 := by
  set N : ℝ := (F.card : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr hFne.card_pos
  have hNne : N ≠ 0 := ne_of_gt hNpos
  set U := ground F
  set lam := meanInter F
  -- Rewrite RHS as ∑_{x ≠ y} p_{xy}^2
  have hRHS : (∑ A ∈ F, ∑ B ∈ F, ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1)) / N ^ 2 =
      ∑ x ∈ U, ∑ y ∈ U.erase x, (pairMarg F x y) ^ 2 := by
    rw [sum_inter_falling_eq, Finset.sum_div]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro y _
    unfold pairMarg
    rw [div_pow]
  rw [hRHS]
  -- Variance of a(A) = ∑_{x ∈ U} 1_{x ∈ A} p_x is nonnegative
  have hvar_nonneg : 0 ≤ (1 / N) * ∑ A ∈ F,
      ((∑ x ∈ U, if x ∈ A then marg F x else 0) - lam) ^ 2 := by
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  -- Expand the variance sum
  have hsum_a : (∑ A ∈ F, ∑ x ∈ U, if x ∈ A then marg F x else 0) = N * lam := by
    rw [Finset.sum_comm]
    have : ∀ x ∈ U, (∑ A ∈ F, if x ∈ A then marg F x else 0) = N * (marg F x) ^ 2 := by
      intro x _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      unfold marg
      change ((F.filter (fun A => x ∈ A)).card : ℝ) * (((F.filter (fun A => x ∈ A)).card : ℝ) / N) =
        N * (((F.filter (fun A => x ∈ A)).card : ℝ) / N) ^ 2
      field_simp [hNne]
    calc ∑ x ∈ U, ∑ A ∈ F, (if x ∈ A then marg F x else 0)
        = ∑ x ∈ U, N * (marg F x) ^ 2 := Finset.sum_congr rfl this
      _ = N * lam := by rw [← Finset.mul_sum]; rfl
  have hsum_a2 : (∑ A ∈ F, (∑ x ∈ U, if x ∈ A then marg F x else 0) ^ 2) =
      N * ((∑ x ∈ U, (marg F x) ^ 3) +
        ∑ x ∈ U, ∑ y ∈ U.erase x, marg F x * marg F y * pairMarg F x y) := by
    have hexp : ∀ A ∈ F, (∑ x ∈ U, if x ∈ A then marg F x else 0) ^ 2 =
        ∑ x ∈ U, ∑ y ∈ U, (if x ∈ A ∧ y ∈ A then marg F x * marg F y else 0) := by
      intro A _
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]
    calc ∑ A ∈ F, (∑ x ∈ U, if x ∈ A then marg F x else 0) ^ 2
        = ∑ A ∈ F, ∑ x ∈ U, ∑ y ∈ U, (if x ∈ A ∧ y ∈ A then marg F x * marg F y else 0) :=
            Finset.sum_congr rfl hexp
      _ = ∑ x ∈ U, ∑ y ∈ U, ∑ A ∈ F, (if x ∈ A ∧ y ∈ A then marg F x * marg F y else 0) := by
            trans (∑ A ∈ F, ∑ x ∈ U, ∑ y ∈ U, (if x ∈ A ∧ y ∈ A then marg F x * marg F y else 0))
            · rfl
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
  have hvar_eq : (1 / N) * ∑ A ∈ F, ((∑ x ∈ U, if x ∈ A then marg F x else 0) - lam) ^ 2 =
      (∑ x ∈ U, (marg F x) ^ 3) +
        (∑ x ∈ U, ∑ y ∈ U.erase x, marg F x * marg F y * pairMarg F x y) - lam ^ 2 := by
    have hsq : ∑ A ∈ F, ((∑ x ∈ U, if x ∈ A then marg F x else 0) - lam) ^ 2 =
        (∑ A ∈ F, (∑ x ∈ U, if x ∈ A then marg F x else 0) ^ 2) -
        2 * lam * (∑ A ∈ F, ∑ x ∈ U, if x ∈ A then marg F x else 0) + N * lam ^ 2 := by
      have : ∀ A ∈ F, ((∑ x ∈ U, if x ∈ A then marg F x else 0) - lam) ^ 2 =
          (∑ x ∈ U, if x ∈ A then marg F x else 0) ^ 2 -
          2 * lam * (∑ x ∈ U, if x ∈ A then marg F x else 0) + lam ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hsq, hsum_a2, hsum_a]
    field_simp [hNne]
    ring
  -- Off-diagonal covariance squared sum is nonnegative
  have hcov_nonneg : 0 ≤ ∑ x ∈ U, ∑ y ∈ U.erase x,
      (pairMarg F x y - marg F x * marg F y) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  -- Expand off-diagonal covariance squared sum
  have hcov_eq : ∑ x ∈ U, ∑ y ∈ U.erase x, (pairMarg F x y - marg F x * marg F y) ^ 2 =
      (∑ x ∈ U, ∑ y ∈ U.erase x, (pairMarg F x y) ^ 2) -
      2 * (∑ x ∈ U, ∑ y ∈ U.erase x, marg F x * marg F y * pairMarg F x y) +
      (lam ^ 2 - ∑ x ∈ U, (marg F x) ^ 4) := by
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
  -- Bound ∑ p_x^3 ≤ u * lam and ∑ p_x^4 ≥ 0
  have hcube : ∑ x ∈ U, (marg F x) ^ 3 ≤ u * lam := by
    dsimp only [lam, meanInter]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro x hx
    have hpx : marg F x ≤ u := hu x hx
    have hsq : 0 ≤ (marg F x) ^ 2 := sq_nonneg _
    nlinarith
  have hfourth : 0 ≤ ∑ x ∈ U, (marg F x) ^ 4 :=
    Finset.sum_nonneg (fun x _ => by positivity)
  linarith

/-- Ordered pairs of distinct disjoint members of `F`. -/
def disjPairs (F : Finset (Finset α)) : Finset (Finset α × Finset α) :=
  (F ×ˢ F).filter (fun p => p.1 ≠ p.2 ∧ Disjoint p.1 p.2)

/-- Equation (2): Disjoint-pair probability lower bound for nonempty sets at pair cap `b ≥ 1`. -/
lemma disjPairs_lower_bound {b k : ℕ} {F : Finset (Finset α)} {u : ℝ}
    (hb : 1 ≤ b) (hFne : F.Nonempty) (hnonempty : ∀ A ∈ F, A.Nonempty)
    (hcap : PairCap b F) (hrank : RankLe k F)
    (hu_le : ∀ x ∈ ground F, marg F x ≤ u) (hu1 : u ≤ 1) :
    1 - (b : ℝ) / 4 - (1 + 1 / (b : ℝ)) * u - (k : ℝ) ^ 2 / ((b : ℝ) * (F.card : ℝ)) ≤
      ((disjPairs F).card : ℝ) / (F.card : ℝ) ^ 2 := by
  set N : ℝ := (F.card : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr hFne.card_pos
  have hNne : N ≠ 0 := ne_of_gt hNpos
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hbne : (b : ℝ) ≠ 0 := ne_of_gt hbpos
  -- Pointwise inequality for every ordered pair (A, B) ∈ F × F
  have hpw : ∀ A ∈ F, ∀ B ∈ F,
      1 - ((A ∩ B).card : ℝ) + ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1) / (b : ℝ) -
        (if A = B then (k : ℝ) ^ 2 / (b : ℝ) else 0) ≤
      (if A ≠ B ∧ Disjoint A B then (1 : ℝ) else 0) := by
    intro A hA B hB
    by_cases hAB : A = B
    · subst hAB
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Finset.inter_self]
      have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := Nat.one_le_cast.mpr (hnonempty A hA).card_pos
      have hAk : (A.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (hrank A hA)
      have hnum : (A.card : ℝ) * ((A.card : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hdiv : (A.card : ℝ) * ((A.card : ℝ) - 1) / (b : ℝ) ≤ (k : ℝ) ^ 2 / (b : ℝ) :=
        div_le_div_of_nonneg_right hnum (le_of_lt hbpos)
      linarith
    · simp only [hAB, ↓reduceIte, sub_zero, ne_eq, not_false_eq_true, true_and]
      by_cases hdisj : Disjoint A B
      · simp [hdisj, Finset.disjoint_iff_inter_eq_empty.mp hdisj]
      · simp only [hdisj, ↓reduceIte]
        have hpos : 1 ≤ (A ∩ B).card := by
          rw [Finset.not_disjoint_iff] at hdisj
          rcases hdisj with ⟨x, hxA, hxB⟩
          exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩
        have hle : (A ∩ B).card ≤ b := hcap A hA B hB hAB
        have h1 : (1 : ℝ) ≤ ((A ∩ B).card : ℝ) := Nat.one_le_cast.mpr hpos
        have h2 : ((A ∩ B).card : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hle
        have hprod : (((A ∩ B).card : ℝ) - 1) * (((A ∩ B).card : ℝ) - (b : ℝ)) ≤ 0 := by nlinarith
        have hdiv : (((A ∩ B).card : ℝ) - 1) * (((A ∩ B).card : ℝ) - (b : ℝ)) / (b : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hprod (le_of_lt hbpos)
        have hid : 1 - ((A ∩ B).card : ℝ) +
            ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1) / (b : ℝ) =
            (((A ∩ B).card : ℝ) - 1) * (((A ∩ B).card : ℝ) - (b : ℝ)) / (b : ℝ) := by
          field_simp [hbne]; ring
        linarith
  -- Sum over all A, B ∈ F
  have hsum : ∑ A ∈ F, ∑ B ∈ F,
      (1 - ((A ∩ B).card : ℝ) + ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1) / (b : ℝ) -
        (if A = B then (k : ℝ) ^ 2 / (b : ℝ) else 0)) ≤
      ((disjPairs F).card : ℝ) := by
    calc ∑ A ∈ F, ∑ B ∈ F, _
        ≤ ∑ A ∈ F, ∑ B ∈ F, (if A ≠ B ∧ Disjoint A B then (1 : ℝ) else 0) :=
            Finset.sum_le_sum (fun A hA => Finset.sum_le_sum (fun B hB => hpw A hA B hB))
      _ = ((disjPairs F).card : ℝ) := by
            unfold disjPairs
            rw [← Finset.sum_product', Finset.sum_boole]
  -- Simplify the LHS sum
  have hdiag : ∑ A ∈ F, ∑ B ∈ F, (if A = B then (k : ℝ) ^ 2 / (b : ℝ) else 0) =
      N * ((k : ℝ) ^ 2 / (b : ℝ)) := by
    have : ∀ A ∈ F, (∑ B ∈ F, if A = B then (k : ℝ) ^ 2 / (b : ℝ) else 0) = (k : ℝ) ^ 2 / (b : ℝ) := by
      intro A hA
      simp [hA]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  have hlam : (∑ A ∈ F, ∑ B ∈ F, ((A ∩ B).card : ℝ)) / N ^ 2 = meanInter F := by
    rw [sum_inter_card_eq, Finset.sum_div]
    apply Finset.sum_congr rfl; intro x _
    unfold marg; rw [div_pow]
  set S1 : ℝ := ∑ A ∈ F, ∑ B ∈ F, ((A ∩ B).card : ℝ)
  set S2 : ℝ := ∑ A ∈ F, ∑ B ∈ F, ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1)
  have hsum_split :
      (∑ A ∈ F, ∑ B ∈ F,
        (1 - ((A ∩ B).card : ℝ) + ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1) / (b : ℝ) -
          (if A = B then (k : ℝ) ^ 2 / (b : ℝ) else 0))) / N ^ 2 =
      1 - meanInter F + (S2 / N ^ 2) / (b : ℝ) - (k : ℝ) ^ 2 / ((b : ℝ) * N) := by
    have h1 : ∑ A ∈ F, ∑ B ∈ F,
        (1 - ((A ∩ B).card : ℝ) + ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1) / (b : ℝ) -
          (if A = B then (k : ℝ) ^ 2 / (b : ℝ) else 0)) =
        N ^ 2 - S1 + S2 / (b : ℝ) - N * ((k : ℝ) ^ 2 / (b : ℝ)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [hdiag]
      have hconst : (∑ _A ∈ F, ∑ _B ∈ F, (1 : ℝ)) = N ^ 2 := by
        simp [N, sq]
      rw [hconst]
    rw [h1]
    have hlam' : S1 = N ^ 2 * meanInter F := by
      rw [← hlam]; field_simp [hNne]
    rw [hlam']
    field_simp [hNne, hbne]
  have hstep : 1 - meanInter F +
      ((∑ A ∈ F, ∑ B ∈ F, ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1)) / N ^ 2) / (b : ℝ) -
      (k : ℝ) ^ 2 / ((b : ℝ) * N) ≤ ((disjPairs F).card : ℝ) / N ^ 2 := by
    rw [← hsum_split]
    exact div_le_div_of_nonneg_right hsum (sq_nonneg N)
  have hcov := covariance_ineq hFne hu_le
  have hcov_div : ((meanInter F) ^ 2 - 2 * u * meanInter F) / (b : ℝ) ≤
      ((∑ A ∈ F, ∑ B ∈ F, ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1)) / N ^ 2) / (b : ℝ) :=
    div_le_div_of_nonneg_right hcov (le_of_lt hbpos)
  -- Complete the square in λ = meanInter F
  have hu0 : 0 ≤ u := by
    obtain ⟨A, hAF⟩ := hFne
    obtain ⟨x, hxA⟩ := hnonempty A hAF
    have hxU : x ∈ ground F := subset_ground hAF hxA
    have hpx0 : 0 ≤ marg F x := by unfold marg; positivity
    exact hpx0.trans (hu_le x hxU)
  have hsq_comp : 1 - (b : ℝ) / 4 - (1 + 1 / (b : ℝ)) * u ≤
      1 - meanInter F + ((meanInter F) ^ 2 - 2 * u * meanInter F) / (b : ℝ) := by
    have hcs : 0 ≤ (meanInter F - ((b : ℝ) / 2 + u)) ^ 2 / (b : ℝ) := by positivity
    have hu2 : u ^ 2 / (b : ℝ) ≤ u / (b : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hbpos)
    have hid : 1 - meanInter F + ((meanInter F) ^ 2 - 2 * u * meanInter F) / (b : ℝ) =
        1 - (b : ℝ) / 4 - u - u ^ 2 / (b : ℝ) + (meanInter F - ((b : ℝ) / 2 + u)) ^ 2 / (b : ℝ) := by
      field_simp [hbne]; ring
    have hu_exp : (1 + 1 / (b : ℝ)) * u = u + u / (b : ℝ) := by ring
    linarith
  linarith

/-! ### Part 3: Clique induction (Eq. 4) and Cap-Three Theorem (Eq. 6) -/

/-- Normalized count `T_j(U)` of ordered `j`-cliques in the disjointness graph. -/
noncomputable def cliqueMass (N : ℝ) : ℕ → Finset (Finset α) → ℝ
  | 0, _ => 1
  | j + 1, U => (1 / N) * ∑ A ∈ U, cliqueMass N j (U.filter (fun B => B ≠ A ∧ Disjoint A B))

lemma cliqueMass_one (N : ℝ) (U : Finset (Finset α)) :
    cliqueMass N 1 U = (U.card : ℝ) / N := by
  simp [cliqueMass, div_eq_mul_inv, mul_comm]

lemma cliqueMass_two (N : ℝ) (U : Finset (Finset α)) :
    cliqueMass N 2 U = ((disjPairs U).card : ℝ) / N ^ 2 := by
  have hstep : cliqueMass N 2 U =
      (1 / N) * ∑ A ∈ U, ((U.filter (fun B => B ≠ A ∧ Disjoint A B)).card : ℝ) / N := by
    simp [cliqueMass, div_eq_mul_inv, mul_comm]
  rw [hstep, ← Finset.sum_div]
  have hcard : (∑ A ∈ U, ((U.filter (fun B => B ≠ A ∧ Disjoint A B)).card : ℝ)) =
      ((disjPairs U).card : ℝ) := by
    unfold disjPairs
    have : ∀ A ∈ U, ((U.filter (fun B => B ≠ A ∧ Disjoint A B)).card : ℝ) =
        ∑ B ∈ U, if A ≠ B ∧ Disjoint A B then (1 : ℝ) else 0 := by
      intro A _
      rw [Finset.sum_boole]
      congr 2; ext B; simp [ne_comm]
    rw [Finset.sum_congr rfl this, ← Finset.sum_product', Finset.sum_boole]
  rw [hcard]; ring

lemma cliqueMass_nonneg {N : ℝ} (hN : 0 ≤ N) :
    ∀ j (U : Finset (Finset α)), 0 ≤ cliqueMass N j U
  | 0, _ => by simp [cliqueMass]
  | j + 1, U => by
      simp only [cliqueMass]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg (fun A _ => cliqueMass_nonneg hN j _))

lemma exists_disjoint_of_cliqueMass_pos {N : ℝ} (hN : 0 < N) :
    ∀ j (U : Finset (Finset α)), 0 < cliqueMass N j U →
      ∃ S ⊆ U, S.card = j ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B
  | 0, _, _ => ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | j + 1, U, hpos => by
      simp only [cliqueMass] at hpos
      have hsumpos : 0 < ∑ A ∈ U, cliqueMass N j (U.filter (fun B => B ≠ A ∧ Disjoint A B)) := by
        by_contra hle
        push Not at hle
        have : (1 / N) * ∑ A ∈ U, cliqueMass N j (U.filter (fun B => B ≠ A ∧ Disjoint A B)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
        linarith
      have hsum0 : (∑ _A ∈ U, (0 : ℝ)) <
          ∑ A ∈ U, cliqueMass N j (U.filter (fun B => B ≠ A ∧ Disjoint A B)) := by
        simpa using hsumpos
      obtain ⟨A, hAU, hApos⟩ := Finset.exists_lt_of_sum_lt hsum0
      obtain ⟨S, hSsub, hScard, hSdisj⟩ :=
        exists_disjoint_of_cliqueMass_pos hN j (U.filter (fun B => B ≠ A ∧ Disjoint A B)) hApos
      have hAnotS : A ∉ S := fun h => ((Finset.mem_filter.mp (hSsub h)).2.1) rfl
      refine ⟨insert A S, Finset.insert_subset hAU (hSsub.trans (Finset.filter_subset _ _)), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hAnotS, hScard]
      · intro X hX Y hY hXY
        rcases Finset.mem_insert.mp hX with rfl | hXS
        · rcases Finset.mem_insert.mp hY with rfl | hYS
          · exact absurd rfl hXY
          · exact (Finset.mem_filter.mp (hSsub hYS)).2.2
        · rcases Finset.mem_insert.mp hY with rfl | hYS
          · exact (Finset.mem_filter.mp (hSsub hXS)).2.2.symm
          · exact hSdisj X hXS Y hYS hXY

/-- Elementary tangent-line inequality `t^j ≥ t0^j + j * t0^(j-1) * (t - t0)` for `t, t0 ≥ 0`. -/
lemma pow_ge_tangent {t t0 : ℝ} (ht : 0 ≤ t) (ht0 : 0 ≤ t0) :
    ∀ j : ℕ, 1 ≤ j → t0 ^ j + (j : ℝ) * t0 ^ (j - 1) * (t - t0) ≤ t ^ j
  | 0, hj => by omega
  | 1, _ => by simp
  | j + 2, _ => by
      have ih := pow_ge_tangent ht ht0 (j + 1) (by omega)
      have hmul : t * (t0 ^ (j + 1) + ((j + 1 : ℕ) : ℝ) * t0 ^ j * (t - t0)) ≤ t * t ^ (j + 1) :=
        mul_le_mul_of_nonneg_left ih ht
      have hdiff : t * (t0 ^ (j + 1) + ((j + 1 : ℕ) : ℝ) * t0 ^ j * (t - t0)) -
          (t0 ^ (j + 2) + ((j + 2 : ℕ) : ℝ) * t0 ^ (j + 1) * (t - t0)) =
          ((j + 1 : ℕ) : ℝ) * t0 ^ j * (t - t0) ^ 2 := by
        push_cast; ring
      have hnonneg : 0 ≤ ((j + 1 : ℕ) : ℝ) * t0 ^ j * (t - t0) ^ 2 := by positivity
      have hpow : t * t ^ (j + 1) = t ^ (j + 2) := by ring
      change t0 ^ (j + 2) + ((j + 2 : ℕ) : ℝ) * t0 ^ (j + 1) * (t - t0) ≤ t ^ (j + 2)
      linarith

/-- Equation (4): Hereditary disjoint-pair lower bound implies clique lower bound. -/
lemma cliqueMass_induction {N p0 L : ℝ} {F : Finset (Finset α)}
    (hN : 0 < N) (hp0 : 0 ≤ p0) (hp01 : p0 ≤ 1) (hL : 0 ≤ L)
    (hbase : ∀ V ⊆ F, p0 * ((V.card : ℝ) / N) ^ 2 - L * ((V.card : ℝ) / N) ≤ cliqueMass N 2 V) :
    ∀ j : ℕ, 1 ≤ j → ∀ V ⊆ F,
      p0 ^ (j.choose 2) * ((V.card : ℝ) / N) ^ j -
        (j.choose 2 : ℝ) * L * ((V.card : ℝ) / N) ^ (j - 1) ≤ cliqueMass N j V
  | 0, hj, _, _ => by omega
  | 1, _, V, _ => by
      simp [cliqueMass_one]
  | j + 1, hj, V, hVF => by
      by_cases hj1 : j = 0
      · subst hj1; simp [cliqueMass_one]
      have hj_ge : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj1
      by_cases hVe : V = ∅
      · subst hVe
        simp only [Nat.add_sub_cancel, Finset.card_empty, Nat.cast_zero, zero_div,
          zero_pow (Nat.succ_ne_zero j), zero_pow hj1, mul_zero, sub_self, cliqueMass,
          Finset.sum_empty, le_refl]
      have hVne : V.Nonempty := Finset.ne_empty_iff_nonempty.mp hVe
      set m : ℝ := (V.card : ℝ) / N
      have hmpos : 0 < m := div_pos (Nat.cast_pos.mpr hVne.card_pos) hN
      have hm0 : 0 ≤ m := le_of_lt hmpos
      let nbr (A : Finset α) := V.filter (fun B => B ≠ A ∧ Disjoint A B)
      let s (A : Finset α) : ℝ := ((nbr A).card : ℝ) / N
      -- Step 1: Apply IH inside each disjoint neighborhood
      have hIH_sum :
          (1 / N) * ∑ A ∈ V, (p0 ^ (j.choose 2) * (s A) ^ j -
            (j.choose 2 : ℝ) * L * (s A) ^ (j - 1)) ≤ cliqueMass N (j + 1) V := by
        simp only [cliqueMass]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro A _
        exact cliqueMass_induction hN hp0 hp01 hL hbase j hj_ge (nbr A)
          ((Finset.filter_subset _ _).trans hVF)
      -- Step 2: Average of s A equals (1/m) * cliqueMass N 2 V ≥ p0 * m - L
      have hsum_s : (1 / N) * ∑ A ∈ V, s A = cliqueMass N 2 V := by
        rw [cliqueMass_two]
        have h1 : ∑ A ∈ V, s A = (∑ A ∈ V, ((nbr A).card : ℝ)) / N := by
          simp only [s]; rw [← Finset.sum_div]
        rw [h1]
        have h2 : ∑ A ∈ V, ((nbr A).card : ℝ) = ((disjPairs V).card : ℝ) := by
          unfold disjPairs
          have : ∀ A ∈ V, ((nbr A).card : ℝ) = ∑ B ∈ V, if A ≠ B ∧ Disjoint A B then (1 : ℝ) else 0 := by
            intro A _
            rw [Finset.sum_boole]
            congr 2; ext B; simp [nbr, ne_comm]
          rw [Finset.sum_congr rfl this, ← Finset.sum_product', Finset.sum_boole]
        rw [h2]; ring
      have havg_s : p0 * m ^ 2 - L * m ≤ (1 / N) * ∑ A ∈ V, s A := by
        rw [hsum_s]; exact hbase V hVF
      -- Step 3: Tangent inequality on s A ^ j
      have hpow_sum : p0 ^ j * m ^ (j + 1) - (j : ℝ) * p0 ^ (j - 1) * L * m ^ j ≤
          (1 / N) * ∑ A ∈ V, (s A) ^ j := by
        have hpt : ∀ A ∈ V, (p0 * m) ^ j + (j : ℝ) * (p0 * m) ^ (j - 1) * (s A - p0 * m) ≤ (s A) ^ j := by
          intro A _
          exact pow_ge_tangent (by positivity) (mul_nonneg hp0 hm0) j hj_ge
        have hsum_pt := Finset.sum_le_sum hpt
        have hmul_pt := mul_le_mul_of_nonneg_left hsum_pt (show (0 : ℝ) ≤ 1 / N by positivity)
        have hVcard : (1 / N) * (V.card : ℝ) = m := by simp [m, div_eq_mul_inv, mul_comm]
        have hlhs_eval :
            (1 / N) * ∑ A ∈ V, ((p0 * m) ^ j + (j : ℝ) * (p0 * m) ^ (j - 1) * (s A - p0 * m)) =
            m * (p0 * m) ^ j + (j : ℝ) * (p0 * m) ^ (j - 1) * ((1 / N) * ∑ A ∈ V, s A - p0 * m ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          have hNne : N ≠ 0 := ne_of_gt hN
          simp only [m]
          field_simp [hNne]
        rw [hlhs_eval] at hmul_pt
        have hlin : - (L * m) ≤ (1 / N) * ∑ A ∈ V, s A - p0 * m ^ 2 := by linarith
        have hcoeff : 0 ≤ (j : ℝ) * (p0 * m) ^ (j - 1) := by positivity
        have hstep : m * (p0 * m) ^ j + (j : ℝ) * (p0 * m) ^ (j - 1) * (-(L * m)) ≤
            (1 / N) * ∑ A ∈ V, (s A) ^ j := by
          nlinarith
        have hsimp : m * (p0 * m) ^ j + (j : ℝ) * (p0 * m) ^ (j - 1) * (-(L * m)) =
            p0 ^ j * m ^ (j + 1) - (j : ℝ) * p0 ^ (j - 1) * L * m ^ j := by
          rw [mul_pow, mul_pow]
          have hm_exp : m ^ (j - 1) * m = m ^ j := by
            rw [← pow_succ, Nat.sub_add_cancel hj_ge]
          calc m * (p0 ^ j * m ^ j) + (j : ℝ) * (p0 ^ (j - 1) * m ^ (j - 1)) * -(L * m)
              = p0 ^ j * (m ^ j * m) - (j : ℝ) * p0 ^ (j - 1) * L * (m ^ (j - 1) * m) := by ring
            _ = p0 ^ j * m ^ (j + 1) - (j : ℝ) * p0 ^ (j - 1) * L * m ^ j := by
                rw [pow_succ, hm_exp]
        linarith
      -- Step 4: Bound the error term ∑ s A ^ (j - 1) ≤ m^j
      have herr_sum : (1 / N) * ∑ A ∈ V, (s A) ^ (j - 1) ≤ m ^ j := by
        have hle : ∀ A ∈ V, (s A) ^ (j - 1) ≤ m ^ (j - 1) := by
          intro A _
          apply pow_le_pow_left₀ (by positivity)
          exact div_le_div_of_nonneg_right
            (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (le_of_lt hN)
        calc (1 / N) * ∑ A ∈ V, (s A) ^ (j - 1)
            ≤ (1 / N) * ∑ _A ∈ V, m ^ (j - 1) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hle) (by positivity)
          _ = ((V.card : ℝ) / N) * m ^ (j - 1) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ = m ^ j := by
              change m * m ^ (j - 1) = m ^ j
              rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hj_ge]
      -- Step 5: Combine everything
      have hchoose : (j + 1).choose 2 = j.choose 2 + j := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
      have hp0_bound : p0 ^ (j.choose 2) * p0 ^ (j - 1) ≤ 1 := by
        calc p0 ^ (j.choose 2) * p0 ^ (j - 1)
            ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hp0 hp01) (pow_le_one₀ hp0 hp01)
                (pow_nonneg hp0 _) zero_le_one
          _ = 1 := one_mul 1
      have hsplit : (1 / N) * ∑ A ∈ V, (p0 ^ (j.choose 2) * (s A) ^ j -
            (j.choose 2 : ℝ) * L * (s A) ^ (j - 1)) =
          p0 ^ (j.choose 2) * ((1 / N) * ∑ A ∈ V, (s A) ^ j) -
          (j.choose 2 : ℝ) * L * ((1 / N) * ∑ A ∈ V, (s A) ^ (j - 1)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      rw [hsplit] at hIH_sum
      have hterm1 : p0 ^ ((j + 1).choose 2) * m ^ (j + 1) - (j : ℝ) * L * m ^ j ≤
          p0 ^ (j.choose 2) * ((1 / N) * ∑ A ∈ V, (s A) ^ j) := by
        have hmul := mul_le_mul_of_nonneg_left hpow_sum (pow_nonneg hp0 (j.choose 2))
        have h1 : p0 ^ (j.choose 2) * (p0 ^ j * m ^ (j + 1) - (j : ℝ) * p0 ^ (j - 1) * L * m ^ j) =
            p0 ^ ((j + 1).choose 2) * m ^ (j + 1) -
            (p0 ^ (j.choose 2) * p0 ^ (j - 1)) * ((j : ℝ) * L * m ^ j) := by
          rw [hchoose, pow_add]; ring
        have h2 : (p0 ^ (j.choose 2) * p0 ^ (j - 1)) * ((j : ℝ) * L * m ^ j) ≤
            1 * ((j : ℝ) * L * m ^ j) :=
          mul_le_mul_of_nonneg_right hp0_bound (by positivity)
        linarith
      have hterm2 : (j.choose 2 : ℝ) * L * ((1 / N) * ∑ A ∈ V, (s A) ^ (j - 1)) ≤
          (j.choose 2 : ℝ) * L * m ^ j :=
        mul_le_mul_of_nonneg_left herr_sum (by positivity)
      have hchooseR : ((j + 1).choose 2 : ℝ) = (j.choose 2 : ℝ) + (j : ℝ) := by
        exact_mod_cast hchoose
      have hsub_eq : j + 1 - 1 = j := Nat.add_sub_cancel j 1
      rw [hsub_eq, hchooseR]
      linarith

/-- **Greedy Disjoint-Clique Lemma:**
If every subset `V ⊆ F` satisfies `p0 * (|V|/N)^2 - L * (|V|/N) ≤ cliqueMass N 2 V`,
then whenever `0 < p0^(s-1) * (|V|/N) - L * ∑_{i < s-1} p0^i`, `V` contains `s` pairwise
disjoint sets. -/
lemma exists_disjoint_of_hereditary_bound {N p0 L : ℝ} {F : Finset (Finset α)}
    (hN : 0 < N) (hp0 : 0 < p0) (hL : 0 ≤ L)
    (hbase : ∀ V ⊆ F, p0 * ((V.card : ℝ) / N) ^ 2 - L * ((V.card : ℝ) / N) ≤ cliqueMass N 2 V) :
    ∀ s : ℕ, 1 ≤ s → ∀ V ⊆ F,
      0 < p0 ^ (s - 1) * ((V.card : ℝ) / N) - L * ∑ i ∈ Finset.range (s - 1), p0 ^ i →
      ∃ S ⊆ V, S.card = s ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B
  | 0, hs, _, _, _ => by omega
  | 1, _, V, _, hpos => by
      simp only [Nat.sub_self, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty,
        mul_zero, sub_zero] at hpos
      have hVpos : 0 < V.card := by
        by_contra h0
        have hVc : V.card = 0 := by omega
        rw [hVc] at hpos; simp at hpos
      obtain ⟨A, hAV⟩ := Finset.card_pos.mp hVpos
      exact ⟨{A}, Finset.singleton_subset_iff.mpr hAV, Finset.card_singleton A, by simp⟩
  | s + 2, _, V, hVF, hpos => by
      have hsub_eq : s + 2 - 1 = s + 1 := rfl
      rw [hsub_eq] at hpos
      have hVne : V.Nonempty := by
        by_contra hVe
        have hVempty : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hVe
        subst hVempty
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (s + 1), p0 ^ i :=
          Finset.sum_nonneg (fun i _ => pow_nonneg (le_of_lt hp0) i)
        have hle0 : p0 ^ (s + 1) * (((∅ : Finset (Finset α)).card : ℝ) / N) -
            L * ∑ i ∈ Finset.range (s + 1), p0 ^ i ≤ 0 := by
          simp only [Finset.card_empty, Nat.cast_zero, zero_div, mul_zero, zero_sub]
          linarith [mul_nonneg hL hsum_nn]
        linarith
      let nbr (A : Finset α) := V.filter (fun B => B ≠ A ∧ Disjoint A B)
      have hsum_nbr : ∑ A ∈ V, ((nbr A).card : ℝ) / N = N * cliqueMass N 2 V := by
        rw [cliqueMass_two, ← Finset.sum_div]
        have h2 : ∑ A ∈ V, ((nbr A).card : ℝ) = ((disjPairs V).card : ℝ) := by
          unfold disjPairs
          have : ∀ A ∈ V, ((nbr A).card : ℝ) =
              ∑ B ∈ V, if A ≠ B ∧ Disjoint A B then (1 : ℝ) else 0 := by
            intro A _; rw [Finset.sum_boole]; congr 2; ext B; simp [nbr, ne_comm]
          rw [Finset.sum_congr rfl this, ← Finset.sum_product', Finset.sum_boole]
        rw [h2]; field_simp [ne_of_gt hN]
      have hsum_lb : ∑ _A ∈ V, (p0 * ((V.card : ℝ) / N) - L) ≤
          ∑ A ∈ V, ((nbr A).card : ℝ) / N := by
        rw [hsum_nbr, Finset.sum_const, nsmul_eq_mul]
        have h1 := mul_le_mul_of_nonneg_left (hbase V hVF) (le_of_lt hN)
        have h2 : (V.card : ℝ) * (p0 * ((V.card : ℝ) / N) - L) =
            N * (p0 * ((V.card : ℝ) / N) ^ 2 - L * ((V.card : ℝ) / N)) := by
          field_simp [ne_of_gt hN]
        linarith
      have hexA : ∃ A ∈ V, p0 * ((V.card : ℝ) / N) - L ≤ ((nbr A).card : ℝ) / N := by
        by_contra hall
        push Not at hall
        have hlt : ∑ A ∈ V, ((nbr A).card : ℝ) / N <
            ∑ _A ∈ V, (p0 * ((V.card : ℝ) / N) - L) :=
          Finset.sum_lt_sum_of_nonempty hVne hall
        linarith
      obtain ⟨A, hAV, hAdeg⟩ := hexA
      have hnext : 0 < p0 ^ s * (((nbr A).card : ℝ) / N) -
          L * ∑ i ∈ Finset.range s, p0 ^ i := by
        have hmul := mul_le_mul_of_nonneg_left hAdeg (le_of_lt (pow_pos hp0 s))
        have hrsum : ∑ i ∈ Finset.range (s + 1), p0 ^ i =
            (∑ i ∈ Finset.range s, p0 ^ i) + p0 ^ s := Finset.sum_range_succ _ s
        rw [hrsum] at hpos
        have hpow : p0 ^ s * (p0 * ((V.card : ℝ) / N) - L) =
            p0 ^ (s + 1) * ((V.card : ℝ) / N) - L * p0 ^ s := by
          rw [pow_succ]; ring
        linarith
      have hsub_s : s + 1 - 1 = s := Nat.add_sub_cancel s 1
      obtain ⟨S, hSsub, hScard, hSdisj⟩ :=
        exists_disjoint_of_hereditary_bound hN hp0 hL hbase (s + 1) (by omega)
          (nbr A) ((Finset.filter_subset _ _).trans hVF) (by rwa [hsub_s])
      have hAnotS : A ∉ S := fun h => ((Finset.mem_filter.mp (hSsub h)).2.1) rfl
      refine ⟨insert A S, Finset.insert_subset hAV (hSsub.trans (Finset.filter_subset _ _)), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hAnotS, hScard]
      · intro X hX Y hY hXY
        rcases Finset.mem_insert.mp hX with rfl | hXS
        · rcases Finset.mem_insert.mp hY with rfl | hYS
          · exact absurd rfl hXY
          · exact (Finset.mem_filter.mp (hSsub hYS)).2.2
        · rcases Finset.mem_insert.mp hY with rfl | hYS
          · exact (Finset.mem_filter.mp (hSsub hXS)).2.2.symm
          · exact hSdisj X hXS Y hYS hXY

/-- Closed-form geometric-series bound for the greedy disjoint-clique lemma:
if `F` has no `s` pairwise disjoint sets (`s ≥ 2`), then `(1 - p0) * p0^(s-1) ≤ L * (1 - p0^(s-1))`. -/
lemma hereditary_disjoint_bound {N p0 L : ℝ} {F : Finset (Finset α)}
    (hFne : F.Nonempty) (hN : N = (F.card : ℝ)) (hp0 : 0 < p0) (hp01 : p0 < 1) (hL : 0 ≤ L)
    (s : ℕ) (hs : 2 ≤ s)
    (hdisj_free : ∀ S ⊆ F, S.card = s → ¬ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
    (hbase : ∀ V ⊆ F, p0 * ((V.card : ℝ) / N) ^ 2 - L * ((V.card : ℝ) / N) ≤ cliqueMass N 2 V) :
    (1 - p0) * p0 ^ (s - 1) ≤ L * (1 - p0 ^ (s - 1)) := by
  have hNpos : 0 < N := hN ▸ Nat.cast_pos.mpr hFne.card_pos
  have hle : p0 ^ (s - 1) * ((F.card : ℝ) / N) - L * ∑ i ∈ Finset.range (s - 1), p0 ^ i ≤ 0 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨S, hSF, hScard, hSdisj⟩ :=
      exists_disjoint_of_hereditary_bound hNpos hp0 hL hbase s (by omega) F (Finset.Subset.refl F) hlt
    exact hdisj_free S hSF hScard hSdisj
  have hdiv1 : (F.card : ℝ) / N = 1 := by rw [← hN, div_self (ne_of_gt hNpos)]
  rw [hdiv1, mul_one] at hle
  have hgeom : ∀ n : ℕ, (1 - p0) * ∑ i ∈ Finset.range n, p0 ^ i = 1 - p0 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have h1p0 : 0 < 1 - p0 := sub_pos.mpr hp01
  have hmul := mul_le_mul_of_nonneg_left (show p0 ^ (s - 1) ≤ L * ∑ i ∈ Finset.range (s - 1), p0 ^ i by linarith)
    (le_of_lt h1p0)
  have hrhs : (1 - p0) * (L * ∑ i ∈ Finset.range (s - 1), p0 ^ i) = L * (1 - p0 ^ (s - 1)) := by
    rw [← hgeom (s - 1)]; ring
  linarith

/-- Helper: cap-three bound for nonempty sets with no `s` pairwise disjoint sets (`s ≥ 2`). -/
private lemma card_le_cap_three_aux {r s k : ℕ} {F : Finset (Finset α)}
    (_hr : 2 ≤ r) (hs : 2 ≤ s) (_hk : 1 ≤ k)
    (hnonempty : ∀ A ∈ F, A.Nonempty)
    (hdisj_free : ∀ S ⊆ F, S.card = s → ¬ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
    (hdeg : ∀ x, (F.filter (fun A => x ∈ A)).card ≤ (r - 1) ^ 3 * k ^ 2)
    (hcap : PairCap 3 F) (hrank : RankLe k F) :
    9 * F.card ≤ 4 * (4 ^ (s - 1) - 1) * (4 * (r - 1) ^ 3 + 1) * k ^ 2 := by
  by_cases hFe : F = ∅
  · subst hFe; simp
  have hFne : F.Nonempty := Finset.ne_empty_iff_nonempty.mp hFe
  set N : ℝ := (F.card : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr hFne.card_pos
  have hNne : N ≠ 0 := ne_of_gt hNpos
  set u0 : ℝ := (((r - 1 : ℕ) : ℝ) ^ 3 * (k : ℝ) ^ 2) / N
  set L : ℝ := (4 / 3 : ℝ) * u0 + (k : ℝ) ^ 2 / (3 * N)
  have hL_nonneg : 0 ≤ L := by positivity
  -- Verify hereditary base hypothesis for cliqueMass N 2 V
  have hbase : ∀ V ⊆ F, (1 / 4 : ℝ) * ((V.card : ℝ) / N) ^ 2 - L * ((V.card : ℝ) / N) ≤
      cliqueMass N 2 V := by
    intro V hVF
    by_cases hVe : V = ∅
    · subst hVe; simp [cliqueMass_two, disjPairs]
    have hVne : V.Nonempty := Finset.ne_empty_iff_nonempty.mp hVe
    set m : ℝ := (V.card : ℝ) / N
    have hmpos : 0 < m := div_pos (Nat.cast_pos.mpr hVne.card_pos) hNpos
    have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hVne.card_pos
    by_cases hum : u0 / m ≤ 1
    · have hmarg : ∀ x ∈ ground V, marg V x ≤ u0 / m := by
        intro x _
        unfold marg
        have h1 : ((V.filter (fun A => x ∈ A)).card : ℝ) ≤ (((r - 1 : ℕ) : ℝ) ^ 3 * (k : ℝ) ^ 2) := by
          have hsub : V.filter (fun A => x ∈ A) ⊆ F.filter (fun A => x ∈ A) :=
            Finset.filter_subset_filter _ hVF
          exact_mod_cast (Finset.card_le_card hsub).trans (hdeg x)
        have h2 : u0 / m = (((r - 1 : ℕ) : ℝ) ^ 3 * (k : ℝ) ^ 2) / (V.card : ℝ) := by
          simp only [u0, m]; field_simp [hNne, ne_of_gt hVpos]
        rw [h2]
        exact div_le_div_of_nonneg_right h1 (le_of_lt hVpos)
      have h2 := disjPairs_lower_bound (b := 3) (k := k) (u := u0 / m) (by omega) hVne
        (fun A hA => hnonempty A (hVF hA)) (pairCap_mono hVF hcap) (rankLe_mono hVF hrank)
        hmarg hum
      have hscale := mul_le_mul_of_nonneg_right h2 (sq_nonneg m)
      have hcm : ((disjPairs V).card : ℝ) / (V.card : ℝ) ^ 2 * m ^ 2 = cliqueMass N 2 V := by
        rw [cliqueMass_two]; simp only [m]; field_simp [hNne, ne_of_gt hVpos]
      rw [hcm] at hscale
      have hlhs : (1 - (3 : ℝ) / 4 - (1 + 1 / (3 : ℝ)) * (u0 / m) -
          (k : ℝ) ^ 2 / ((3 : ℝ) * (V.card : ℝ))) * m ^ 2 =
          (1 / 4 : ℝ) * m ^ 2 - L * m := by
        simp only [L, m]; field_simp [hNne, ne_of_gt hVpos]; ring
      linarith
    · -- If u0 / m > 1, then (1/4) m^2 - L m < 0 ≤ cliqueMass N 2 V
      push Not at hum
      have hu0_gt : m < u0 := (one_lt_div hmpos).mp hum
      have hneg : (1 / 4 : ℝ) * m ^ 2 - L * m ≤ 0 := by
        have hLgt : (4 / 3 : ℝ) * m ≤ L := by
          have hLdef : L = (4 / 3 : ℝ) * u0 + (k : ℝ) ^ 2 / (3 * N) := rfl
          have : 0 ≤ (k : ℝ) ^ 2 / (3 * N) := by positivity
          linarith
        nlinarith
      exact hneg.trans (cliqueMass_nonneg (le_of_lt hNpos) 2 V)
  -- Apply greedy disjoint-clique bound
  have hind := hereditary_disjoint_bound hFne rfl (by norm_num) (by norm_num) hL_nonneg s hs
    hdisj_free hbase
  have hLval : L = ((4 * (((r - 1 : ℕ) : ℝ) ^ 3) + 1) * (k : ℝ) ^ 2) / (3 * N) := by
    simp only [L, u0]; field_simp [hNne]
  rw [hLval] at hind
  have h4pow : (1 / 4 : ℝ) ^ (s - 1) = 1 / (4 : ℝ) ^ (s - 1) := by
    rw [one_div, inv_pow, one_div]
  rw [h4pow] at hind
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ (s - 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hind
    (show (0 : ℝ) ≤ 4 * (4 : ℝ) ^ (s - 1) * (3 * N) by positivity)
  have hlhs : 4 * (4 : ℝ) ^ (s - 1) * (3 * N) * ((1 - 1 / 4) * (1 / (4 : ℝ) ^ (s - 1))) = 9 * N := by
    field_simp [ne_of_gt h4pos]; norm_num
  have hrhs : 4 * (4 : ℝ) ^ (s - 1) * (3 * N) *
      ((((4 * (((r - 1 : ℕ) : ℝ) ^ 3) + 1) * (k : ℝ) ^ 2) / (3 * N)) * (1 - 1 / (4 : ℝ) ^ (s - 1))) =
      4 * ((4 : ℝ) ^ (s - 1) - 1) * (4 * (((r - 1 : ℕ) : ℝ) ^ 3) + 1) * (k : ℝ) ^ 2 := by
    field_simp [hNne, ne_of_gt h4pos]
  have hreal : 9 * N ≤ 4 * ((4 : ℝ) ^ (s - 1) - 1) * (4 * (((r - 1 : ℕ) : ℝ) ^ 3) + 1) * (k : ℝ) ^ 2 := by
    linarith
  have hsub_cast : ((4 ^ (s - 1) - 1 : ℕ) : ℝ) = (4 : ℝ) ^ (s - 1) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]; push_cast; rfl
  rw [← hsub_cast] at hreal
  change (9 : ℝ) * (F.card : ℝ) ≤
    4 * ((4 ^ (s - 1) - 1 : ℕ) : ℝ) * (4 * (((r - 1 : ℕ) : ℝ) ^ 3) + 1) * (k : ℝ) ^ 2 at hreal
  exact_mod_cast hreal

/-- **Main Theorem (Quadratic Ceiling at Cap Three, Single-Exponential in `r`):**
For every fixed petal count `r ≥ 3` and rank `k ≥ 1`, every `r`-sunflower-free family `F`
of distinct sets of size at most `k` with pairwise intersections of size at most `3` satisfies
$$9 \cdot |F| \le 4 (4^{r - 1} - 1) \bigl(4(r-1)^3 + 1\bigr) k^2.$$
At `r = 3`, this gives `|F| ≤ 220 k^2`. -/
theorem card_le_of_pairCap_three {r k : ℕ} {F : Finset (Finset α)}
    (hr : 3 ≤ r) (hk : 1 ≤ k) (hsf : SunflowerFree r F)
    (hcap : PairCap 3 F) (hrank : RankLe k F) :
    9 * F.card ≤ 4 * (4 ^ (r - 1) - 1) * (4 * (r - 1) ^ 3 + 1) * k ^ 2 := by
  have hdeg : ∀ x, (F.filter (fun A => x ∈ A)).card ≤ (r - 1) ^ 3 * k ^ 2 := fun x => by
    rw [← card_pointLink]
    exact card_le_of_pairCap_two (by omega) hk (sunflowerFree_pointLink x hsf)
      (pairCap_pointLink x hcap) (rankLe_pointLink x hrank)
  by_cases hempty : (∅ : Finset α) ∈ F
  · -- Remove ∅: F.erase ∅ has no (r - 1) pairwise disjoint sets
    let F' := F.erase ∅
    have hF'sub : F' ⊆ F := Finset.erase_subset ∅ F
    have hnonempty : ∀ A ∈ F', A.Nonempty := fun A hA =>
      Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hA).1
    have hdisj : ∀ S ⊆ F', S.card = r - 1 → ¬ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B := by
      intro S hSF' hScard hSdisj
      have hnot : (∅ : Finset α) ∉ S := fun h => (Finset.mem_erase.mp (hSF' h)).1 rfl
      apply hsf (insert ∅ S) (Finset.insert_subset hempty (hSF'.trans hF'sub))
      · rw [Finset.card_insert_of_notMem hnot, hScard]; omega
      · apply isSunflower_of_pairwiseDisjoint
        intro A hA B hB hAB
        rcases Finset.mem_insert.mp hA with rfl | hAS
        · exact Finset.disjoint_empty_left B
        · rcases Finset.mem_insert.mp hB with rfl | hBS
          · exact Finset.disjoint_empty_right A
          · exact hSdisj A hAS B hBS hAB
    have hdeg' : ∀ x, (F'.filter (fun A => x ∈ A)).card ≤ (r - 1) ^ 3 * k ^ 2 := fun x =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hF'sub)).trans (hdeg x)
    have haux := card_le_cap_three_aux (r := r) (s := r - 1) (k := k) (by omega) (by omega) hk
      hnonempty hdisj hdeg' (pairCap_mono hF'sub hcap) (rankLe_mono hF'sub hrank)
    have hcard : F.card = F'.card + 1 := (Finset.card_erase_add_one hempty).symm
    have hpow_step : 4 ^ (r - 1) = 4 * 4 ^ (r - 1 - 1) := by
      have hsub : r - 1 = (r - 1 - 1) + 1 := by omega
      calc 4 ^ (r - 1) = 4 ^ ((r - 1 - 1) + 1) := congrArg (4 ^ ·) hsub
        _ = 4 * 4 ^ (r - 1 - 1) := by rw [pow_succ]; ring
    have hpow_ge : 4 ≤ 4 ^ (r - 1 - 1) := by
      have h1 : 1 ≤ r - 1 - 1 := by omega
      calc 4 = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ (r - 1 - 1) := Nat.pow_le_pow_right (by norm_num) h1
    have hW_ge : 1 ≤ (4 * (r - 1) ^ 3 + 1) * k ^ 2 :=
      Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.one_le_pow 2 k hk)
    have hdiff : 4 * (4 ^ (r - 1 - 1) - 1) + 9 ≤ 4 * (4 ^ (r - 1) - 1) := by omega
    have hstep : 4 * (4 ^ (r - 1 - 1) - 1) * ((4 * (r - 1) ^ 3 + 1) * k ^ 2) + 9 ≤
        4 * (4 ^ (r - 1) - 1) * ((4 * (r - 1) ^ 3 + 1) * k ^ 2) := by
      nlinarith
    have haux' : 9 * F'.card ≤ 4 * (4 ^ (r - 1 - 1) - 1) * ((4 * (r - 1) ^ 3 + 1) * k ^ 2) := by
      linarith
    have hgoal' : 4 * (4 ^ (r - 1) - 1) * (4 * (r - 1) ^ 3 + 1) * k ^ 2 =
        4 * (4 ^ (r - 1) - 1) * ((4 * (r - 1) ^ 3 + 1) * k ^ 2) := by ring
    omega
  · have hnonempty : ∀ A ∈ F, A.Nonempty := fun A hA =>
      Finset.ne_empty_iff_nonempty.mp (fun h => hempty (h ▸ hA))
    have hdisj : ∀ S ⊆ F, S.card = r → ¬ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B :=
      fun S hSF hScard hSdisj => hsf S hSF hScard (isSunflower_of_pairwiseDisjoint hSdisj)
    exact card_le_cap_three_aux (r := r) (s := r) (k := k) (by omega) (by omega) hk
      hnonempty hdisj hdeg hcap hrank

end SunflowerCrownJewels.CapThree
