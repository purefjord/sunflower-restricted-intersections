import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import SunflowerCrownJewels.Basic
import SunflowerCrownJewels.RecurringPairs

/-!
# Cap-Free Recurring `t`-Tuple Clique Bound

Generalizes `SunflowerCrownJewels.RecurringPairs` from recurring pairs (`t = 2`) to arbitrary
`t`-tuples (`t ≥ 2`) of codegree `> L`:

For fixed `r ≥ 3`, `t ≥ 2`, `k ≥ 1`, `L ≥ 1`, let `F` be an `r`-sunflower-free family of distinct
sets of size at most `k`. Suppose that inside every member `A ∈ F`, any subset `C ⊆ A` whose
`t`-subsets all occur in strictly more than `L` members of `F` has size at most `w`, and let `Sr`
bound the size of every `w`-uniform `r`-sunflower-free family. Then
$$|F| \le L k^t \left(\frac{t!}{t! - 1} (r - 1) S_r + \frac{B(t) - 1}{t! - 1}\right)^t
  \le L k^t \left(\frac{t!}{t! - 1} (r - 1) S_r + 1\right)^t
  \le L k^t \bigl(2 (r - 1) S_r + 1\bigr)^t,$$
where `B(t) ≤ t!` is the `t`-th Bell number (number of set partitions of `Fin t`).

Notice that as `t → ∞` the leading factor `(t! / (t! - 1))^t → 1` and the additive offset
`(B(t) - 1) / (t! - 1) → 0`: there is no factorial or exponential blowup in `t`. In particular,
for any fixed `t ≥ 2` and `w = O(1)`, `|F| = O_{r,t,w}(L k^t)` is polynomial in `k` even when the
pairwise recurring-clique number `w_L^{(2)}` is `Ω(k)`.
-/

namespace SunflowerCrownJewels.RecurringTuples

open Finset BigOperators SunflowerCrownJewels.RecurringPairs

variable {α : Type*} [DecidableEq α]

/-! ### Part 1: Set partitions of `Fin t` and the Bell-number bound `B(t) ≤ t!` -/

/-- Set partitions of `Fin t`: sets of nonempty pairwise-disjoint blocks covering `Finset.univ`. -/
def finPartitions (t : ℕ) : Finset (Finset (Finset (Fin t))) :=
  (Finset.univ : Finset (Fin t)).powerset.powerset.filter (fun P =>
    (∀ C ∈ P, C.Nonempty) ∧
    (∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
    P.biUnion id = Finset.univ)

/-- Set partitions of `Fin t` into exactly `s` nonempty blocks (cardinality = Stirling number `S(t, s)`). -/
def finPartitionsOfCard (t s : ℕ) : Finset (Finset (Finset (Fin t))) :=
  (finPartitions t).filter (fun P => P.card = s)

lemma mem_finPartitions {t : ℕ} {P : Finset (Finset (Fin t))} :
    P ∈ finPartitions t ↔
      (∀ C ∈ P, C.Nonempty) ∧
      (∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
      P.biUnion id = Finset.univ := by
  unfold finPartitions
  simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  intro _ C _; exact Finset.mem_powerset.mpr (Finset.subset_univ C)

lemma card_le_of_mem_finPartitions {t : ℕ} {P : Finset (Finset (Fin t))}
    (hP : P ∈ finPartitions t) : P.card ≤ t := by
  rcases mem_finPartitions.mp hP with ⟨hne, hdisj, hcov⟩
  have hsum : P.card ≤ ∑ C ∈ P, C.card := by
    calc P.card = ∑ _C ∈ P, 1 := by simp
      _ ≤ ∑ C ∈ P, C.card := Finset.sum_le_sum (fun C hC => Finset.card_pos.mpr (hne C hC))
  have hpw : (P : Set (Finset (Fin t))).PairwiseDisjoint id := fun C₁ hC₁ C₂ hC₂ hne' =>
    hdisj C₁ hC₁ C₂ hC₂ hne'
  have hbi : (P.biUnion id).card = ∑ C ∈ P, C.card := Finset.card_biUnion hpw
  rw [hcov, Finset.card_univ, Fintype.card_fin] at hbi
  omega

lemma one_le_card_of_mem_finPartitions {t : ℕ} (ht : 1 ≤ t) {P : Finset (Finset (Fin t))}
    (hP : P ∈ finPartitions t) : 1 ≤ P.card := by
  rcases mem_finPartitions.mp hP with ⟨_, _, hcov⟩
  have h0 : (⟨0, ht⟩ : Fin t) ∈ P.biUnion id := by rw [hcov]; exact Finset.mem_univ _
  rcases Finset.mem_biUnion.mp h0 with ⟨C, hCP, _⟩
  exact Finset.card_pos.mpr ⟨C, hCP⟩

/-- Discrete (singleton) partition of `Fin t`. -/
def singletonPartition (t : ℕ) : Finset (Finset (Fin t)) :=
  (Finset.univ : Finset (Fin t)).image (fun i => ({i} : Finset (Fin t)))

lemma singletonPartition_mem (t : ℕ) : singletonPartition t ∈ finPartitionsOfCard t t := by
  rw [finPartitionsOfCard, Finset.mem_filter, mem_finPartitions]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
    exact Finset.singleton_nonempty i
  · intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨i₂, _, rfl⟩
    have hi : i₁ ≠ i₂ := fun h => hne (by rw [h])
    exact Finset.disjoint_singleton.mpr hi
  · ext i
    simp only [singletonPartition, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, id_eq, iff_true]
    exact ⟨{i}, ⟨i, rfl⟩, Finset.mem_singleton_self i⟩
  · dsimp only [singletonPartition]
    rw [Finset.card_image_of_injective _ (fun i j h => Finset.singleton_injective h),
      Finset.card_univ, Fintype.card_fin]

lemma card_finPartitionsOfCard_self (t : ℕ) : (finPartitionsOfCard t t).card = 1 := by
  have heq : finPartitionsOfCard t t = {singletonPartition t} := by
    ext P
    simp only [Finset.mem_singleton]
    constructor
    · intro hP
      have hPmem : P ∈ finPartitions t := (Finset.mem_filter.mp hP).1
      have hPcard : P.card = t := (Finset.mem_filter.mp hP).2
      rcases mem_finPartitions.mp hPmem with ⟨hne, hdisj, hcov⟩
      have hpw : (P : Set (Finset (Fin t))).PairwiseDisjoint id := fun C₁ hC₁ C₂ hC₂ hne' =>
        hdisj C₁ hC₁ C₂ hC₂ hne'
      have hbi : (P.biUnion id).card = ∑ C ∈ P, C.card := Finset.card_biUnion hpw
      have hsum : ∑ C ∈ P, C.card = t := by
        rw [← hbi, hcov, Finset.card_univ, Fintype.card_fin]
      have hall1 : ∀ C ∈ P, C.card = 1 := by
        intro C hC
        by_contra hne1
        have hge2 : 2 ≤ C.card := by
          have := Finset.card_pos.mpr (hne C hC); omega
        have hlt : ∑ _D ∈ P, 1 < ∑ D ∈ P, D.card :=
          Finset.sum_lt_sum (fun D hD => Finset.card_pos.mpr (hne D hD)) ⟨C, hC, by omega⟩
        simp only [Finset.sum_const, smul_eq_mul, mul_one, hPcard] at hlt
        omega
      ext C
      simp only [singletonPartition, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hC
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (hall1 C hC)
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        have hi : i ∈ P.biUnion id := by rw [hcov]; exact Finset.mem_univ i
        rcases Finset.mem_biUnion.mp hi with ⟨D, hDP, hiD⟩
        obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (hall1 D hDP)
        have hij : i = j := Finset.mem_singleton.mp hiD
        subst hij; exact hDP
    · rintro rfl; exact singletonPartition_mem t
  rw [heq, Finset.card_singleton]

/-- Restrict a partition of `Fin (t + 1)` to `Fin t` by dropping `Fin.last t`. -/
private def restrictPart {t : ℕ} (P : Finset (Finset (Fin (t + 1)))) : Finset (Finset (Fin t)) :=
  (P.image (fun C => (Finset.univ : Finset (Fin t)).filter (fun i => i.castSucc ∈ C))).filter
    Finset.Nonempty

private def liftBlock {t : ℕ} (D : Finset (Fin t)) : Finset (Fin (t + 1)) :=
  D.image Fin.castSucc

private def liftSingleton {t : ℕ} (P' : Finset (Finset (Fin t))) :
    Finset (Finset (Fin (t + 1))) :=
  insert {Fin.last t} (P'.image liftBlock)

private def liftInto {t : ℕ} (P' : Finset (Finset (Fin t))) (D : Finset (Fin t)) :
    Finset (Finset (Fin (t + 1))) :=
  insert (insert (Fin.last t) (liftBlock D)) ((P'.erase D).image liftBlock)

private lemma restrictPart_mem {t : ℕ} {P : Finset (Finset (Fin (t + 1)))}
    (hP : P ∈ finPartitions (t + 1)) : restrictPart P ∈ finPartitions t := by
  rcases mem_finPartitions.mp hP with ⟨_, hdisj, hcov⟩
  rw [mem_finPartitions]
  refine ⟨?_, ?_, ?_⟩
  · intro D hD; exact (Finset.mem_filter.mp hD).2
  · intro D₁ hD₁ D₂ hD₂ hne
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hD₁).1 with ⟨C₁, hC₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hD₂).1 with ⟨C₂, hC₂, rfl⟩
    have hCne : C₁ ≠ C₂ := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact Finset.disjoint_left.mp (hdisj C₁ hC₁ C₂ hC₂ hCne)
      (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
  · ext i
    simp only [restrictPart, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, id_eq, iff_true]
    have hi : i.castSucc ∈ P.biUnion id := by rw [hcov]; exact Finset.mem_univ _
    rcases Finset.mem_biUnion.mp hi with ⟨C, hCP, hiC⟩
    let D := (Finset.univ : Finset (Fin t)).filter (fun j => j.castSucc ∈ C)
    refine ⟨D, ⟨⟨C, hCP, rfl⟩, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiC⟩⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiC⟩⟩

private lemma mem_lift_candidates {t : ℕ} {P : Finset (Finset (Fin (t + 1)))}
    (hP : P ∈ finPartitions (t + 1)) :
    P ∈ insert (liftSingleton (restrictPart P))
      ((restrictPart P).image (liftInto (restrictPart P))) := by
  rcases mem_finPartitions.mp hP with ⟨hne, hdisj, hcov⟩
  have hlast : Fin.last t ∈ P.biUnion id := by rw [hcov]; exact Finset.mem_univ _
  rcases Finset.mem_biUnion.mp hlast with ⟨C0, hC0P, hlastC0⟩
  have hno_last : ∀ C ∈ P, C ≠ C0 → Fin.last t ∉ C := fun C hCP hne' hmem =>
    Finset.disjoint_left.mp (hdisj C hCP C0 hC0P hne') hmem hlastC0
  have hrest_eq : ∀ C ∈ P, C ≠ C0 →
      liftBlock ((Finset.univ : Finset (Fin t)).filter (fun i => i.castSucc ∈ C)) = C := by
    intro C hCP hne'
    ext j
    simp only [liftBlock, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · refine Fin.lastCases ?_ ?_ j
      · intro h; exact absurd h (hno_last C hCP hne')
      · intro i hi; exact ⟨i, hi, rfl⟩
  let D0 := (Finset.univ : Finset (Fin t)).filter (fun i => i.castSucc ∈ C0)
  have hC0_eq : C0 = insert (Fin.last t) (liftBlock D0) := by
    ext j
    simp only [Finset.mem_insert, liftBlock, D0, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · refine Fin.lastCases (fun _ => Or.inl rfl) (fun i hi => Or.inr ⟨i, hi, rfl⟩) j
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact hlastC0
      · exact hi
  have hother_nonempty : ∀ C ∈ P, C ≠ C0 →
      ((Finset.univ : Finset (Fin t)).filter (fun i => i.castSucc ∈ C)).Nonempty := by
    intro C hCP hne'
    obtain ⟨j, hjC⟩ := hne C hCP
    refine Fin.lastCases (fun h => absurd h (hno_last C hCP hne')) ?_ j hjC
    intro i hi
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  by_cases hD0e : D0 = ∅
  · -- Case 1: C0 = {Fin.last t}, so P = liftSingleton (restrictPart P)
    have hC0_sing : C0 = {Fin.last t} := by
      rw [hC0_eq, hD0e]; simp [liftBlock]
    have hPeq : P = liftSingleton (restrictPart P) := by
      ext C
      simp only [liftSingleton, Finset.mem_insert, Finset.mem_image, restrictPart, Finset.mem_filter]
      constructor
      · intro hCP
        by_cases hCC0 : C = C0
        · exact Or.inl (hCC0.trans hC0_sing)
        · refine Or.inr ⟨(Finset.univ : Finset (Fin t)).filter (fun i => i.castSucc ∈ C),
            ⟨⟨C, hCP, rfl⟩, hother_nonempty C hCP hCC0⟩, hrest_eq C hCP hCC0⟩
      · rintro (rfl | ⟨D, ⟨⟨C', hC'P, rfl⟩, hDne⟩, rfl⟩)
        · rw [← hC0_sing]; exact hC0P
        · have hC'ne : C' ≠ C0 := by
            intro heq; subst heq
            exact hDne.ne_empty hD0e
          rw [hrest_eq C' hC'P hC'ne]; exact hC'P
    rw [Finset.mem_insert]; exact Or.inl hPeq
  · -- Case 2: D0 is nonempty, so D0 ∈ restrictPart P and P = liftInto (restrictPart P) D0
    have hD0ne : D0.Nonempty := Finset.ne_empty_iff_nonempty.mp hD0e
    have hD0_mem : D0 ∈ restrictPart P :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨C0, hC0P, rfl⟩, hD0ne⟩
    have hrest_ne_D0 : ∀ C ∈ P, C ≠ C0 →
        (Finset.univ : Finset (Fin t)).filter (fun i => i.castSucc ∈ C) ≠ D0 := by
      intro C hCP hne' heq
      obtain ⟨i, hiD0⟩ := hD0ne
      have hiC0 : i.castSucc ∈ C0 := (Finset.mem_filter.mp hiD0).2
      have hiC : i.castSucc ∈ C := by
        have : i ∈ (Finset.univ : Finset (Fin t)).filter (fun j => j.castSucc ∈ C) := by
          rw [heq]; exact hiD0
        exact (Finset.mem_filter.mp this).2
      exact Finset.disjoint_left.mp (hdisj C hCP C0 hC0P hne') hiC hiC0
    have hPeq : P = liftInto (restrictPart P) D0 := by
      ext C
      simp only [liftInto, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
        restrictPart, Finset.mem_filter]
      constructor
      · intro hCP
        by_cases hCC0 : C = C0
        · exact Or.inl (hCC0.trans hC0_eq)
        · refine Or.inr ⟨(Finset.univ : Finset (Fin t)).filter (fun i => i.castSucc ∈ C),
            ⟨hrest_ne_D0 C hCP hCC0, ⟨C, hCP, rfl⟩, hother_nonempty C hCP hCC0⟩,
            hrest_eq C hCP hCC0⟩
      · rintro (rfl | ⟨D, ⟨hDneD0, ⟨C', hC'P, rfl⟩, _⟩, rfl⟩)
        · rw [← hC0_eq]; exact hC0P
        · have hC'ne : C' ≠ C0 := fun heq => hDneD0 (by subst heq; rfl)
          rw [hrest_eq C' hC'P hC'ne]; exact hC'P
    rw [Finset.mem_insert]
    exact Or.inr (Finset.mem_image.mpr ⟨D0, hD0_mem, hPeq.symm⟩)

/-- **Bell-number upper bound:** the number of set partitions of `Fin t` is at most `t!`. -/
lemma card_finPartitions_le_factorial : ∀ t : ℕ, (finPartitions t).card ≤ t.factorial
  | 0 => by
      have hsub : finPartitions 0 ⊆ {∅} := by
        intro P hP
        rw [Finset.mem_singleton, Finset.eq_empty_iff_forall_notMem]
        intro C hCP
        obtain ⟨i, _⟩ := (mem_finPartitions.mp hP).1 C hCP
        exact Fin.elim0 i
      exact (Finset.card_le_card hsub).trans (by simp)
  | t + 1 => by
      have hfib : ∀ P' ∈ finPartitions t,
          ((finPartitions (t + 1)).filter (fun P => restrictPart P = P')).card ≤ t + 1 := by
        intro P' hP'
        have hsub : (finPartitions (t + 1)).filter (fun P => restrictPart P = P') ⊆
            insert (liftSingleton P') (P'.image (liftInto P')) := by
          intro P hP
          rcases Finset.mem_filter.mp hP with ⟨hPmem, hPeq⟩
          have hcand := mem_lift_candidates hPmem
          rwa [hPeq] at hcand
        have hcard_le : (insert (liftSingleton P') (P'.image (liftInto P'))).card ≤ P'.card + 1 := by
          calc (insert (liftSingleton P') (P'.image (liftInto P'))).card
              ≤ (P'.image (liftInto P')).card + 1 := Finset.card_insert_le _ _
            _ ≤ P'.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        have hP't : P'.card ≤ t := card_le_of_mem_finPartitions hP'
        exact (Finset.card_le_card hsub).trans (by omega)
      have hpart := Finset.card_eq_sum_card_fiberwise (s := finPartitions (t + 1))
        (t := finPartitions t) (f := restrictPart) (fun P hP => restrictPart_mem hP)
      calc (finPartitions (t + 1)).card
          = ∑ P' ∈ finPartitions t,
              ((finPartitions (t + 1)).filter (fun P => restrictPart P = P')).card := hpart
        _ ≤ ∑ _P' ∈ finPartitions t, (t + 1) := Finset.sum_le_sum hfib
        _ = (finPartitions t).card * (t + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ t.factorial * (t + 1) := Nat.mul_le_mul_right (t + 1) (card_finPartitions_le_factorial t)
        _ = (t + 1).factorial := by rw [Nat.factorial_succ, mul_comm]

lemma sum_card_finPartitionsOfCard_lt {t : ℕ} (ht : 2 ≤ t) :
    ∑ s ∈ Finset.Icc 1 (t - 1), (finPartitionsOfCard t s).card = (finPartitions t).card - 1 := by
  have hpart := Finset.card_eq_sum_card_fiberwise (s := finPartitions t) (t := Finset.Icc 1 t)
    (f := Finset.card) (fun P hP => Finset.mem_Icc.mpr
      ⟨one_le_card_of_mem_finPartitions (by omega) hP, card_le_of_mem_finPartitions hP⟩)
  have hIcc : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : t ∉ Finset.Icc 1 (t - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnotmem] at hpart
  have hself : ((finPartitions t).filter (fun P => P.card = t)).card = 1 :=
    card_finPartitionsOfCard_self t
  change (finPartitions t).card =
    (finPartitionsOfCard t t).card + ∑ s ∈ Finset.Icc 1 (t - 1), (finPartitionsOfCard t s).card at hpart
  rw [card_finPartitionsOfCard_self t] at hpart
  omega

/-! ### Part 2: `t`-tuple codegree and marked obstruction `(s + 1)`-sets `M_{s+1}` -/

/-- `t`-tuple codegree: number of members of `F` containing all elements of `T`. -/
def tupleDeg (F : Finset (Finset α)) (T : Finset α) : ℕ :=
  (F.filter (fun A => T ⊆ A)).card

/-- Marked `(s + 1)`-subsets `M_{s+1}`: sets `Q ⊆ F` of size `s + 1` where one member `A ∈ Q`
contains an infrequent `t`-subset `T` (`tupleDeg F T ≤ L`) whose elements are covered by the
remaining `s` members via a surjection `ψ : T ↠ Q.erase A` with `x ∈ ψ x`. -/
noncomputable def markedStep (t s L : ℕ) (F : Finset (Finset α)) : Finset (Finset (Finset α)) := by
  classical
  exact (F.powersetCard (s + 1)).filter (fun Q =>
    ∃ A ∈ Q, ∃ T ⊆ A, T.card = t ∧ tupleDeg F T ≤ L ∧
      ∃ ψ : α → Finset α, T.image ψ = Q.erase A ∧ ∀ x ∈ T, x ∈ ψ x)

lemma mem_markedStep {t s L : ℕ} {F : Finset (Finset α)} {Q : Finset (Finset α)} :
    Q ∈ markedStep t s L F ↔
      (Q ⊆ F ∧ Q.card = s + 1) ∧
      ∃ A ∈ Q, ∃ T ⊆ A, T.card = t ∧ tupleDeg F T ≤ L ∧
        ∃ ψ : α → Finset α, T.image ψ = Q.erase A ∧ ∀ x ∈ T, x ∈ ψ x := by
  classical
  unfold markedStep
  simp only [Finset.mem_filter, Finset.mem_powersetCard]

/-- **Uniform Obstruction Counting Bound:**
For every `1 ≤ s ≤ t`,
$$t! \cdot |M_{s+1}| \le S(t, s) \cdot L \cdot |F|^s \cdot k^t,$$
where `S(t, s) = (finPartitionsOfCard t s).card`. -/
lemma factorial_mul_card_markedStep_le {t s L k : ℕ} {F : Finset (Finset α)}
    (hs1 : 1 ≤ s) (hrank : RankLe k F) :
    t.factorial * (markedStep t s L F).card ≤
      (finPartitionsOfCard t s).card * L * F.card ^ s * k ^ t := by
  classical
  let U := F.biUnion id
  -- Ambient finite set of witnesses `(P, B, x, A)`
  let AmbP := finPartitionsOfCard t s
  let AmbB : Finset (Fin t → Finset α) := Fintype.piFinset (fun _ : Fin t => F)
  let AmbX : Finset (Fin t → α) := Fintype.piFinset (fun _ : Fin t => U)
  let W := (((AmbP ×ˢ AmbB) ×ˢ AmbX) ×ˢ F).filter (fun w =>
    let P := w.1.1.1
    let B := w.1.1.2
    let x := w.1.2
    let A := w.2
    (∀ C ∈ P, ∀ i ∈ C, ∀ j ∈ C, B i = B j) ∧
    (Finset.univ.image B).card = s ∧
    Function.Injective x ∧
    (∀ i : Fin t, x i ∈ B i) ∧
    (∀ i : Fin t, x i ∈ A) ∧
    A ∉ Finset.univ.image B ∧
    tupleDeg F (Finset.univ.image x) ≤ L)
  -- Lower bound: each `Q ∈ markedStep t s L F` produces at least `t!` witnesses in `W`
  have hlb : t.factorial * (markedStep t s L F).card ≤ W.card := by
    let fiber (Q : Finset (Finset α)) :=
      W.filter (fun w => insert w.2 (Finset.univ.image w.1.1.2) = Q)
    have hdisj : (markedStep t s L F : Set (Finset (Finset α))).PairwiseDisjoint fiber := by
      intro Q₁ _ Q₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact hne ((Finset.mem_filter.mp hw1).2.symm.trans (Finset.mem_filter.mp hw2).2)
    have hsub : (markedStep t s L F).biUnion fiber ⊆ W := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨Q, _, hwQ⟩
      exact (Finset.mem_filter.mp hwQ).1
    have hfib_lb : ∀ Q ∈ markedStep t s L F, t.factorial ≤ (fiber Q).card := by
      intro Q hQ
      rcases mem_markedStep.mp hQ with ⟨⟨hQF, hQcard⟩, A, hAQ, T, hTA, hTcard, hdeg, ψ, hψimg, hψmem⟩
      have hAF : A ∈ F := hQF hAQ
      have hQerase_card : (Q.erase A).card = s := by
        rw [Finset.card_erase_of_mem hAQ, hQcard]; omega
      -- Choose a base bijection `e0 : Fin t ≃ T` and compose with all `σ ∈ Equiv.Perm (Fin t)`
      have hcardT : Fintype.card T = Fintype.card (Fin t) := by
        rw [Fintype.card_coe, Fintype.card_fin, hTcard]
      let e0 : Fin t ≃ T := (Fintype.equivOfCardEq hcardT).symm
      let mkW (σ : Equiv.Perm (Fin t)) :=
        let x : Fin t → α := fun i => (e0 (σ i)).val
        let B : Fin t → Finset α := fun i => ψ (x i)
        let P : Finset (Finset (Fin t)) :=
          (Q.erase A).image (fun D => Finset.univ.filter (fun i : Fin t => B i = D))
        (((P, B), x), A)
      have hmkW_inj : Function.Injective mkW := by
        intro σ₁ σ₂ heq
        have hx : (fun i => (e0 (σ₁ i)).val) = (fun i => (e0 (σ₂ i)).val) :=
          congrArg (fun w => w.1.2) heq
        ext i
        have hval : (e0 (σ₁ i)).val = (e0 (σ₂ i)).val := congrFun hx i
        exact congrArg Fin.val (e0.injective (Subtype.ext hval))
      have hmkW_mem : ∀ σ : Equiv.Perm (Fin t), mkW σ ∈ fiber Q := by
        intro σ
        let x : Fin t → α := fun i => (e0 (σ i)).val
        let B : Fin t → Finset α := fun i => ψ (x i)
        let P : Finset (Finset (Fin t)) :=
          (Q.erase A).image (fun D => Finset.univ.filter (fun i : Fin t => B i = D))
        have hx_inj : Function.Injective x := fun i j hij =>
          σ.injective (e0.injective (Subtype.ext hij))
        have hx_img : Finset.univ.image x = T := by
          ext u
          simp only [Finset.mem_image, Finset.mem_univ, true_and, x]
          constructor
          · rintro ⟨i, rfl⟩; exact (e0 (σ i)).property
          · intro hu
            exact ⟨σ.symm (e0.symm ⟨u, hu⟩), by simp⟩
        have hB_img : Finset.univ.image B = Q.erase A := by
          have : Finset.univ.image B = (Finset.univ.image x).image ψ := by
            rw [Finset.image_image]; rfl
          rw [this, hx_img, hψimg]
        have hBF : ∀ i, B i ∈ F := fun i => by
          have : B i ∈ Q.erase A := by rw [← hB_img]; exact Finset.mem_image_of_mem B (Finset.mem_univ i)
          exact hQF (Finset.erase_subset A Q this)
        have hxU : ∀ i, x i ∈ U := fun i =>
          Finset.mem_biUnion.mpr ⟨A, hAF, hTA (e0 (σ i)).property⟩
        have hP_part : P ∈ finPartitions t := by
          rw [mem_finPartitions]
          refine ⟨?_, ?_, ?_⟩
          · intro C hC
            rcases Finset.mem_image.mp hC with ⟨D, hD, rfl⟩
            rw [← hB_img] at hD
            rcases Finset.mem_image.mp hD with ⟨i, _, hi⟩
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
          · intro C₁ hC₁ C₂ hC₂ hne
            rcases Finset.mem_image.mp hC₁ with ⟨D₁, _, rfl⟩
            rcases Finset.mem_image.mp hC₂ with ⟨D₂, _, rfl⟩
            have hDne : D₁ ≠ D₂ := fun h => hne (by rw [h])
            rw [Finset.disjoint_left]
            intro i hi₁ hi₂
            exact hDne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
          · ext i
            simp only [P, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, id_eq, iff_true]
            have hBi : B i ∈ Q.erase A := by
              rw [← hB_img]; exact Finset.mem_image_of_mem B (Finset.mem_univ i)
            exact ⟨Finset.univ.filter (fun j => B j = B i), ⟨B i, hBi, rfl⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
        have hP_card : P.card = s := by
          rw [← hQerase_card]
          apply Finset.card_image_of_injOn
          intro D₁ hD₁ D₂ hD₂ heq
          dsimp only at heq
          rw [Finset.mem_coe, ← hB_img] at hD₁
          rcases Finset.mem_image.mp hD₁ with ⟨i, _, hi⟩
          have hi1 : i ∈ Finset.univ.filter (fun j => B j = D₁) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          rw [heq] at hi1
          exact hi.symm.trans (Finset.mem_filter.mp hi1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩, hAF⟩
          · exact Finset.mem_filter.mpr ⟨hP_part, hP_card⟩
          · exact Fintype.mem_piFinset.mpr hBF
          · exact Fintype.mem_piFinset.mpr hxU
        · refine ⟨?_, ?_, hx_inj, ?_, ?_, ?_, ?_⟩
          · intro C hC i hi j hj
            rcases Finset.mem_image.mp hC with ⟨D, _, rfl⟩
            exact (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
          · rw [hB_img, hQerase_card]
          · intro i; exact hψmem (x i) (e0 (σ i)).property
          · intro i; exact hTA (e0 (σ i)).property
          · rw [hB_img]; exact Finset.notMem_erase A Q
          · rw [hx_img]; exact hdeg
        · dsimp only [mkW]
          rw [hB_img, Finset.insert_erase hAQ]
      calc t.factorial
          = Fintype.card (Equiv.Perm (Fin t)) := by rw [Fintype.card_perm, Fintype.card_fin]
        _ = (Finset.univ.image mkW).card := by
            rw [Finset.card_image_of_injective _ hmkW_inj, Finset.card_univ]
        _ ≤ (fiber Q).card := Finset.card_le_card (by
            intro w hw
            rcases Finset.mem_image.mp hw with ⟨σ, _, rfl⟩
            exact hmkW_mem σ)
    calc t.factorial * (markedStep t s L F).card
        = ∑ _Q ∈ markedStep t s L F, t.factorial := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ Q ∈ markedStep t s L F, (fiber Q).card := Finset.sum_le_sum hfib_lb
      _ = ((markedStep t s L F).biUnion fiber).card := (Finset.card_biUnion hdisj).symm
      _ ≤ W.card := Finset.card_le_card hsub
  -- Upper bound: fix `P`, then `B` constant on blocks of `P` (`|F|^s`), then `x i ∈ B i` (`k^t`), then `A` (`L`)
  have hub : W.card ≤ (finPartitionsOfCard t s).card * L * F.card ^ s * k ^ t := by
    let W_P (P : Finset (Finset (Fin t))) := W.filter (fun w => w.1.1.1 = P)
    have hpartP : W = AmbP.biUnion W_P := by
      ext w
      simp only [W_P, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hw
        have h1 := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp hw).1).1).1).1
        exact ⟨w.1.1.1, h1, hw, rfl⟩
      · rintro ⟨_, _, hw, _⟩; exact hw
    have hP_bound : ∀ P ∈ AmbP, (W_P P).card ≤ F.card ^ s * (k ^ t * L) := by
      intro P hP
      have hPpart : P ∈ finPartitions t := (Finset.mem_filter.mp hP).1
      have hPcard : P.card = s := (Finset.mem_filter.mp hP).2
      -- Allowed block-constant functions `B : Fin t → Finset α`
      let GoodB := AmbB.filter (fun B => ∀ C ∈ P, ∀ i ∈ C, ∀ j ∈ C, B i = B j)
      have hGoodB_card : GoodB.card ≤ F.card ^ s := by
        -- Map `B ∈ GoodB` injectively to its values on the `s` blocks `C ∈ P`
        let toBlock (B : Fin t → Finset α) : P → Finset α := fun C =>
          B ((mem_finPartitions.mp hPpart).1 C.1 C.2).choose
        have htoBlock_inj : Set.InjOn toBlock GoodB := by
          intro B₁ hB₁ B₂ hB₂ heq
          have h1 := (Finset.mem_filter.mp hB₁).2
          have h2 := (Finset.mem_filter.mp hB₂).2
          funext i
          have hi : i ∈ P.biUnion id := by
            rw [(mem_finPartitions.mp hPpart).2.2]; exact Finset.mem_univ i
          rcases Finset.mem_biUnion.mp hi with ⟨C, hCP, hiC⟩
          let j := ((mem_finPartitions.mp hPpart).1 C hCP).choose
          have hjC : j ∈ C := ((mem_finPartitions.mp hPpart).1 C hCP).choose_spec
          have hBj : B₁ j = B₂ j := congrFun heq ⟨C, hCP⟩
          rw [h1 C hCP i hiC j hjC, h2 C hCP i hiC j hjC, hBj]
        have htoBlock_sub : GoodB.image toBlock ⊆ Fintype.piFinset (fun _ : P => F) := by
          intro f hf
          rcases Finset.mem_image.mp hf with ⟨B, hB, rfl⟩
          exact Fintype.mem_piFinset.mpr (fun C =>
            Fintype.mem_piFinset.mp (Finset.mem_filter.mp hB).1 _)
        calc GoodB.card
            = (GoodB.image toBlock).card := (Finset.card_image_of_injOn htoBlock_inj).symm
          _ ≤ (Fintype.piFinset (fun _ : P => F)).card := Finset.card_le_card htoBlock_sub
          _ = ∏ _C : P, F.card := Fintype.card_piFinset _
          _ = F.card ^ P.card := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
          _ = F.card ^ s := by rw [hPcard]
      let W_PB (B : Fin t → Finset α) := (W_P P).filter (fun w => w.1.1.2 = B)
      have hpartB : W_P P = GoodB.biUnion W_PB := by
        ext w
        simp only [W_PB, W_P, GoodB, Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨hw, hwP⟩
          have hBmem := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp
            (Finset.mem_filter.mp hw).1).1).1).2
          have hBconst := (Finset.mem_filter.mp hw).2.1
          rw [hwP] at hBconst
          exact ⟨w.1.1.2, ⟨hBmem, hBconst⟩, ⟨hw, hwP⟩, rfl⟩
        · rintro ⟨_, _, h, _⟩; exact h
      have hB_bound : ∀ B ∈ GoodB, (W_PB B).card ≤ k ^ t * L := by
        intro B hB
        have hBF : ∀ i, B i ∈ F := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hB).1
        let BoxX : Finset (Fin t → α) := Fintype.piFinset (fun i : Fin t => B i)
        have hBoxX_card : BoxX.card ≤ k ^ t := by
          calc BoxX.card = ∏ i : Fin t, (B i).card := Fintype.card_piFinset _
            _ ≤ ∏ _i : Fin t, k := Finset.prod_le_prod (fun i _ => hrank (B i) (hBF i))
            _ = k ^ t := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        let W_PBx (x : Fin t → α) := (W_PB B).filter (fun w => w.1.2 = x)
        have hpartX : W_PB B = BoxX.biUnion W_PBx := by
          ext w
          simp only [W_PBx, W_PB, W_P, BoxX, Finset.mem_biUnion, Finset.mem_filter,
            Fintype.mem_piFinset]
          constructor
          · rintro ⟨⟨hw, hwP⟩, hwB⟩
            have hxi := (Finset.mem_filter.mp hw).2.2.2.2.1
            rw [hwB] at hxi
            exact ⟨w.1.2, hxi, ⟨⟨hw, hwP⟩, hwB⟩, rfl⟩
          · rintro ⟨_, _, h, _⟩; exact h
        have hX_bound : ∀ x ∈ BoxX, (W_PBx x).card ≤ L := by
          intro x _
          by_cases hdeg : tupleDeg F (Finset.univ.image x) ≤ L
          · let projA (w : (((Finset (Finset (Fin t)) × (Fin t → Finset α)) × (Fin t → α)) × Finset α)) := w.2
            have hinj : Set.InjOn projA (W_PBx x) := by
              intro w₁ hw₁ w₂ hw₂ heq
              simp only [Finset.mem_coe, W_PBx, W_PB, W_P, Finset.mem_filter] at hw₁ hw₂
              dsimp only [projA] at heq
              exact Prod.ext (Prod.ext (Prod.ext (hw₁.1.1.2.trans hw₂.1.1.2.symm)
                (hw₁.1.2.trans hw₂.1.2.symm)) (hw₁.2.trans hw₂.2.symm)) heq
            have hsubA : (W_PBx x).image projA ⊆ F.filter (fun A => Finset.univ.image x ⊆ A) := by
              intro A hA
              rcases Finset.mem_image.mp hA with ⟨w, hw, rfl⟩
              simp only [W_PBx, W_PB, W_P, W, Finset.mem_filter, Finset.mem_product] at hw
              refine Finset.mem_filter.mpr ⟨hw.1.1.1.1.2, ?_⟩
              intro u hu
              rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
              rw [← hw.2]
              exact hw.1.1.1.2.2.2.2.2.1 i
            calc (W_PBx x).card
                = ((W_PBx x).image projA).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ (F.filter (fun A => Finset.univ.image x ⊆ A)).card := Finset.card_le_card hsubA
              _ = tupleDeg F (Finset.univ.image x) := rfl
              _ ≤ L := hdeg
          · have hemp : W_PBx x = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro w hw
              simp only [W_PBx, W_PB, W_P, W, Finset.mem_filter] at hw
              apply hdeg
              rw [← hw.2]; exact hw.1.1.1.2.2.2.2.2.2.2
            rw [hemp]; simp
        calc (W_PB B).card
            = (BoxX.biUnion W_PBx).card := by rw [hpartX]
          _ ≤ ∑ x ∈ BoxX, (W_PBx x).card := Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ BoxX, L := Finset.sum_le_sum hX_bound
          _ = BoxX.card * L := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ k ^ t * L := Nat.mul_le_mul_right L hBoxX_card
      calc (W_P P).card
          = (GoodB.biUnion W_PB).card := by rw [hpartB]
        _ ≤ ∑ B ∈ GoodB, (W_PB B).card := Finset.card_biUnion_le
        _ ≤ ∑ _B ∈ GoodB, (k ^ t * L) := Finset.sum_le_sum hB_bound
        _ = GoodB.card * (k ^ t * L) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ F.card ^ s * (k ^ t * L) := Nat.mul_le_mul_right _ hGoodB_card
    calc W.card
        = (AmbP.biUnion W_P).card := by rw [hpartP]
      _ ≤ ∑ P ∈ AmbP, (W_P P).card := Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ AmbP, (F.card ^ s * (k ^ t * L)) := Finset.sum_le_sum hP_bound
      _ = (finPartitionsOfCard t s).card * (F.card ^ s * (k ^ t * L)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (finPartitionsOfCard t s).card * L * F.card ^ s * k ^ t := by ring
  exact hlb.trans hub

/-! ### Part 3: Clean subfamily compression for recurring `t`-tuples -/

/-- If `S' ⊆ F` avoids `markedStep t s L F` for all `1 ≤ s ≤ t`, then `|S'| ≤ (r - 1) * Sr`. -/
lemma card_clean_tuples_le {r t L w Sr : ℕ} {F S' : Finset (Finset α)}
    (ht : 2 ≤ t) (hS'F : S' ⊆ F) (hsf : SunflowerFree r F)
    (hclique : ∀ A ∈ F, ∀ C ⊆ A,
      (∀ T ⊆ C, T.card = t → L < tupleDeg F T) → C.card ≤ w)
    (hSr : ∀ G : Finset (Finset (α ⊕ (Finset α × Fin w))),
      Uniform w G → SunflowerFree r G → G.card ≤ Sr)
    (hno : ∀ s ∈ Finset.Icc 1 t, ∀ Q ∈ markedStep t s L F, ¬ Q ⊆ S') :
    S'.card ≤ (r - 1) * Sr := by
  classical
  let sig (A : Finset α) : Finset α := A.filter (fun x => 2 ≤ (S'.filter (fun B => x ∈ B)).card)
  -- Property 1: `sig` preserves all pairwise intersections of distinct sets in `S'`
  have hsig_inter : ∀ A ∈ S', ∀ B ∈ S', A ≠ B → sig A ∩ sig B = A ∩ B := by
    intro A hA B hB hAB
    ext x
    simp only [sig, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hxA, _⟩, ⟨hxB, _⟩⟩; exact ⟨hxA, hxB⟩
    · rintro ⟨hxA, hxB⟩
      have hpair : ({A, B} : Finset (Finset α)) ⊆ S'.filter (fun D => x ∈ D) := by
        intro D hD
        simp only [Finset.mem_insert, Finset.mem_singleton] at hD
        rcases hD with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hA, hxA⟩
        · exact Finset.mem_filter.mpr ⟨hB, hxB⟩
      have h2 : 2 ≤ (S'.filter (fun D => x ∈ D)).card := by
        calc 2 = ({A, B} : Finset (Finset α)).card := (Finset.card_pair hAB).symm
          _ ≤ (S'.filter (fun D => x ∈ D)).card := Finset.card_le_card hpair
      exact ⟨⟨hxA, h2⟩, ⟨hxB, h2⟩⟩
  -- Property 2: every signature has size at most `w`
  have hsig_card : ∀ A ∈ S', (sig A).card ≤ w := by
    intro A hA
    apply hclique A (hS'F hA) (sig A) (Finset.filter_subset _ _)
    intro T hTsig hTcard
    by_contra hle
    push Not at hle
    have hTA : T ⊆ A := hTsig.trans (Finset.filter_subset _ _)
    -- For each `x ∈ T`, pick a witness `ψ x ∈ S' \ {A}` containing `x`
    have hex : ∀ x : α, x ∈ T → ∃ B ∈ S', B ≠ A ∧ x ∈ B := by
      intro x hxT
      have hxsig := hTsig hxT
      have hxA : x ∈ A := (Finset.mem_filter.mp hxsig).1
      have hdeg2 : 2 ≤ (S'.filter (fun B => x ∈ B)).card := (Finset.mem_filter.mp hxsig).2
      have hAx : A ∈ S'.filter (fun B => x ∈ B) := Finset.mem_filter.mpr ⟨hA, hxA⟩
      have hne : ((S'.filter (fun B => x ∈ B)).erase A).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem hAx]; omega
      obtain ⟨B, hB⟩ := hne
      simp only [Finset.mem_erase, Finset.mem_filter] at hB
      exact ⟨B, hB.2.1, hB.1, hB.2.2⟩
    let ψ (x : α) : Finset α := if h : x ∈ T then (hex x h).choose else ∅
    have hψ_mem : ∀ x ∈ T, ψ x ∈ S' ∧ ψ x ≠ A ∧ x ∈ ψ x := fun x hx => by
      simp only [ψ, hx, ↓reduceDIte]; exact (hex x hx).choose_spec
    let Wset := T.image ψ
    let Q := insert A Wset
    have hAnotW : A ∉ Wset := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hxT, hEq⟩
      exact (hψ_mem x hxT).2.1 hEq
    have hs1 : 1 ≤ Wset.card := by
      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      exact Finset.card_pos.mpr ⟨ψ x0, Finset.mem_image_of_mem ψ hx0⟩
    have hst : Wset.card ≤ t := (Finset.card_image_le).trans (by omega)
    have hQsubS' : Q ⊆ S' := by
      intro D hD
      rcases Finset.mem_insert.mp hD with rfl | hDW
      · exact hA
      · rcases Finset.mem_image.mp hDW with ⟨x, hxT, rfl⟩
        exact (hψ_mem x hxT).1
    have hQcard : Q.card = Wset.card + 1 := Finset.card_insert_of_notMem hAnotW
    have hQmem : Q ∈ markedStep t Wset.card L F := by
      rw [mem_markedStep]
      refine ⟨⟨hQsubS'.trans hS'F, hQcard⟩, A, Finset.mem_insert_self A Wset, T, hTA, hTcard, hle,
        ψ, ?_, fun x hx => (hψ_mem x hx).2.2⟩
      rw [Finset.erase_insert hAnotW]
    exact hno Wset.card (Finset.mem_Icc.mpr ⟨hs1, hst⟩) Q hQmem hQsubS'
  -- Property 3: each distinct signature has at most `r - 1` preimages in `S'`
  let Img := S'.image sig
  have hfiber : ∀ U ∈ Img, (S'.filter (fun A => sig A = U)).card ≤ r - 1 := by
    intro U _
    by_contra hlt
    have hge : r ≤ (S'.filter (fun A => sig A = U)).card := by omega
    obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hge
    apply hsf R (hRsub.trans ((Finset.filter_subset _ _).trans hS'F)) hRcard
    refine ⟨U, fun A hA B hB hAB => ?_⟩
    have hA' := Finset.mem_filter.mp (hRsub hA)
    have hB' := Finset.mem_filter.mp (hRsub hB)
    rw [← hsig_inter A hA'.1 B hB'.1 hAB, hA'.2, hB'.2, Finset.inter_self]
  -- Property 4: `|Img| ≤ Sr` via private padding
  have hImg_le : Img.card ≤ Sr := by
    let G := Img.image (padSet w)
    have hGcard : G.card = Img.card :=
      Finset.card_image_of_injective Img (padSet_injective w)
    have hGunif : Uniform w G := by
      intro P hP
      rcases Finset.mem_image.mp hP with ⟨U, hU, rfl⟩
      rcases Finset.mem_image.mp hU with ⟨A, hAS', rfl⟩
      exact card_padSet (hsig_card A hAS')
    have hGsf : SunflowerFree r G := by
      intro P hPG hPcard ⟨K, hK⟩
      let R := Img.filter (fun U => padSet w U ∈ P)
      have hPR : R.image (padSet w) = P := by
        ext X
        simp only [R, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨U, ⟨_, hUP⟩, rfl⟩; exact hUP
        · intro hXP
          rcases Finset.mem_image.mp (hPG hXP) with ⟨U, hUImg, rfl⟩
          exact ⟨U, ⟨hUImg, hXP⟩, rfl⟩
      have hRcard : R.card = r := by
        rw [← hPcard, ← hPR, Finset.card_image_of_injective R (padSet_injective w)]
      have hex : ∀ U : Finset α, U ∈ R → ∃ A ∈ S', sig A = U := fun U hU =>
        Finset.mem_image.mp (Finset.mem_filter.mp hU).1
      let f (U : Finset α) : Finset α := if h : U ∈ R then (hex U h).choose else ∅
      have hf_mem : ∀ U ∈ R, f U ∈ S' := fun U hU => by
        simp only [f, hU, ↓reduceDIte]; exact (hex U hU).choose_spec.1
      have hf_sig : ∀ U ∈ R, sig (f U) = U := fun U hU => by
        simp only [f, hU, ↓reduceDIte]; exact (hex U hU).choose_spec.2
      have hf_inj : Set.InjOn f R := by
        intro U₁ hU₁ U₂ hU₂ heq
        rw [← hf_sig U₁ hU₁, ← hf_sig U₂ hU₂, heq]
      let Q := R.image f
      have hQsub : Q ⊆ F := by
        intro A hA
        rcases Finset.mem_image.mp hA with ⟨U, hUR, rfl⟩
        exact hS'F (hf_mem U hUR)
      have hQcard : Q.card = r := by
        rw [← hRcard]; exact Finset.card_image_of_injOn hf_inj
      let K0 : Finset α := (F.biUnion id).filter (fun x => Sum.inl x ∈ K)
      apply hsf Q hQsub hQcard
      refine ⟨K0, fun A₁ hA₁ A₂ hA₂ hAne => ?_⟩
      rcases Finset.mem_image.mp hA₁ with ⟨U₁, hU₁, rfl⟩
      rcases Finset.mem_image.mp hA₂ with ⟨U₂, hU₂, rfl⟩
      have hUne : U₁ ≠ U₂ := fun h => hAne (by rw [h])
      have hP1 : padSet w U₁ ∈ P := (Finset.mem_filter.mp hU₁).2
      have hP2 : padSet w U₂ ∈ P := (Finset.mem_filter.mp hU₂).2
      have hPne : padSet w U₁ ≠ padSet w U₂ := fun h => hUne (padSet_injective w h)
      have hinterK : (U₁ ∩ U₂).image Sum.inl = K := by
        rw [← padSet_inter_of_ne hUne]
        exact hK (padSet w U₁) hP1 (padSet w U₂) hP2 hPne
      have hfinter : f U₁ ∩ f U₂ = U₁ ∩ U₂ := by
        rw [← hsig_inter (f U₁) (hf_mem U₁ hU₁) (f U₂) (hf_mem U₂ hU₂) hAne,
          hf_sig U₁ hU₁, hf_sig U₂ hU₂]
      rw [hfinter]
      ext x
      simp only [K0, Finset.mem_filter, Finset.mem_biUnion, id_eq]
      constructor
      · intro hx
        refine ⟨⟨f U₁, hS'F (hf_mem U₁ hU₁), ?_⟩, ?_⟩
        · have hx1 : x ∈ U₁ := (Finset.mem_inter.mp hx).1
          rw [← hf_sig U₁ hU₁] at hx1
          exact (Finset.mem_filter.mp hx1).1
        · rw [← hinterK]; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
      · rintro ⟨_, hxK⟩
        rw [← hinterK] at hxK
        rcases Finset.mem_image.mp hxK with ⟨y, hy, hyx⟩
        cases hyx; exact hy
    rw [← hGcard]
    exact hSr G hGunif hGsf
  have hpart : S'.card = ∑ U ∈ Img, (S'.filter (fun A => sig A = U)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (fun A hA => Finset.mem_image_of_mem sig hA)]
  calc S'.card
      = ∑ U ∈ Img, (S'.filter (fun A => sig A = U)).card := hpart
    _ ≤ ∑ _U ∈ Img, (r - 1) := Finset.sum_le_sum hfiber
    _ = Img.card * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Sr * (r - 1) := Nat.mul_le_mul_right (r - 1) hImg_le
    _ = (r - 1) * Sr := Nat.mul_comm _ _

/-! ### Part 4: Main Theorems for Recurring `t`-Tuple Cliques -/

/-- **Sharp Cap-Free Recurring `t`-Tuple Clique Bound (Bell-number form):**
For every `r ≥ 3`, `t ≥ 2`, `k ≥ 1`, `L ≥ 1`, if every subset `C ⊆ A` (`A ∈ F`) whose `t`-subsets
all have codegree `> L` satisfies `|C| ≤ w`, and `Sr` bounds `w`-uniform `r`-sunflower-free
families, then
$$|F| \le L k^t \left(\frac{t!}{t! - 1} (r - 1) S_r + \frac{B(t) - 1}{t! - 1}\right)^t.$$ -/
theorem card_le_recurring_tuples_sharp {r t k L w Sr : ℕ} {F : Finset (Finset α)}
    (hr : 3 ≤ r) (ht : 2 ≤ t) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hsf : SunflowerFree r F) (hrank : RankLe k F)
    (hclique : ∀ A ∈ F, ∀ C ⊆ A,
      (∀ T ⊆ C, T.card = t → L < tupleDeg F T) → C.card ≤ w)
    (hSr : ∀ G : Finset (Finset (α ⊕ (Finset α × Fin w))),
      Uniform w G → SunflowerFree r G → G.card ≤ Sr) :
    (F.card : ℝ) ≤ (L : ℝ) * (k : ℝ) ^ t *
      (((t.factorial : ℝ) / ((t.factorial : ℝ) - 1) * ((r - 1 : ℕ) : ℝ) * (Sr : ℝ) +
        (((finPartitions t).card - 1 : ℕ) : ℝ) / ((t.factorial : ℝ) - 1)) ^ t) := by
  classical
  have hSr1 : 1 ≤ Sr := one_le_Sr hr hSr
  have htfact2 : 2 ≤ t.factorial := by
    calc 2 = (2 : ℕ).factorial := by decide
      _ ≤ t.factorial := Nat.factorial_le ht
  have htfact_gt1 : (1 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast (by omega : 1 < t.factorial)
  have htfact_sub_pos : (0 : ℝ) < (t.factorial : ℝ) - 1 := sub_pos.mpr htfact_gt1
  have htfact_pos : (0 : ℝ) < (t.factorial : ℝ) := by linarith
  set Bbase : ℝ := (t.factorial : ℝ) / ((t.factorial : ℝ) - 1) * ((r - 1 : ℕ) : ℝ) * (Sr : ℝ) +
      (((finPartitions t).card - 1 : ℕ) : ℝ) / ((t.factorial : ℝ) - 1)
  have hBbase_ge2 : (2 : ℝ) ≤ Bbase := by
    have hfrac1 : (1 : ℝ) ≤ (t.factorial : ℝ) / ((t.factorial : ℝ) - 1) := by
      rw [one_le_div htfact_sub_pos]; linarith
    have hr2 : (2 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ r - 1)
    have hSrR : (1 : ℝ) ≤ (Sr : ℝ) := by exact_mod_cast hSr1
    have hrem : (0 : ℝ) ≤ (((finPartitions t).card - 1 : ℕ) : ℝ) / ((t.factorial : ℝ) - 1) := by
      positivity
    have h12 : (2 : ℝ) ≤ (t.factorial : ℝ) / ((t.factorial : ℝ) - 1) * ((r - 1 : ℕ) : ℝ) := by
      nlinarith
    have h123 : (2 : ℝ) ≤
        (t.factorial : ℝ) / ((t.factorial : ℝ) - 1) * ((r - 1 : ℕ) : ℝ) * (Sr : ℝ) := by
      nlinarith
    dsimp only [Bbase]; linarith
  -- Trivial case: `F.card ≤ L * k^t`
  by_cases hsmall : F.card ≤ L * k ^ t
  · have hF_le : (F.card : ℝ) ≤ (L : ℝ) * (k : ℝ) ^ t := by exact_mod_cast hsmall
    have hpow1 : (1 : ℝ) ≤ Bbase ^ t := one_le_pow₀ (by linarith)
    have hLk_nn : (0 : ℝ) ≤ (L : ℝ) * (k : ℝ) ^ t := by positivity
    nlinarith
  -- Nontrivial case: `L * k^t < F.card`
  push Not at hsmall
  have hN1 : 1 ≤ F.card := by
    have : 1 ≤ L * k ^ t := Nat.mul_pos hL (Nat.pow_pos hk)
    omega
  set N : ℝ := (F.card : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr hN1
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hNgt : (L : ℝ) * (k : ℝ) ^ t < N := by dsimp only [N]; exact_mod_cast hsmall
  -- Choose sampling probability `p = 1 / (k * (L * N^(t-1))^(1/t))`
  set D : ℝ := (L : ℝ) * N ^ (t - 1)
  have hDpos : 0 < D := by positivity
  set rootD : ℝ := D ^ ((1 : ℝ) / (t : ℝ))
  have hrootD_pos : 0 < rootD := Real.rpow_pos_of_pos hDpos _
  have hrootD_pow : rootD ^ t = D := by
    dsimp only [rootD]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hDpos)]
    have htne : (t : ℝ) ≠ 0 := by positivity
    rw [one_div_mul_cancel htne, Real.rpow_one]
  set p : ℝ := 1 / ((k : ℝ) * rootD)
  have hp_pos : 0 < p := by positivity
  have hp_pow_eq : p ^ t * (L : ℝ) * N ^ (t - 1) * (k : ℝ) ^ t = 1 := by
    have hpt : p ^ t = 1 / ((k : ℝ) ^ t * D) := by
      dsimp only [p]
      rw [div_pow, one_pow, mul_pow, hrootD_pow]
    rw [hpt]
    dsimp only [D]
    have hkne : (k : ℝ) ^ t ≠ 0 := by positivity
    have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
    have hNne : N ^ (t - 1) ≠ 0 := by positivity
    field_simp [hkne, hLne, hNne]
  have hpN_pow : (p * N) ^ t = N / ((L : ℝ) * (k : ℝ) ^ t) := by
    rw [mul_pow]
    have hNt : N ^ t = N ^ (t - 1) * N := by
      have : t = (t - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    have hpt : p ^ t = 1 / ((L : ℝ) * N ^ (t - 1) * (k : ℝ) ^ t) := by
      have hden : (L : ℝ) * N ^ (t - 1) * (k : ℝ) ^ t ≠ 0 := by positivity
      exact eq_div_of_mul_eq hden (by linarith [hp_pow_eq])
    rw [hpt, hNt]
    have hkne : (k : ℝ) ^ t ≠ 0 := by positivity
    have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
    have hNne : N ^ (t - 1) ≠ 0 := by positivity
    field_simp [hkne, hLne, hNne]
  have hpN_gt1 : 1 < p * N := by
    by_contra hle1
    push Not at hle1
    have hpow_le : (p * N) ^ t ≤ 1 := pow_le_one₀ (by positivity) hle1
    rw [hpN_pow] at hpow_le
    have hgt1 : 1 < N / ((L : ℝ) * (k : ℝ) ^ t) := (one_lt_div (by positivity)).mpr hNgt
    linarith
  have hp_le1 : p ≤ 1 := by
    have hD_ge1 : 1 ≤ D := by
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have hN1R : (1 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hN1
      have hNp1 : (1 : ℝ) ≤ N ^ (t - 1) := one_le_pow₀ hN1R
      dsimp only [D]; nlinarith
    have hroot_ge1 : 1 ≤ rootD := Real.one_le_rpow hD_ge1 (by positivity)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only [p]
    rw [div_le_one (by positivity)]
    nlinarith
  -- Define score over all obstruction sizes `s ∈ Icc 1 t`
  let score (S : Finset (Finset α)) : ℝ :=
    (S.card : ℝ) - ∑ s ∈ Finset.Icc 1 t, (((markedStep t s L F).filter (fun Q => Q ⊆ S)).card : ℝ)
  have hEMs : ∀ s ∈ Finset.Icc 1 t,
      ∑ S ∈ F.powerset, bernoulliWeight p F S *
        (((markedStep t s L F).filter (fun Q => Q ⊆ S)).card : ℝ) =
      p ^ (s + 1) * ((markedStep t s L F).card : ℝ) := by
    intro s _
    have h1 : ∀ S ∈ F.powerset,
        bernoulliWeight p F S * (((markedStep t s L F).filter (fun Q => Q ⊆ S)).card : ℝ) =
          ∑ Q ∈ markedStep t s L F, if Q ⊆ S then bernoulliWeight p F S else 0 := by
      intro S _
      have hc : (((markedStep t s L F).filter (fun Q => Q ⊆ S)).card : ℝ) =
          ∑ Q ∈ markedStep t s L F, if Q ⊆ S then (1 : ℝ) else 0 := by rw [Finset.sum_boole]
      rw [hc, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro Q _; split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have hpt : ∀ Q ∈ markedStep t s L F,
        (∑ S ∈ F.powerset, if Q ⊆ S then bernoulliWeight p F S else 0) = p ^ (s + 1) := by
      intro Q hQ
      have hQ' := (mem_markedStep.mp hQ).1
      rw [sum_bernoulliWeight_superset p hQ'.1, hQ'.2]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hEscore : ∑ S ∈ F.powerset, bernoulliWeight p F S * score S =
      p * N - ∑ s ∈ Finset.Icc 1 t, p ^ (s + 1) * ((markedStep t s L F).card : ℝ) := by
    have hpt : ∀ S ∈ F.powerset, bernoulliWeight p F S * score S =
        bernoulliWeight p F S * (S.card : ℝ) -
        ∑ s ∈ Finset.Icc 1 t, bernoulliWeight p F S *
          (((markedStep t s L F).filter (fun Q => Q ⊆ S)).card : ℝ) := by
      intro S _; dsimp only [score]; rw [mul_sub, Finset.mul_sum]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, sum_bernoulliWeight_card, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl hEMs
  -- Bound each obstruction term `p^(s+1) * |M_{s+1}|`
  have hterm_top : p ^ (t + 1) * ((markedStep t t L F).card : ℝ) ≤ (1 / (t.factorial : ℝ)) * (p * N) := by
    have hcnt := factorial_mul_card_markedStep_le (t := t) (s := t) (L := L) (by omega) hrank
    rw [card_finPartitionsOfCard_self t, one_mul] at hcnt
    have hcntR : (t.factorial : ℝ) * ((markedStep t t L F).card : ℝ) ≤
        (L : ℝ) * N ^ t * (k : ℝ) ^ t := by
      change (t.factorial : ℝ) * ((markedStep t t L F).card : ℝ) ≤
        (L : ℝ) * (F.card : ℝ) ^ t * (k : ℝ) ^ t
      exact_mod_cast hcnt
    have hdiv : ((markedStep t t L F).card : ℝ) ≤ (L : ℝ) * N ^ t * (k : ℝ) ^ t / (t.factorial : ℝ) :=
      (le_div_iff₀' htfact_pos).mpr hcntR
    have hmul := mul_le_mul_of_nonneg_left hdiv (pow_nonneg (le_of_lt hp_pos) (t + 1))
    have hid : p ^ (t + 1) * ((L : ℝ) * N ^ t * (k : ℝ) ^ t / (t.factorial : ℝ)) =
        (1 / (t.factorial : ℝ)) * (p * N) := by
      have hNt : N ^ t = N ^ (t - 1) * N := by
        have : t = (t - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      rw [pow_succ, hNt]
      calc p ^ t * p * ((L : ℝ) * (N ^ (t - 1) * N) * (k : ℝ) ^ t / (t.factorial : ℝ))
          = (p ^ t * (L : ℝ) * N ^ (t - 1) * (k : ℝ) ^ t) * ((1 / (t.factorial : ℝ)) * (p * N)) := by
            ring
        _ = (1 / (t.factorial : ℝ)) * (p * N) := by rw [hp_pow_eq, one_mul]
    linarith
  have hterm_low : ∀ s ∈ Finset.Icc 1 (t - 1),
      p ^ (s + 1) * ((markedStep t s L F).card : ℝ) ≤
      ((finPartitionsOfCard t s).card : ℝ) / (t.factorial : ℝ) := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hst1 : s ≤ t - 1 := (Finset.mem_Icc.mp hs).2
    have hcnt := factorial_mul_card_markedStep_le (t := t) (s := s) (L := L) hs1 hrank
    have hcntR : (t.factorial : ℝ) * ((markedStep t s L F).card : ℝ) ≤
        ((finPartitionsOfCard t s).card : ℝ) * (L : ℝ) * N ^ s * (k : ℝ) ^ t := by
      change (t.factorial : ℝ) * ((markedStep t s L F).card : ℝ) ≤
        ((finPartitionsOfCard t s).card : ℝ) * (L : ℝ) * (F.card : ℝ) ^ s * (k : ℝ) ^ t
      exact_mod_cast hcnt
    have hdiv : ((markedStep t s L F).card : ℝ) ≤
        ((finPartitionsOfCard t s).card : ℝ) * (L : ℝ) * N ^ s * (k : ℝ) ^ t / (t.factorial : ℝ) :=
      (le_div_iff₀' htfact_pos).mpr hcntR
    have hmul := mul_le_mul_of_nonneg_left hdiv (pow_nonneg (le_of_lt hp_pos) (s + 1))
    -- Show `p^(s+1) * L * N^s * k^t ≤ 1` via multiplication by `(p * N)^(t - 1 - s) ≥ 1`
    have hprod_le1 : p ^ (s + 1) * (L : ℝ) * N ^ s * (k : ℝ) ^ t ≤ 1 := by
      set m := t - 1 - s
      have hm_ge1 : (1 : ℝ) ≤ (p * N) ^ m := one_le_pow₀ (le_of_lt hpN_gt1)
      have hexp1 : s + 1 + m = t := by omega
      have hexp2 : s + m = t - 1 := by omega
      have hid : (p ^ (s + 1) * (L : ℝ) * N ^ s * (k : ℝ) ^ t) * (p * N) ^ m = 1 := by
        rw [mul_pow]
        calc p ^ (s + 1) * (L : ℝ) * N ^ s * (k : ℝ) ^ t * (p ^ m * N ^ m)
            = (p ^ (s + 1) * p ^ m) * (L : ℝ) * (N ^ s * N ^ m) * (k : ℝ) ^ t := by ring
          _ = p ^ (s + 1 + m) * (L : ℝ) * N ^ (s + m) * (k : ℝ) ^ t := by rw [← pow_add, ← pow_add]
          _ = p ^ t * (L : ℝ) * N ^ (t - 1) * (k : ℝ) ^ t := by rw [hexp1, hexp2]
          _ = 1 := hp_pow_eq
      have hnn : 0 ≤ p ^ (s + 1) * (L : ℝ) * N ^ s * (k : ℝ) ^ t := by positivity
      nlinarith
    calc p ^ (s + 1) * ((markedStep t s L F).card : ℝ)
        ≤ p ^ (s + 1) * (((finPartitionsOfCard t s).card : ℝ) * (L : ℝ) * N ^ s * (k : ℝ) ^ t /
            (t.factorial : ℝ)) := hmul
      _ = (((finPartitionsOfCard t s).card : ℝ) / (t.factorial : ℝ)) *
            (p ^ (s + 1) * (L : ℝ) * N ^ s * (k : ℝ) ^ t) := by ring
      _ ≤ (((finPartitionsOfCard t s).card : ℝ) / (t.factorial : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hprod_le1 (by positivity)
      _ = ((finPartitionsOfCard t s).card : ℝ) / (t.factorial : ℝ) := mul_one _
  have hsum_low :
      ∑ s ∈ Finset.Icc 1 (t - 1), p ^ (s + 1) * ((markedStep t s L F).card : ℝ) ≤
      (((finPartitions t).card - 1 : ℕ) : ℝ) / (t.factorial : ℝ) := by
    calc ∑ s ∈ Finset.Icc 1 (t - 1), p ^ (s + 1) * ((markedStep t s L F).card : ℝ)
        ≤ ∑ s ∈ Finset.Icc 1 (t - 1), ((finPartitionsOfCard t s).card : ℝ) / (t.factorial : ℝ) :=
          Finset.sum_le_sum hterm_low
      _ = (∑ s ∈ Finset.Icc 1 (t - 1), ((finPartitionsOfCard t s).card : ℝ)) / (t.factorial : ℝ) := by
          rw [← Finset.sum_div]
      _ = (((finPartitions t).card - 1 : ℕ) : ℝ) / (t.factorial : ℝ) := by
          congr 1
          have hsum_nat := sum_card_finPartitionsOfCard_lt ht
          exact_mod_cast hsum_nat
  have hIcc_split : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have ht_notmem : t ∉ Finset.Icc 1 (t - 1) := by simp only [Finset.mem_Icc]; omega
  set target : ℝ :=
    (1 - 1 / (t.factorial : ℝ)) * (p * N) -
      (((finPartitions t).card - 1 : ℕ) : ℝ) / (t.factorial : ℝ)
  have hE_lb : target ≤ ∑ S ∈ F.powerset, bernoulliWeight p F S * score S := by
    rw [hEscore, hIcc_split, Finset.sum_insert ht_notmem]
    dsimp only [target]
    linarith
  -- Pick `S ⊆ F` with `score S ≥ target`
  have hexS : ∃ S ∈ F.powerset, target ≤ score S := by
    by_contra hall
    push Not at hall
    have hlt : ∑ S ∈ F.powerset, bernoulliWeight p F S * score S <
        ∑ S ∈ F.powerset, bernoulliWeight p F S * target := by
      have hpos_sum : (∑ _S ∈ F.powerset, (0 : ℝ)) < ∑ S ∈ F.powerset, bernoulliWeight p F S := by
        rw [sum_bernoulliWeight_eq_one]; simp
      obtain ⟨S₀, hS₀, hwS₀⟩ := Finset.exists_lt_of_sum_lt hpos_sum
      apply Finset.sum_lt_sum
      · intro S hS
        exact mul_le_mul_of_nonneg_left (le_of_lt (hall S hS))
          (bernoulliWeight_nonneg (le_of_lt hp_pos) hp_le1 F S)
      · exact ⟨S₀, hS₀, mul_lt_mul_of_pos_left (hall S₀ hS₀) hwS₀⟩
    rw [← Finset.sum_mul, sum_bernoulliWeight_eq_one, one_mul] at hlt
    linarith
  obtain ⟨S, hSpow, hSscore⟩ := hexS
  have hSF : S ⊆ F := Finset.mem_powerset.mp hSpow
  -- Delete one representative from every surviving obstruction `Q ∈ ⋃_{s=1}^t M_{s+1}` with `Q ⊆ S`
  let Bad := (Finset.Icc 1 t).biUnion (fun s => (markedStep t s L F).filter (fun Q => Q ⊆ S))
  have hBad_ne : ∀ Q ∈ Bad, Q.Nonempty := by
    intro Q hQ
    rcases Finset.mem_biUnion.mp hQ with ⟨s, hs, hQs⟩
    have hQcard := (mem_markedStep.mp (Finset.mem_filter.mp hQs).1).1.2
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    exact Finset.card_pos.mp (by omega)
  let rep (Q : Finset (Finset α)) : Finset α := if h : Q.Nonempty then h.choose else ∅
  have hrep_mem : ∀ Q ∈ Bad, rep Q ∈ Q := fun Q hQ => by
    simp only [rep, hBad_ne Q hQ, ↓reduceDIte]; exact (hBad_ne Q hQ).choose_spec
  let Dset := Bad.image rep
  let S' := S \ Dset
  have hS'sub : S' ⊆ S := Finset.sdiff_subset
  have hno : ∀ s ∈ Finset.Icc 1 t, ∀ Q ∈ markedStep t s L F, ¬ Q ⊆ S' := by
    intro s hs Q hQ hQS'
    have hQBad : Q ∈ Bad :=
      Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hQ, hQS'.trans hS'sub⟩⟩
    have hrm : rep Q ∈ S' := hQS' (hrep_mem Q hQBad)
    exact (Finset.mem_sdiff.mp hrm).2 (Finset.mem_image_of_mem rep hQBad)
  have hS'card_lb : score S ≤ (S'.card : ℝ) := by
    have hD_le : Dset.card ≤ ∑ s ∈ Finset.Icc 1 t, ((markedStep t s L F).filter (fun Q => Q ⊆ S)).card :=
      Finset.card_image_le.trans Finset.card_biUnion_le
    have hcard_sdiff : S.card ≤ S'.card + Dset.card := by
      have h1 : S.card - Dset.card ≤ S'.card := by
        dsimp only [S']
        rw [Finset.card_sdiff]
        have : (Dset ∩ S).card ≤ Dset.card := Finset.card_le_card Finset.inter_subset_left
        omega
      omega
    have hcard_R : (S.card : ℝ) ≤ (S'.card : ℝ) + (Dset.card : ℝ) := by exact_mod_cast hcard_sdiff
    have hD_R : (Dset.card : ℝ) ≤
        ∑ s ∈ Finset.Icc 1 t, (((markedStep t s L F).filter (fun Q => Q ⊆ S)).card : ℝ) := by
      exact_mod_cast hD_le
    dsimp only [score]; linarith
  have hclean := card_clean_tuples_le ht (hS'sub.trans hSF) hsf hclique hSr hno
  have hcleanR : (S'.card : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * (Sr : ℝ) := by exact_mod_cast hclean
  -- Rearrange `(1 - 1/t!) * (p * N) ≤ (r - 1) * Sr + (B(t) - 1) / t!`, then raise to power `t`
  have hpN_le : p * N ≤ Bbase := by
    have h1 : (1 - 1 / (t.factorial : ℝ)) * (p * N) ≤
        ((r - 1 : ℕ) : ℝ) * (Sr : ℝ) + (((finPartitions t).card - 1 : ℕ) : ℝ) / (t.factorial : ℝ) := by
      dsimp only [target] at hSscore
      linarith
    have hcoeff : 1 - 1 / (t.factorial : ℝ) = ((t.factorial : ℝ) - 1) / (t.factorial : ℝ) := by
      field_simp [ne_of_gt htfact_pos]
    rw [hcoeff] at h1
    have hmul := mul_le_mul_of_nonneg_left h1
      (show (0 : ℝ) ≤ (t.factorial : ℝ) / ((t.factorial : ℝ) - 1) by positivity)
    have hlhs : (t.factorial : ℝ) / ((t.factorial : ℝ) - 1) *
        (((t.factorial : ℝ) - 1) / (t.factorial : ℝ) * (p * N)) = p * N := by
      field_simp [ne_of_gt htfact_pos, ne_of_gt htfact_sub_pos]
    have hrhs : (t.factorial : ℝ) / ((t.factorial : ℝ) - 1) *
        (((r - 1 : ℕ) : ℝ) * (Sr : ℝ) + (((finPartitions t).card - 1 : ℕ) : ℝ) / (t.factorial : ℝ)) =
        Bbase := by
      dsimp only [Bbase]
      field_simp [ne_of_gt htfact_pos, ne_of_gt htfact_sub_pos]
    linarith
  have hpow := pow_le_pow_left₀ (by positivity) hpN_le t
  rw [hpN_pow] at hpow
  exact (div_le_iff₀ (by positivity)).mp hpow |> fun h => by
    change N ≤ (L : ℝ) * (k : ℝ) ^ t * Bbase ^ t
    linarith

/-- **Clean Real Form of the Recurring `t`-Tuple Bound:**
Using `B(t) ≤ t!`, replaces `(B(t) - 1) / (t! - 1)` by `1`:
$$|F| \le L k^t \left(\frac{t!}{t! - 1} (r - 1) S_r + 1\right)^t.$$ -/
theorem card_le_recurring_tuples {r t k L w Sr : ℕ} {F : Finset (Finset α)}
    (hr : 3 ≤ r) (ht : 2 ≤ t) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hsf : SunflowerFree r F) (hrank : RankLe k F)
    (hclique : ∀ A ∈ F, ∀ C ⊆ A,
      (∀ T ⊆ C, T.card = t → L < tupleDeg F T) → C.card ≤ w)
    (hSr : ∀ G : Finset (Finset (α ⊕ (Finset α × Fin w))),
      Uniform w G → SunflowerFree r G → G.card ≤ Sr) :
    (F.card : ℝ) ≤ (L : ℝ) * (k : ℝ) ^ t *
      (((t.factorial : ℝ) / ((t.factorial : ℝ) - 1) * ((r - 1 : ℕ) : ℝ) * (Sr : ℝ) + 1) ^ t) := by
  have h := card_le_recurring_tuples_sharp hr ht hk hL hsf hrank hclique hSr
  have htfact2 : 2 ≤ t.factorial := by
    calc 2 = (2 : ℕ).factorial := by decide
      _ ≤ t.factorial := Nat.factorial_le ht
  have htfact_sub_pos : (0 : ℝ) < (t.factorial : ℝ) - 1 := by
    have : (1 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast (by omega : 1 < t.factorial)
    linarith
  have hBell : (finPartitions t).card ≤ t.factorial := card_finPartitions_le_factorial t
  have hfrac_le1 : (((finPartitions t).card - 1 : ℕ) : ℝ) / ((t.factorial : ℝ) - 1) ≤ 1 := by
    rw [div_le_one htfact_sub_pos]
    have hnat : (finPartitions t).card - 1 ≤ t.factorial - 1 := by omega
    have hcast : (((t.factorial - 1 : ℕ) : ℝ)) = (t.factorial : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ t.factorial)]; simp
    rw [← hcast]
    exact_mod_cast hnat
  have hbase : (t.factorial : ℝ) / ((t.factorial : ℝ) - 1) * ((r - 1 : ℕ) : ℝ) * (Sr : ℝ) +
      (((finPartitions t).card - 1 : ℕ) : ℝ) / ((t.factorial : ℝ) - 1) ≤
      (t.factorial : ℝ) / ((t.factorial : ℝ) - 1) * ((r - 1 : ℕ) : ℝ) * (Sr : ℝ) + 1 := by
    linarith
  have hpow := pow_le_pow_left₀ (by positivity) hbase t
  exact h.trans (mul_le_mul_of_nonneg_left hpow (by positivity))

/-- **Exact Natural-Number Corollary for Recurring `t`-Tuples:**
Since `t! / (t! - 1) ≤ 2` for all `t ≥ 2`,
$$|F| \le L k^t \bigl(2 (r - 1) S_r + 1\bigr)^t.$$ -/
theorem card_le_recurring_tuples_nat {r t k L w Sr : ℕ} {F : Finset (Finset α)}
    (hr : 3 ≤ r) (ht : 2 ≤ t) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hsf : SunflowerFree r F) (hrank : RankLe k F)
    (hclique : ∀ A ∈ F, ∀ C ⊆ A,
      (∀ T ⊆ C, T.card = t → L < tupleDeg F T) → C.card ≤ w)
    (hSr : ∀ G : Finset (Finset (α ⊕ (Finset α × Fin w))),
      Uniform w G → SunflowerFree r G → G.card ≤ Sr) :
    F.card ≤ L * k ^ t * (2 * (r - 1) * Sr + 1) ^ t := by
  have h := card_le_recurring_tuples hr ht hk hL hsf hrank hclique hSr
  have htfact2 : 2 ≤ t.factorial := by
    calc 2 = (2 : ℕ).factorial := by decide
      _ ≤ t.factorial := Nat.factorial_le ht
  have htfact_sub_pos : (0 : ℝ) < (t.factorial : ℝ) - 1 := by
    have : (1 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast (by omega : 1 < t.factorial)
    linarith
  have hratio_le2 : (t.factorial : ℝ) / ((t.factorial : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ htfact_sub_pos]
    have : (2 : ℝ) ≤ (t.factorial : ℝ) := by exact_mod_cast htfact2
    linarith
  have hbase : (t.factorial : ℝ) / ((t.factorial : ℝ) - 1) * ((r - 1 : ℕ) : ℝ) * (Sr : ℝ) + 1 ≤
      2 * ((r - 1 : ℕ) : ℝ) * (Sr : ℝ) + 1 := by
    have hnn : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * (Sr : ℝ) := by positivity
    nlinarith
  have hpow := pow_le_pow_left₀ (by positivity) hbase t
  have hreal := h.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  exact_mod_cast hreal

end SunflowerCrownJewels.RecurringTuples
