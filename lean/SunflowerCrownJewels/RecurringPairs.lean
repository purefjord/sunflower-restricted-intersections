import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import SunflowerCrownJewels.Basic

/-!
# Cap-Free Recurring-Pair Clique Bound (Equation 38)

Formalizes the cap-free recurring-pair bound from `papers/erdos20_research_record.pdf`
(pp. 55–56, Eq. (38)):

For fixed `r ≥ 3`, `k ≥ 1`, `L ≥ 1`, let `F` be an `r`-sunflower-free family of distinct
sets of size at most `k`. Suppose that inside every member `A ∈ F`, any subset `C ⊆ A`
whose distinct pairs all occur in strictly more than `L` members of `F` has size at most `wL`,
and let `Sr` bound the size of every `wL`-uniform `r`-sunflower-free family. Then
$$|F| \le 4 L k^2 \bigl((r - 1) S_r + \tfrac{1}{4}\bigr)^2$$
and when `L = 1` (the `1/4` term disappears because no two sets share an infrequent pair),
$$|F| \le 4 k^2 \bigl((r - 1) S_r\bigr)^2.$$
-/

namespace SunflowerCrownJewels.RecurringPairs

open Finset BigOperators

variable {α : Type*} [DecidableEq α]

/-! ### Part 1: Finite Bernoulli expectation on `F.powerset` -/

/-- Bernoulli product weight `p^|S| (1 - p)^(|F| - |S|)` for a subsample `S ⊆ F`. -/
def bernoulliWeight {β : Type*} (p : ℝ) (F S : Finset β) : ℝ :=
  p ^ S.card * (1 - p) ^ (F.card - S.card)

lemma bernoulliWeight_nonneg {β : Type*} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F S : Finset β) : 0 ≤ bernoulliWeight p F S :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

lemma sum_bernoulliWeight_eq_one {β : Type*} [DecidableEq β] (p : ℝ) (F : Finset β) :
    ∑ S ∈ F.powerset, bernoulliWeight p F S = 1 := by
  induction F using Finset.induction_on with
  | empty =>
      simp [bernoulliWeight]
  | @insert a F ha ih =>
      have hdisj : Disjoint F.powerset (F.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro S hS1 hS2
        rcases Finset.mem_image.mp hS2 with ⟨R, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a R))
      have hpow : (insert a F).powerset = F.powerset ∪ F.powerset.image (insert a) :=
        Finset.powerset_insert F a
      rw [hpow, Finset.sum_union hdisj]
      have h1 : ∑ S ∈ F.powerset, bernoulliWeight p (insert a F) S =
          (1 - p) * ∑ S ∈ F.powerset, bernoulliWeight p F S := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro S hS
        have hle : S.card ≤ F.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        unfold bernoulliWeight
        rw [Finset.card_insert_of_notMem ha]
        have hsub : F.card + 1 - S.card = (F.card - S.card) + 1 := by omega
        rw [hsub, pow_succ]; ring
      have h2 : ∑ S ∈ F.powerset.image (insert a), bernoulliWeight p (insert a F) S =
          p * ∑ S ∈ F.powerset, bernoulliWeight p F S := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro S hS
          have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
          unfold bernoulliWeight
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haS,
            Nat.add_sub_add_right, pow_succ]
          ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have ha1 : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
          have ha2 : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
          have := congrArg (fun X => X.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, ih]; ring

lemma sum_bernoulliWeight_superset {β : Type*} [DecidableEq β] (p : ℝ)
    {F T : Finset β} (hTF : T ⊆ F) :
    ∑ S ∈ F.powerset, (if T ⊆ S then bernoulliWeight p F S else 0) = p ^ T.card := by
  rw [← Finset.sum_filter]
  have hbij : F.powerset.filter (fun S => T ⊆ S) = (F \ T).powerset.image (fun R => R ∪ T) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hSF, hTS⟩
      refine ⟨S \ T, ?_, Finset.sdiff_union_of_subset hTS⟩
      exact Finset.sdiff_subset_sdiff hSF (Finset.Subset.refl T)
    · rintro ⟨R, hR, rfl⟩
      exact ⟨Finset.union_subset (hR.trans Finset.sdiff_subset) hTF, Finset.subset_union_right⟩
  rw [hbij, Finset.sum_image]
  · have hterm : ∀ R ∈ (F \ T).powerset,
        bernoulliWeight p F (R ∪ T) = p ^ T.card * bernoulliWeight p (F \ T) R := by
      intro R hR
      have hRsub : R ⊆ F \ T := Finset.mem_powerset.mp hR
      have hdisj : Disjoint R T := Finset.disjoint_of_subset_left hRsub Finset.sdiff_disjoint
      unfold bernoulliWeight
      rw [Finset.card_union_of_disjoint hdisj, pow_add]
      have hcardFT : (F \ T).card = F.card - T.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTF]
      have hsub : F.card - (R.card + T.card) = (F \ T).card - R.card := by omega
      rw [hsub]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_bernoulliWeight_eq_one, mul_one]
  · intro R₁ hR₁ R₂ hR₂ heq
    dsimp only at heq
    have hd1 : Disjoint R₁ T :=
      Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hR₁) Finset.sdiff_disjoint
    have hd2 : Disjoint R₂ T :=
      Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hR₂) Finset.sdiff_disjoint
    have h1 := Finset.union_sdiff_cancel_right hd1
    have h2 := Finset.union_sdiff_cancel_right hd2
    rw [← h1, ← h2, heq]

lemma sum_bernoulliWeight_card {β : Type*} [DecidableEq β] (p : ℝ) (F : Finset β) :
    ∑ S ∈ F.powerset, bernoulliWeight p F S * (S.card : ℝ) = p * (F.card : ℝ) := by
  have hcard : ∀ S ∈ F.powerset,
      bernoulliWeight p F S * (S.card : ℝ) =
        ∑ a ∈ F, if ({a} : Finset β) ⊆ S then bernoulliWeight p F S else 0 := by
    intro S hS
    have hSF : S ⊆ F := Finset.mem_powerset.mp hS
    have h1 : (S.card : ℝ) = ∑ a ∈ F, if ({a} : Finset β) ⊆ S then (1 : ℝ) else 0 := by
      have : ∀ a ∈ F, (if ({a} : Finset β) ⊆ S then (1 : ℝ) else 0) =
          if a ∈ S then (1 : ℝ) else 0 := fun a _ => by simp
      rw [Finset.sum_congr rfl this, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSF]
      simp
    rw [h1, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; split_ifs <;> ring
  rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
  have hpt : ∀ a ∈ F,
      (∑ S ∈ F.powerset, if ({a} : Finset β) ⊆ S then bernoulliWeight p F S else 0) = p := by
    intro a ha
    have hsub : ({a} : Finset β) ⊆ F := Finset.singleton_subset_iff.mpr ha
    rw [sum_bernoulliWeight_superset p hsub, Finset.card_singleton, pow_one]
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### Part 2: Infrequent pairs and marked pairs / triples -/

/-- Pair codegree: number of members of `F` containing both `x` and `y`. -/
def pairDeg (F : Finset (Finset α)) (x y : α) : ℕ :=
  (F.filter (fun A => x ∈ A ∧ y ∈ A)).card

/-- Marked row pairs `M₂`: 2-subsets `{A, B} ⊆ F` sharing a pair of distinct points
with codegree at most `L`. -/
def markedPairs (L : ℕ) (F : Finset (Finset α)) : Finset (Finset (Finset α)) :=
  (F.powersetCard 2).filter (fun e =>
    ∃ A ∈ e, ∃ B ∈ e, A ≠ B ∧ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x ∈ B ∧ y ∈ B ∧ pairDeg F x y ≤ L)

/-- Marked row triples `M₃`: 3-subsets `{A, B, C} ⊆ F` where one member contains an
infrequent pair `(x, y)` (`pairDeg F x y ≤ L`) witnessed separately by the other two. -/
def markedTriples (L : ℕ) (F : Finset (Finset α)) : Finset (Finset (Finset α)) :=
  (F.powersetCard 3).filter (fun t =>
    ∃ A ∈ t, ∃ B ∈ t, ∃ C ∈ t, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x ∈ B ∧ y ∈ C ∧ pairDeg F x y ≤ L)

/-- Counting bound `4 * |M₂| ≤ (L - 1) * |F| * k^2`. -/
lemma four_mul_card_markedPairs_le {L k : ℕ} {F : Finset (Finset α)}
    (hrank : RankLe k F) :
    4 * (markedPairs L F).card ≤ (L - 1) * F.card * k ^ 2 := by
  let U := F.biUnion id
  let Q2 := (((F ×ˢ F) ×ˢ (U ×ˢ U)).filter (fun q =>
    q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
    q.2.1 ∈ q.1.1 ∧ q.2.2 ∈ q.1.1 ∧ q.2.1 ∈ q.1.2 ∧ q.2.2 ∈ q.1.2 ∧
    pairDeg F q.2.1 q.2.2 ≤ L))
  -- Lower bound: each e ∈ M₂ contributes at least 4 tuples in Q2
  have hlb : 4 * (markedPairs L F).card ≤ Q2.card := by
    let fiber (e : Finset (Finset α)) := Q2.filter (fun q => ({q.1.1, q.1.2} : Finset (Finset α)) = e)
    have hdisj : (markedPairs L F : Set (Finset (Finset α))).PairwiseDisjoint fiber := by
      intro e₁ _ e₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      exact hne ((Finset.mem_filter.mp hq1).2.symm.trans (Finset.mem_filter.mp hq2).2)
    have hsub : (markedPairs L F).biUnion fiber ⊆ Q2 := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨e, _, hqe⟩
      exact (Finset.mem_filter.mp hqe).1
    have h4 : ∀ e ∈ markedPairs L F, 4 ≤ (fiber e).card := by
      intro e he
      simp only [markedPairs, Finset.mem_filter, Finset.mem_powersetCard] at he
      rcases he with ⟨⟨heF, hecard⟩, A, hAe, B, hBe, hAB, x, hxA, y, hyA, hxy, hxB, hyB, hdeg⟩
      have he_eq : ({A, B} : Finset (Finset α)) = e := by
        apply Finset.eq_of_subset_of_card_le
        · intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl <;> assumption
        · rw [hecard, Finset.card_pair hAB]
      have hAF : A ∈ F := heF hAe
      have hBF : B ∈ F := heF hBe
      have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A, hAF, hxA⟩
      have hyU : y ∈ U := Finset.mem_biUnion.mpr ⟨A, hAF, hyA⟩
      have hdeg_yx : pairDeg F y x ≤ L := by
        have : pairDeg F y x = pairDeg F x y := by
          unfold pairDeg; congr 1; ext D; simp [and_comm]
        omega
      let S4 : Finset ((Finset α × Finset α) × (α × α)) :=
        {((A, B), (x, y)), ((A, B), (y, x)), ((B, A), (x, y)), ((B, A), (y, x))}
      have hS4_card : S4.card = 4 := by
        simp [S4, hAB, hAB.symm, hxy, hxy.symm]
      have hS4_sub : S4 ⊆ fiber e := by
        intro q hq
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, he_eq⟩
          · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hAF, hBF⟩, Finset.mem_product.mpr ⟨hxU, hyU⟩⟩
          · exact ⟨hAB, hxy, hxA, hyA, hxB, hyB, hdeg⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, he_eq⟩
          · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hAF, hBF⟩, Finset.mem_product.mpr ⟨hyU, hxU⟩⟩
          · exact ⟨hAB, hxy.symm, hyA, hxA, hyB, hxB, hdeg_yx⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, by rw [Finset.pair_comm]; exact he_eq⟩
          · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hBF, hAF⟩, Finset.mem_product.mpr ⟨hxU, hyU⟩⟩
          · exact ⟨hAB.symm, hxy, hxB, hyB, hxA, hyA, hdeg⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, by rw [Finset.pair_comm]; exact he_eq⟩
          · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hBF, hAF⟩, Finset.mem_product.mpr ⟨hyU, hxU⟩⟩
          · exact ⟨hAB.symm, hxy.symm, hyB, hxB, hyA, hxA, hdeg_yx⟩
      rw [← hS4_card]
      exact Finset.card_le_card hS4_sub
    calc 4 * (markedPairs L F).card
        = ∑ _e ∈ markedPairs L F, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ markedPairs L F, (fiber e).card := Finset.sum_le_sum h4
      _ = ((markedPairs L F).biUnion fiber).card := (Finset.card_biUnion hdisj).symm
      _ ≤ Q2.card := Finset.card_le_card hsub
  -- Upper bound: Q2.card ≤ (L - 1) * |F| * k^2 by fixing A, x, y ∈ A, then B ≠ A
  have hub : Q2.card ≤ (L - 1) * F.card * k ^ 2 := by
    let Q2_A (A : Finset α) := Q2.filter (fun q => q.1.1 = A)
    have hpart : Q2 = F.biUnion Q2_A := by
      ext q
      simp only [Q2_A, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hq
        have hq1 : q.1.1 ∈ F := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1).1
        exact ⟨q.1.1, hq1, hq, rfl⟩
      · rintro ⟨_, _, hq, _⟩; exact hq
    have hA_bound : ∀ A ∈ F, (Q2_A A).card ≤ (L - 1) * k ^ 2 := by
      intro A hAF
      let Q2_Axy (p : α × α) := (Q2_A A).filter (fun q => q.2 = p)
      have hpart2 : Q2_A A = (A ×ˢ A).biUnion Q2_Axy := by
        ext q
        simp only [Q2_Axy, Q2_A, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨hq, hqA⟩
          have hcond := (Finset.mem_filter.mp hq).2
          rw [hqA] at hcond
          exact ⟨q.2, ⟨hcond.2.2.1, hcond.2.2.2.1⟩, ⟨hq, hqA⟩, rfl⟩
        · rintro ⟨_, _, h, _⟩; exact h
      have hxy_bound : ∀ p ∈ A ×ˢ A, (Q2_Axy p).card ≤ L - 1 := by
        intro p _
        by_cases hdeg : pairDeg F p.1 p.2 ≤ L
        · have hinj : (Q2_Axy p).card ≤ ((F.erase A).filter (fun B => p.1 ∈ B ∧ p.2 ∈ B)).card := by
            let f (q : (Finset α × Finset α) × (α × α)) : Finset α := q.1.2
            have hf_map : (Q2_Axy p).image f ⊆ (F.erase A).filter (fun B => p.1 ∈ B ∧ p.2 ∈ B) := by
              intro B hB
              rcases Finset.mem_image.mp hB with ⟨q, hq, rfl⟩
              simp only [Q2_Axy, Q2_A, Q2, Finset.mem_filter, Finset.mem_product] at hq
              rcases hq with ⟨⟨⟨⟨⟨_, hBF⟩, _⟩, hne, _, _, _, hxB, hyB, _⟩, hqA⟩, hqp⟩
              have hBA : q.1.2 ≠ A := fun h => hne (hqA.trans h.symm)
              rw [hqp] at hxB hyB
              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hBA, hBF⟩, hxB, hyB⟩
            have hf_inj : Set.InjOn f (Q2_Axy p) := by
              intro q₁ hq₁ q₂ hq₂ heq
              simp only [Finset.mem_coe, Q2_Axy, Q2_A, Finset.mem_filter] at hq₁ hq₂
              dsimp only [f] at heq
              exact Prod.ext (Prod.ext (hq₁.1.2.trans hq₂.1.2.symm) heq)
                (hq₁.2.trans hq₂.2.symm)
            rw [← Finset.card_image_of_injOn hf_inj]
            exact Finset.card_le_card hf_map
          have hsub_erase : (F.erase A).filter (fun B => p.1 ∈ B ∧ p.2 ∈ B) =
              (F.filter (fun B => p.1 ∈ B ∧ p.2 ∈ B)).erase A := by
            ext B; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hsub_erase] at hinj
          by_cases hAin : A ∈ F.filter (fun B => p.1 ∈ B ∧ p.2 ∈ B)
          · rw [Finset.card_erase_of_mem hAin] at hinj
            have : (F.filter (fun B => p.1 ∈ B ∧ p.2 ∈ B)).card = pairDeg F p.1 p.2 := rfl
            omega
          · -- If A ∉ filter, then Q2_Axy p is actually empty!
            have hemp : Q2_Axy p = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro q hq
              simp only [Q2_Axy, Q2_A, Q2, Finset.mem_filter] at hq
              apply hAin
              rw [Finset.mem_filter]
              refine ⟨hAF, ?_, ?_⟩
              · rw [← hq.2, ← hq.1.2]; exact hq.1.1.2.2.2.1
              · rw [← hq.2, ← hq.1.2]; exact hq.1.1.2.2.2.2.1
            rw [hemp]; simp
        · have hemp : Q2_Axy p = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro q hq
            simp only [Q2_Axy, Q2_A, Q2, Finset.mem_filter] at hq
            apply hdeg
            rw [← hq.2]; exact hq.1.1.2.2.2.2.2.2.2
          rw [hemp]; simp
      calc (Q2_A A).card
          = ((A ×ˢ A).biUnion Q2_Axy).card := by rw [hpart2]
        _ ≤ ∑ p ∈ A ×ˢ A, (Q2_Axy p).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ A ×ˢ A, (L - 1) := Finset.sum_le_sum hxy_bound
        _ = A.card * A.card * (L - 1) := by simp [Finset.card_product]
        _ ≤ k * k * (L - 1) := by
              have hAk := hrank A hAF
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hAk hAk)
        _ = (L - 1) * k ^ 2 := by ring
    calc Q2.card
        = (F.biUnion Q2_A).card := by rw [hpart]
      _ ≤ ∑ A ∈ F, (Q2_A A).card := Finset.card_biUnion_le
      _ ≤ ∑ _A ∈ F, ((L - 1) * k ^ 2) := Finset.sum_le_sum hA_bound
      _ = (L - 1) * F.card * k ^ 2 := by rw [Finset.sum_const, smul_eq_mul]; ring
  exact hlb.trans hub

/-- Counting bound `2 * |M₃| ≤ L * |F|^2 * k^2`. -/
lemma two_mul_card_markedTriples_le {L k : ℕ} {F : Finset (Finset α)}
    (hrank : RankLe k F) :
    2 * (markedTriples L F).card ≤ L * F.card ^ 2 * k ^ 2 := by
  let U := F.biUnion id
  let Q3 := (((F ×ˢ (F ×ˢ F)) ×ˢ (U ×ˢ U)).filter (fun q =>
    q.1.1 ≠ q.1.2.1 ∧ q.1.1 ≠ q.1.2.2 ∧ q.1.2.1 ≠ q.1.2.2 ∧
    q.2.1 ≠ q.2.2 ∧ q.2.1 ∈ q.1.1 ∧ q.2.2 ∈ q.1.1 ∧
    q.2.1 ∈ q.1.2.1 ∧ q.2.2 ∈ q.1.2.2 ∧ pairDeg F q.2.1 q.2.2 ≤ L))
  -- Lower bound: each t ∈ M₃ contributes at least 2 tuples (A,B,C,x,y) and (A,C,B,y,x) in Q3
  have hlb : 2 * (markedTriples L F).card ≤ Q3.card := by
    let fiber (t : Finset (Finset α)) :=
      Q3.filter (fun q => ({q.1.1, q.1.2.1, q.1.2.2} : Finset (Finset α)) = t)
    have hdisj : (markedTriples L F : Set (Finset (Finset α))).PairwiseDisjoint fiber := by
      intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      exact hne ((Finset.mem_filter.mp hq1).2.symm.trans (Finset.mem_filter.mp hq2).2)
    have hsub : (markedTriples L F).biUnion fiber ⊆ Q3 := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨t, _, hqt⟩
      exact (Finset.mem_filter.mp hqt).1
    have h2 : ∀ t ∈ markedTriples L F, 2 ≤ (fiber t).card := by
      intro t ht
      simp only [markedTriples, Finset.mem_filter, Finset.mem_powersetCard] at ht
      rcases ht with ⟨⟨htF, htcard⟩, A, hAt, B, hBt, C, hCt, hAB, hAC, hBC, x, hxA, y, hyA, hxy, hxB, hyC, hdeg⟩
      have ht_eq : ({A, B, C} : Finset (Finset α)) = t := by
        apply Finset.eq_of_subset_of_card_le
        · intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl | rfl <;> assumption
        · rw [htcard]; simp [hAB, hAC, hBC]
      have ht_eq' : ({A, C, B} : Finset (Finset α)) = t := by
        rw [← ht_eq]; ext X; simp; tauto
      have hAF : A ∈ F := htF hAt
      have hBF : B ∈ F := htF hBt
      have hCF : C ∈ F := htF hCt
      have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A, hAF, hxA⟩
      have hyU : y ∈ U := Finset.mem_biUnion.mpr ⟨A, hAF, hyA⟩
      have hdeg_yx : pairDeg F y x ≤ L := by
        have : pairDeg F y x = pairDeg F x y := by
          unfold pairDeg; congr 1; ext D; simp [and_comm]
        omega
      let q1 : (Finset α × (Finset α × Finset α)) × (α × α) := ((A, (B, C)), (x, y))
      let q2 : (Finset α × (Finset α × Finset α)) × (α × α) := ((A, (C, B)), (y, x))
      have hq12 : q1 ≠ q2 := fun heq => hxy (congrArg (fun q => q.2.1) heq)
      have hq1_mem : q1 ∈ fiber t := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ht_eq⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hAF, Finset.mem_product.mpr ⟨hBF, hCF⟩⟩,
            Finset.mem_product.mpr ⟨hxU, hyU⟩⟩
        · exact ⟨hAB, hAC, hBC, hxy, hxA, hyA, hxB, hyC, hdeg⟩
      have hq2_mem : q2 ∈ fiber t := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ht_eq'⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hAF, Finset.mem_product.mpr ⟨hCF, hBF⟩⟩,
            Finset.mem_product.mpr ⟨hyU, hxU⟩⟩
        · exact ⟨hAC, hAB, hBC.symm, hxy.symm, hyA, hxA, hyC, hxB, hdeg_yx⟩
      have hpair : ({q1, q2} : Finset _) ⊆ fiber t := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl; exact hq1_mem; exact hq2_mem
      calc 2 = ({q1, q2} : Finset _).card := (Finset.card_pair hq12).symm
        _ ≤ (fiber t).card := Finset.card_le_card hpair
    calc 2 * (markedTriples L F).card
        = ∑ _t ∈ markedTriples L F, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ markedTriples L F, (fiber t).card := Finset.sum_le_sum h2
      _ = ((markedTriples L F).biUnion fiber).card := (Finset.card_biUnion hdisj).symm
      _ ≤ Q3.card := Finset.card_le_card hsub
  -- Upper bound: fix (B, C) ∈ F × F, then (x, y) ∈ B × C, then at most L choices for A
  have hub : Q3.card ≤ L * F.card ^ 2 * k ^ 2 := by
    let Q3_BC (bc : Finset α × Finset α) := Q3.filter (fun q => q.1.2 = bc)
    have hpart : Q3 = (F ×ˢ F).biUnion Q3_BC := by
      ext q
      simp only [Q3_BC, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
      constructor
      · intro hq
        have hbc := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1).2
        rw [Finset.mem_product] at hbc
        exact ⟨q.1.2, hbc, hq, rfl⟩
      · rintro ⟨_, _, hq, _⟩; exact hq
    have hBC_bound : ∀ bc ∈ F ×ˢ F, (Q3_BC bc).card ≤ L * k ^ 2 := by
      intro bc hbc
      rw [Finset.mem_product] at hbc
      let Q3_BCxy (xy : α × α) := (Q3_BC bc).filter (fun q => q.2 = xy)
      have hpart2 : Q3_BC bc = (bc.1 ×ˢ bc.2).biUnion Q3_BCxy := by
        ext q
        simp only [Q3_BCxy, Q3_BC, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨hq, hqbc⟩
          have hcond := (Finset.mem_filter.mp hq).2
          have h1 : q.1.2.1 = bc.1 := congrArg Prod.fst hqbc
          have h2 : q.1.2.2 = bc.2 := congrArg Prod.snd hqbc
          rw [h1, h2] at hcond
          exact ⟨q.2, ⟨hcond.2.2.2.2.2.2.1, hcond.2.2.2.2.2.2.2.1⟩, ⟨hq, hqbc⟩, rfl⟩
        · rintro ⟨_, _, h, _⟩; exact h
      have hxy_bound : ∀ xy ∈ bc.1 ×ˢ bc.2, (Q3_BCxy xy).card ≤ L := by
        intro xy _
        by_cases hdeg : pairDeg F xy.1 xy.2 ≤ L
        · let f (q : (Finset α × (Finset α × Finset α)) × (α × α)) : Finset α := q.1.1
          have hf_map : (Q3_BCxy xy).image f ⊆ F.filter (fun A => xy.1 ∈ A ∧ xy.2 ∈ A) := by
            intro A hA
            rcases Finset.mem_image.mp hA with ⟨q, hq, rfl⟩
            simp only [Q3_BCxy, Q3_BC, Q3, Finset.mem_filter, Finset.mem_product] at hq
            rcases hq with ⟨⟨⟨⟨⟨hAF, _⟩, _⟩, _, _, _, _, hxA, hyA, _, _, _⟩, _⟩, hqxy⟩
            rw [hqxy] at hxA hyA
            exact Finset.mem_filter.mpr ⟨hAF, hxA, hyA⟩
          have hf_inj : Set.InjOn f (Q3_BCxy xy) := by
            intro q₁ hq₁ q₂ hq₂ heq
            simp only [Finset.mem_coe, Q3_BCxy, Q3_BC, Finset.mem_filter] at hq₁ hq₂
            dsimp only [f] at heq
            have hbc_eq : q₁.1.2 = q₂.1.2 := hq₁.1.2.trans hq₂.1.2.symm
            have hxy_eq : q₁.2 = q₂.2 := hq₁.2.trans hq₂.2.symm
            exact Prod.ext (Prod.ext heq hbc_eq) hxy_eq
          calc (Q3_BCxy xy).card
              = ((Q3_BCxy xy).image f).card := (Finset.card_image_of_injOn hf_inj).symm
            _ ≤ (F.filter (fun A => xy.1 ∈ A ∧ xy.2 ∈ A)).card := Finset.card_le_card hf_map
            _ = pairDeg F xy.1 xy.2 := rfl
            _ ≤ L := hdeg
        · have hemp : Q3_BCxy xy = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro q hq
            simp only [Q3_BCxy, Q3_BC, Q3, Finset.mem_filter] at hq
            apply hdeg
            rw [← hq.2]; exact hq.1.1.2.2.2.2.2.2.2.2.2
          rw [hemp]; simp
      calc (Q3_BC bc).card
          = ((bc.1 ×ˢ bc.2).biUnion Q3_BCxy).card := by rw [hpart2]
        _ ≤ ∑ xy ∈ bc.1 ×ˢ bc.2, (Q3_BCxy xy).card := Finset.card_biUnion_le
        _ ≤ ∑ _xy ∈ bc.1 ×ˢ bc.2, L := Finset.sum_le_sum hxy_bound
        _ = bc.1.card * bc.2.card * L := by simp [Finset.card_product]
        _ ≤ k * k * L := Nat.mul_le_mul_right _ (Nat.mul_le_mul (hrank bc.1 hbc.1) (hrank bc.2 hbc.2))
        _ = L * k ^ 2 := by ring
    calc Q3.card
        = ((F ×ˢ F).biUnion Q3_BC).card := by rw [hpart]
      _ ≤ ∑ bc ∈ F ×ˢ F, (Q3_BC bc).card := Finset.card_biUnion_le
      _ ≤ ∑ _bc ∈ F ×ˢ F, (L * k ^ 2) := Finset.sum_le_sum hBC_bound
      _ = L * F.card ^ 2 * k ^ 2 := by simp [Finset.card_product]; ring
  exact hlb.trans hub

/-! ### Part 3: Signature compression and private padding -/

/-- Privately pad a set `U` of size `≤ wL` to exact size `wL` inside `α ⊕ (Finset α × Fin wL)`. -/
def padSet (wL : ℕ) (U : Finset α) : Finset (α ⊕ (Finset α × Fin wL)) :=
  U.image Sum.inl ∪
    ((Finset.univ : Finset (Fin wL)).filter (fun i => i.val < wL - U.card)).image
      (fun i => Sum.inr (U, i))

lemma card_padSet {wL : ℕ} {U : Finset α} (hle : U.card ≤ wL) :
    (padSet wL U).card = wL := by
  unfold padSet
  have hdisj : Disjoint (U.image Sum.inl)
      (((Finset.univ : Finset (Fin wL)).filter (fun i => i.val < wL - U.card)).image
        (fun i => Sum.inr (U, i))) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨i, _, h⟩
    cases h
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ (fun i j h => by cases h; rfl)]
  have hfilt : ((Finset.univ : Finset (Fin wL)).filter (fun i => i.val < wL - U.card)).card =
      wL - U.card := by
    have hbij : ((Finset.univ : Finset (Fin wL)).filter (fun i => i.val < wL - U.card)).image Fin.val =
        Finset.range (wL - U.card) := by
      ext n
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hn
        exact ⟨⟨n, by omega⟩, hn, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
  rw [hfilt]; omega

lemma padSet_injective (wL : ℕ) : Function.Injective (padSet (α := α) wL) := by
  intro U₁ U₂ heq
  ext x
  have hmem : (Sum.inl x : α ⊕ (Finset α × Fin wL)) ∈ padSet wL U₁ ↔
      Sum.inl x ∈ padSet wL U₂ := by rw [heq]
  simp only [padSet, Finset.mem_union, Finset.mem_image, Sum.inl.injEq,
    exists_eq_right, reduceCtorEq, and_false, exists_false, or_false] at hmem
  exact hmem

lemma padSet_inter_of_ne {wL : ℕ} {U₁ U₂ : Finset α} (hne : U₁ ≠ U₂) :
    padSet wL U₁ ∩ padSet wL U₂ = (U₁ ∩ U₂).image Sum.inl := by
  ext z
  simp only [padSet, Finset.mem_inter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx1, rfl⟩ | ⟨i, _, rfl⟩, ⟨y, hy2, hxy⟩ | ⟨j, _, hij⟩⟩
    · cases hxy; exact ⟨x, ⟨hx1, hy2⟩, rfl⟩
    · cases hij
    · cases hxy
    · cases hij; exact absurd rfl hne
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Or.inl ⟨x, hx.1, rfl⟩, Or.inl ⟨x, hx.2, rfl⟩⟩

/-- Every `wL`-uniform bound `Sr` satisfies `1 ≤ Sr` when `r ≥ 3`. -/
lemma one_le_Sr {r wL Sr : ℕ} (hr : 3 ≤ r)
    (hSr : ∀ G : Finset (Finset (α ⊕ (Finset α × Fin wL))),
      Uniform wL G → SunflowerFree r G → G.card ≤ Sr) :
    1 ≤ Sr := by
  let U0 : Finset (α ⊕ (Finset α × Fin wL)) :=
    (Finset.univ : Finset (Fin wL)).image (fun i => Sum.inr (∅, i))
  have hU0 : U0.card = wL := by
    rw [Finset.card_image_of_injective _ (fun i j h => by cases h; rfl), Finset.card_univ, Fintype.card_fin]
  have hle := hSr {U0}
    (fun A hA => by rw [Finset.mem_singleton.mp hA]; exact hU0)
    (fun S hS hScard _ => by
      have : S.card ≤ ({U0} : Finset _).card := Finset.card_le_card hS
      simp only [Finset.card_singleton] at this
      omega)
  simpa using hle

/-- If `S' ⊆ F` avoids all marked pairs `M₂` and marked triples `M₃`, then `|S'| ≤ (r - 1) * Sr`. -/
lemma card_clean_le {r L wL Sr : ℕ} {F S' : Finset (Finset α)}
    (hS'F : S' ⊆ F) (hsf : SunflowerFree r F)
    (hclique : ∀ A ∈ F, ∀ C ⊆ A,
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → L < pairDeg F x y) → C.card ≤ wL)
    (hSr : ∀ G : Finset (Finset (α ⊕ (Finset α × Fin wL))),
      Uniform wL G → SunflowerFree r G → G.card ≤ Sr)
    (hno2 : ∀ e ∈ markedPairs L F, ¬ e ⊆ S')
    (hno3 : ∀ t ∈ markedTriples L F, ¬ t ⊆ S') :
    S'.card ≤ (r - 1) * Sr := by
  let sig (A : Finset α) : Finset α := A.filter (fun x => 2 ≤ (S'.filter (fun B => x ∈ B)).card)
  -- Property 1: sig preserves all pairwise intersections of distinct sets in S'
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
  -- Property 2: every signature has size at most wL
  have hsig_card : ∀ A ∈ S', (sig A).card ≤ wL := by
    intro A hA
    apply hclique A (hS'F hA) (sig A) (Finset.filter_subset _ _)
    intro x hx y hy hxy
    by_contra hle
    push Not at hle
    have hx_deg : 2 ≤ (S'.filter (fun B => x ∈ B)).card := (Finset.mem_filter.mp hx).2
    have hy_deg : 2 ≤ (S'.filter (fun C => y ∈ C)).card := (Finset.mem_filter.mp hy).2
    have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
    have hyA : y ∈ A := (Finset.mem_filter.mp hy).1
    have hAx : A ∈ S'.filter (fun B => x ∈ B) := Finset.mem_filter.mpr ⟨hA, hxA⟩
    have hAy : A ∈ S'.filter (fun C => y ∈ C) := Finset.mem_filter.mpr ⟨hA, hyA⟩
    have hBne : ((S'.filter (fun B => x ∈ B)).erase A).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hAx]; omega
    have hCne : ((S'.filter (fun C => y ∈ C)).erase A).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hAy]; omega
    obtain ⟨B, hB⟩ := hBne
    obtain ⟨C, hC⟩ := hCne
    simp only [Finset.mem_erase, Finset.mem_filter] at hB hC
    by_cases hBC : B = C
    · subst hBC
      have he_mem : ({A, B} : Finset (Finset α)) ∈ markedPairs L F := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hB.1.symm⟩, ?_⟩
        · intro D hD; simp only [Finset.mem_insert, Finset.mem_singleton] at hD
          rcases hD with rfl | rfl; exact hS'F hA; exact hS'F hB.2.1
        · exact ⟨A, Finset.mem_insert_self _ _, B, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            hB.1.symm, x, hxA, y, hyA, hxy, hB.2.2, hC.2.2, hle⟩
      apply hno2 {A, B} he_mem
      intro D hD; simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl; exact hA; exact hB.2.1
    · have ht_card : ({A, B, C} : Finset (Finset α)).card = 3 := by
        simp [hB.1.symm, hC.1.symm, hBC]
      have ht_mem : ({A, B, C} : Finset (Finset α)) ∈ markedTriples L F := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ht_card⟩, ?_⟩
        · intro D hD; simp only [Finset.mem_insert, Finset.mem_singleton] at hD
          rcases hD with rfl | rfl | rfl; exact hS'F hA; exact hS'F hB.2.1; exact hS'F hC.2.1
        · exact ⟨A, by simp, B, by simp, C, by simp,
            hB.1.symm, hC.1.symm, hBC, x, hxA, y, hyA, hxy, hB.2.2, hC.2.2, hle⟩
      apply hno3 {A, B, C} ht_mem
      intro D hD; simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl | rfl; exact hA; exact hB.2.1; exact hC.2.1
  -- Property 3: each distinct signature has at most r - 1 preimages in S'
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
  -- Property 4: |Img| ≤ Sr via private padding
  have hImg_le : Img.card ≤ Sr := by
    let G := Img.image (padSet wL)
    have hGcard : G.card = Img.card :=
      Finset.card_image_of_injective Img (padSet_injective wL)
    have hGunif : Uniform wL G := by
      intro P hP
      rcases Finset.mem_image.mp hP with ⟨U, hU, rfl⟩
      rcases Finset.mem_image.mp hU with ⟨A, hAS', rfl⟩
      exact card_padSet (hsig_card A hAS')
    have hGsf : SunflowerFree r G := by
      intro P hPG hPcard ⟨K, hK⟩
      let R := Img.filter (fun U => padSet wL U ∈ P)
      have hPR : R.image (padSet wL) = P := by
        ext X
        simp only [R, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨U, ⟨_, hUP⟩, rfl⟩; exact hUP
        · intro hXP
          rcases Finset.mem_image.mp (hPG hXP) with ⟨U, hUImg, rfl⟩
          exact ⟨U, ⟨hUImg, hXP⟩, rfl⟩
      have hRcard : R.card = r := by
        rw [← hPcard, ← hPR, Finset.card_image_of_injective R (padSet_injective wL)]
      -- Pick one witness f(U) ∈ S' with sig(f(U)) = U for each U ∈ R
      have hex : ∀ U : Finset α, U ∈ R → ∃ A ∈ S', sig A = U := fun U hU =>
        Finset.mem_image.mp (Finset.mem_filter.mp hU).1
      classical
      let f (U : Finset α) : Finset α :=
        if h : U ∈ R then (hex U h).choose else ∅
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
      have hP1 : padSet wL U₁ ∈ P := (Finset.mem_filter.mp hU₁).2
      have hP2 : padSet wL U₂ ∈ P := (Finset.mem_filter.mp hU₂).2
      have hPne : padSet wL U₁ ≠ padSet wL U₂ := fun h => hUne (padSet_injective wL h)
      have hinterK : (U₁ ∩ U₂).image Sum.inl = K := by
        rw [← padSet_inter_of_ne hUne]
        exact hK (padSet wL U₁) hP1 (padSet wL U₂) hP2 hPne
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
  -- Sum preimage counts over Img
  have hpart : S'.card = ∑ U ∈ Img, (S'.filter (fun A => sig A = U)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (fun A hA => Finset.mem_image_of_mem sig hA)]
  calc S'.card
      = ∑ U ∈ Img, (S'.filter (fun A => sig A = U)).card := hpart
    _ ≤ ∑ _U ∈ Img, (r - 1) := Finset.sum_le_sum hfiber
    _ = Img.card * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Sr * (r - 1) := Nat.mul_le_mul_right (r - 1) hImg_le
    _ = (r - 1) * Sr := Nat.mul_comm _ _

/-! ### Part 4: Main Theorems (Equation 38 and the `L = 1` Corollary) -/

/-- **Main Theorem (Equation 38, pp. 55–56):**
For fixed `r ≥ 3`, `k ≥ 1`, `L ≥ 1`, let `F` be an `r`-sunflower-free family of distinct
sets of size at most `k`. If every subset `C ⊆ A` (`A ∈ F`) whose distinct pairs all have
codegree `> L` satisfies `|C| ≤ wL`, and every `wL`-uniform `r`-sunflower-free family has
size at most `Sr`, then
$$|F| \le 4 L k^2 \bigl((r - 1) S_r + \tfrac{L - 1}{4 L}\bigr)^2.$$ -/
theorem card_le_recurring_pairs_sharp {r k L wL Sr : ℕ} {F : Finset (Finset α)}
    (hr : 3 ≤ r) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hsf : SunflowerFree r F) (hrank : RankLe k F)
    (hclique : ∀ A ∈ F, ∀ C ⊆ A,
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → L < pairDeg F x y) → C.card ≤ wL)
    (hSr : ∀ G : Finset (Finset (α ⊕ (Finset α × Fin wL))),
      Uniform wL G → SunflowerFree r G → G.card ≤ Sr) :
    (F.card : ℝ) ≤ 4 * (L : ℝ) * (k : ℝ) ^ 2 *
      ((((r - 1 : ℕ) : ℝ) * (Sr : ℝ) + ((L - 1 : ℕ) : ℝ) / (4 * (L : ℝ))) ^ 2) := by
  have hSr1 : 1 ≤ Sr := one_le_Sr hr hSr
  by_cases hN0 : F.card = 0
  · rw [hN0]; simp; positivity
  have hN1 : 1 ≤ F.card := Nat.one_le_iff_ne_zero.mpr hN0
  set N : ℝ := (F.card : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr hN1
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  -- Trivial case: k * √(L * N) ≤ 1 implies N = 1, whereas RHS ≥ 16
  by_cases hp_triv : (k : ℝ) * Real.sqrt ((L : ℝ) * N) ≤ 1
  · have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((L : ℝ) * N) := by
      have hLN1 : (1 : ℝ) ≤ (L : ℝ) * N := by
        have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        have h2 : (1 : ℝ) ≤ N := by change (1 : ℝ) ≤ (F.card : ℝ); exact_mod_cast hN1
        nlinarith
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((L : ℝ) * N) := Real.sqrt_le_sqrt hLN1
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hLN_le1 : (L : ℝ) * N ≤ 1 := by
      have hle1 : Real.sqrt ((L : ℝ) * N) ≤ 1 := by nlinarith
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle1
      rw [← sq, Real.sq_sqrt (by positivity)] at hsq
      linarith
    have hN_le1 : N ≤ 1 := by
      have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      nlinarith
    have hrSr : (2 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * (Sr : ℝ) := by
      have h1 : (2 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
        have : 2 ≤ r - 1 := by omega
        exact_mod_cast this
      have h2 : (1 : ℝ) ≤ (Sr : ℝ) := by exact_mod_cast hSr1
      nlinarith
    have hrem : (0 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) / (4 * (L : ℝ)) := by positivity
    have hsq : (4 : ℝ) ≤ (((r - 1 : ℕ) : ℝ) * (Sr : ℝ) + ((L - 1 : ℕ) : ℝ) / (4 * (L : ℝ))) ^ 2 := by
      nlinarith
    have h4Lk : (4 : ℝ) ≤ 4 * (L : ℝ) * (k : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  · -- Non-trivial case: p = 1 / (k * √(L * N)) ∈ (0, 1)
    push Not at hp_triv
    set p : ℝ := 1 / ((k : ℝ) * Real.sqrt ((L : ℝ) * N))
    have hp_pos : 0 < p := by positivity
    have hp_le1 : p ≤ 1 := by
      dsimp only [p]; exact (div_le_one (by positivity)).mpr (le_of_lt hp_triv)
    let M2 := markedPairs L F
    let M3 := markedTriples L F
    let score (S : Finset (Finset α)) : ℝ :=
      (S.card : ℝ) - ((M2.filter (fun e => e ⊆ S)).card : ℝ) -
        ((M3.filter (fun t => t ⊆ S)).card : ℝ)
    -- Compute expected score over F.powerset
    have hEM2 : ∑ S ∈ F.powerset, bernoulliWeight p F S * ((M2.filter (fun e => e ⊆ S)).card : ℝ) =
        p ^ 2 * (M2.card : ℝ) := by
      have h1 : ∀ S ∈ F.powerset,
          bernoulliWeight p F S * ((M2.filter (fun e => e ⊆ S)).card : ℝ) =
            ∑ e ∈ M2, if e ⊆ S then bernoulliWeight p F S else 0 := by
        intro S _
        have hc : ((M2.filter (fun e => e ⊆ S)).card : ℝ) =
            ∑ e ∈ M2, if e ⊆ S then (1 : ℝ) else 0 := by rw [Finset.sum_boole]
        rw [hc, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e _; split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have hpt : ∀ e ∈ M2,
          (∑ S ∈ F.powerset, if e ⊆ S then bernoulliWeight p F S else 0) = p ^ 2 := by
        intro e he
        have he' := Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1
        rw [sum_bernoulliWeight_superset p he'.1, he'.2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hEM3 : ∑ S ∈ F.powerset, bernoulliWeight p F S * ((M3.filter (fun t => t ⊆ S)).card : ℝ) =
        p ^ 3 * (M3.card : ℝ) := by
      have h1 : ∀ S ∈ F.powerset,
          bernoulliWeight p F S * ((M3.filter (fun t => t ⊆ S)).card : ℝ) =
            ∑ t ∈ M3, if t ⊆ S then bernoulliWeight p F S else 0 := by
        intro S _
        have hc : ((M3.filter (fun t => t ⊆ S)).card : ℝ) =
            ∑ t ∈ M3, if t ⊆ S then (1 : ℝ) else 0 := by rw [Finset.sum_boole]
        rw [hc, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro t _; split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have hpt : ∀ t ∈ M3,
          (∑ S ∈ F.powerset, if t ⊆ S then bernoulliWeight p F S else 0) = p ^ 3 := by
        intro t ht
        have ht' := Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1
        rw [sum_bernoulliWeight_superset p ht'.1, ht'.2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hEscore : ∑ S ∈ F.powerset, bernoulliWeight p F S * score S =
        p * N - p ^ 2 * (M2.card : ℝ) - p ^ 3 * (M3.card : ℝ) := by
      have hpt : ∀ S ∈ F.powerset, bernoulliWeight p F S * score S =
          bernoulliWeight p F S * (S.card : ℝ) -
          bernoulliWeight p F S * ((M2.filter (fun e => e ⊆ S)).card : ℝ) -
          bernoulliWeight p F S * ((M3.filter (fun t => t ⊆ S)).card : ℝ) := by
        intro S _; dsimp only [score]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        sum_bernoulliWeight_card, hEM2, hEM3]
    -- Lower bound the expectation using counting bounds on M2 and M3
    have hM2R : (M2.card : ℝ) ≤ ((L - 1 : ℕ) : ℝ) * N * (k : ℝ) ^ 2 / 4 := by
      have h := four_mul_card_markedPairs_le (L := L) hrank
      have hR : (4 : ℝ) * (M2.card : ℝ) ≤ ((L - 1 : ℕ) : ℝ) * N * (k : ℝ) ^ 2 := by
        change (4 : ℝ) * (M2.card : ℝ) ≤ ((L - 1 : ℕ) : ℝ) * (F.card : ℝ) * (k : ℝ) ^ 2
        exact_mod_cast h
      linarith
    have hM3R : (M3.card : ℝ) ≤ (L : ℝ) * N ^ 2 * (k : ℝ) ^ 2 / 2 := by
      have h := two_mul_card_markedTriples_le (L := L) hrank
      have hR : (2 : ℝ) * (M3.card : ℝ) ≤ (L : ℝ) * N ^ 2 * (k : ℝ) ^ 2 := by
        change (2 : ℝ) * (M3.card : ℝ) ≤ (L : ℝ) * (F.card : ℝ) ^ 2 * (k : ℝ) ^ 2
        exact_mod_cast h
      linarith
    set rootLN : ℝ := Real.sqrt ((L : ℝ) * N)
    have hroot_pos : 0 < rootLN := Real.sqrt_pos.mpr (mul_pos hLpos hNpos)
    have hroot_ne : rootLN ≠ 0 := ne_of_gt hroot_pos
    have hroot_sq : rootLN ^ 2 = (L : ℝ) * N := Real.sq_sqrt (by positivity)
    have hp2_M2 : p ^ 2 * (M2.card : ℝ) ≤ ((L - 1 : ℕ) : ℝ) / (4 * (L : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hM2R (sq_nonneg p)
      have hid : p ^ 2 * (((L - 1 : ℕ) : ℝ) * N * (k : ℝ) ^ 2 / 4) =
          ((L - 1 : ℕ) : ℝ) / (4 * (L : ℝ)) := by
        dsimp only [p]
        have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
        have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
        have hNne : N ≠ 0 := ne_of_gt hNpos
        have hsq : ((k : ℝ) * rootLN) ^ 2 = (k : ℝ) ^ 2 * ((L : ℝ) * N) := by
          rw [mul_pow, hroot_sq]
        rw [div_pow, one_pow]
        change (1 / ((k : ℝ) * rootLN) ^ 2) * (((L - 1 : ℕ) : ℝ) * N * (k : ℝ) ^ 2 / 4) = _
        rw [hsq]
        field_simp [hkne, hLne, hNne]
      linarith
    have hp3_M3 : p ^ 3 * (M3.card : ℝ) ≤ N / (2 * (k : ℝ) * rootLN) := by
      have h1 := mul_le_mul_of_nonneg_left hM3R (pow_nonneg (le_of_lt hp_pos) 3)
      have hid : p ^ 3 * ((L : ℝ) * N ^ 2 * (k : ℝ) ^ 2 / 2) = N / (2 * (k : ℝ) * rootLN) := by
        dsimp only [p]
        have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
        have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
        have hNne : N ≠ 0 := ne_of_gt hNpos
        have hcub : ((k : ℝ) * rootLN) ^ 3 = (k : ℝ) ^ 3 * ((L : ℝ) * N) * rootLN := by
          calc ((k : ℝ) * rootLN) ^ 3 = (k : ℝ) ^ 3 * (rootLN ^ 2 * rootLN) := by ring
            _ = (k : ℝ) ^ 3 * ((L : ℝ) * N) * rootLN := by rw [hroot_sq]; ring
        rw [div_pow, one_pow]
        change (1 / ((k : ℝ) * rootLN) ^ 3) * ((L : ℝ) * N ^ 2 * (k : ℝ) ^ 2 / 2) = _
        rw [hcub]
        field_simp [hkne, hLne, hNne, hroot_ne]
      linarith
    have hpN : p * N = N / ((k : ℝ) * rootLN) := by
      dsimp only [p]; ring
    set target : ℝ := N / (2 * (k : ℝ) * rootLN) - ((L - 1 : ℕ) : ℝ) / (4 * (L : ℝ))
    have hE_lb : target ≤ ∑ S ∈ F.powerset, bernoulliWeight p F S * score S := by
      rw [hEscore, hpN]
      have : N / ((k : ℝ) * rootLN) - N / (2 * (k : ℝ) * rootLN) = N / (2 * (k : ℝ) * rootLN) := by
        have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
        field_simp [hkne, hroot_ne]; ring
      linarith
    -- Pick a subsample S ∈ F.powerset with score S ≥ target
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
    -- Delete one element from each surviving marked pair or triple to obtain clean S' ⊆ S
    let Bad := M2.filter (fun e => e ⊆ S) ∪ M3.filter (fun t => t ⊆ S)
    have hBad_ne : ∀ B ∈ Bad, B.Nonempty := by
      intro B hB
      rcases Finset.mem_union.mp hB with h2 | h3
      · have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2
        exact Finset.card_pos.mp (by omega)
      · have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h3).1).1).2
        exact Finset.card_pos.mp (by omega)
    classical
    let rep (B : Finset (Finset α)) : Finset α :=
      if h : B.Nonempty then h.choose else ∅
    have hrep_mem : ∀ B ∈ Bad, rep B ∈ B := fun B hB => by
      simp only [rep, hBad_ne B hB, ↓reduceDIte]; exact (hBad_ne B hB).choose_spec
    let D := Bad.image rep
    let S' := S \ D
    have hS'sub : S' ⊆ S := Finset.sdiff_subset
    have hno2 : ∀ e ∈ M2, ¬ e ⊆ S' := by
      intro e heM2 heS'
      have heBad : e ∈ Bad :=
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heM2, heS'.trans hS'sub⟩)
      have hrm : rep e ∈ S' := heS' (hrep_mem e heBad)
      exact (Finset.mem_sdiff.mp hrm).2 (Finset.mem_image_of_mem rep heBad)
    have hno3 : ∀ t ∈ M3, ¬ t ⊆ S' := by
      intro t htM3 htS'
      have htBad : t ∈ Bad :=
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htM3, htS'.trans hS'sub⟩)
      have hrm : rep t ∈ S' := htS' (hrep_mem t htBad)
      exact (Finset.mem_sdiff.mp hrm).2 (Finset.mem_image_of_mem rep htBad)
    have hS'card_lb : score S ≤ (S'.card : ℝ) := by
      have hD_le : D.card ≤ (M2.filter (fun e => e ⊆ S)).card + (M3.filter (fun t => t ⊆ S)).card :=
        Finset.card_image_le.trans (Finset.card_union_le _ _)
      have hcard_sdiff : S.card ≤ S'.card + D.card := by
        have h1 : S.card - D.card ≤ S'.card := by
          dsimp only [S']
          rw [Finset.card_sdiff]
          have : (D ∩ S).card ≤ D.card := Finset.card_le_card Finset.inter_subset_left
          omega
        omega
      have hcard_R : (S.card : ℝ) ≤ (S'.card : ℝ) + (D.card : ℝ) := by exact_mod_cast hcard_sdiff
      have hD_R : (D.card : ℝ) ≤
          ((M2.filter (fun e => e ⊆ S)).card : ℝ) + ((M3.filter (fun t => t ⊆ S)).card : ℝ) := by
        exact_mod_cast hD_le
      dsimp only [score]; linarith
    have hclean := card_clean_le (hS'sub.trans hSF) hsf hclique hSr hno2 hno3
    have hcleanR : (S'.card : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * (Sr : ℝ) := by exact_mod_cast hclean
    -- Conclude N / (2 k √(L N)) ≤ (r - 1) Sr + (L - 1) / (4 L), then square
    set B : ℝ := ((r - 1 : ℕ) : ℝ) * (Sr : ℝ) + ((L - 1 : ℕ) : ℝ) / (4 * (L : ℝ))
    have hB_ge : N / (2 * (k : ℝ) * rootLN) ≤ B := by
      dsimp only [target, B] at hSscore ⊢
      linarith
    have hB_nonneg : 0 ≤ B := by positivity
    have hsq := mul_self_le_mul_self (by positivity) hB_ge
    rw [← sq, ← sq] at hsq
    have hlhs_sq : (N / (2 * (k : ℝ) * rootLN)) ^ 2 = N / (4 * (L : ℝ) * (k : ℝ) ^ 2) := by
      have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
      have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
      have hNne : N ≠ 0 := ne_of_gt hNpos
      rw [div_pow, mul_pow, mul_pow, hroot_sq]
      field_simp [hkne, hLne, hNne]
      ring
    rw [hlhs_sq] at hsq
    have hden_pos : (0 : ℝ) < 4 * (L : ℝ) * (k : ℝ) ^ 2 := by positivity
    exact (div_le_iff₀ hden_pos).mp hsq |> fun h => by linarith

/-- **Equation (38) in the standard form of the paper:**
`|F| ≤ 4 L k^2 ((r - 1) S_r + 1/4)^2`. -/
theorem card_le_recurring_pairs {r k L wL Sr : ℕ} {F : Finset (Finset α)}
    (hr : 3 ≤ r) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hsf : SunflowerFree r F) (hrank : RankLe k F)
    (hclique : ∀ A ∈ F, ∀ C ⊆ A,
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → L < pairDeg F x y) → C.card ≤ wL)
    (hSr : ∀ G : Finset (Finset (α ⊕ (Finset α × Fin wL))),
      Uniform wL G → SunflowerFree r G → G.card ≤ Sr) :
    (F.card : ℝ) ≤ 4 * (L : ℝ) * (k : ℝ) ^ 2 *
      ((((r - 1 : ℕ) : ℝ) * (Sr : ℝ) + 1 / 4) ^ 2) := by
  have h := card_le_recurring_pairs_sharp hr hk hL hsf hrank hclique hSr
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hfrac : ((L - 1 : ℕ) : ℝ) / (4 * (L : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hL1 : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
      have : L - 1 ≤ L := Nat.sub_le L 1
      exact_mod_cast this
    linarith
  have hbase : ((r - 1 : ℕ) : ℝ) * (Sr : ℝ) + ((L - 1 : ℕ) : ℝ) / (4 * (L : ℝ)) ≤
      ((r - 1 : ℕ) : ℝ) * (Sr : ℝ) + 1 / 4 := by linarith
  have hsq : (((r - 1 : ℕ) : ℝ) * (Sr : ℝ) + ((L - 1 : ℕ) : ℝ) / (4 * (L : ℝ))) ^ 2 ≤
      (((r - 1 : ℕ) : ℝ) * (Sr : ℝ) + 1 / 4) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hbase 2
  exact h.trans (mul_le_mul_of_nonneg_left hsq (by positivity))

/-- **`L = 1` Corollary (exact integer bound without the `+ 1/4` term):**
If every pair occurring in `≥ 2` sets induces cliques of size `≤ w₁` inside each row, then
`|F| ≤ 4 k^2 ((r - 1) S_r)^2`. -/
theorem card_le_recurring_pairs_one {r k w1 Sr : ℕ} {F : Finset (Finset α)}
    (hr : 3 ≤ r) (hk : 1 ≤ k)
    (hsf : SunflowerFree r F) (hrank : RankLe k F)
    (hclique : ∀ A ∈ F, ∀ C ⊆ A,
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 1 < pairDeg F x y) → C.card ≤ w1)
    (hSr : ∀ G : Finset (Finset (α ⊕ (Finset α × Fin w1))),
      Uniform w1 G → SunflowerFree r G → G.card ≤ Sr) :
    F.card ≤ 4 * k ^ 2 * ((r - 1) * Sr) ^ 2 := by
  have h := card_le_recurring_pairs_sharp (L := 1) hr hk le_rfl hsf hrank hclique hSr
  simp only [Nat.cast_one, Nat.sub_self, Nat.cast_zero, zero_div, add_zero, mul_one] at h
  exact_mod_cast h

end SunflowerCrownJewels.RecurringPairs
