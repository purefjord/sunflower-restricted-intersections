import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic
import SunflowerCrownJewels.Basic
import SunflowerCrownJewels.CapThree

/-!
# Shifted Cap-Interval Quadratic Ceilings and General Fixed-Cap Bounds

Extends `SunflowerCrownJewels.CapThree` in three directions:
1. **Corollary 1.4 (`card_le_of_pairCap`):** `M_r(k, d) = O_{r,d}(k^{d-1})` for all
   `r ≥ 3`, `d ≥ 3`, `k ≥ 1`.
2. **Shifted cap-interval reduction (`card_le_of_pairInterInInterval_step`):**
   If all nonzero pairwise intersections of an `r`-sunflower-free family lie in `[t, d]`
   with `(t + d - 1)^2 < 4 t d` (equivalently `d < (√t + 1)^2`), then the family size is
   controlled by the maximum point degree plus `k^2` with **zero exponent loss** and
   **single-exponential `r`-dependence**:
   `(t + d - 1)^2 * Δ^{r-1} * |F| ≤ 4 * ((4 t d)^{r-1} - Δ^{r-1}) * ((t + d) M + t d + k^2)`.
3. **Unconditional quadratic ceiling for every width-3 interval
   (`card_le_of_pairInterInInterval_width_two`):**
   For every `r ≥ 3`, `t ≥ 1`, `k ≥ 1`, every `r`-sunflower-free family with pairwise
   intersections in `{0, t, t+1, t+2}` has size `O_{r,t}(k^2)`. In particular:
   * `M_r(k, {0, 2, 3, 4}) = O_r(k^2)` (`card_le_cap_four_no_singletons`),
   * `M_r(k, {0, 3, 4, 5, 6}) = O_r(k^3)` (`card_le_cap_six_min_three`),
   * matching quadratic lower bound `M_r(k, {0, t, t+1, t+2}) = Ω(k^2)` for all `t ≥ 1`
     (`exists_quadratic_interval_all_ranks`), which at `t = 1` also formalizes
     Proposition 1.3 (`M_r(k, 2) > k^2 / 36` for `k ≥ 6`).
-/

namespace SunflowerCrownJewels.IntervalCap

open Finset BigOperators SunflowerCrownJewels.CapThree

variable {α : Type*} [DecidableEq α]

/-! ### Part 1: Monotonicity in petal count and Corollary 1.4 -/

/-- An `r`-sunflower-free family is also `r'`-sunflower-free for every `r' ≥ r`. -/
lemma sunflowerFree_of_le {r r' : ℕ} {F : Finset (Finset α)}
    (hrr' : r ≤ r') (hsf : SunflowerFree r F) : SunflowerFree r' F := by
  intro S hSF hScard ⟨K, hK⟩
  have hge : r ≤ S.card := by omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hge
  exact hsf T (hTS.trans hSF) hTcard ⟨K, fun A hA B hB hne => hK A (hTS hA) B (hTS hB) hne⟩

/-- **Corollary 1.4 (`M_r(k, d) = O_{r,d}(k^{d-1})`):**
For every `r ≥ 3`, `d ≥ 3`, and `k ≥ 1`, every `r`-sunflower-free family `F` of sets of size
at most `k` with pair cap `d` satisfies
`9 * |F| ≤ (r - 1)^{d - 3} * 4 * (4^{r - 1} - 1) * (4(r - 1)^3 + 1) * k^{d - 1}`. -/
theorem card_le_of_pairCap {r k : ℕ} (hr : 3 ≤ r) (hk : 1 ≤ k) :
    ∀ d : ℕ, 3 ≤ d → ∀ {F : Finset (Finset α)},
      SunflowerFree r F → PairCap d F → RankLe k F →
      9 * F.card ≤ (r - 1) ^ (d - 3) * (4 * (4 ^ (r - 1) - 1) * (4 * (r - 1) ^ 3 + 1)) *
        k ^ (d - 1)
  | 0, hd, _, _, _, _ => by omega
  | 1, hd, _, _, _, _ => by omega
  | 2, hd, _, _, _, _ => by omega
  | 3, _, F, hsf, hcap, hrank => by
      have h3 := card_le_of_pairCap_three hr hk hsf hcap hrank
      simpa [Nat.sub_self, pow_zero, one_mul, mul_assoc] using h3
  | d + 4, _, F, hsf, hcap, hrank => by
      have ih := fun x =>
        card_le_of_pairCap hr hk (d + 3) (by omega)
          (sunflowerFree_pointLink x hsf) (pairCap_pointLink x hcap) (rankLe_pointLink x hrank)
      set C : ℕ := 4 * (4 ^ (r - 1) - 1) * (4 * (r - 1) ^ 3 + 1)
      set M : ℕ := ((r - 1) ^ d * C * k ^ (d + 2)) / 9
      have hdeg : ∀ x, (F.filter (fun A => x ∈ A)).card ≤ M := by
        intro x
        rw [← card_pointLink]
        have hx := ih x
        have hsub1 : d + 3 - 3 = d := by omega
        have hsub2 : d + 3 - 1 = d + 2 := by omega
        rw [hsub1, hsub2] at hx
        omega
      have hMpos : 1 ≤ M := by
        have h4 : 16 ≤ 4 ^ (r - 1) := by
          have h2 : 2 ≤ r - 1 := by omega
          calc 16 = 4 ^ 2 := by norm_num
            _ ≤ 4 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) h2
        have hfac : 1 ≤ 4 * (r - 1) ^ 3 + 1 := by omega
        have hC9 : 9 ≤ C := by
          dsimp only [C]
          have h1 : 60 ≤ 4 * (4 ^ (r - 1) - 1) := by omega
          nlinarith
        have hr1 : 1 ≤ (r - 1) ^ d := Nat.one_le_pow _ _ (by omega)
        have hk1 : 1 ≤ k ^ (d + 2) := Nat.one_le_pow _ _ hk
        have hprod : 9 ≤ (r - 1) ^ d * C * k ^ (d + 2) := by
          have : 9 ≤ (r - 1) ^ d * C := by nlinarith
          nlinarith
        omega
      have hhit := card_le_hitting_set (M := M) (by omega) hk hMpos hsf hrank hdeg
      have h9M : 9 * M ≤ (r - 1) ^ d * C * k ^ (d + 2) := Nat.mul_div_le _ 9
      have hsub1 : d + 4 - 3 = d + 1 := by omega
      have hsub2 : d + 4 - 1 = d + 3 := by omega
      rw [hsub1, hsub2]
      calc 9 * F.card
          ≤ 9 * ((r - 1) * k * M) := Nat.mul_le_mul_left 9 hhit
        _ = (r - 1) * k * (9 * M) := by ring
        _ ≤ (r - 1) * k * ((r - 1) ^ d * C * k ^ (d + 2)) := Nat.mul_le_mul_left _ h9M
        _ = (r - 1) ^ (d + 1) * C * k ^ (d + 3) := by ring

/-! ### Part 2: Interval-intersection predicate and disjoint-pair lower bound -/

/-- Every pair of distinct members of `F` is either disjoint or intersects in `[t, d]`. -/
def PairInterInInterval (t d : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 0 ∨ (t ≤ (A ∩ B).card ∧ (A ∩ B).card ≤ d)

lemma pairInterInInterval_mono {t d : ℕ} {F G : Finset (Finset α)} (hsub : G ⊆ F)
    (hF : PairInterInInterval t d F) : PairInterInInterval t d G :=
  fun A hA B hB hne => hF A (hsub hA) B (hsub hB) hne

lemma pairInterInInterval_one_iff {d : ℕ} {F : Finset (Finset α)} :
    PairInterInInterval 1 d F ↔ PairCap d F := by
  constructor
  · intro h A hA B hB hne
    rcases h A hA B hB hne with h0 | ⟨_, hle⟩
    · omega
    · exact hle
  · intro h A hA B hB hne
    have hle := h A hA B hB hne
    by_cases h0 : (A ∩ B).card = 0
    · exact Or.inl h0
    · exact Or.inr ⟨by omega, hle⟩

/-- Point links shift both endpoints of a nonzero intersection interval down by `1`. -/
lemma pairInterInInterval_pointLink {t d : ℕ} {F : Finset (Finset α)} (x : α)
    (_ht : 1 ≤ t) (hint : PairInterInInterval (t + 1) (d + 1) F) :
    PairInterInInterval t d (pointLink F x) := by
  intro B₁ hB₁ B₂ hB₂ hne
  unfold pointLink at hB₁ hB₂
  rcases Finset.mem_image.mp hB₁ with ⟨A₁, hA₁, rfl⟩
  rcases Finset.mem_image.mp hB₂ with ⟨A₂, hA₂, rfl⟩
  simp only [Finset.mem_filter] at hA₁ hA₂
  have hAne : A₁ ≠ A₂ := fun h => hne (by rw [h])
  have hxinter : x ∈ A₁ ∩ A₂ := Finset.mem_inter.mpr ⟨hA₁.2, hA₂.2⟩
  have hpos : 0 < (A₁ ∩ A₂).card := Finset.card_pos.mpr ⟨x, hxinter⟩
  have hinter : A₁.erase x ∩ A₂.erase x = (A₁ ∩ A₂).erase x := by
    ext z; simp [and_left_comm]
  rw [hinter, Finset.card_erase_of_mem hxinter]
  rcases hint A₁ hA₁.1 A₂ hA₂.1 hAne with h0 | ⟨hlo, hhi⟩
  · omega
  · exact Or.inr ⟨by omega, by omega⟩

/-- Point link of a `{0} ∪ [2, d+1]` family has `PairCap d`. -/
lemma pairCap_pointLink_of_interval {d : ℕ} {F : Finset (Finset α)} (x : α)
    (hint : PairInterInInterval 2 (d + 1) F) : PairCap d (pointLink F x) := by
  have h := pairInterInInterval_pointLink (t := 1) (d := d) x (by omega) hint
  exact pairInterInInterval_one_iff.mp h

/-- Generalized disjoint-pair lower bound for `PairInterInInterval t d F`:
with `Δ = 4 t d - (t + d - 1)^2`,
`Δ / (4 t d) - (t + d) / (t d) * u - (t d + k^2) / (t d * |F|) ≤ |disjPairs F| / |F|^2`. -/
lemma disjPairs_lower_bound_interval {t d k : ℕ} {F : Finset (Finset α)} {u : ℝ}
    (ht : 1 ≤ t) (htd : t ≤ d) (hFne : F.Nonempty)
    (hnonempty : ∀ A ∈ F, A.Nonempty)
    (hint : PairInterInInterval t d F) (hrank : RankLe k F)
    (hu_le : ∀ x ∈ ground F, marg F x ≤ u) (hu1 : u ≤ 1) :
    ((4 * (t : ℝ) * (d : ℝ) - ((t : ℝ) + (d : ℝ) - 1) ^ 2) / (4 * (t : ℝ) * (d : ℝ))) -
      (((t : ℝ) + (d : ℝ)) / ((t : ℝ) * (d : ℝ))) * u -
      (((t : ℝ) * (d : ℝ) + (k : ℝ) ^ 2) / ((t : ℝ) * (d : ℝ) * (F.card : ℝ))) ≤
    ((disjPairs F).card : ℝ) / (F.card : ℝ) ^ 2 := by
  set N : ℝ := (F.card : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr hFne.card_pos
  have hNne : N ≠ 0 := ne_of_gt hNpos
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set td : ℝ := (t : ℝ) * (d : ℝ)
  have htdpos : 0 < td := mul_pos htpos hdpos
  have htdne : td ≠ 0 := ne_of_gt htdpos
  set s : ℝ := (t : ℝ) + (d : ℝ) - 1
  have hspos : 0 < s := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (by omega)
    dsimp only [s]; linarith
  -- Pointwise inequality for every ordered pair (A, B) ∈ F × F
  have hpw : ∀ A ∈ F, ∀ B ∈ F,
      1 - (s / td) * ((A ∩ B).card : ℝ) +
        ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1) / td -
        (if A = B then (td + (k : ℝ) ^ 2) / td else 0) ≤
      (if A ≠ B ∧ Disjoint A B then (1 : ℝ) else 0) := by
    intro A hA B hB
    by_cases hAB : A = B
    · subst hAB
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Finset.inter_self]
      have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
      have hAk : (A.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (hrank A hA)
      have hnum : (A.card : ℝ) * ((A.card : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hdiv : ((A.card : ℝ) * ((A.card : ℝ) - 1) - (k : ℝ) ^ 2) / td ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt htdpos)
      have hlin : 0 ≤ (s / td) * (A.card : ℝ) := by positivity
      have hid : 1 - (s / td) * (A.card : ℝ) +
          (A.card : ℝ) * ((A.card : ℝ) - 1) / td - (td + (k : ℝ) ^ 2) / td =
          -((s / td) * (A.card : ℝ)) + ((A.card : ℝ) * ((A.card : ℝ) - 1) - (k : ℝ) ^ 2) / td := by
        field_simp [htdne]; ring
      linarith
    · simp only [hAB, ↓reduceIte, sub_zero, ne_eq, not_false_eq_true, true_and]
      by_cases hdisj : Disjoint A B
      · simp [hdisj, Finset.disjoint_iff_inter_eq_empty.mp hdisj]
      · simp only [hdisj, ↓reduceIte]
        have hpos : 1 ≤ (A ∩ B).card := by
          rw [Finset.not_disjoint_iff] at hdisj
          rcases hdisj with ⟨x, hxA, hxB⟩
          exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩
        rcases hint A hA B hB hAB with h0 | ⟨hlo, hhi⟩
        · omega
        · have h1 : (t : ℝ) ≤ ((A ∩ B).card : ℝ) := Nat.cast_le.mpr hlo
          have h2 : ((A ∩ B).card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hhi
          have hprod : (((A ∩ B).card : ℝ) - (t : ℝ)) * (((A ∩ B).card : ℝ) - (d : ℝ)) ≤ 0 := by
            nlinarith
          have hdiv : (((A ∩ B).card : ℝ) - (t : ℝ)) * (((A ∩ B).card : ℝ) - (d : ℝ)) / td ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hprod (le_of_lt htdpos)
          have hid : 1 - (s / td) * ((A ∩ B).card : ℝ) +
              ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1) / td =
              (((A ∩ B).card : ℝ) - (t : ℝ)) * (((A ∩ B).card : ℝ) - (d : ℝ)) / td := by
            dsimp only [s, td]; field_simp [htdne]; ring
          linarith
  -- Sum over all A, B ∈ F
  have hsum : ∑ A ∈ F, ∑ B ∈ F,
      (1 - (s / td) * ((A ∩ B).card : ℝ) +
        ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1) / td -
        (if A = B then (td + (k : ℝ) ^ 2) / td else 0)) ≤
      ((disjPairs F).card : ℝ) := by
    calc ∑ A ∈ F, ∑ B ∈ F, _
        ≤ ∑ A ∈ F, ∑ B ∈ F, (if A ≠ B ∧ Disjoint A B then (1 : ℝ) else 0) :=
            Finset.sum_le_sum (fun A hA => Finset.sum_le_sum (fun B hB => hpw A hA B hB))
      _ = ((disjPairs F).card : ℝ) := by
            unfold disjPairs
            rw [← Finset.sum_product', Finset.sum_boole]
  have hdiag : ∑ A ∈ F, ∑ B ∈ F, (if A = B then (td + (k : ℝ) ^ 2) / td else 0) =
      N * ((td + (k : ℝ) ^ 2) / td) := by
    have : ∀ A ∈ F, (∑ B ∈ F, if A = B then (td + (k : ℝ) ^ 2) / td else 0) =
        (td + (k : ℝ) ^ 2) / td := fun A hA => by simp [hA]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  have hlam : (∑ A ∈ F, ∑ B ∈ F, ((A ∩ B).card : ℝ)) / N ^ 2 = meanInter F := by
    rw [sum_inter_card_eq, Finset.sum_div]
    apply Finset.sum_congr rfl; intro x _
    unfold marg; rw [div_pow]
  set S1 : ℝ := ∑ A ∈ F, ∑ B ∈ F, ((A ∩ B).card : ℝ)
  set S2 : ℝ := ∑ A ∈ F, ∑ B ∈ F, ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1)
  have hsum_split :
      (∑ A ∈ F, ∑ B ∈ F,
        (1 - (s / td) * ((A ∩ B).card : ℝ) +
          ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1) / td -
          (if A = B then (td + (k : ℝ) ^ 2) / td else 0))) / N ^ 2 =
      1 - (s / td) * meanInter F + (S2 / N ^ 2) / td - (td + (k : ℝ) ^ 2) / (td * N) := by
    have h1 : ∑ A ∈ F, ∑ B ∈ F,
        (1 - (s / td) * ((A ∩ B).card : ℝ) +
          ((A ∩ B).card : ℝ) * (((A ∩ B).card : ℝ) - 1) / td -
          (if A = B then (td + (k : ℝ) ^ 2) / td else 0)) =
        N ^ 2 - (s / td) * S1 + S2 / td - N * ((td + (k : ℝ) ^ 2) / td) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
      rw [hdiag]
      have hconst : (∑ _A ∈ F, ∑ _B ∈ F, (1 : ℝ)) = N ^ 2 := by simp [N, sq]
      rw [hconst]
    rw [h1]
    have hlam' : S1 = N ^ 2 * meanInter F := by rw [← hlam]; field_simp [hNne]
    rw [hlam']
    field_simp [hNne, htdne]
  have hstep : 1 - (s / td) * meanInter F + (S2 / N ^ 2) / td - (td + (k : ℝ) ^ 2) / (td * N) ≤
      ((disjPairs F).card : ℝ) / N ^ 2 := by
    rw [← hsum_split]
    exact div_le_div_of_nonneg_right hsum (sq_nonneg N)
  have hcov := covariance_ineq hFne hu_le
  have hcov_div : ((meanInter F) ^ 2 - 2 * u * meanInter F) / td ≤ (S2 / N ^ 2) / td :=
    div_le_div_of_nonneg_right hcov (le_of_lt htdpos)
  have hu0 : 0 ≤ u := by
    obtain ⟨A, hAF⟩ := hFne
    obtain ⟨x, hxA⟩ := hnonempty A hAF
    have hxU : x ∈ ground F := subset_ground hAF hxA
    have hpx0 : 0 ≤ marg F x := by unfold marg; positivity
    exact hpx0.trans (hu_le x hxU)
  -- Complete the square in λ = meanInter F
  have hsq_comp :
      (4 * td - s ^ 2) / (4 * td) - ((t : ℝ) + (d : ℝ)) / td * u ≤
      1 - (s / td) * meanInter F + ((meanInter F) ^ 2 - 2 * u * meanInter F) / td := by
    have hcs : 0 ≤ (meanInter F - (s + 2 * u) / 2) ^ 2 / td := by positivity
    have hu2 : u ^ 2 / td ≤ u / td := div_le_div_of_nonneg_right (by nlinarith) (le_of_lt htdpos)
    have hid : 1 - (s / td) * meanInter F + ((meanInter F) ^ 2 - 2 * u * meanInter F) / td =
        (4 * td - s ^ 2) / (4 * td) - (s * u + u ^ 2) / td +
          (meanInter F - (s + 2 * u) / 2) ^ 2 / td := by
      field_simp [htdne]; ring
    have hlin : (s * u + u ^ 2) / td ≤ ((t : ℝ) + (d : ℝ)) / td * u := by
      have hsu : ((t : ℝ) + (d : ℝ)) / td * u = (s * u + u) / td := by
        dsimp only [s]; field_simp [htdne]; ring
      rw [hsu]
      exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt htdpos)
    linarith
  have hgoal : (4 * (t : ℝ) * (d : ℝ) - ((t : ℝ) + (d : ℝ) - 1) ^ 2) / (4 * (t : ℝ) * (d : ℝ)) =
      (4 * td - s ^ 2) / (4 * td) := by dsimp only [td, s]; ring
  rw [hgoal]
  change (4 * td - s ^ 2) / (4 * td) - ((t : ℝ) + (d : ℝ)) / td * u - (td + (k : ℝ) ^ 2) / (td * N) ≤
    ((disjPairs F).card : ℝ) / N ^ 2
  linarith

/-! ### Part 3: Zero-exponent-loss step reduction and width-3 quadratic ceiling -/

/-- Helper for nonempty sets with no `s` pairwise disjoint members (`s ≥ 2`). -/
private lemma card_le_interval_aux {s k t d M : ℕ} {F : Finset (Finset α)}
    (hs : 2 ≤ s) (ht : 1 ≤ t) (htd : t ≤ d) (hdisc : (t + d - 1) ^ 2 < 4 * t * d)
    (hnonempty : ∀ A ∈ F, A.Nonempty)
    (hdisj_free : ∀ S ⊆ F, S.card = s → ¬ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
    (hdeg : ∀ x, (F.filter (fun A => x ∈ A)).card ≤ M)
    (hint : PairInterInInterval t d F) (hrank : RankLe k F) :
    (t + d - 1) ^ 2 * (4 * t * d - (t + d - 1) ^ 2) ^ (s - 1) * F.card ≤
      4 * ((4 * t * d) ^ (s - 1) - (4 * t * d - (t + d - 1) ^ 2) ^ (s - 1)) *
        ((t + d) * M + t * d + k ^ 2) := by
  by_cases hFe : F = ∅
  · subst hFe; simp
  have hFne : F.Nonempty := Finset.ne_empty_iff_nonempty.mp hFe
  set N : ℝ := (F.card : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr hFne.card_pos
  have hNne : N ≠ 0 := ne_of_gt hNpos
  set td : ℝ := (t : ℝ) * (d : ℝ)
  have htdpos : 0 < td := mul_pos (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr (by omega))
  have htdne : td ≠ 0 := ne_of_gt htdpos
  set Δnat : ℕ := 4 * t * d - (t + d - 1) ^ 2
  have hΔnat_pos : 1 ≤ Δnat := by omega
  have hΔ_cast : (Δnat : ℝ) = 4 * td - ((t : ℝ) + (d : ℝ) - 1) ^ 2 := by
    have hle : (t + d - 1) ^ 2 ≤ 4 * t * d := le_of_lt hdisc
    have htd1 : 1 ≤ t + d := by omega
    dsimp only [Δnat, td]
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_sub htd1]
    push_cast; ring
  have hΔ_le_4t : Δnat ≤ 4 * t := by
    have hid : 4 * (t : ℤ) * (d : ℤ) - ((t : ℤ) + (d : ℤ) - 1) ^ 2 =
        4 * (t : ℤ) - ((d : ℤ) - (t : ℤ) - 1) ^ 2 := by ring
    have hsq : 0 ≤ ((d : ℤ) - (t : ℤ) - 1) ^ 2 := sq_nonneg _
    have hleZ : (Δnat : ℤ) ≤ 4 * (t : ℤ) := by
      have hcast : (Δnat : ℤ) = 4 * (t : ℤ) * (d : ℤ) - ((t : ℤ) + (d : ℤ) - 1) ^ 2 := by
        have hle : (t + d - 1) ^ 2 ≤ 4 * t * d := le_of_lt hdisc
        have htd1 : 1 ≤ t + d := by omega
        dsimp only [Δnat]
        rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_sub htd1]
        push_cast; ring
      linarith
    omega
  set p0 : ℝ := (Δnat : ℝ) / (4 * td)
  have hp0_pos : 0 < p0 := div_pos (Nat.cast_pos.mpr hΔnat_pos) (by positivity)
  have hS2_pos : 1 ≤ (t + d - 1) ^ 2 := by
    have : 1 ≤ t + d - 1 := by omega
    exact Nat.one_le_pow 2 _ this
  have hΔ_lt_4td : Δnat < 4 * t * d := by omega
  have hp0_lt_one : p0 < 1 := by
    dsimp only [p0]
    rw [div_lt_one (by positivity)]
    have h4td_cast : (4 * td) = ((4 * t * d : ℕ) : ℝ) := by dsimp only [td]; push_cast; ring
    rw [h4td_cast]
    exact_mod_cast hΔ_lt_4td
  set u0 : ℝ := (M : ℝ) / N
  set L : ℝ := (((t : ℝ) + (d : ℝ)) / td) * u0 + (td + (k : ℝ) ^ 2) / (td * N)
  have hL_nonneg : 0 ≤ L := by positivity
  -- Verify hereditary base hypothesis for cliqueMass N 2 V
  have hbase : ∀ V ⊆ F, p0 * ((V.card : ℝ) / N) ^ 2 - L * ((V.card : ℝ) / N) ≤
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
        have h1 : ((V.filter (fun A => x ∈ A)).card : ℝ) ≤ (M : ℝ) := by
          have hsub : V.filter (fun A => x ∈ A) ⊆ F.filter (fun A => x ∈ A) :=
            Finset.filter_subset_filter _ hVF
          exact_mod_cast (Finset.card_le_card hsub).trans (hdeg x)
        have h2 : u0 / m = (M : ℝ) / (V.card : ℝ) := by
          simp only [u0, m]; field_simp [hNne, ne_of_gt hVpos]
        rw [h2]
        exact div_le_div_of_nonneg_right h1 (le_of_lt hVpos)
      have h2 := disjPairs_lower_bound_interval (t := t) (d := d) (k := k) (u := u0 / m)
        ht htd hVne (fun A hA => hnonempty A (hVF hA))
        (pairInterInInterval_mono hVF hint) (rankLe_mono hVF hrank) hmarg hum
      have hscale := mul_le_mul_of_nonneg_right h2 (sq_nonneg m)
      have hcm : ((disjPairs V).card : ℝ) / (V.card : ℝ) ^ 2 * m ^ 2 = cliqueMass N 2 V := by
        rw [cliqueMass_two]; simp only [m]; field_simp [hNne, ne_of_gt hVpos]
      rw [hcm] at hscale
      have hlhs :
          ((4 * (t : ℝ) * (d : ℝ) - ((t : ℝ) + (d : ℝ) - 1) ^ 2) / (4 * (t : ℝ) * (d : ℝ)) -
            (((t : ℝ) + (d : ℝ)) / ((t : ℝ) * (d : ℝ))) * (u0 / m) -
            (((t : ℝ) * (d : ℝ) + (k : ℝ) ^ 2) / ((t : ℝ) * (d : ℝ) * (V.card : ℝ)))) * m ^ 2 =
          p0 * m ^ 2 - L * m := by
        have htd_eq : (t : ℝ) * (d : ℝ) = td := rfl
        have h4td : 4 * (t : ℝ) * (d : ℝ) = 4 * td := by dsimp only [td]; ring
        rw [h4td, htd_eq, ← hΔ_cast]
        simp only [p0, L, m]
        field_simp [hNne, ne_of_gt hVpos, htdne]
        ring
      linarith
    · push Not at hum
      have hu0_gt : m < u0 := (one_lt_div hmpos).mp hum
      have hp0_le_coeff : p0 ≤ ((t : ℝ) + (d : ℝ)) / td := by
        dsimp only [p0]
        rw [div_le_div_iff₀ (by positivity) htdpos]
        have h1 : (Δnat : ℝ) ≤ 4 * (t : ℝ) := by exact_mod_cast hΔ_le_4t
        have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        nlinarith
      have hLge : p0 * m ≤ L := by
        have h1 : p0 * m ≤ (((t : ℝ) + (d : ℝ)) / td) * u0 := by
          have : 0 ≤ ((t : ℝ) + (d : ℝ)) / td := by positivity
          nlinarith
        have h2 : 0 ≤ (td + (k : ℝ) ^ 2) / (td * N) := by positivity
        dsimp only [L]; linarith
      have hneg : p0 * m ^ 2 - L * m ≤ 0 := by nlinarith
      exact hneg.trans (cliqueMass_nonneg (le_of_lt hNpos) 2 V)
  -- Apply greedy disjoint-clique bound
  have hind := hereditary_disjoint_bound hFne rfl hp0_pos hp0_lt_one hL_nonneg s hs hdisj_free hbase
  have hLval : L = (((t : ℝ) + (d : ℝ)) * (M : ℝ) + td + (k : ℝ) ^ 2) / (td * N) := by
    simp only [L, u0]; field_simp [hNne, htdne]; ring
  rw [hLval] at hind
  have h1p0 : 1 - p0 = ((t + d - 1 : ℕ) : ℝ) ^ 2 / (4 * td) := by
    have htd1 : 1 ≤ t + d := by omega
    have hS_cast : ((t + d - 1 : ℕ) : ℝ) = (t : ℝ) + (d : ℝ) - 1 := by
      rw [Nat.cast_sub htd1]; push_cast; rfl
    dsimp only [p0]
    rw [hΔ_cast, hS_cast]
    field_simp [htdne]; ring
  have hp0_pow : p0 ^ (s - 1) = (Δnat : ℝ) ^ (s - 1) / (4 * td) ^ (s - 1) := by
    dsimp only [p0]; rw [div_pow]
  rw [h1p0, hp0_pow] at hind
  have hden_pos : (0 : ℝ) < (4 * td) ^ (s - 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hind
    (show (0 : ℝ) ≤ (4 * td) * (4 * td) ^ (s - 1) * N by positivity)
  have hlhs : (4 * td) * (4 * td) ^ (s - 1) * N *
      (((t + d - 1 : ℕ) : ℝ) ^ 2 / (4 * td) * ((Δnat : ℝ) ^ (s - 1) / (4 * td) ^ (s - 1))) =
      ((t + d - 1 : ℕ) : ℝ) ^ 2 * (Δnat : ℝ) ^ (s - 1) * N := by
    field_simp [htdne, ne_of_gt hden_pos]
  have hrhs : (4 * td) * (4 * td) ^ (s - 1) * N *
      ((((t : ℝ) + (d : ℝ)) * (M : ℝ) + td + (k : ℝ) ^ 2) / (td * N) *
        (1 - (Δnat : ℝ) ^ (s - 1) / (4 * td) ^ (s - 1))) =
      4 * ((4 * td) ^ (s - 1) - (Δnat : ℝ) ^ (s - 1)) *
        (((t : ℝ) + (d : ℝ)) * (M : ℝ) + td + (k : ℝ) ^ 2) := by
    field_simp [hNne, htdne, ne_of_gt hden_pos]
  have hreal : ((t + d - 1 : ℕ) : ℝ) ^ 2 * (Δnat : ℝ) ^ (s - 1) * N ≤
      4 * ((4 * td) ^ (s - 1) - (Δnat : ℝ) ^ (s - 1)) *
        (((t : ℝ) + (d : ℝ)) * (M : ℝ) + td + (k : ℝ) ^ 2) := by
    linarith
  have h4td_cast : (4 * td) = ((4 * t * d : ℕ) : ℝ) := by dsimp only [td]; push_cast; ring
  have htd_cast : td = ((t * d : ℕ) : ℝ) := by dsimp only [td]; push_cast; ring
  have hpow_le : Δnat ^ (s - 1) ≤ (4 * t * d) ^ (s - 1) :=
    Nat.pow_le_pow_left (le_of_lt hΔ_lt_4td) _
  have hdiff_cast : (((4 * t * d) ^ (s - 1) - Δnat ^ (s - 1) : ℕ) : ℝ) =
      (4 * td) ^ (s - 1) - (Δnat : ℝ) ^ (s - 1) := by
    rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow, h4td_cast]
  rw [← hdiff_cast, htd_cast] at hreal
  dsimp only [N] at hreal
  exact_mod_cast hreal

/-- **Main Interval-Reduction Step Theorem (Single-Exponential in `r`):**
If `r ≥ 3`, `1 ≤ t ≤ d`, `(t + d - 1)^2 < 4 t d`, and `F` is an `r`-sunflower-free family
of sets of size at most `k` with `PairInterInInterval t d F` and maximum point degree `≤ M`,
then with `Δ = 4 t d - (t + d - 1)^2`,
`(t + d - 1)^2 * Δ^{r-1} * |F| ≤ 4 * ((4 t d)^{r-1} - Δ^{r-1}) * ((t + d) M + t d + k^2)`. -/
theorem card_le_of_pairInterInInterval_step {r k t d M : ℕ} {F : Finset (Finset α)}
    (hr : 3 ≤ r) (ht : 1 ≤ t) (htd : t ≤ d) (hdisc : (t + d - 1) ^ 2 < 4 * t * d)
    (hsf : SunflowerFree r F) (hint : PairInterInInterval t d F) (hrank : RankLe k F)
    (hdeg : ∀ x, (F.filter (fun A => x ∈ A)).card ≤ M) :
    (t + d - 1) ^ 2 * (4 * t * d - (t + d - 1) ^ 2) ^ (r - 1) * F.card ≤
      4 * ((4 * t * d) ^ (r - 1) - (4 * t * d - (t + d - 1) ^ 2) ^ (r - 1)) *
        ((t + d) * M + t * d + k ^ 2) := by
  by_cases hempty : (∅ : Finset α) ∈ F
  · let F' := F.erase ∅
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
    have hdeg' : ∀ x, (F'.filter (fun A => x ∈ A)).card ≤ M := fun x =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hF'sub)).trans (hdeg x)
    have haux := card_le_interval_aux (s := r - 1) (k := k) (t := t) (d := d) (M := M)
      (by omega) ht htd hdisc hnonempty hdisj hdeg'
      (pairInterInInterval_mono hF'sub hint) (rankLe_mono hF'sub hrank)
    have hcard : F.card = F'.card + 1 := (Finset.card_erase_add_one hempty).symm
    set S2 := (t + d - 1) ^ 2
    set A := 4 * t * d
    set Δ := A - S2
    set W := (t + d) * M + t * d + k ^ 2
    have hΔ_add : Δ + S2 = A := Nat.sub_add_cancel (le_of_lt hdisc)
    have hΔleA : Δ ≤ A := Nat.sub_le A S2
    have hpow_le1 : Δ ^ (r - 1 - 1) ≤ A ^ (r - 1 - 1) := Nat.pow_le_pow_left hΔleA _
    have hpow_le2 : Δ ^ (r - 1) ≤ A ^ (r - 1) := Nat.pow_le_pow_left hΔleA _
    have hsub_r : r - 1 = (r - 1 - 1) + 1 := by omega
    have hΔ_pow : Δ ^ (r - 1) = Δ * Δ ^ (r - 1 - 1) := by
      calc Δ ^ (r - 1) = Δ ^ ((r - 1 - 1) + 1) := congrArg (Δ ^ ·) hsub_r
        _ = Δ * Δ ^ (r - 1 - 1) := by rw [pow_succ]; ring
    have hA_pow : A ^ (r - 1) = A * A ^ (r - 1 - 1) := by
      calc A ^ (r - 1) = A ^ ((r - 1 - 1) + 1) := congrArg (A ^ ·) hsub_r
        _ = A * A ^ (r - 1 - 1) := by rw [pow_succ]; ring
    have hΔ_le_4W : Δ ≤ 4 * W := by
      have htdW : t * d ≤ W := by dsimp only [W]; omega
      have hA_eq : A = 4 * (t * d) := by dsimp only [A]; ring
      omega
    -- Finish via exact integer cancellation using Δ + S2 = A
    have hauxZ : (S2 : ℤ) * (Δ : ℤ) ^ (r - 1 - 1) * (F'.card : ℤ) ≤
        4 * ((A : ℤ) ^ (r - 1 - 1) - (Δ : ℤ) ^ (r - 1 - 1)) * (W : ℤ) := by
      have h1 : (((A ^ (r - 1 - 1) - Δ ^ (r - 1 - 1) : ℕ) : ℤ)) =
          (A : ℤ) ^ (r - 1 - 1) - (Δ : ℤ) ^ (r - 1 - 1) := by
        rw [Nat.cast_sub hpow_le1]; push_cast; rfl
      rw [← h1]
      exact_mod_cast haux
    have hgoalZ : (S2 : ℤ) * (Δ : ℤ) ^ (r - 1) * (F.card : ℤ) ≤
        4 * ((A : ℤ) ^ (r - 1) - (Δ : ℤ) ^ (r - 1)) * (W : ℤ) := by
      have hΔ_addZ : (Δ : ℤ) + (S2 : ℤ) = (A : ℤ) := by exact_mod_cast hΔ_add
      have hΔ_powZ : (Δ : ℤ) ^ (r - 1) = (Δ : ℤ) * (Δ : ℤ) ^ (r - 1 - 1) := by
        exact_mod_cast hΔ_pow
      have hA_powZ : (A : ℤ) ^ (r - 1) = (A : ℤ) * (A : ℤ) ^ (r - 1 - 1) := by
        exact_mod_cast hA_pow
      have hcardZ : (F.card : ℤ) = (F'.card : ℤ) + 1 := by exact_mod_cast hcard
      have hpow_le1Z : (Δ : ℤ) ^ (r - 1 - 1) ≤ (A : ℤ) ^ (r - 1 - 1) := by
        exact_mod_cast hpow_le1
      have hΔ_le_4WZ : (Δ : ℤ) ≤ 4 * (W : ℤ) := by exact_mod_cast hΔ_le_4W
      have h1 : (S2 : ℤ) * (Δ : ℤ) ^ (r - 1) * (F'.card : ℤ) ≤
          4 * ((Δ : ℤ) * (A : ℤ) ^ (r - 1 - 1) - (Δ : ℤ) ^ (r - 1)) * (W : ℤ) := by
        have hmul := mul_le_mul_of_nonneg_left hauxZ (Nat.cast_nonneg Δ)
        rw [hΔ_powZ]; linarith
      have h2 : (S2 : ℤ) * (Δ : ℤ) ^ (r - 1) ≤
          4 * ((S2 : ℤ) * (A : ℤ) ^ (r - 1 - 1)) * (W : ℤ) := by
        have hstep1 : (Δ : ℤ) ^ (r - 1) ≤ 4 * (W : ℤ) * (A : ℤ) ^ (r - 1 - 1) := by
          rw [hΔ_powZ]
          have hnn1 : (0 : ℤ) ≤ (Δ : ℤ) := Nat.cast_nonneg Δ
          have hnn2 : (0 : ℤ) ≤ (A : ℤ) ^ (r - 1 - 1) := by positivity
          nlinarith
        have hnnS : (0 : ℤ) ≤ (S2 : ℤ) := Nat.cast_nonneg S2
        nlinarith
      have hsum : (S2 : ℤ) * (Δ : ℤ) ^ (r - 1) * (F'.card : ℤ) + (S2 : ℤ) * (Δ : ℤ) ^ (r - 1) ≤
          4 * ((Δ : ℤ) * (A : ℤ) ^ (r - 1 - 1) - (Δ : ℤ) ^ (r - 1)) * (W : ℤ) +
          4 * ((S2 : ℤ) * (A : ℤ) ^ (r - 1 - 1)) * (W : ℤ) := add_le_add h1 h2
      have hlhs_eq : (S2 : ℤ) * (Δ : ℤ) ^ (r - 1) * (F.card : ℤ) =
          (S2 : ℤ) * (Δ : ℤ) ^ (r - 1) * (F'.card : ℤ) + (S2 : ℤ) * (Δ : ℤ) ^ (r - 1) := by
        rw [hcardZ]; ring
      have hrhs_eq : 4 * ((Δ : ℤ) * (A : ℤ) ^ (r - 1 - 1) - (Δ : ℤ) ^ (r - 1)) * (W : ℤ) +
          4 * ((S2 : ℤ) * (A : ℤ) ^ (r - 1 - 1)) * (W : ℤ) =
          4 * ((A : ℤ) ^ (r - 1) - (Δ : ℤ) ^ (r - 1)) * (W : ℤ) := by
        rw [hA_powZ, ← hΔ_addZ]; ring
      linarith
    have h2 : (((A ^ (r - 1) - Δ ^ (r - 1) : ℕ) : ℤ)) = (A : ℤ) ^ (r - 1) - (Δ : ℤ) ^ (r - 1) := by
      rw [Nat.cast_sub hpow_le2]; push_cast; rfl
    rw [← h2] at hgoalZ
    exact_mod_cast hgoalZ
  · have hnonempty : ∀ A ∈ F, A.Nonempty := fun A hA =>
      Finset.ne_empty_iff_nonempty.mp (fun h => hempty (h ▸ hA))
    have hdisj : ∀ S ⊆ F, S.card = r → ¬ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B :=
      fun S hSF hScard hSdisj => hsf S hSF hScard (isSunflower_of_pairwiseDisjoint hSdisj)
    exact card_le_interval_aux (s := r) (k := k) (t := t) (d := d) (M := M)
      (by omega) ht htd hdisc hnonempty hdisj hdeg hint hrank

/-- Explicit single-exponential-in-`r` constant `C(r, t)` for the shifted width-3 interval
`{0, t, t+1, t+2}`. -/
def intervalWidthTwoConst (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 4 * (4 ^ (r - 1) - 1) * (4 * (r - 1) ^ 3 + 1)
  | t + 2 =>
      4 * (4 * (t + 2) * (t + 4)) ^ (r - 1) *
        ((2 * t + 6) * intervalWidthTwoConst r (t + 1) + (t + 2) * (t + 4) + 1)

/-- **Shifted Cap-Interval Quadratic Ceiling (`M_r(k, {0, t, t+1, t+2}) = O_{r,t}(k^2)`):**
For every fixed petal count `r ≥ 3`, shift `t ≥ 1`, and rank `k ≥ 1`, every `r`-sunflower-free
family `F` of sets of size at most `k` whose nonzero pairwise intersections all lie in
`{t, t + 1, t + 2}` satisfies `|F| ≤ intervalWidthTwoConst r t * k^2`. -/
theorem card_le_of_pairInterInInterval_width_two {r k : ℕ} (hr : 3 ≤ r) (hk : 1 ≤ k) :
    ∀ t : ℕ, 1 ≤ t → ∀ {F : Finset (Finset α)},
      SunflowerFree r F → PairInterInInterval t (t + 2) F → RankLe k F →
      F.card ≤ intervalWidthTwoConst r t * k ^ 2
  | 0, ht, _, _, _, _ => by omega
  | 1, _, F, hsf, hint, hrank => by
      have hcap : PairCap 3 F := pairInterInInterval_one_iff.mp hint
      have h3 := card_le_of_pairCap_three hr hk hsf hcap hrank
      dsimp only [intervalWidthTwoConst]
      omega
  | t + 2, _, F, hsf, hint, hrank => by
      set M : ℕ := intervalWidthTwoConst r (t + 1) * k ^ 2
      have hdeg : ∀ x, (F.filter (fun A => x ∈ A)).card ≤ M := by
        intro x
        rw [← card_pointLink]
        exact card_le_of_pairInterInInterval_width_two hr hk (t + 1) (by omega)
          (sunflowerFree_pointLink x hsf)
          (pairInterInInterval_pointLink (t := t + 1) (d := t + 3) x (by omega) hint)
          (rankLe_pointLink x hrank)
      have hdisc : ((t + 2) + (t + 4) - 1) ^ 2 < 4 * (t + 2) * (t + 4) := by
        have h1 : (t + 2) + (t + 4) - 1 = 2 * t + 5 := by omega
        rw [h1]
        nlinarith
      have hstep := card_le_of_pairInterInInterval_step (r := r) (k := k) (t := t + 2) (d := t + 4)
        (M := M) hr (by omega) (by omega) hdisc hsf hint hrank hdeg
      have hΔpos : 1 ≤ 4 * (t + 2) * (t + 4) - ((t + 2) + (t + 4) - 1) ^ 2 := by omega
      have hΔpow : 1 ≤ (4 * (t + 2) * (t + 4) - ((t + 2) + (t + 4) - 1) ^ 2) ^ (r - 1) :=
        Nat.one_le_pow _ _ hΔpos
      have hS2pos : 1 ≤ ((t + 2) + (t + 4) - 1) ^ 2 := by
        have : 1 ≤ (t + 2) + (t + 4) - 1 := by omega
        exact Nat.one_le_pow 2 _ this
      have hlhs : F.card ≤ ((t + 2) + (t + 4) - 1) ^ 2 *
          (4 * (t + 2) * (t + 4) - ((t + 2) + (t + 4) - 1) ^ 2) ^ (r - 1) * F.card := by
        have hprod : 1 ≤ ((t + 2) + (t + 4) - 1) ^ 2 *
            (4 * (t + 2) * (t + 4) - ((t + 2) + (t + 4) - 1) ^ 2) ^ (r - 1) :=
          Nat.mul_pos hS2pos hΔpow
        nlinarith
      have hsub_le : (4 * (t + 2) * (t + 4)) ^ (r - 1) -
          (4 * (t + 2) * (t + 4) - ((t + 2) + (t + 4) - 1) ^ 2) ^ (r - 1) ≤
          (4 * (t + 2) * (t + 4)) ^ (r - 1) := Nat.sub_le _ _
      have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
      have hW : ((t + 2) + (t + 4)) * M + (t + 2) * (t + 4) + k ^ 2 ≤
          ((2 * t + 6) * intervalWidthTwoConst r (t + 1) + (t + 2) * (t + 4) + 1) * k ^ 2 := by
        dsimp only [M]
        have h1 : (t + 2) * (t + 4) ≤ (t + 2) * (t + 4) * k ^ 2 := by nlinarith
        have h2 : (t + 2) + (t + 4) = 2 * t + 6 := by omega
        rw [h2]; nlinarith
      dsimp only [intervalWidthTwoConst]
      calc F.card
          ≤ ((t + 2) + (t + 4) - 1) ^ 2 *
              (4 * (t + 2) * (t + 4) - ((t + 2) + (t + 4) - 1) ^ 2) ^ (r - 1) * F.card := hlhs
        _ ≤ 4 * ((4 * (t + 2) * (t + 4)) ^ (r - 1) -
              (4 * (t + 2) * (t + 4) - ((t + 2) + (t + 4) - 1) ^ 2) ^ (r - 1)) *
              (((t + 2) + (t + 4)) * M + (t + 2) * (t + 4) + k ^ 2) := hstep
        _ ≤ 4 * (4 * (t + 2) * (t + 4)) ^ (r - 1) *
              (((t + 2) + (t + 4)) * M + (t + 2) * (t + 4) + k ^ 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hsub_le)
        _ ≤ 4 * (4 * (t + 2) * (t + 4)) ^ (r - 1) *
              (((2 * t + 6) * intervalWidthTwoConst r (t + 1) + (t + 2) * (t + 4) + 1) * k ^ 2) :=
            Nat.mul_le_mul_left _ hW
        _ = 4 * (4 * (t + 2) * (t + 4)) ^ (r - 1) *
              ((2 * t + 6) * intervalWidthTwoConst r (t + 1) + (t + 2) * (t + 4) + 1) * k ^ 2 := by
            ring

/-- **Cap-four without singletons is quadratic (`M_r(k, {0, 2, 3, 4}) = O_r(k^2)`):**
Direct specialization of `card_le_of_pairInterInInterval_step` at `t = 2, d = 4` (`Δ = 7`, `4 t d = 32`).
At `r = 3`, this gives `3675 * |F| ≤ 3900 * 3987 * k^2`, i.e., `|F| ≤ 4231 k^2`. -/
theorem card_le_cap_four_no_singletons {r k : ℕ} {F : Finset (Finset α)}
    (hr : 3 ≤ r) (hk : 1 ≤ k) (hsf : SunflowerFree r F)
    (hint : PairInterInInterval 2 4 F) (hrank : RankLe k F) :
    75 * 7 ^ (r - 1) * F.card ≤
      4 * (32 ^ (r - 1) - 7 ^ (r - 1)) *
        (2 * (4 * (4 ^ (r - 1) - 1) * (4 * (r - 1) ^ 3 + 1)) + 27) * k ^ 2 := by
  set C3 := 4 * (4 ^ (r - 1) - 1) * (4 * (r - 1) ^ 3 + 1)
  have hdeg : ∀ x, (F.filter (fun A => x ∈ A)).card ≤ (C3 * k ^ 2) / 9 := by
    intro x
    rw [← card_pointLink]
    have hx := card_le_of_pairCap_three hr hk (sunflowerFree_pointLink x hsf)
      (pairCap_pointLink_of_interval (d := 3) x hint) (rankLe_pointLink x hrank)
    dsimp only [C3]; omega
  have hstep := card_le_of_pairInterInInterval_step (r := r) (k := k) (t := 2) (d := 4)
    (M := (C3 * k ^ 2) / 9) hr (by omega) (by omega) (by norm_num) hsf hint hrank hdeg
  have hM18 : 18 * ((C3 * k ^ 2) / 9) ≤ 2 * C3 * k ^ 2 := by
    have hdiv : 9 * ((C3 * k ^ 2) / 9) ≤ C3 * k ^ 2 := Nat.mul_div_le _ 9
    have hmul : 2 * C3 * k ^ 2 = 2 * (C3 * k ^ 2) := by ring
    omega
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
  have hW : 3 * ((2 + 4) * ((C3 * k ^ 2) / 9) + 2 * 4 + k ^ 2) ≤ (2 * C3 + 27) * k ^ 2 := by
    have h24 : 24 ≤ 24 * k ^ 2 := by nlinarith
    nlinarith
  have hnorm1 : (2 + 4 - 1) ^ 2 = 25 := by norm_num
  have hnorm2 : 4 * 2 * 4 - (2 + 4 - 1) ^ 2 = 7 := by norm_num
  have hnorm3 : 4 * 2 * 4 = 32 := by norm_num
  rw [hnorm2, hnorm1, hnorm3] at hstep
  calc 75 * 7 ^ (r - 1) * F.card
      = 3 * (25 * 7 ^ (r - 1) * F.card) := by ring
    _ ≤ 3 * (4 * (32 ^ (r - 1) - 7 ^ (r - 1)) * ((2 + 4) * ((C3 * k ^ 2) / 9) + 2 * 4 + k ^ 2)) :=
        Nat.mul_le_mul_left 3 hstep
    _ = 4 * (32 ^ (r - 1) - 7 ^ (r - 1)) * (3 * ((2 + 4) * ((C3 * k ^ 2) / 9) + 2 * 4 + k ^ 2)) := by
        ring
    _ ≤ 4 * (32 ^ (r - 1) - 7 ^ (r - 1)) * ((2 * C3 + 27) * k ^ 2) :=
        Nat.mul_le_mul_left _ hW
    _ = 4 * (32 ^ (r - 1) - 7 ^ (r - 1)) * (2 * C3 + 27) * k ^ 2 := by ring

/-- **Cap-six with minimum nonzero intersection 3 is cubic (`M_r(k, {0, 3, 4, 5, 6}) = O_r(k^3)`):**
Cascades `(3, 6) → (2, 5) → cap 4` using zero-exponent-loss reductions at both steps
(`8^2 < 72` and `6^2 < 40`), saving three factors of `k` over naive `k^6` with single-exponential
`r`-dependence. -/
theorem card_le_cap_six_min_three {r k : ℕ} {F : Finset (Finset α)}
    (hr : 3 ≤ r) (hk : 1 ≤ k) (hsf : SunflowerFree r F)
    (hint : PairInterInInterval 3 6 F) (hrank : RankLe k F) :
    ∃ C : ℕ, C = 4 * 72 ^ (r - 1) *
      (9 * (4 * 40 ^ (r - 1) *
        (7 * ((r - 1) * (4 * (4 ^ (r - 1) - 1) * (4 * (r - 1) ^ 3 + 1))) + 11)) + 19) ∧
      F.card ≤ C * k ^ 3 := by
  refine ⟨_, rfl, ?_⟩
  set C3 := 4 * (4 ^ (r - 1) - 1) * (4 * (r - 1) ^ 3 + 1)
  set C4 := (r - 1) * C3
  set C5 := 4 * 40 ^ (r - 1) * (7 * C4 + 11)
  have hdeg25 : ∀ {G : Finset (Finset α)},
      SunflowerFree r G → PairInterInInterval 2 5 G → RankLe k G → G.card ≤ C5 * k ^ 3 := by
    intro G hGsf hGint hGrank
    have hGdeg : ∀ x, (G.filter (fun A => x ∈ A)).card ≤ C4 * k ^ 3 := by
      intro x
      rw [← card_pointLink]
      have hx := card_le_of_pairCap hr hk 4 (by omega)
        (sunflowerFree_pointLink x hGsf)
        (pairCap_pointLink_of_interval (d := 4) x hGint)
        (rankLe_pointLink x hGrank)
      have hsub1 : 4 - 3 = 1 := rfl
      have hsub2 : 4 - 1 = 3 := rfl
      rw [hsub1, hsub2, pow_one] at hx
      dsimp only [C4, C3]; omega
    have hstep25 := card_le_of_pairInterInInterval_step (r := r) (k := k) (t := 2) (d := 5)
      (M := C4 * k ^ 3) hr (by omega) (by omega) (by norm_num) hGsf hGint hGrank hGdeg
    have hk2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by omega)
    have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k hk
    have hW : (2 + 5) * (C4 * k ^ 3) + 2 * 5 + k ^ 2 ≤ (7 * C4 + 11) * k ^ 3 := by nlinarith
    have hΔ1 : 1 ≤ (2 + 5 - 1) ^ 2 * (4 * 2 * 5 - (2 + 5 - 1) ^ 2) ^ (r - 1) := by
      have h1 : (2 + 5 - 1) ^ 2 = 36 := by norm_num
      have h2 : 4 * 2 * 5 - (2 + 5 - 1) ^ 2 = 4 := by norm_num
      rw [h2, h1]
      have hp : 1 ≤ 4 ^ (r - 1) := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    have h40 : 4 * 2 * 5 = 40 := by norm_num
    have hsub25 : 40 ^ (r - 1) - (4 * 2 * 5 - (2 + 5 - 1) ^ 2) ^ (r - 1) ≤ 40 ^ (r - 1) :=
      Nat.sub_le _ _
    rw [h40] at hstep25
    dsimp only [C5]
    calc G.card
        ≤ (2 + 5 - 1) ^ 2 * (4 * 2 * 5 - (2 + 5 - 1) ^ 2) ^ (r - 1) * G.card := by nlinarith
      _ ≤ 4 * (40 ^ (r - 1) - (40 - (2 + 5 - 1) ^ 2) ^ (r - 1)) *
            ((2 + 5) * (C4 * k ^ 3) + 2 * 5 + k ^ 2) := hstep25
      _ ≤ 4 * 40 ^ (r - 1) * ((2 + 5) * (C4 * k ^ 3) + 2 * 5 + k ^ 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.sub_le _ _))
      _ ≤ 4 * 40 ^ (r - 1) * ((7 * C4 + 11) * k ^ 3) := Nat.mul_le_mul_left _ hW
      _ = 4 * 40 ^ (r - 1) * (7 * C4 + 11) * k ^ 3 := by ring
  have hdeg36 : ∀ x, (F.filter (fun A => x ∈ A)).card ≤ C5 * k ^ 3 := by
    intro x
    rw [← card_pointLink]
    exact hdeg25 (sunflowerFree_pointLink x hsf)
      (pairInterInInterval_pointLink (t := 2) (d := 5) x (by omega) hint)
      (rankLe_pointLink x hrank)
  have hstep36 := card_le_of_pairInterInInterval_step (r := r) (k := k) (t := 3) (d := 6)
    (M := C5 * k ^ 3) hr (by omega) (by omega) (by norm_num) hsf hint hrank hdeg36
  have hk2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by omega)
  have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k hk
  have hW : (3 + 6) * (C5 * k ^ 3) + 3 * 6 + k ^ 2 ≤ (9 * C5 + 19) * k ^ 3 := by nlinarith
  have hΔ1 : 1 ≤ (3 + 6 - 1) ^ 2 * (4 * 3 * 6 - (3 + 6 - 1) ^ 2) ^ (r - 1) := by
    have h1 : (3 + 6 - 1) ^ 2 = 64 := by norm_num
    have h2 : 4 * 3 * 6 - (3 + 6 - 1) ^ 2 = 8 := by norm_num
    rw [h2, h1]
    have hp : 1 ≤ 8 ^ (r - 1) := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  have h72 : 4 * 3 * 6 = 72 := by norm_num
  rw [h72] at hstep36
  calc F.card
      ≤ (3 + 6 - 1) ^ 2 * (4 * 3 * 6 - (3 + 6 - 1) ^ 2) ^ (r - 1) * F.card := by nlinarith
    _ ≤ 4 * (72 ^ (r - 1) - (72 - (3 + 6 - 1) ^ 2) ^ (r - 1)) *
          ((3 + 6) * (C5 * k ^ 3) + 3 * 6 + k ^ 2) := hstep36
    _ ≤ 4 * 72 ^ (r - 1) * ((3 + 6) * (C5 * k ^ 3) + 3 * 6 + k ^ 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.sub_le _ _))
    _ ≤ 4 * 72 ^ (r - 1) * ((9 * C5 + 19) * k ^ 3) := Nat.mul_le_mul_left _ hW
    _ = 4 * 72 ^ (r - 1) * (9 * C5 + 19) * k ^ 3 := by ring

/-! ### Part 4: Matching quadratic lower bound for `{0, t, t+1, t+2}` and Proposition 1.3 -/

/-- Ground universe for the shifted cap-2 construction (Proposition 1.3 + `t - 1` global points). -/
inductive QuadGround (F : Type*) (s : ℕ)
  | graph (j : Fin 2) (t y : F)
  | slope (u : F)
  | pair (u : F) (p : Finset F)
  | global (i : Fin s)
  deriving DecidableEq

section QuadField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Row `R(u, v)` of the shifted quadratic construction over any finite field `F`. -/
def quadRow (s : ℕ) (p : F × F) : Finset (QuadGround F s) :=
  let u := p.1
  let v := p.2
  ((Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ : Finset F)).image
      (fun jt => QuadGround.graph jt.1 jt.2 (v + (if jt.1 = 1 then u ^ 2 else 0) - jt.2 * u)) ∪
    {QuadGround.slope u} ∪
    ((Finset.univ : Finset F).erase v).image (fun w => QuadGround.pair u {v, w}) ∪
    (Finset.univ : Finset (Fin s)).image QuadGround.global

/-- Membership characterizations for each block of `quadRow`. -/
lemma mem_quadRow_graph (s : ℕ) (u v : F) (j : Fin 2) (t y : F) :
    QuadGround.graph j t y ∈ quadRow s (u, v) ↔
      v + (if j = 1 then u ^ 2 else 0) - t * u = y := by
  unfold quadRow
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    Finset.mem_singleton, Finset.mem_erase, and_true, true_and, reduceCtorEq,
    QuadGround.graph.injEq, and_false, false_or, or_false, exists_false]
  constructor
  · rintro ⟨⟨j', t'⟩, rfl, rfl, hy⟩; exact hy
  · intro hy; exact ⟨(j, t), rfl, rfl, hy⟩

lemma mem_quadRow_slope (s : ℕ) (u v u' : F) :
    QuadGround.slope u' ∈ quadRow s (u, v) ↔ u' = u := by
  unfold quadRow
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    Finset.mem_singleton, Finset.mem_erase, and_true, true_and, reduceCtorEq,
    QuadGround.slope.injEq, and_false, false_or, or_false, exists_false]

lemma mem_quadRow_pair (s : ℕ) (u v u' : F) (p : Finset F) :
    QuadGround.pair u' p ∈ quadRow s (u, v) ↔ u' = u ∧ ∃ w : F, w ≠ v ∧ ({v, w} : Finset F) = p := by
  unfold quadRow
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    Finset.mem_singleton, Finset.mem_erase, and_true, true_and, reduceCtorEq,
    QuadGround.pair.injEq, and_false, false_or, or_false, exists_false]
  constructor
  · rintro ⟨w, hw, hu, hp⟩; exact ⟨hu.symm, w, hw, hp⟩
  · rintro ⟨rfl, w, hw, hp⟩; exact ⟨w, hw, rfl, hp⟩

lemma mem_quadRow_global (s : ℕ) (u v : F) (i : Fin s) :
    QuadGround.global i ∈ quadRow s (u, v) := by
  unfold quadRow
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

lemma card_quadRow (s : ℕ) (p : F × F) :
    (quadRow s p).card = 3 * Fintype.card F + s := by
  rcases p with ⟨u, v⟩
  unfold quadRow
  set B1 := ((Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ : Finset F)).image
    (fun jt => (QuadGround.graph jt.1 jt.2 (v + (if jt.1 = 1 then u ^ 2 else 0) - jt.2 * u) : QuadGround F s))
  set B2 : Finset (QuadGround F s) := {QuadGround.slope u}
  set B3 := ((Finset.univ : Finset F).erase v).image (fun w => (QuadGround.pair u {v, w} : QuadGround F s))
  set B4 := (Finset.univ : Finset (Fin s)).image (QuadGround.global : Fin s → QuadGround F s)
  have hd12 : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
    simp [B2] at hz2
  have hd123 : Disjoint (B1 ∪ B2) B3 := by
    rw [Finset.disjoint_left]; intro z hz12 hz3
    rcases Finset.mem_image.mp hz3 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp hz12 with hz1 | hz2
    · rcases Finset.mem_image.mp hz1 with ⟨_, _, h⟩; cases h
    · simp [B2] at hz2
  have hd1234 : Disjoint (B1 ∪ B2 ∪ B3) B4 := by
    rw [Finset.disjoint_left]; intro z hz123 hz4
    rcases Finset.mem_image.mp hz4 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp hz123 with hz12 | hz3
    · rcases Finset.mem_union.mp hz12 with hz1 | hz2
      · rcases Finset.mem_image.mp hz1 with ⟨_, _, h⟩; cases h
      · simp [B2] at hz2
    · rcases Finset.mem_image.mp hz3 with ⟨_, _, h⟩; cases h
  have hB1 : B1.card = 2 * Fintype.card F := by
    rw [Finset.card_image_of_injective _ (fun a b hab => by
      injection hab with h1 h2 _
      exact Prod.ext h1 h2)]
    simp
  have hB2 : B2.card = 1 := Finset.card_singleton _
  have hB3 : B3.card = Fintype.card F - 1 := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    · intro w₁ hw₁ w₂ hw₂ heq
      injection heq with _ hset
      have hw1ne : w₁ ≠ v := (Finset.mem_erase.mp hw₁).1
      have hmem : w₁ ∈ ({v, w₂} : Finset F) := by rw [← hset]; simp
      simp [hw1ne] at hmem
      exact hmem
  have hB4 : B4.card = s := by
    rw [Finset.card_image_of_injective _ (fun i j h => by injection h)]
    simp
  rw [Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
    Finset.card_union_of_disjoint hd12, hB1, hB2, hB3, hB4]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  omega

lemma quadRow_injective (s : ℕ) : Function.Injective (quadRow (F := F) s) := by
  intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
  have hu : QuadGround.slope u₁ ∈ quadRow s (u₂, v₂) := by
    rw [← heq, mem_quadRow_slope]
  have hu_eq : u₁ = u₂ := (mem_quadRow_slope s u₂ v₂ u₁).mp hu
  subst hu_eq
  have hv : QuadGround.graph 0 0 v₁ ∈ quadRow s (u₁, v₂) := by
    rw [← heq, mem_quadRow_graph]; simp
  have hv_eq : v₁ = v₂ := by
    have h := (mem_quadRow_graph s u₁ v₂ 0 0 v₁).mp hv
    simp at h
    exact h.symm
  exact Prod.ext rfl hv_eq

/-- Every pair of distinct rows in `quadRow s` intersects in exact size `2 + s`. -/
lemma card_inter_quadRow (s : ℕ) {p₁ p₂ : F × F} (hne : p₁ ≠ p₂) :
    (quadRow s p₁ ∩ quadRow s p₂).card = 2 + s := by
  rcases p₁ with ⟨u₁, v₁⟩
  rcases p₂ with ⟨u₂, v₂⟩
  by_cases hu : u₁ = u₂
  · subst hu
    have hv : v₁ ≠ v₂ := fun h => hne (Prod.ext rfl h)
    have hinter : quadRow s (u₁, v₁) ∩ quadRow s (u₁, v₂) =
        {QuadGround.slope u₁, QuadGround.pair u₁ {v₁, v₂}} ∪
          (Finset.univ : Finset (Fin s)).image QuadGround.global := by
      ext z
      cases z with
      | graph j t y =>
          simp only [Finset.mem_inter, mem_quadRow_graph, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq,
            or_false, exists_false, iff_false, not_and]
          intro h1 h2
          exact hv (by linear_combination h1 - h2)
      | slope u' =>
          simp only [Finset.mem_inter, mem_quadRow_slope, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq,
            QuadGround.slope.injEq, or_false, exists_false, and_self]
      | pair u' p =>
          simp only [Finset.mem_inter, mem_quadRow_pair, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq,
            QuadGround.pair.injEq, false_or, or_false, exists_false]
          constructor
          · rintro ⟨⟨rfl, w₁, _, rfl⟩, ⟨_, w₂, _, hp⟩⟩
            have hv2in : v₂ ∈ ({v₁, w₁} : Finset F) := by rw [← hp]; simp
            have hw1 : w₁ = v₂ := by simp [hv.symm] at hv2in; exact hv2in.symm
            rw [hw1]; exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, rfl⟩
            refine ⟨⟨rfl, v₂, hv.symm, rfl⟩, ⟨rfl, v₁, hv, ?_⟩⟩
            ext x; simp [or_comm]
      | global i =>
          simp [mem_quadRow_global]
    rw [hinter]
    have hdisj : Disjoint ({QuadGround.slope u₁, QuadGround.pair u₁ {v₁, v₂}} : Finset (QuadGround F s))
        ((Finset.univ : Finset (Fin s)).image QuadGround.global) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.mp hz2 with ⟨_, _, rfl⟩
      simp at hz1
    have hne_sp : (QuadGround.slope u₁ : QuadGround F s) ≠ QuadGround.pair u₁ {v₁, v₂} := by
      intro h; cases h
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne_sp,
      Finset.card_image_of_injective _ (fun i j h => by injection h), Finset.card_univ,
      Fintype.card_fin]
  · -- u₁ ≠ u₂: unique meeting point in each of the two graphs j = 0, 1 plus s global elements
    let t0 : F := (v₁ - v₂) / (u₁ - u₂)
    let t1 : F := (v₁ + u₁ ^ 2 - (v₂ + u₂ ^ 2)) / (u₁ - u₂)
    have hdu : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hu
    have ht0_eq : v₁ - t0 * u₁ = v₂ - t0 * u₂ := by
      dsimp only [t0]; field_simp [hdu]; ring
    have ht1_eq : v₁ + u₁ ^ 2 - t1 * u₁ = v₂ + u₂ ^ 2 - t1 * u₂ := by
      dsimp only [t1]; field_simp [hdu]; ring
    have hinter : quadRow s (u₁, v₁) ∩ quadRow s (u₂, v₂) =
        {QuadGround.graph 0 t0 (v₁ - t0 * u₁),
         QuadGround.graph 1 t1 (v₁ + u₁ ^ 2 - t1 * u₁)} ∪
          (Finset.univ : Finset (Fin s)).image QuadGround.global := by
      ext z
      cases z with
      | graph j t y =>
          simp only [Finset.mem_inter, mem_quadRow_graph, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq,
            QuadGround.graph.injEq, or_false, exists_false]
          constructor
          · rintro ⟨h1, h2⟩
            fin_cases j
            · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero] at h1 h2
              have hteq : t = t0 := by
                dsimp only [t0]
                have hdiff : t * (u₁ - u₂) = v₁ - v₂ := by linear_combination h2 - h1
                field_simp [hdu]; linear_combination hdiff
              subst hteq
              exact Or.inl ⟨rfl, rfl, h1.symm⟩
            · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte] at h1 h2
              have hteq : t = t1 := by
                dsimp only [t1]
                have hdiff : t * (u₁ - u₂) = v₁ + u₁ ^ 2 - (v₂ + u₂ ^ 2) := by
                  linear_combination h2 - h1
                field_simp [hdu]; linear_combination hdiff
              subst hteq
              exact Or.inr ⟨rfl, rfl, h1.symm⟩
          · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
            · simp [ht0_eq]
            · simp [ht1_eq]
      | slope u' =>
          simp only [Finset.mem_inter, mem_quadRow_slope, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq,
            or_false, exists_false, iff_false, not_and]
          rintro rfl h2; exact hu h2
      | pair u' p =>
          simp only [Finset.mem_inter, mem_quadRow_pair, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq,
            or_false, exists_false, iff_false]
          rintro ⟨⟨rfl, _⟩, ⟨h2, _⟩⟩; exact hu h2
      | global i =>
          simp [mem_quadRow_global]
    rw [hinter]
    have hdisj : Disjoint
        ({QuadGround.graph 0 t0 (v₁ - t0 * u₁),
          QuadGround.graph 1 t1 (v₁ + u₁ ^ 2 - t1 * u₁)} : Finset (QuadGround F s))
        ((Finset.univ : Finset (Fin s)).image QuadGround.global) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.mp hz2 with ⟨_, _, rfl⟩
      simp at hz1
    have hne_g : (QuadGround.graph 0 t0 (v₁ - t0 * u₁) : QuadGround F s) ≠
        QuadGround.graph 1 t1 (v₁ + u₁ ^ 2 - t1 * u₁) := by
      intro h; cases h
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne_g,
      Finset.card_image_of_injective _ (fun i j h => by injection h), Finset.card_univ,
      Fintype.card_fin]

/-- The shifted quadratic family is `3`-sunflower-free over any finite field `F`. -/
lemma sunflowerFree_quadFamily (s : ℕ) :
    SunflowerFree 3 ((Finset.univ : Finset (F × F)).image (quadRow s)) := by
  intro S hS hScard ⟨K, hK⟩
  -- Extract three distinct sets from S
  obtain ⟨A₁, hA₁S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hS1 : (S.erase A₁).card = 2 := by rw [Finset.card_erase_of_mem hA₁S, hScard]
  obtain ⟨A₂, hA₂S1⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase A₁).card)
  have hS2 : ((S.erase A₁).erase A₂).card = 1 := by rw [Finset.card_erase_of_mem hA₂S1, hS1]
  obtain ⟨A₃, hA₃S2⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase A₁).erase A₂).card)
  have hA₂₁ : A₂ ≠ A₁ := (Finset.mem_erase.mp hA₂S1).1
  have hA₂S : A₂ ∈ S := (Finset.mem_erase.mp hA₂S1).2
  have hA₃₂ : A₃ ≠ A₂ := (Finset.mem_erase.mp hA₃S2).1
  have hA₃S1 : A₃ ∈ S.erase A₁ := (Finset.mem_erase.mp hA₃S2).2
  have hA₃₁ : A₃ ≠ A₁ := (Finset.mem_erase.mp hA₃S1).1
  have hA₃S : A₃ ∈ S := (Finset.mem_erase.mp hA₃S1).2
  rcases Finset.mem_image.mp (hS hA₁S) with ⟨⟨u₁, v₁⟩, _, rfl⟩
  rcases Finset.mem_image.mp (hS hA₂S) with ⟨⟨u₂, v₂⟩, _, rfl⟩
  rcases Finset.mem_image.mp (hS hA₃S) with ⟨⟨u₃, v₃⟩, _, rfl⟩
  have hp12 : (u₁, v₁) ≠ (u₂, v₂) := fun h => hA₂₁ (by rw [h])
  have hp13 : (u₁, v₁) ≠ (u₃, v₃) := fun h => hA₃₁ (by rw [h])
  have hp23 : (u₂, v₂) ≠ (u₃, v₃) := fun h => hA₃₂ (by rw [h])
  have hK12 : quadRow s (u₁, v₁) ∩ quadRow s (u₂, v₂) = K := hK _ hA₁S _ hA₂S hA₂₁.symm
  have hK13 : quadRow s (u₁, v₁) ∩ quadRow s (u₃, v₃) = K := hK _ hA₁S _ hA₃S hA₃₁.symm
  have hK23 : quadRow s (u₂, v₂) ∩ quadRow s (u₃, v₃) = K := hK _ hA₂S _ hA₃S hA₃₂.symm
  -- No two can share the same first coordinate u
  have no_same_u : ∀ a b c : F × F, a ≠ b → a ≠ c → b ≠ c →
      quadRow s a ∩ quadRow s b = quadRow s a ∩ quadRow s c → a.1 ≠ b.1 := by
    rintro ⟨ua, va⟩ ⟨ub, vb⟩ ⟨uc, vc⟩ hab hac hbc heq hEqU
    dsimp only at hEqU; subst hEqU
    have hvab : va ≠ vb := fun h => hab (Prod.ext rfl h)
    have hmem : QuadGround.pair ua {va, vb} ∈ quadRow s (ua, va) ∩ quadRow s (ua, vb) := by
      refine Finset.mem_inter.mpr ⟨(mem_quadRow_pair s ua va ua _).mpr ⟨rfl, vb, hvab.symm, rfl⟩,
        (mem_quadRow_pair s ua vb ua _).mpr ⟨rfl, va, hvab, by ext x; simp [or_comm]⟩⟩
    rw [heq] at hmem
    obtain ⟨huc, w, _, hp⟩ := (mem_quadRow_pair s uc vc ua _).mp (Finset.mem_inter.mp hmem).2
    subst huc
    have hvcin : vc ∈ ({va, vb} : Finset F) := by rw [← hp]; simp
    rcases Finset.mem_insert.mp hvcin with rfl | hvc
    · exact hac rfl
    · simp at hvc; subst hvc; exact hbc rfl
  have hu12 : u₁ ≠ u₂ := no_same_u (u₁, v₁) (u₂, v₂) (u₃, v₃) hp12 hp13 hp23 (hK12.trans hK13.symm)
  have hu13 : u₁ ≠ u₃ := no_same_u (u₁, v₁) (u₃, v₃) (u₂, v₂) hp13 hp12 hp23.symm (hK13.trans hK12.symm)
  have hu23 : u₂ ≠ u₃ := no_same_u (u₂, v₂) (u₃, v₃) (u₁, v₁) hp23 hp12.symm hp13.symm
    (by rw [hK23, ← hK12, Finset.inter_comm])
  -- Extract the unique graph-0 and graph-1 intersection points shared by all three
  let t0 : F := (v₁ - v₂) / (u₁ - u₂)
  let t1 : F := (v₁ + u₁ ^ 2 - (v₂ + u₂ ^ 2)) / (u₁ - u₂)
  have hdu : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hu12
  have ht0_12 : v₁ - t0 * u₁ = v₂ - t0 * u₂ := by dsimp only [t0]; field_simp [hdu]; ring
  have ht1_12 : v₁ + u₁ ^ 2 - t1 * u₁ = v₂ + u₂ ^ 2 - t1 * u₂ := by
    dsimp only [t1]; field_simp [hdu]; ring
  have hg0_12 : QuadGround.graph 0 t0 (v₁ - t0 * u₁) ∈ quadRow s (u₁, v₁) ∩ quadRow s (u₂, v₂) :=
    Finset.mem_inter.mpr ⟨(mem_quadRow_graph s u₁ v₁ 0 t0 _).mpr (by simp),
      (mem_quadRow_graph s u₂ v₂ 0 t0 _).mpr (by simp [ht0_12])⟩
  have hg1_12 : QuadGround.graph 1 t1 (v₁ + u₁ ^ 2 - t1 * u₁) ∈
      quadRow s (u₁, v₁) ∩ quadRow s (u₂, v₂) :=
    Finset.mem_inter.mpr ⟨(mem_quadRow_graph s u₁ v₁ 1 t1 _).mpr (by simp),
      (mem_quadRow_graph s u₂ v₂ 1 t1 _).mpr (by simp [ht1_12])⟩
  have hg0_3 : QuadGround.graph 0 t0 (v₁ - t0 * u₁) ∈ quadRow s (u₃, v₃) := by
    rw [hK12, ← hK13] at hg0_12; exact (Finset.mem_inter.mp hg0_12).2
  have hg1_3 : QuadGround.graph 1 t1 (v₁ + u₁ ^ 2 - t1 * u₁) ∈ quadRow s (u₃, v₃) := by
    rw [hK12, ← hK13] at hg1_12; exact (Finset.mem_inter.mp hg1_12).2
  have ht0_13 : v₃ - t0 * u₃ = v₁ - t0 * u₁ := by
    simpa using (mem_quadRow_graph s u₃ v₃ 0 t0 _).mp hg0_3
  have ht1_13 : v₃ + u₃ ^ 2 - t1 * u₃ = v₁ + u₁ ^ 2 - t1 * u₁ := by
    simpa using (mem_quadRow_graph s u₃ v₃ 1 t1 _).mp hg1_3
  -- Subtracting shows u₁, u₂, u₃ are three distinct roots of X^2 - (t1 - t0) X - (y1 - y0) = 0
  set y0 := v₁ - t0 * u₁
  set y1 := v₁ + u₁ ^ 2 - t1 * u₁
  have hq1 : u₁ ^ 2 - (t1 - t0) * u₁ - (y1 - y0) = 0 := by dsimp only [y0, y1]; ring
  have hq2 : u₂ ^ 2 - (t1 - t0) * u₂ - (y1 - y0) = 0 := by
    dsimp only [y0, y1]; linear_combination ht0_12 - ht1_12
  have hq3 : u₃ ^ 2 - (t1 - t0) * u₃ - (y1 - y0) = 0 := by
    dsimp only [y0, y1]; linear_combination ht1_13 - ht0_13
  have hd12 : (u₁ - u₂) * (u₁ + u₂ - (t1 - t0)) = 0 := by linear_combination hq1 - hq2
  have hd13 : (u₁ - u₃) * (u₁ + u₃ - (t1 - t0)) = 0 := by linear_combination hq1 - hq3
  have hl12 : u₁ + u₂ - (t1 - t0) = 0 :=
    (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr hu12)
  have hl13 : u₁ + u₃ - (t1 - t0) = 0 :=
    (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr hu13)
  have h23 : u₂ - u₃ = 0 := by linear_combination hl12 - hl13
  exact hu23 (sub_eq_zero.mp h23)

/-- Finite-field shifted quadratic lower bound: over any finite field `F` of size `q`,
there is a `(3q + t - 1)`-uniform `3`-sunflower-free family of `q^2` sets in which every pair
of distinct sets intersects in exact size `t + 1`. -/
theorem exists_quadratic_interval_field (t : ℕ) (ht : 1 ≤ t) :
    ∃ G : Finset (Finset (QuadGround F (t - 1))),
      Uniform (3 * Fintype.card F + (t - 1)) G ∧
      (∀ A ∈ G, ∀ B ∈ G, A ≠ B → (A ∩ B).card = t + 1) ∧
      SunflowerFree 3 G ∧
      G.card = (Fintype.card F) ^ 2 := by
  let G := (Finset.univ : Finset (F × F)).image (quadRow (t - 1))
  refine ⟨G, ?_, ?_, sunflowerFree_quadFamily (t - 1), ?_⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨p, _, rfl⟩
    exact card_quadRow (t - 1) p
  · intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨p₁, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨p₂, _, rfl⟩
    have hp : p₁ ≠ p₂ := fun h => hAB (by rw [h])
    rw [card_inter_quadRow (t - 1) hp]
    omega
  · rw [Finset.card_image_of_injective _ (quadRow_injective (t - 1)), Finset.card_univ,
      Fintype.card_prod, sq]

end QuadField

/-- **Matching Universal Quadratic Lower Bound (`M_r(k, {0, t, t+1, t+2}) = Ω(k^2)`):**
For every `r ≥ 3`, `t ≥ 1`, and `k ≥ t + 5`, there exists a `k`-uniform `r`-sunflower-free family
with all pairwise intersections equal to `t + 1` (hence in `{0, t, t+1, t+2}`) and cardinality
strictly exceeding `((k - (t - 1)) / 6)^2`. At `t = 1` this gives `M_r(k, 2) > k^2 / 36` (`k ≥ 6`). -/
theorem exists_quadratic_interval_all_ranks (r t k : ℕ) (hr : 3 ≤ r) (ht : 1 ≤ t)
    (hk : t + 5 ≤ k) :
    ∃ (α : Type) (_ : DecidableEq α) (F : Finset (Finset α)),
      Uniform k F ∧
      PairInterInInterval t (t + 2) F ∧
      SunflowerFree r F ∧
      (k - (t - 1)) ^ 2 < 36 * F.card := by
  let k' := k - (t - 1)
  have hk'6 : 6 ≤ k' := by omega
  let e := Nat.log 2 (k' / 3)
  have hdiv2 : 2 ≤ k' / 3 := by omega
  have he : 1 ≤ e := by
    have : Nat.log 2 2 ≤ e := Nat.log_mono_right hdiv2
    have hlog2 : Nat.log 2 2 = 1 := by decide
    omega
  have hq_le : 2 ^ e ≤ k' / 3 := Nat.pow_log_le_self 2 (by omega)
  have hq_gt : k' / 3 < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hwidth_le : 3 * 2 ^ e + (t - 1) ≤ k := by omega
  have h6q : k' < 6 * 2 ^ e := by
    have h2e : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ, mul_comm]
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  have : Fintype (GaloisField 2 e) := Fintype.ofFinite (GaloisField 2 e)
  have hcard : Fintype.card (GaloisField 2 e) = 2 ^ e := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 e (by omega)
  obtain ⟨G, hunif, hinter, hsf3, hGcard⟩ :=
    exists_quadratic_interval_field (F := GaloisField 2 e) t ht
  rw [hcard] at hunif hGcard
  -- Privately pad each set to exact size k
  let d := k - (3 * 2 ^ e + (t - 1))
  let α := QuadGround (GaloisField 2 e) (t - 1)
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
  · intro B hB
    rcases Finset.mem_image.mp hB with ⟨A, hAG, rfl⟩
    have hdisj : Disjoint (A.image Sum.inl)
        ((Finset.univ : Finset (Fin d)).image (fun i => Sum.inr (A, i))) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨_, _, h⟩; cases h
    dsimp only [pad]
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ (fun i j h => by cases h; rfl),
      Finset.card_univ, Fintype.card_fin, hunif A hAG]
    omega
  · intro B₁ hB₁ B₂ hB₂ hne
    rcases Finset.mem_image.mp hB₁ with ⟨A₁, hA₁, rfl⟩
    rcases Finset.mem_image.mp hB₂ with ⟨A₂, hA₂, rfl⟩
    have hAne : A₁ ≠ A₂ := fun h => hne (by rw [h])
    rw [hpad_inter A₁ A₂ hAne, Finset.card_image_of_injective _ Sum.inl_injective,
      hinter A₁ hA₁ A₂ hA₂ hAne]
    exact Or.inr ⟨by omega, by omega⟩
  · apply sunflowerFree_of_le hr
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
    apply hsf3 R (Finset.filter_subset _ _) hRcard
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
  · have hFcard : F.card = (2 ^ e) ^ 2 := by
      rw [Finset.card_image_of_injective G hpad_inj, hGcard]
    change k' ^ 2 < 36 * F.card
    rw [hFcard]
    have hsq : k' ^ 2 < (6 * 2 ^ e) ^ 2 := Nat.pow_lt_pow_left h6q (by norm_num)
    have h36 : (6 * 2 ^ e) ^ 2 = 36 * (2 ^ e) ^ 2 := by ring
    omega

end SunflowerCrownJewels.IntervalCap
