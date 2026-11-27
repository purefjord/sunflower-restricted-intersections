import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.Log
import Mathlib.Tactic
import SunflowerCrownJewels.Basic
import SunflowerCrownJewels.CubicCapEight
import SunflowerCrownJewels.IntervalCap

/-!
# Characteristic-2 Subspace Construction for Arbitrary Polynomial Degree (`D_m < 2^{2m-1}`)

Formalizes the binary-field arbitrary-polynomial-degree theorem:

For every fixed degree `m ≥ 2` and every finite field `F` of characteristic `2` with
`q = |F| ≥ 2^{m - 1}`, there is an explicit `binWidth m q`-uniform, `3`-sunflower-free family
of `q^m` sets such that:
1. every pair of distinct sets intersects in `[1, binCap m]` with `binCap m + 6 ≤ 2^{2m - 1}`,
2. every ground point belongs to at most `q^{m - 1}` sets (maximum frequency `≤ 1/q`),
3. `binWidth m q < 2^{m + 1} * q`.

Consequently, for every fixed `r ≥ 3`, `m ≥ 2`, and every rank `k ≥ 2^{2m}`,
`M_r(k, 2^{2m - 1}) > (k / 2^{m + 2})^m = Ω_m(k^m)`, improving the cap growth from
superexponential `(4m)^{m - 1}` to exponential `2^{2m - 1}` and upgrading the asymptotic
exponent bound to `α(d) ≥ (1/2 - o(1)) log_2 d = Ω(log d)`.
-/

namespace SunflowerCrownJewels.BinaryPolyDegree

open Finset BigOperators SunflowerCrownJewels.CubicCapEight SunflowerCrownJewels.IntervalCap

/-! ### Part 1: Explicit width and cap recurrences and closed-form bounds -/

/-- Exact uniformity width `K_m(q)` of the `m`-parameter binary construction. -/
def binWidth : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | 2, q => 3 * q
  | s + 1, q => (2 ^ s - 1) * (q - 1) + (2 ^ s - 1) * q + binWidth s q + (q - 1)

/-- Exact pairwise intersection cap `D_m` of the `m`-parameter binary construction. -/
def binCap : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | s + 1 =>
      max (binCap s + (2 ^ s - 1) * (3 * 2 ^ (s - 1) - 1))
          ((2 ^ s - 1) * (3 * 2 ^ (s - 1)))

/-- Exact closed form `binWidth m q = (2^{m+1} - m - 3) * q - (2^m - 4)` for `m ≥ 2`, `q ≥ 1`,
and in particular `binWidth m q ≤ (2^{m+1} - 5) * q`. -/
lemma binWidth_le : ∀ m : ℕ, 2 ≤ m → ∀ q : ℕ, 1 ≤ q →
    binWidth m q ≤ (2 ^ (m + 1) - 5) * q
  | 0, hm, _, _ => by omega
  | 1, hm, _, _ => by omega
  | 2, _, q, _ => by
      simp [binWidth]
  | s + 3, _, q, hq => by
      have ih := binWidth_le (s + 2) (by omega) q hq
      have hpow : 2 ^ (s + 3) = 2 * 2 ^ (s + 2) := by rw [pow_succ, mul_comm]
      have hpow2 : 2 ^ (s + 4) = 2 * 2 ^ (s + 3) := by rw [pow_succ, mul_comm]
      have hge4 : 4 ≤ 2 ^ (s + 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (s + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hstep : binWidth (s + 3) q =
          (2 ^ (s + 2) - 1) * (q - 1) + (2 ^ (s + 2) - 1) * q + binWidth (s + 2) q + (q - 1) := rfl
      rw [hstep]
      have hq1 : (2 ^ (s + 2) - 1) * (q - 1) ≤ (2 ^ (s + 2) - 1) * q :=
        Nat.mul_le_mul_left _ (Nat.sub_le q 1)
      have hq2 : q - 1 ≤ q := Nat.sub_le q 1
      have hcoeff : 2 ^ (s + 2) - 1 + (2 ^ (s + 2) - 1) + (2 ^ (s + 3) - 5) + 1 ≤
          2 ^ (s + 4) - 5 := by
        rw [hpow2, hpow]; omega
      calc (2 ^ (s + 2) - 1) * (q - 1) + (2 ^ (s + 2) - 1) * q + binWidth (s + 2) q + (q - 1)
          ≤ (2 ^ (s + 2) - 1) * q + (2 ^ (s + 2) - 1) * q + (2 ^ (s + 3) - 5) * q + q :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hq1 (le_refl _)) ih) hq2
        _ = (2 ^ (s + 2) - 1 + (2 ^ (s + 2) - 1) + (2 ^ (s + 3) - 5) + 1) * q := by ring
        _ ≤ (2 ^ (s + 4) - 5) * q := Nat.mul_le_mul_right q hcoeff

/-- Exponential cap upper bound: `binCap m + 6 ≤ 2^{2m - 1}` for all `m ≥ 2`. -/
lemma binCap_add_six_le : ∀ m : ℕ, 2 ≤ m → binCap m + 6 ≤ 2 ^ (2 * m - 1)
  | 0, hm => by omega
  | 1, hm => by omega
  | 2, _ => by simp [binCap]
  | s + 3, _ => by
      have ih := binCap_add_six_le (s + 2) (by omega)
      have hstep : binCap (s + 3) =
          max (binCap (s + 2) + (2 ^ (s + 2) - 1) * (3 * 2 ^ (s + 1) - 1))
              ((2 ^ (s + 2) - 1) * (3 * 2 ^ (s + 1))) := rfl
      rw [hstep]
      have hexp1 : 2 * (s + 2) - 1 = 2 * s + 3 := by omega
      have hexp2 : 2 * (s + 3) - 1 = 2 * s + 5 := by omega
      rw [hexp1] at ih
      rw [hexp2]
      have hpow_prod : 2 ^ (s + 2) * 2 ^ (s + 1) = 2 ^ (2 * s + 3) := by
        rw [← pow_add]; congr 1; omega
      have hpow_4 : 2 ^ (2 * s + 5) = 4 * 2 ^ (2 * s + 3) := by
        have : 2 * s + 5 = (2 * s + 3) + 2 := by omega
        rw [this, pow_add]; ring
      have hge2 : 2 ≤ 2 ^ (s + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hge4 : 4 ≤ 2 ^ (s + 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (s + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hge8 : 8 ≤ 2 ^ (2 * s + 3) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (2 * s + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul_le : (2 ^ (s + 2) - 1) * (3 * 2 ^ (s + 1)) ≤ 3 * 2 ^ (2 * s + 3) := by
        calc (2 ^ (s + 2) - 1) * (3 * 2 ^ (s + 1))
            ≤ 2 ^ (s + 2) * (3 * 2 ^ (s + 1)) := Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
          _ = 3 * (2 ^ (s + 2) * 2 ^ (s + 1)) := by ring
          _ = 3 * 2 ^ (2 * s + 3) := by rw [hpow_prod]
      have hmul_le' : (2 ^ (s + 2) - 1) * (3 * 2 ^ (s + 1) - 1) ≤ 3 * 2 ^ (2 * s + 3) :=
        (Nat.mul_le_mul_left _ (Nat.sub_le _ 1)).trans hmul_le
      rw [hpow_4]
      have hmax : max (binCap (s + 2) + (2 ^ (s + 2) - 1) * (3 * 2 ^ (s + 1) - 1))
          ((2 ^ (s + 2) - 1) * (3 * 2 ^ (s + 1))) ≤ 4 * 2 ^ (2 * s + 3) - 6 := by
        apply max_le
        · omega
        · omega
      omega

lemma binCap_lt_pow {m : ℕ} (hm : 2 ≤ m) : binCap m < 2 ^ (2 * m - 1) := by
  have := binCap_add_six_le m hm
  omega

/-! ### Part 2: Characteristic-2 linearized polynomials and the subspace counting lemma -/

section CharTwoLinearized

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- Every finite field of characteristic `2` with `2^s ≤ |F|` contains an additive subgroup
of cardinality `2^s`. -/
lemma exists_addSubgroup_card_pow_two :
    ∀ s : ℕ, 2 ^ s ≤ Fintype.card F →
      ∃ W : Finset F, (0 : F) ∈ W ∧ (∀ x ∈ W, ∀ y ∈ W, x + y ∈ W) ∧ W.card = 2 ^ s
  | 0, _ => by
      refine ⟨{0}, Finset.mem_singleton_self 0, ?_, by simp⟩
      intro x hx y hy
      simp only [Finset.mem_singleton] at hx hy ⊢
      rw [hx, hy, add_zero]
  | s + 1, hs => by
      have hle : 2 ^ s ≤ Fintype.card F := by
        have : 2 ^ s ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      obtain ⟨W, h0, hadd, hWcard⟩ := exists_addSubgroup_card_pow_two s hle
      have hlt : W.card < (Finset.univ : Finset F).card := by
        rw [hWcard, Finset.card_univ]
        have hpos : 0 < 2 ^ s := Nat.pow_pos (by norm_num)
        have h2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ, mul_comm]
        omega
      obtain ⟨v, _, hvW⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      let vW := W.image (fun w => v + w)
      have hdisj : Disjoint W vW := by
        rw [Finset.disjoint_left]
        intro x hxW hxvW
        rcases Finset.mem_image.mp hxvW with ⟨w, hwW, rfl⟩
        have hv : v = (v + w) + w := by rw [add_assoc, add_self', add_zero]
        rw [hv] at hvW
        exact hvW (hadd (v + w) hxW w hwW)
      refine ⟨W ∪ vW, Finset.mem_union_left _ h0, ?_, ?_⟩
      · intro x hx y hy
        rcases Finset.mem_union.mp hx with hxW | hxvW <;>
        rcases Finset.mem_union.mp hy with hyW | hyvW
        · exact Finset.mem_union_left _ (hadd x hxW y hyW)
        · rcases Finset.mem_image.mp hyvW with ⟨w, hwW, rfl⟩
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x + w, hadd x hxW w hwW, ?_⟩)
          ring
        · rcases Finset.mem_image.mp hxvW with ⟨w, hwW, rfl⟩
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w + y, hadd w hwW y hyW, ?_⟩)
          ring
        · rcases Finset.mem_image.mp hxvW with ⟨w₁, hw₁, rfl⟩
          rcases Finset.mem_image.mp hyvW with ⟨w₂, hw₂, rfl⟩
          have heq : (v + w₁) + (v + w₂) = w₁ + w₂ := by
            calc (v + w₁) + (v + w₂) = (v + v) + (w₁ + w₂) := by ring
              _ = 0 + (w₁ + w₂) := by rw [add_self']
              _ = w₁ + w₂ := zero_add _
          rw [heq]
          exact Finset.mem_union_left _ (hadd w₁ hw₁ w₂ hw₂)
      · rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun a b hab => add_left_cancel hab), hWcard,
          pow_succ, mul_two]

omit [Fintype F] [DecidableEq F] in
lemma add_pow_two_pow (x y : F) : ∀ n : ℕ, (x + y) ^ (2 ^ n) = x ^ (2 ^ n) + y ^ (2 ^ n)
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, pow_mul, pow_mul, pow_mul, add_pow_two_pow x y n, CubicCapEight.add_sq']

/-- Evaluation of the `𝔽_2`-linearized polynomial `L_a(x) = ∑_{i=0}^{s-1} a_i x^{2^i}`. -/
def linEval {s : ℕ} (a : Fin s → F) (x : F) : F :=
  ∑ i : Fin s, a i * x ^ (2 ^ i.val)

omit [Fintype F] [DecidableEq F] in
lemma linEval_add {s : ℕ} (a : Fin s → F) (x y : F) :
    linEval a (x + y) = linEval a x + linEval a y := by
  unfold linEval
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [add_pow_two_pow, mul_add]

omit [Fintype F] [DecidableEq F] in
lemma linEval_zero {s : ℕ} (a : Fin s → F) : linEval a 0 = 0 := by
  unfold linEval
  apply Finset.sum_eq_zero; intro i _
  have hpos : 2 ^ i.val ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by norm_num))
  rw [zero_pow hpos, mul_zero]

omit [Fintype F] [DecidableEq F] in
lemma linEval_add_coeff {s : ℕ} (a b : Fin s → F) (x : F) :
    linEval (fun i => a i + b i) x = linEval a x + linEval b x := by
  unfold linEval
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  ring

omit [Fintype F] [DecidableEq F] in
lemma linEval_smul_coeff {s : ℕ} (c : F) (a : Fin s → F) (x : F) :
    linEval (fun i => c * a i) x = c * linEval a x := by
  unfold linEval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  ring

/-- The formal polynomial `∑_{i=0}^{s-1} a_i X^{2^i} ∈ F[X]`. -/
noncomputable def linPoly {s : ℕ} (a : Fin s → F) : Polynomial F :=
  ∑ i : Fin s, Polynomial.C (a i) * Polynomial.X ^ (2 ^ i.val)

omit [Fintype F] [DecidableEq F] [CharP F 2] in
private lemma eval_finset_sum' {ι : Type*} (S : Finset ι) (f : ι → Polynomial F) (x : F) :
    (∑ i ∈ S, f i).eval x = ∑ i ∈ S, (f i).eval x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

omit [Fintype F] [DecidableEq F] [CharP F 2] in
private lemma coeff_finset_sum' {ι : Type*} (S : Finset ι) (f : ι → Polynomial F) (n : ℕ) :
    (∑ i ∈ S, f i).coeff n = ∑ i ∈ S, (f i).coeff n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

omit [Fintype F] [DecidableEq F] [CharP F 2] in
private lemma natDegree_finset_sum_le' {ι : Type*} (S : Finset ι) (f : ι → Polynomial F) (d : ℕ)
    (h : ∀ i ∈ S, (f i).natDegree ≤ d) : (∑ i ∈ S, f i).natDegree ≤ d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (h a (Finset.mem_insert_self a s))
          (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

omit [Fintype F] [DecidableEq F] [CharP F 2] in
lemma eval_linPoly {s : ℕ} (a : Fin s → F) (x : F) :
    (linPoly a).eval x = linEval a x := by
  unfold linPoly linEval
  rw [eval_finset_sum']
  apply Finset.sum_congr rfl; intro i _
  simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

omit [Fintype F] [DecidableEq F] [CharP F 2] in
lemma coeff_linPoly {s : ℕ} (a : Fin s → F) (j : Fin s) :
    (linPoly a).coeff (2 ^ j.val) = a j := by
  unfold linPoly
  rw [coeff_finset_sum']
  rw [Finset.sum_eq_single j]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro i _ hij
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : 2 ^ j.val ≠ 2 ^ i.val := by
      intro h
      exact hij (Fin.ext ((Nat.pow_right_injective (by norm_num : 2 ≤ 2) h).symm))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ j) h

omit [Fintype F] [DecidableEq F] [CharP F 2] in
lemma linPoly_ne_zero {s : ℕ} {a : Fin s → F} (ha : a ≠ 0) : linPoly a ≠ 0 := by
  intro h0
  apply ha
  funext j
  have hc := congrArg (fun P : Polynomial F => P.coeff (2 ^ j.val)) h0
  rw [coeff_linPoly, Polynomial.coeff_zero] at hc
  exact hc

omit [Fintype F] [DecidableEq F] [CharP F 2] in
lemma natDegree_linPoly_le {s : ℕ} (hs : 1 ≤ s) (a : Fin s → F) :
    (linPoly a).natDegree ≤ 2 ^ (s - 1) := by
  unfold linPoly
  apply natDegree_finset_sum_le'
  intro i _
  refine (Polynomial.natDegree_C_mul_X_pow_le (a i) (2 ^ i.val)).trans ?_
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

omit [CharP F 2] in
/-- For any nonzero `a ∈ F^s` (`s ≥ 1`), the kernel of `L_a` has size at most `2^{s-1}`. -/
lemma card_ker_linEval_le {s : ℕ} (hs : 1 ≤ s) {a : Fin s → F} (ha : a ≠ 0) :
    ((Finset.univ : Finset F).filter (fun x => linEval a x = 0)).card ≤ 2 ^ (s - 1) := by
  classical
  have hp0 : linPoly a ≠ 0 := linPoly_ne_zero ha
  have hsub : (Finset.univ : Finset F).filter (fun x => linEval a x = 0) ⊆
      (linPoly a).roots.toFinset := by
    intro x hx
    have hev : (linPoly a).eval x = 0 := by
      rw [eval_linPoly]; exact (Finset.mem_filter.mp hx).2
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr hev)
  calc ((Finset.univ : Finset F).filter (fun x => linEval a x = 0)).card
      ≤ (linPoly a).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card (linPoly a).roots := Multiset.toFinset_card_le _
    _ ≤ (linPoly a).natDegree := Polynomial.card_roots' _
    _ ≤ 2 ^ (s - 1) := natDegree_linPoly_le hs a

/-- Every fiber `{x ∈ F : L_a(x) = y}` for `a ≠ 0` has size at most `2^{s-1}`. -/
lemma card_fiber_linEval_le {s : ℕ} (hs : 1 ≤ s) {a : Fin s → F} (ha : a ≠ 0) (y : F) :
    ((Finset.univ : Finset F).filter (fun x => linEval a x = y)).card ≤ 2 ^ (s - 1) := by
  set S := (Finset.univ : Finset F).filter (fun x => linEval a x = y)
  by_cases hSne : S.Nonempty
  · rcases hSne with ⟨x0, hx0⟩
    have hx0_eq : linEval a x0 = y := (Finset.mem_filter.mp hx0).2
    have hcard : S.card = (S.image (fun x => x + x0)).card :=
      (Finset.card_image_of_injective S (fun u v huv => add_right_cancel huv)).symm
    have hsub : S.image (fun x => x + x0) ⊆
        (Finset.univ : Finset F).filter (fun x => linEval a x = 0) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hxS, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [linEval_add, (Finset.mem_filter.mp hxS).2, hx0_eq, add_self']
    rw [hcard]
    exact (Finset.card_le_card hsub).trans (card_ker_linEval_le hs ha)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp

/-- **Subspace Preimage Lemma (fiber-counting rank-nullity):**
For any additive subgroup `W ⊆ F` of size `2^s`, any `a ∈ F^s`, and any `c ≠ 0`,
the set `U = {x ∈ F : ∃ t ∈ W, L_a(x) = t * c}` has cardinality at least `2^s`. -/
lemma card_preimage_subspace_ge {s : ℕ} (W : Finset F)
    (hWadd : ∀ x ∈ W, ∀ y ∈ W, x + y ∈ W) (hWcard : W.card = 2 ^ s)
    (a : Fin s → F) {c : F} (hc : c ≠ 0) :
    2 ^ s ≤ ((Finset.univ : Finset F).filter (fun x => ∃ t ∈ W, linEval a x = t * c)).card := by
  let Φ : F × F → F := fun p => p.1 * c + linEval a p.2
  let D : Finset (F × F) := W ×ˢ (Finset.univ : Finset F)
  let K : Finset (F × F) := D.filter (fun p => Φ p = 0)
  -- Every nonempty fiber of Φ on D has size ≤ K.card via translation
  have hfib : ∀ y ∈ D.image Φ, (D.filter (fun p => Φ p = y)).card ≤ K.card := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p0, hp0D, hp0y⟩
    have hshift_inj : Function.Injective (fun p : F × F => (p.1 + p0.1, p.2 + p0.2)) := by
      intro p q hpq
      have h1 : p.1 + p0.1 = q.1 + p0.1 := congrArg Prod.fst hpq
      have h2 : p.2 + p0.2 = q.2 + p0.2 := congrArg Prod.snd hpq
      exact Prod.ext (add_right_cancel h1) (add_right_cancel h2)
    have hsub : (D.filter (fun p => Φ p = y)).image (fun p => (p.1 + p0.1, p.2 + p0.2)) ⊆ K := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      have hpD : p ∈ D := (Finset.mem_filter.mp hp).1
      have hpy : Φ p = y := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_product.mpr
          ⟨hWadd p.1 (Finset.mem_product.mp hpD).1 p0.1 (Finset.mem_product.mp hp0D).1,
            Finset.mem_univ _⟩
      · dsimp only [Φ]
        rw [add_mul, linEval_add]
        have hsum : (p.1 * c + p0.1 * c) + (linEval a p.2 + linEval a p0.2) = Φ p + Φ p0 := by
          dsimp only [Φ]; ring
        rw [hsum, hpy, hp0y, add_self']
    rw [← Finset.card_image_of_injective _ hshift_inj]
    exact Finset.card_le_card hsub
  have hpart : D.card = ∑ y ∈ D.image Φ, (D.filter (fun p => Φ p = y)).card :=
    Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem Φ hp)
  have hKge : 2 ^ s ≤ K.card := by
    have hDcard : D.card = 2 ^ s * Fintype.card F := by
      rw [Finset.card_product, hWcard, Finset.card_univ]
    have hbound : 2 ^ s * Fintype.card F ≤ Fintype.card F * K.card := by
      calc 2 ^ s * Fintype.card F
          = D.card := hDcard.symm
        _ = ∑ y ∈ D.image Φ, (D.filter (fun p => Φ p = y)).card := hpart
        _ ≤ ∑ _y ∈ D.image Φ, K.card := Finset.sum_le_sum hfib
        _ = (D.image Φ).card * K.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Fintype.card F * K.card := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    have hqpos : 0 < Fintype.card F := Fintype.card_pos
    nlinarith
  -- Prod.snd maps K injectively into U
  have hKinj : Set.InjOn Prod.snd (K : Set (F × F)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁.1 * c + linEval a p₁.2 = 0 := (Finset.mem_filter.mp hp₁).2
    have h2 : p₂.1 * c + linEval a p₂.2 = 0 := (Finset.mem_filter.mp hp₂).2
    have htc : p₁.1 * c = p₂.1 * c := by
      have h1' : p₁.1 * c = linEval a p₁.2 := (eq_iff_add_eq_zero _ _).mpr h1
      have h2' : p₂.1 * c = linEval a p₂.2 := (eq_iff_add_eq_zero _ _).mpr h2
      rw [h1', heq, ← h2']
    have ht : p₁.1 = p₂.1 := mul_right_cancel₀ hc htc
    exact Prod.ext ht heq
  have hKsub : K.image Prod.snd ⊆
      (Finset.univ : Finset F).filter (fun x => ∃ t ∈ W, linEval a x = t * c) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hpK, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hpK).1).1, ?_⟩
    have h0 : p.1 * c + linEval a p.2 = 0 := (Finset.mem_filter.mp hpK).2
    exact ((eq_iff_add_eq_zero _ _).mpr (by rw [add_comm]; exact h0))
  calc 2 ^ s ≤ K.card := hKge
    _ = (K.image Prod.snd).card := (Finset.card_image_of_injOn hKinj).symm
    _ ≤ ((Finset.univ : Finset F).filter (fun x => ∃ t ∈ W, linEval a x = t * c)).card :=
        Finset.card_le_card hKsub

/-- Corollary: for any `a ≠ 0` (`s ≥ 1`) and `c ≠ 0`, there exist `t ∈ W \ {0}` and `x ∈ F`
with `x ≠ 0` and `L_a(x) = t * c`. -/
lemma exists_nonzero_subspace_hit {s : ℕ} (hs : 1 ≤ s) (W : Finset F)
    (hWadd : ∀ x ∈ W, ∀ y ∈ W, x + y ∈ W) (hWcard : W.card = 2 ^ s)
    {a : Fin s → F} (ha : a ≠ 0) {c : F} (hc : c ≠ 0) :
    ∃ t ∈ W.erase 0, ∃ x : F, x ≠ 0 ∧ linEval a x = t * c := by
  set U := (Finset.univ : Finset F).filter (fun x => ∃ t ∈ W, linEval a x = t * c)
  set Ker := (Finset.univ : Finset F).filter (fun x => linEval a x = 0)
  have hU : 2 ^ s ≤ U.card := card_preimage_subspace_ge W hWadd hWcard a hc
  have hK : Ker.card ≤ 2 ^ (s - 1) := card_ker_linEval_le hs ha
  have hlt : Ker.card < U.card := by
    have hpow : 2 ^ (s - 1) < 2 ^ s := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨x, hxU, hxKer⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨t, htW, htx⟩ := (Finset.mem_filter.mp hxU).2
  have hLne : linEval a x ≠ 0 := by
    intro h0; exact hxKer (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h0⟩)
  have ht0 : t ≠ 0 := by
    intro ht; subst ht; rw [zero_mul] at htx; exact hLne htx
  have hx0 : x ≠ 0 := by
    intro hx; subst hx; rw [linEval_zero] at hLne; exact hLne rfl
  exact ⟨t, Finset.mem_erase.mpr ⟨ht0, htW⟩, x, hx0, htx⟩

/-- Quadratic Artin–Schreier block root count: for `a ≠ 0`, `t ≠ 0`, and any `c`,
`t⁻¹ L_a(z) + (t⁻¹ L_a(z))^2 + c^2 = 0` has at most `2^s` solutions `z ∈ F`. -/
lemma card_quad_roots_le {s : ℕ} (hs : 1 ≤ s) {a : Fin s → F} (ha : a ≠ 0)
    {t : F} (ht : t ≠ 0) (c : F) :
    ((Finset.univ : Finset F).filter
      (fun z => (t⁻¹ * linEval a z) + (t⁻¹ * linEval a z) ^ 2 + c ^ 2 = 0)).card ≤ 2 ^ s := by
  set Y := (Finset.univ : Finset F).filter (fun y => 1 * y ^ 2 + 1 * y + c ^ 2 = 0)
  have hY : Y.card ≤ 2 := card_roots_quadratic_le_two 1 1 (c ^ 2) (Or.inl one_ne_zero)
  have hsub : (Finset.univ : Finset F).filter
      (fun z => (t⁻¹ * linEval a z) + (t⁻¹ * linEval a z) ^ 2 + c ^ 2 = 0) ⊆
      Y.biUnion (fun y => (Finset.univ : Finset F).filter (fun z => linEval a z = t * y)) := by
    intro z hz
    have h0 := (Finset.mem_filter.mp hz).2
    refine Finset.mem_biUnion.mpr ⟨t⁻¹ * linEval a z, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [one_mul, add_comm, add_left_comm] using h0
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  calc ((Finset.univ : Finset F).filter _).card
      ≤ (Y.biUnion (fun y => (Finset.univ : Finset F).filter (fun z => linEval a z = t * y))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ y ∈ Y, ((Finset.univ : Finset F).filter (fun z => linEval a z = t * y)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ Y, 2 ^ (s - 1) := Finset.sum_le_sum (fun y _ => card_fiber_linEval_le hs ha (t * y))
    _ = Y.card * 2 ^ (s - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * 2 ^ (s - 1) := Nat.mul_le_mul_right _ hY
    _ = 2 ^ s := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hs]

end CharTwoLinearized

/-! ### Part 3: Inductive step `s → s + 1` -/

/-- Ground universe for one inductive lift `s → s + 1`. -/
inductive StepGround (F : Type*) (s : ℕ) (Prev : Type*)
  | lin (t x y : F)
  | quad (t z y : F)
  | fib (c : F) (elem : Prev)
  | vert (a : Fin s → F) (p : Finset F)
  deriving DecidableEq

/-- Packaging of the four inductive invariants for an `m`-parameter family over `F`. -/
structure BinaryFamily.{u} (F : Type u) [Fintype F] (m K D : ℕ) where
  α : Type u
  dec : DecidableEq α
  row : (Fin m → F) → Finset α
  unif : ∀ P, (row P).card = K
  inj : Function.Injective row
  inter_ge : ∀ P₁ P₂, P₁ ≠ P₂ → 1 ≤ (row P₁ ∩ row P₂).card
  inter_le : ∀ P₁ P₂, P₁ ≠ P₂ → (row P₁ ∩ row P₂).card ≤ D
  sf : ∀ P₁ P₂ P₃, P₁ ≠ P₂ → P₁ ≠ P₃ → P₂ ≠ P₃ →
    ¬ (row P₁ ∩ row P₂ = row P₁ ∩ row P₃ ∧ row P₁ ∩ row P₂ = row P₂ ∩ row P₃)
  mult_le : ∀ z : α, ((Finset.univ : Finset (Fin m → F)).filter (fun P => z ∈ row P)).card ≤
    (Fintype.card F) ^ (m - 1)

attribute [local instance] BinaryFamily.dec

section StepConstruction

universe u
variable {F : Type u} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- Base case `m = 2`: `QuadGround F 0` from `IntervalCap`, indexed by `Fin 2 → F`. -/
def baseBinaryFamily (hq : 2 ≤ Fintype.card F) : BinaryFamily F 2 (3 * Fintype.card F) 2 where
  α := QuadGround F 0
  dec := inferInstance
  row := fun P => quadRow 0 (P 0, P 1)
  unif := fun P => by simpa using card_quadRow (F := F) 0 (P 0, P 1)
  inj := by
    intro P₁ P₂ heq
    have hp := quadRow_injective (F := F) 0 heq
    funext i; fin_cases i
    · exact congrArg Prod.fst hp
    · exact congrArg Prod.snd hp
  inter_ge := by
    intro P₁ P₂ hne
    have hp : (P₁ 0, P₁ 1) ≠ (P₂ 0, P₂ 1) := by
      intro h; apply hne; funext i; fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    rw [card_inter_quadRow 0 hp]; omega
  inter_le := by
    intro P₁ P₂ hne
    have hp : (P₁ 0, P₁ 1) ≠ (P₂ 0, P₂ 1) := by
      intro h; apply hne; funext i; fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    rw [card_inter_quadRow 0 hp]
  sf := by
    intro P₁ P₂ P₃ h12 h13 h23 ⟨hK123, hK1223⟩
    have hsf := sunflowerFree_quadFamily (F := F) 0
    let A₁ := quadRow 0 (P₁ 0, P₁ 1)
    let A₂ := quadRow 0 (P₂ 0, P₂ 1)
    let A₃ := quadRow 0 (P₃ 0, P₃ 1)
    have hinj : Function.Injective (fun P : Fin 2 → F => quadRow 0 (P 0, P 1)) := by
      intro Q₁ Q₂ heq
      have hp := quadRow_injective (F := F) 0 heq
      funext i; fin_cases i
      · exact congrArg Prod.fst hp
      · exact congrArg Prod.snd hp
    have hA12 : A₁ ≠ A₂ := fun h => h12 (hinj h)
    have hA13 : A₁ ≠ A₃ := fun h => h13 (hinj h)
    have hA23 : A₂ ≠ A₃ := fun h => h23 (hinj h)
    apply hsf {A₁, A₂, A₃}
    · intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl <;>
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · rw [Finset.card_insert_of_notMem (by simp [hA12, hA13]),
        Finset.card_pair hA23]
    · refine ⟨A₁ ∩ A₂, fun X hX Y hY hXY => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
      · exact absurd rfl hXY
      · rfl
      · exact hK123.symm
      · rw [Finset.inter_comm]
      · exact absurd rfl hXY
      · exact hK1223.symm
      · rw [Finset.inter_comm]; exact hK123.symm
      · rw [Finset.inter_comm]; exact hK1223.symm
      · exact absurd rfl hXY
  mult_le := by
    intro z
    simp only [Nat.reduceSub, pow_one]
    cases z with
    | graph j t y =>
        -- Fixing (j, t, y) determines P 1 uniquely from P 0
        have hinj : Set.InjOn (fun P : Fin 2 → F => P 0)
            (((Finset.univ : Finset (Fin 2 → F)).filter
              (fun P => QuadGround.graph j t y ∈ quadRow 0 (P 0, P 1))) : Set (Fin 2 → F)) := by
          intro P₁ hP₁ P₂ hP₂ hu
          have he1 := (mem_quadRow_graph 0 (P₁ 0) (P₁ 1) j t y).mp (Finset.mem_filter.mp hP₁).2
          have he2 := (mem_quadRow_graph 0 (P₂ 0) (P₂ 1) j t y).mp (Finset.mem_filter.mp hP₂).2
          have hv : P₁ 1 = P₂ 1 := by
            dsimp only at hu; rw [hu] at he1; linear_combination he1 - he2
          funext i; fin_cases i
          · exact hu
          · exact hv
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_univ _
    | slope u =>
        have hinj : Set.InjOn (fun P : Fin 2 → F => P 1)
            (((Finset.univ : Finset (Fin 2 → F)).filter
              (fun P => QuadGround.slope u ∈ quadRow 0 (P 0, P 1))) : Set (Fin 2 → F)) := by
          intro P₁ hP₁ P₂ hP₂ hv
          have hu1 := (mem_quadRow_slope 0 (P₁ 0) (P₁ 1) u).mp (Finset.mem_filter.mp hP₁).2
          have hu2 := (mem_quadRow_slope 0 (P₂ 0) (P₂ 1) u).mp (Finset.mem_filter.mp hP₂).2
          funext i; fin_cases i
          · exact hu1.symm.trans hu2
          · exact hv
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_univ _
    | pair u p =>
        -- Only P with P 0 = u and P 1 ∈ p can contain `pair u p` (and |p| = 2)
        have hsub : (Finset.univ : Finset (Fin 2 → F)).filter
            (fun P => QuadGround.pair u p ∈ quadRow 0 (P 0, P 1)) ⊆
            if h : p.card = 2 then
              p.image (fun v => fun i : Fin 2 => if i = 0 then u else v)
            else ∅ := by
          intro P hP
          obtain ⟨hu, w, hwne, hp⟩ :=
            (mem_quadRow_pair 0 (P 0) (P 1) u p).mp (Finset.mem_filter.mp hP).2
          have hcard2 : p.card = 2 := by rw [← hp]; exact Finset.card_pair hwne.symm
          rw [dite_eq_left_iff.mpr (fun h => absurd hcard2 h)]
          refine Finset.mem_image.mpr ⟨P 1, by rw [← hp]; simp, ?_⟩
          funext i; fin_cases i
          · simpa using hu
          · simp
        refine (Finset.card_le_card hsub).trans ?_
        split_ifs with hcard2
        · exact (Finset.card_image_le).trans (by omega)
        · simp
    | global i => exact Fin.elim0 i

/-- Split `P : Fin (s + 1) → F` into leading coordinates `Fin.init P : Fin s → F` and
height scalar `P (Fin.last s) : F`. -/
def stepRow {s K D : ℕ} (prev : BinaryFamily F s K D) (W : Finset F)
    (P : Fin (s + 1) → F) : Finset (StepGround F s prev.α) :=
  let a : Fin s → F := Fin.init P
  let c : F := P (Fin.last s)
  let Wnz := W.erase 0
  let Fnz := (Finset.univ : Finset F).erase 0
  ((Wnz ×ˢ Fnz).image (fun tx => StepGround.lin tx.1 tx.2 (tx.1⁻¹ * linEval a tx.2 + c))) ∪
  ((Wnz ×ˢ (Finset.univ : Finset F)).image (fun tz =>
    let v := tz.1⁻¹ * linEval a tz.2
    StepGround.quad tz.1 tz.2 (v + v ^ 2 + c ^ 2))) ∪
  ((prev.row a).image (StepGround.fib c)) ∪
  (((Finset.univ : Finset F).erase c).image (fun c' => StepGround.vert a {c, c'}))

omit [CharP F 2] in
lemma mem_stepRow_lin {s K D : ℕ} (prev : BinaryFamily F s K D) (W : Finset F)
    (P : Fin (s + 1) → F) (t x y : F) :
    StepGround.lin t x y ∈ stepRow prev W P ↔
      t ∈ W.erase 0 ∧ x ≠ 0 ∧ t⁻¹ * linEval (Fin.init P) x + P (Fin.last s) = y := by
  unfold stepRow
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_erase,
    Finset.mem_univ, and_true, reduceCtorEq, StepGround.lin.injEq, and_false,
    or_false, exists_false]
  constructor
  · rintro ⟨⟨t', x'⟩, ⟨ht, hx⟩, rfl, rfl, hy⟩; exact ⟨ht, hx, hy⟩
  · rintro ⟨ht, hx, hy⟩; exact ⟨(t, x), ⟨ht, hx⟩, rfl, rfl, hy⟩

omit [CharP F 2] in
lemma mem_stepRow_quad {s K D : ℕ} (prev : BinaryFamily F s K D) (W : Finset F)
    (P : Fin (s + 1) → F) (t z y : F) :
    StepGround.quad t z y ∈ stepRow prev W P ↔
      t ∈ W.erase 0 ∧
        t⁻¹ * linEval (Fin.init P) z + (t⁻¹ * linEval (Fin.init P) z) ^ 2 +
          P (Fin.last s) ^ 2 = y := by
  unfold stepRow
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_erase,
    Finset.mem_univ, and_true, reduceCtorEq, StepGround.quad.injEq, and_false,
    false_or, or_false, exists_false]
  constructor
  · rintro ⟨⟨t', z'⟩, ht, rfl, rfl, hy⟩; exact ⟨ht, hy⟩
  · rintro ⟨ht, hy⟩; exact ⟨(t, z), ht, rfl, rfl, hy⟩

omit [CharP F 2] in
lemma mem_stepRow_fib {s K D : ℕ} (prev : BinaryFamily F s K D) (W : Finset F)
    (P : Fin (s + 1) → F) (c : F) (e : prev.α) :
    StepGround.fib c e ∈ stepRow prev W P ↔
      P (Fin.last s) = c ∧ e ∈ prev.row (Fin.init P) := by
  unfold stepRow
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_erase,
    Finset.mem_univ, and_true, reduceCtorEq, StepGround.fib.injEq, and_false,
    false_or, or_false, exists_false]
  constructor
  · rintro ⟨e', he', hc, rfl⟩; exact ⟨hc, he'⟩
  · rintro ⟨hc, he⟩; exact ⟨e, he, hc, rfl⟩

omit [CharP F 2] in
lemma mem_stepRow_vert {s K D : ℕ} (prev : BinaryFamily F s K D) (W : Finset F)
    (P : Fin (s + 1) → F) (a : Fin s → F) (p : Finset F) :
    StepGround.vert a p ∈ stepRow prev W P ↔
      Fin.init P = a ∧ ∃ c' : F, c' ≠ P (Fin.last s) ∧ ({P (Fin.last s), c'} : Finset F) = p := by
  unfold stepRow
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_erase,
    Finset.mem_univ, and_true, reduceCtorEq, StepGround.vert.injEq, and_false,
    false_or, or_false, exists_false]
  constructor
  · rintro ⟨c', hc', ha, hp⟩; exact ⟨ha, c', hc', hp⟩
  · rintro ⟨ha, c', hc', hp⟩; exact ⟨c', hc', ha, hp⟩

omit [Field F] [Fintype F] [DecidableEq F] [CharP F 2] in
/-- Helper: reconstruct `P : Fin (s + 1) → F` from `Fin.init P` and `P (Fin.last s)`. -/
lemma fun_eq_of_init_last {s : ℕ} {P₁ P₂ : Fin (s + 1) → F}
    (hinit : Fin.init P₁ = Fin.init P₂) (hlast : P₁ (Fin.last s) = P₂ (Fin.last s)) :
    P₁ = P₂ := by
  funext i
  refine Fin.lastCases hlast (fun j => ?_) i
  simpa [Fin.init] using congrFun hinit j

/-- Inductive step theorem: lifts `BinaryFamily F s K D` to `BinaryFamily F (s + 1) K' D'`. -/
noncomputable def liftBinaryFamily {s K D : ℕ} (hs : 2 ≤ s)
    (prev : BinaryFamily F s K D)
    (W : Finset F) (hW0 : (0 : F) ∈ W) (hWadd : ∀ x ∈ W, ∀ y ∈ W, x + y ∈ W)
    (hWcard : W.card = 2 ^ s) :
    BinaryFamily F (s + 1)
      ((2 ^ s - 1) * (Fintype.card F - 1) + (2 ^ s - 1) * Fintype.card F + K + (Fintype.card F - 1))
      (max (D + (2 ^ s - 1) * (3 * 2 ^ (s - 1) - 1)) ((2 ^ s - 1) * (3 * 2 ^ (s - 1)))) := by
  let _ : DecidableEq prev.α := prev.dec
  have hWnz_card : (W.erase 0).card = 2 ^ s - 1 := by
    rw [Finset.card_erase_of_mem hW0, hWcard]
  have hFnz_card : ((Finset.univ : Finset F).erase 0).card = Fintype.card F - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have hq2 : 2 ≤ Fintype.card F := by
    have h4 : 4 ≤ 2 ^ s := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    have hle : W.card ≤ Fintype.card F := Finset.card_le_univ W
    omega
  refine
    { α := StepGround F s prev.α
      dec := inferInstance
      row := stepRow prev W
      unif := ?_
      inj := ?_
      inter_ge := ?_
      inter_le := ?_
      sf := ?_
      mult_le := ?_ }
  · -- Uniformity
    intro P
    unfold stepRow
    set a := Fin.init P
    set c := P (Fin.last s)
    set B1 := ((W.erase 0 ×ˢ (Finset.univ : Finset F).erase 0).image
      (fun tx => (StepGround.lin tx.1 tx.2 (tx.1⁻¹ * linEval a tx.2 + c) : StepGround F s prev.α)))
    set B2 := ((W.erase 0 ×ˢ (Finset.univ : Finset F)).image (fun tz =>
      let v := tz.1⁻¹ * linEval a tz.2
      (StepGround.quad tz.1 tz.2 (v + v ^ 2 + c ^ 2) : StepGround F s prev.α)))
    set B3 := (prev.row a).image (StepGround.fib c : prev.α → StepGround F s prev.α)
    set B4 := ((Finset.univ : Finset F).erase c).image
      (fun c' => (StepGround.vert a {c, c'} : StepGround F s prev.α))
    have hd12 : Disjoint B1 B2 := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨_, _, h⟩; cases h
    have hd123 : Disjoint (B1 ∪ B2) B3 := by
      rw [Finset.disjoint_left]; intro z hz12 hz3
      rcases Finset.mem_image.mp hz3 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp hz12 with hz1 | hz2
      · rcases Finset.mem_image.mp hz1 with ⟨_, _, h⟩; cases h
      · rcases Finset.mem_image.mp hz2 with ⟨_, _, h⟩; cases h
    have hd1234 : Disjoint (B1 ∪ B2 ∪ B3) B4 := by
      rw [Finset.disjoint_left]; intro z hz123 hz4
      rcases Finset.mem_image.mp hz4 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp hz123 with hz12 | hz3
      · rcases Finset.mem_union.mp hz12 with hz1 | hz2
        · rcases Finset.mem_image.mp hz1 with ⟨_, _, h⟩; cases h
        · rcases Finset.mem_image.mp hz2 with ⟨_, _, h⟩; cases h
      · rcases Finset.mem_image.mp hz3 with ⟨_, _, h⟩; cases h
    have hB1 : B1.card = (2 ^ s - 1) * (Fintype.card F - 1) := by
      rw [Finset.card_image_of_injective _ (fun p q h => by
        injection h with h1 h2 _; exact Prod.ext h1 h2),
        Finset.card_product, hWnz_card, hFnz_card]
    have hB2 : B2.card = (2 ^ s - 1) * Fintype.card F := by
      rw [Finset.card_image_of_injective _ (fun p q h => by
        injection h with h1 h2 _; exact Prod.ext h1 h2),
        Finset.card_product, hWnz_card, Finset.card_univ]
    have hB3 : B3.card = K := by
      rw [Finset.card_image_of_injective _ (fun x y h => by injection h), prev.unif a]
    have hB4 : B4.card = Fintype.card F - 1 := by
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
      · intro c₁ hc₁ c₂ hc₂ heq
        injection heq with _ hset
        have hc1ne : c₁ ≠ c := (Finset.mem_erase.mp hc₁).1
        have hmem : c₁ ∈ ({c, c₂} : Finset F) := by rw [← hset]; simp
        simp [hc1ne] at hmem; exact hmem
    rw [Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
      Finset.card_union_of_disjoint hd12, hB1, hB2, hB3, hB4]
  · -- Injectivity
    intro P₁ P₂ heq
    have hq_pos : 1 < ((Finset.univ : Finset F)).card := by rw [Finset.card_univ]; omega
    obtain ⟨u₁, _, u₂, _, hu12⟩ := Finset.one_lt_card.mp hq_pos
    have hex_c' : ∃ c' : F, c' ≠ P₁ (Fin.last s) := by
      by_cases h : u₁ = P₁ (Fin.last s)
      · exact ⟨u₂, fun he => hu12 (h.trans he.symm)⟩
      · exact ⟨u₁, h⟩
    obtain ⟨c', hc'ne⟩ := hex_c'
    have hv1 : StepGround.vert (Fin.init P₁) {P₁ (Fin.last s), c'} ∈ stepRow prev W P₂ := by
      rw [← heq]; exact (mem_stepRow_vert prev W P₁ _ _).mpr ⟨rfl, c', hc'ne, rfl⟩
    have ha_eq : Fin.init P₁ = Fin.init P₂ := ((mem_stepRow_vert prev W P₂ _ _).mp hv1).1.symm
    have hWnz_ne : (W.erase 0).Nonempty := Finset.card_pos.mp (by
      rw [hWnz_card]; have : 4 ≤ 2 ^ s := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
      omega)
    obtain ⟨t0, ht0⟩ := hWnz_ne
    have hq1 : StepGround.quad t0 0 ((P₁ (Fin.last s)) ^ 2) ∈ stepRow prev W P₂ := by
      rw [← heq]; exact (mem_stepRow_quad prev W P₁ t0 0 _).mpr ⟨ht0, by simp [linEval_zero]⟩
    have hq2 := ((mem_stepRow_quad prev W P₂ t0 0 _).mp hq1).2
    simp only [linEval_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hq2
    exact fun_eq_of_init_last ha_eq (sq_injective' hq2).symm
  · -- Minimum pairwise intersection ≥ 1
    intro P₁ P₂ hne
    set a₁ := Fin.init P₁; set c₁ := P₁ (Fin.last s)
    set a₂ := Fin.init P₂; set c₂ := P₂ (Fin.last s)
    by_cases ha : a₁ = a₂
    · have hc : c₁ ≠ c₂ := fun h => hne (fun_eq_of_init_last ha h)
      refine Finset.card_pos.mpr ⟨StepGround.vert a₁ {c₁, c₂}, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact (mem_stepRow_vert prev W P₁ a₁ {c₁, c₂}).mpr ⟨rfl, c₂, hc.symm, rfl⟩
      · exact (mem_stepRow_vert prev W P₂ a₁ {c₁, c₂}).mpr ⟨ha.symm, c₁, hc, by
          ext x; simp [c₁, c₂, or_comm]⟩
    · by_cases hc : c₁ = c₂
      · obtain ⟨e, he⟩ := Finset.card_pos.mp (prev.inter_ge a₁ a₂ ha)
        refine Finset.card_pos.mpr ⟨StepGround.fib c₁ e, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
        · exact (mem_stepRow_fib prev W P₁ c₁ e).mpr ⟨rfl, (Finset.mem_inter.mp he).1⟩
        · exact (mem_stepRow_fib prev W P₂ c₁ e).mpr ⟨hc.symm, (Finset.mem_inter.mp he).2⟩
      · set da : Fin s → F := fun i => a₁ i + a₂ i
        have hda : da ≠ 0 := by
          intro h0; apply ha; funext i
          exact (eq_iff_add_eq_zero _ _).mpr (congrFun h0 i)
        have hdc : c₁ + c₂ ≠ 0 := fun h => hc ((eq_iff_add_eq_zero c₁ c₂).mpr h)
        obtain ⟨t, htW, x, hx0, htx⟩ :=
          exists_nonzero_subspace_hit (by omega) W hWadd hWcard hda hdc
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp htW).1
        have hmatch : t⁻¹ * linEval a₁ x + c₁ = t⁻¹ * linEval a₂ x + c₂ := by
          rw [eq_iff_add_eq_zero]
          have hlin : linEval a₁ x + linEval a₂ x = t * (c₁ + c₂) := by
            rw [← linEval_add_coeff]; exact htx
          calc (t⁻¹ * linEval a₁ x + c₁) + (t⁻¹ * linEval a₂ x + c₂)
              = t⁻¹ * (linEval a₁ x + linEval a₂ x) + (c₁ + c₂) := by ring
            _ = t⁻¹ * (t * (c₁ + c₂)) + (c₁ + c₂) := by rw [hlin]
            _ = (t⁻¹ * t) * (c₁ + c₂) + (c₁ + c₂) := by ring
            _ = (c₁ + c₂) + (c₁ + c₂) := by rw [inv_mul_cancel₀ ht0, one_mul]
            _ = 0 := add_self' _
        refine Finset.card_pos.mpr
          ⟨StepGround.lin t x (t⁻¹ * linEval a₁ x + c₁), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
        · exact (mem_stepRow_lin prev W P₁ t x _).mpr ⟨htW, hx0, rfl⟩
        · exact (mem_stepRow_lin prev W P₂ t x _).mpr ⟨htW, hx0, hmatch.symm⟩
  · -- Pairwise intersection upper bound ≤ D_{s+1}
    intro P₁ P₂ hne
    set a₁ := Fin.init P₁; set c₁ := P₁ (Fin.last s)
    set a₂ := Fin.init P₂; set c₂ := P₂ (Fin.last s)
    set da : Fin s → F := fun i => a₁ i + a₂ i
    set dc : F := c₁ + c₂
    by_cases ha : a₁ = a₂
    · -- Case A: vertical pair (a₁ = a₂, c₁ ≠ c₂) -> intersection size ≤ 1
      have hc : c₁ ≠ c₂ := fun h => hne (fun_eq_of_init_last ha h)
      have hsub : stepRow prev W P₁ ∩ stepRow prev W P₂ ⊆ {StepGround.vert a₁ {c₁, c₂}} := by
        intro z hz
        have h1 := (Finset.mem_inter.mp hz).1
        have h2 := (Finset.mem_inter.mp hz).2
        cases z with
        | lin t x y =>
            have e1 := ((mem_stepRow_lin prev W P₁ t x y).mp h1).2.2
            have e2 := ((mem_stepRow_lin prev W P₂ t x y).mp h2).2.2
            change t⁻¹ * linEval a₁ x + c₁ = y at e1
            change t⁻¹ * linEval a₂ x + c₂ = y at e2
            rw [ha] at e1
            exact absurd (add_left_cancel (e1.trans e2.symm)) hc
        | quad t z' y =>
            have e1 := ((mem_stepRow_quad prev W P₁ t z' y).mp h1).2
            have e2 := ((mem_stepRow_quad prev W P₂ t z' y).mp h2).2
            change t⁻¹ * linEval a₁ z' + (t⁻¹ * linEval a₁ z') ^ 2 + c₁ ^ 2 = y at e1
            change t⁻¹ * linEval a₂ z' + (t⁻¹ * linEval a₂ z') ^ 2 + c₂ ^ 2 = y at e2
            rw [ha] at e1
            exact absurd (sq_injective' (add_left_cancel (e1.trans e2.symm))) hc
        | fib c e =>
            have e1 := ((mem_stepRow_fib prev W P₁ c e).mp h1).1
            have e2 := ((mem_stepRow_fib prev W P₂ c e).mp h2).1
            exact absurd (e1.trans e2.symm) hc
        | vert a p =>
            obtain ⟨ha1, c', _, hp1⟩ := (mem_stepRow_vert prev W P₁ a p).mp h1
            obtain ⟨_, c'', _, hp2⟩ := (mem_stepRow_vert prev W P₂ a p).mp h2
            have hc2in : c₂ ∈ ({c₁, c'} : Finset F) := by rw [hp1, ← hp2]; simp [c₂]
            have hc'eq : c' = c₂ := by simp [hc.symm] at hc2in; exact hc2in.symm
            rw [← ha1, ← hp1, hc'eq]; exact Finset.mem_singleton_self _
      have hcard1 : (stepRow prev W P₁ ∩ stepRow prev W P₂).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      have hge1 : 1 ≤ (2 ^ s - 1) * (3 * 2 ^ (s - 1)) := by
        have h1 : 1 ≤ 2 ^ s - 1 := by
          have : 4 ≤ 2 ^ s := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
          omega
        have h2 : 1 ≤ 3 * 2 ^ (s - 1) := by
          have : 1 ≤ 2 ^ (s - 1) := Nat.one_le_pow _ _ (by norm_num)
          omega
        nlinarith
      exact hcard1.trans (hge1.trans (le_max_right _ _))
    · -- Nonvertical: a₁ ≠ a₂ (so da ≠ 0)
      have hda : da ≠ 0 := by
        intro h0; apply ha; funext i
        exact (eq_iff_add_eq_zero _ _).mpr (congrFun h0 i)
      set Ilin := (W.erase 0).biUnion (fun t =>
        (((Finset.univ : Finset F).erase 0).filter (fun x => linEval da x = t * dc)).image
          (fun x => (StepGround.lin t x (t⁻¹ * linEval a₁ x + c₁) : StepGround F s prev.α)))
      set Iquad := (W.erase 0).biUnion (fun t =>
        ((Finset.univ : Finset F).filter (fun z =>
          (t⁻¹ * linEval da z) + (t⁻¹ * linEval da z) ^ 2 + dc ^ 2 = 0)).image
          (fun z => let v := t⁻¹ * linEval a₁ z
            (StepGround.quad t z (v + v ^ 2 + c₁ ^ 2) : StepGround F s prev.α)))
      set Ifib : Finset (StepGround F s prev.α) :=
        if c₁ = c₂ then (prev.row a₁ ∩ prev.row a₂).image (StepGround.fib c₁) else ∅
      have hsub : stepRow prev W P₁ ∩ stepRow prev W P₂ ⊆ Ilin ∪ Iquad ∪ Ifib := by
        intro z hz
        have h1 := (Finset.mem_inter.mp hz).1
        have h2 := (Finset.mem_inter.mp hz).2
        cases z with
        | lin t x y =>
            obtain ⟨ht1, hx1, e1⟩ := (mem_stepRow_lin prev W P₁ t x y).mp h1
            obtain ⟨_, _, e2⟩ := (mem_stepRow_lin prev W P₂ t x y).mp h2
            have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht1).1
            refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
            refine Finset.mem_biUnion.mpr ⟨t, ht1, ?_⟩
            refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ _⟩, ?_⟩, by rw [e1]⟩
            have heq : t⁻¹ * linEval a₂ x + c₂ = t⁻¹ * linEval a₁ x + c₁ := e2.trans e1.symm
            have h0 : t⁻¹ * linEval da x + dc = 0 := by
              have := (eq_iff_add_eq_zero _ _).mp heq
              dsimp only [da, dc]; rw [linEval_add_coeff]
              calc t⁻¹ * (linEval a₁ x + linEval a₂ x) + (c₁ + c₂)
                  = (t⁻¹ * linEval a₂ x + c₂) + (t⁻¹ * linEval a₁ x + c₁) := by ring
                _ = 0 := this
            have hinv : t⁻¹ * linEval da x = dc := (eq_iff_add_eq_zero _ _).mpr h0
            calc linEval da x = t * (t⁻¹ * linEval da x) := by
                  rw [← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
              _ = t * dc := by rw [hinv]
        | quad t z' y =>
            obtain ⟨ht1, e1⟩ := (mem_stepRow_quad prev W P₁ t z' y).mp h1
            obtain ⟨_, e2⟩ := (mem_stepRow_quad prev W P₂ t z' y).mp h2
            refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            refine Finset.mem_biUnion.mpr ⟨t, ht1, ?_⟩
            refine Finset.mem_image.mpr ⟨z', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · have heq : t⁻¹ * linEval a₂ z' + (t⁻¹ * linEval a₂ z') ^ 2 + c₂ ^ 2 =
                  t⁻¹ * linEval a₁ z' + (t⁻¹ * linEval a₁ z') ^ 2 + c₁ ^ 2 := e2.trans e1.symm
              have h0 := (eq_iff_add_eq_zero _ _).mp heq
              dsimp only [da, dc]
              rw [linEval_add_coeff, mul_add, CubicCapEight.add_sq', CubicCapEight.add_sq']
              calc t⁻¹ * linEval a₁ z' + t⁻¹ * linEval a₂ z' +
                    ((t⁻¹ * linEval a₁ z') ^ 2 + (t⁻¹ * linEval a₂ z') ^ 2) +
                    (c₁ ^ 2 + c₂ ^ 2)
                  = (t⁻¹ * linEval a₂ z' + (t⁻¹ * linEval a₂ z') ^ 2 + c₂ ^ 2) +
                    (t⁻¹ * linEval a₁ z' + (t⁻¹ * linEval a₁ z') ^ 2 + c₁ ^ 2) := by ring
                _ = 0 := h0
            · dsimp only
              change StepGround.quad t z' (t⁻¹ * linEval (Fin.init P₁) z' +
                (t⁻¹ * linEval (Fin.init P₁) z') ^ 2 + P₁ (Fin.last s) ^ 2) = StepGround.quad t z' y
              rw [e1]
        | fib c e =>
            obtain ⟨hc1, he1⟩ := (mem_stepRow_fib prev W P₁ c e).mp h1
            obtain ⟨hc2, he2⟩ := (mem_stepRow_fib prev W P₂ c e).mp h2
            have hc_eq : c₁ = c₂ := hc1.trans hc2.symm
            refine Finset.mem_union_right _ ?_
            dsimp only [Ifib]; rw [ite_eq_left_iff.mpr (fun h => absurd hc_eq h)]
            exact Finset.mem_image.mpr ⟨e, Finset.mem_inter.mpr ⟨he1, he2⟩, by
              change StepGround.fib (P₁ (Fin.last s)) e = StepGround.fib c e; rw [hc1]⟩
        | vert a p =>
            obtain ⟨ha1, _⟩ := (mem_stepRow_vert prev W P₁ a p).mp h1
            obtain ⟨ha2, _⟩ := (mem_stepRow_vert prev W P₂ a p).mp h2
            exact absurd (ha1.trans ha2.symm) ha
      have hquad_card : Iquad.card ≤ (2 ^ s - 1) * 2 ^ s := by
        calc Iquad.card
            ≤ ∑ t ∈ W.erase 0, (((Finset.univ : Finset F).filter (fun z =>
                (t⁻¹ * linEval da z) + (t⁻¹ * linEval da z) ^ 2 + dc ^ 2 = 0)).image _).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ t ∈ W.erase 0, ((Finset.univ : Finset F).filter (fun z =>
                (t⁻¹ * linEval da z) + (t⁻¹ * linEval da z) ^ 2 + dc ^ 2 = 0)).card :=
              Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
          _ ≤ ∑ _t ∈ W.erase 0, 2 ^ s :=
              Finset.sum_le_sum (fun t ht => card_quad_roots_le (by omega) hda
                (Finset.mem_erase.mp ht).1 dc)
          _ = (W.erase 0).card * 2 ^ s := by rw [Finset.sum_const, smul_eq_mul]
          _ = (2 ^ s - 1) * 2 ^ s := by rw [hWnz_card]
      have h2s_eq : 2 ^ s = 2 * 2 ^ (s - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
      by_cases hc : c₁ = c₂
      · -- Case B: c₁ = c₂ (dc = 0): each lin chart has ≤ 2^{s-1} - 1 nonzero roots, fib ≤ D
        have hdc0 : dc = 0 := by dsimp only [dc]; rw [hc, add_self']
        have hlin_card : Ilin.card ≤ (2 ^ s - 1) * (2 ^ (s - 1) - 1) := by
          calc Ilin.card
              ≤ ∑ t ∈ W.erase 0, ((((Finset.univ : Finset F).erase 0).filter
                  (fun x => linEval da x = t * dc)).image _).card := Finset.card_biUnion_le
            _ ≤ ∑ t ∈ W.erase 0, (((Finset.univ : Finset F).erase 0).filter
                  (fun x => linEval da x = t * dc)).card :=
                Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
            _ ≤ ∑ _t ∈ W.erase 0, (2 ^ (s - 1) - 1) := by
                apply Finset.sum_le_sum; intro t _
                rw [hdc0, mul_zero]
                have hfilt : ((Finset.univ : Finset F).erase 0).filter (fun x => linEval da x = 0) =
                    ((Finset.univ : Finset F).filter (fun x => linEval da x = 0)).erase 0 := by
                  ext x; simp [and_comm]
                have h0mem : (0 : F) ∈ (Finset.univ : Finset F).filter (fun x => linEval da x = 0) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ 0, linEval_zero da⟩
                rw [hfilt, Finset.card_erase_of_mem h0mem]
                have hker := card_ker_linEval_le (by omega) hda
                omega
            _ = (2 ^ s - 1) * (2 ^ (s - 1) - 1) := by
                rw [Finset.sum_const, smul_eq_mul, hWnz_card]
        have hfib_card : Ifib.card ≤ D := by
          dsimp only [Ifib]; rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
          exact Finset.card_image_le.trans (prev.inter_le a₁ a₂ ha)
        have hpow_pos : 1 ≤ 2 ^ (s - 1) := Nat.one_le_pow _ _ (by norm_num)
        have harith : (2 ^ s - 1) * (2 ^ (s - 1) - 1) + (2 ^ s - 1) * 2 ^ s + D =
            D + (2 ^ s - 1) * (3 * 2 ^ (s - 1) - 1) := by
          have hsub : (2 ^ (s - 1) - 1) + 2 ^ s = 3 * 2 ^ (s - 1) - 1 := by omega
          calc (2 ^ s - 1) * (2 ^ (s - 1) - 1) + (2 ^ s - 1) * 2 ^ s + D
              = D + (2 ^ s - 1) * ((2 ^ (s - 1) - 1) + 2 ^ s) := by ring
            _ = D + (2 ^ s - 1) * (3 * 2 ^ (s - 1) - 1) := by rw [hsub]
        calc (stepRow prev W P₁ ∩ stepRow prev W P₂).card
            ≤ (Ilin ∪ Iquad ∪ Ifib).card := Finset.card_le_card hsub
          _ ≤ (Ilin ∪ Iquad).card + Ifib.card := Finset.card_union_le _ _
          _ ≤ Ilin.card + Iquad.card + Ifib.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ (2 ^ s - 1) * (2 ^ (s - 1) - 1) + (2 ^ s - 1) * 2 ^ s + D := by omega
          _ = D + (2 ^ s - 1) * (3 * 2 ^ (s - 1) - 1) := harith
          _ ≤ max _ _ := le_max_left _ _
      · -- Case C: c₁ ≠ c₂: fib = ∅, each lin chart has ≤ 2^{s-1} roots
        have hlin_card : Ilin.card ≤ (2 ^ s - 1) * 2 ^ (s - 1) := by
          calc Ilin.card
              ≤ ∑ t ∈ W.erase 0, ((((Finset.univ : Finset F).erase 0).filter
                  (fun x => linEval da x = t * dc)).image _).card := Finset.card_biUnion_le
            _ ≤ ∑ t ∈ W.erase 0, (((Finset.univ : Finset F).erase 0).filter
                  (fun x => linEval da x = t * dc)).card :=
                Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
            _ ≤ ∑ _t ∈ W.erase 0, 2 ^ (s - 1) := by
                apply Finset.sum_le_sum; intro t _
                have hsub' : ((Finset.univ : Finset F).erase 0).filter (fun x => linEval da x = t * dc) ⊆
                    (Finset.univ : Finset F).filter (fun x => linEval da x = t * dc) :=
                  Finset.filter_subset_filter _ (Finset.erase_subset 0 _)
                exact (Finset.card_le_card hsub').trans (card_fiber_linEval_le (by omega) hda (t * dc))
            _ = (2 ^ s - 1) * 2 ^ (s - 1) := by
                rw [Finset.sum_const, smul_eq_mul, hWnz_card]
        have hfib_card : Ifib.card = 0 := by
          dsimp only [Ifib]; rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]; simp
        have harith : (2 ^ s - 1) * 2 ^ (s - 1) + (2 ^ s - 1) * 2 ^ s =
            (2 ^ s - 1) * (3 * 2 ^ (s - 1)) := by
          have hsum : 2 ^ (s - 1) + 2 ^ s = 3 * 2 ^ (s - 1) := by omega
          calc (2 ^ s - 1) * 2 ^ (s - 1) + (2 ^ s - 1) * 2 ^ s
              = (2 ^ s - 1) * (2 ^ (s - 1) + 2 ^ s) := by ring
            _ = (2 ^ s - 1) * (3 * 2 ^ (s - 1)) := by rw [hsum]
        calc (stepRow prev W P₁ ∩ stepRow prev W P₂).card
            ≤ (Ilin ∪ Iquad ∪ Ifib).card := Finset.card_le_card hsub
          _ ≤ (Ilin ∪ Iquad).card + Ifib.card := Finset.card_union_le _ _
          _ ≤ Ilin.card + Iquad.card + 0 := by rw [hfib_card]; exact Nat.add_le_add_right (Finset.card_union_le _ _) 0
          _ ≤ (2 ^ s - 1) * 2 ^ (s - 1) + (2 ^ s - 1) * 2 ^ s := by omega
          _ = (2 ^ s - 1) * (3 * 2 ^ (s - 1)) := harith
          _ ≤ max _ _ := le_max_right _ _
  · -- 3-sunflower-freeness
    intro P₁ P₂ P₃ h12 h13 h23 ⟨hK123, hK1223⟩
    set a₁ := Fin.init P₁; set c₁ := P₁ (Fin.last s)
    set a₂ := Fin.init P₂; set c₂ := P₂ (Fin.last s)
    set a₃ := Fin.init P₃; set c₃ := P₃ (Fin.last s)
    -- Step 1: No two share the same leading vector `a` (vertical pair marker is private)
    have no_same_a : ∀ Q₁ Q₂ Q₃ : Fin (s + 1) → F, Q₁ ≠ Q₂ → Q₁ ≠ Q₃ → Q₂ ≠ Q₃ →
        stepRow prev W Q₁ ∩ stepRow prev W Q₂ = stepRow prev W Q₁ ∩ stepRow prev W Q₃ →
        Fin.init Q₁ ≠ Fin.init Q₂ := by
      intro Q₁ Q₂ Q₃ hq12 hq13 hq23 heq ha_eq
      have hc12 : Q₁ (Fin.last s) ≠ Q₂ (Fin.last s) := fun h => hq12 (fun_eq_of_init_last ha_eq h)
      have hmem : StepGround.vert (Fin.init Q₁) {Q₁ (Fin.last s), Q₂ (Fin.last s)} ∈
          stepRow prev W Q₁ ∩ stepRow prev W Q₂ :=
        Finset.mem_inter.mpr ⟨(mem_stepRow_vert prev W Q₁ _ _).mpr ⟨rfl, Q₂ (Fin.last s), hc12.symm, rfl⟩,
          (mem_stepRow_vert prev W Q₂ _ _).mpr ⟨ha_eq.symm, Q₁ (Fin.last s), hc12, by ext x; simp [or_comm]⟩⟩
      rw [heq] at hmem
      obtain ⟨ha31, c', _, hp3⟩ := (mem_stepRow_vert prev W Q₃ _ _).mp (Finset.mem_inter.mp hmem).2
      have hcin : Q₃ (Fin.last s) ∈ ({Q₁ (Fin.last s), Q₂ (Fin.last s)} : Finset F) := by
        rw [← hp3]; simp
      rcases Finset.mem_insert.mp hcin with hq31 | hq32
      · exact hq13 (fun_eq_of_init_last ha31.symm hq31.symm)
      · simp at hq32
        exact hq23 (fun_eq_of_init_last (ha_eq.symm.trans ha31.symm) hq32.symm)
    have ha12 : a₁ ≠ a₂ := no_same_a P₁ P₂ P₃ h12 h13 h23 hK123
    have ha13 : a₁ ≠ a₃ := no_same_a P₁ P₃ P₂ h13 h12 h23.symm hK123.symm
    have ha23 : a₂ ≠ a₃ := no_same_a P₂ P₃ P₁ h23 h12.symm h13.symm
      (by rw [← hK1223, Finset.inter_comm])
    -- Step 2: No two share the same height scalar `c` (auxiliary fiber forces sunflower in `prev`)
    have no_same_c : ∀ Q₁ Q₂ Q₃ : Fin (s + 1) → F,
        Fin.init Q₁ ≠ Fin.init Q₂ → Fin.init Q₁ ≠ Fin.init Q₃ → Fin.init Q₂ ≠ Fin.init Q₃ →
        stepRow prev W Q₁ ∩ stepRow prev W Q₂ = stepRow prev W Q₁ ∩ stepRow prev W Q₃ →
        stepRow prev W Q₁ ∩ stepRow prev W Q₂ = stepRow prev W Q₂ ∩ stepRow prev W Q₃ →
        Q₁ (Fin.last s) ≠ Q₂ (Fin.last s) := by
      intro Q₁ Q₂ Q₃ haq12 haq13 haq23 heq13 heq23 hc12
      obtain ⟨e0, he0⟩ := Finset.card_pos.mp (prev.inter_ge (Fin.init Q₁) (Fin.init Q₂) haq12)
      have hfmem : StepGround.fib (Q₁ (Fin.last s)) e0 ∈ stepRow prev W Q₁ ∩ stepRow prev W Q₂ :=
        Finset.mem_inter.mpr ⟨(mem_stepRow_fib prev W Q₁ _ _).mpr ⟨rfl, (Finset.mem_inter.mp he0).1⟩,
          (mem_stepRow_fib prev W Q₂ _ _).mpr ⟨hc12.symm, (Finset.mem_inter.mp he0).2⟩⟩
      rw [heq13] at hfmem
      have hc13 : Q₁ (Fin.last s) = Q₃ (Fin.last s) :=
        ((mem_stepRow_fib prev W Q₃ _ _).mp (Finset.mem_inter.mp hfmem).2).1.symm
      have hfib_iff : ∀ Q : Fin (s + 1) → F, Q (Fin.last s) = Q₁ (Fin.last s) →
          ∀ e : prev.α, StepGround.fib (Q₁ (Fin.last s)) e ∈ stepRow prev W Q ↔
            e ∈ prev.row (Fin.init Q) := fun Q hQc e => by
        rw [mem_stepRow_fib, hQc]; simp
      apply prev.sf (Fin.init Q₁) (Fin.init Q₂) (Fin.init Q₃) haq12 haq13 haq23
      constructor
      · ext e
        simp only [Finset.mem_inter, ← hfib_iff Q₁ rfl, ← hfib_iff Q₂ hc12.symm,
          ← hfib_iff Q₃ hc13.symm]
        have := Finset.ext_iff.mp heq13 (StepGround.fib (Q₁ (Fin.last s)) e)
        simpa [Finset.mem_inter] using this
      · ext e
        simp only [Finset.mem_inter, ← hfib_iff Q₁ rfl, ← hfib_iff Q₂ hc12.symm,
          ← hfib_iff Q₃ hc13.symm]
        have := Finset.ext_iff.mp heq23 (StepGround.fib (Q₁ (Fin.last s)) e)
        simpa [Finset.mem_inter] using this
    have hc12 : c₁ ≠ c₂ := no_same_c P₁ P₂ P₃ ha12 ha13 ha23 hK123 hK1223
    have hc13 : c₁ ≠ c₃ := no_same_c P₁ P₃ P₂ ha13 ha12 ha23.symm hK123.symm
      (by rw [← hK123, hK1223, Finset.inter_comm])
    have hc23 : c₂ ≠ c₃ := no_same_c P₂ P₃ P₁ ha23 ha12.symm ha13.symm
      (by rw [← hK1223, Finset.inter_comm])
      (by rw [← hK1223, hK123, Finset.inter_comm])
    -- Step 3: Collinearity forced by the linear block + subspace preimage lemma
    set da : Fin s → F := fun i => a₂ i + a₁ i
    set db : Fin s → F := fun i => a₃ i + a₁ i
    set dc : F := c₂ + c₁
    set dc' : F := c₃ + c₁
    have hda : da ≠ 0 := by
      intro h0; apply ha12; funext i
      exact ((eq_iff_add_eq_zero _ _).mpr (congrFun h0 i)).symm
    have hdc : dc ≠ 0 := fun h => hc12 ((eq_iff_add_eq_zero _ _).mpr h).symm
    have hdc' : dc' ≠ 0 := fun h => hc13 ((eq_iff_add_eq_zero _ _).mpr h).symm
    set lam : F := dc' / dc
    have hlam0 : lam ≠ 0 := div_ne_zero hdc' hdc
    have hlam1 : lam ≠ 1 := by
      intro h1
      have hcc : dc' = dc := (div_eq_one_iff_eq hdc).mp h1
      apply hc23
      rw [eq_iff_add_eq_zero]
      have hdiff : c₂ + c₃ = dc + dc' := by
        dsimp only [dc, dc']
        calc c₂ + c₃ = (c₂ + c₃) + (c₁ + c₁) := by rw [add_self', add_zero]
          _ = (c₂ + c₁) + (c₃ + c₁) := by ring
      rw [hdiff, hcc, add_self']
    set U := (Finset.univ : Finset F).filter (fun x => ∃ t ∈ W, linEval da x = t * dc)
    set Ker := (Finset.univ : Finset F).filter (fun x => linEval da x = 0)
    have hUcard : 2 ^ s ≤ U.card := card_preimage_subspace_ge W hWadd hWcard da hdc
    have hKcard : Ker.card ≤ 2 ^ (s - 1) := card_ker_linEval_le (by omega) hda
    set ddiff : Fin s → F := fun i => db i + lam * da i
    -- Show L_{db + lam * da}(x) = 0 for every x ∈ U \ Ker
    have hvanish_out : ∀ x ∈ U, x ∉ Ker → linEval ddiff x = 0 := by
      intro x hxU hxKer
      obtain ⟨t, htW, htx⟩ := (Finset.mem_filter.mp hxU).2
      have hLne : linEval da x ≠ 0 := fun h0 => hxKer (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      have ht0 : t ≠ 0 := by intro h; subst h; rw [zero_mul] at htx; exact hLne htx
      have hx0 : x ≠ 0 := by intro h; subst h; rw [linEval_zero] at hLne; exact hLne rfl
      have hm12 : t⁻¹ * linEval a₁ x + c₁ = t⁻¹ * linEval a₂ x + c₂ := by
        rw [eq_iff_add_eq_zero]
        have hlin : linEval a₂ x + linEval a₁ x = t * dc := by
          rw [← linEval_add_coeff]; exact htx
        calc (t⁻¹ * linEval a₁ x + c₁) + (t⁻¹ * linEval a₂ x + c₂)
            = t⁻¹ * (linEval a₂ x + linEval a₁ x) + dc := by dsimp only [dc]; ring
          _ = t⁻¹ * (t * dc) + dc := by rw [hlin]
          _ = (t⁻¹ * t) * dc + dc := by ring
          _ = dc + dc := by rw [inv_mul_cancel₀ ht0, one_mul]
          _ = 0 := add_self' _
      have hmem12 : StepGround.lin t x (t⁻¹ * linEval a₁ x + c₁) ∈
          stepRow prev W P₁ ∩ stepRow prev W P₂ :=
        Finset.mem_inter.mpr ⟨(mem_stepRow_lin prev W P₁ t x _).mpr ⟨Finset.mem_erase.mpr ⟨ht0, htW⟩, hx0, rfl⟩,
          (mem_stepRow_lin prev W P₂ t x _).mpr ⟨Finset.mem_erase.mpr ⟨ht0, htW⟩, hx0, hm12.symm⟩⟩
      rw [hK123] at hmem12
      have hm13 : t⁻¹ * linEval a₃ x + c₃ = t⁻¹ * linEval a₁ x + c₁ :=
        ((mem_stepRow_lin prev W P₃ t x _).mp (Finset.mem_inter.mp hmem12).2).2.2
      have hbx : linEval db x = t * dc' := by
        have h0 := (eq_iff_add_eq_zero _ _).mp hm13
        have hinv : t⁻¹ * linEval db x + dc' = 0 := by
          dsimp only [db, dc']
          rw [linEval_add_coeff]
          calc t⁻¹ * (linEval a₃ x + linEval a₁ x) + (c₃ + c₁)
              = (t⁻¹ * linEval a₃ x + c₃) + (t⁻¹ * linEval a₁ x + c₁) := by ring
            _ = 0 := h0
        have heq := (eq_iff_add_eq_zero _ _).mpr hinv
        calc linEval db x = t * (t⁻¹ * linEval db x) := by
              rw [← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
          _ = t * dc' := by rw [heq]
      dsimp only [ddiff]
      rw [linEval_add_coeff, linEval_smul_coeff, hbx, htx]
      have hlam_dc : lam * dc = dc' := div_mul_cancel₀ dc' hdc
      calc t * dc' + lam * (t * dc) = t * dc' + t * (lam * dc) := by ring
        _ = t * dc' + t * dc' := by rw [hlam_dc]
        _ = 0 := add_self' _
    -- Pick x0 ∈ U \ Ker (exists since |Ker| ≤ 2^{s-1} < 2^s ≤ |U|)
    have hlt_KU : Ker.card < U.card := by
      have : 2 ^ (s - 1) < 2 ^ s := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨x0, hx0U, hx0Ker⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_KU
    have hvanish_all : ∀ x ∈ U, linEval ddiff x = 0 := by
      intro x hxU
      by_cases hxKer : x ∈ Ker
      · have hx0xU : x0 + x ∈ U := by
          obtain ⟨t0, ht0W, ht0x⟩ := (Finset.mem_filter.mp hx0U).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, t0, ht0W, ?_⟩
          rw [linEval_add, ht0x, (Finset.mem_filter.mp hxKer).2, add_zero]
        have hx0xKer : x0 + x ∉ Ker := by
          intro hmem
          have h0 : linEval da (x0 + x) = 0 := (Finset.mem_filter.mp hmem).2
          rw [linEval_add, (Finset.mem_filter.mp hxKer).2, add_zero] at h0
          exact hx0Ker (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
        have h1 := hvanish_out (x0 + x) hx0xU hx0xKer
        have h2 := hvanish_out x0 hx0U hx0Ker
        rw [linEval_add, h2, zero_add] at h1
        exact h1
      · exact hvanish_out x hxU hxKer
    have hddiff0 : ddiff = 0 := by
      by_contra hne0
      have hker_ddiff := card_ker_linEval_le (by omega) hne0
      have hUsub : U ⊆ (Finset.univ : Finset F).filter (fun x => linEval ddiff x = 0) :=
        fun x hxU => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvanish_all x hxU⟩
      have hle : 2 ^ s ≤ 2 ^ (s - 1) := hUcard.trans ((Finset.card_le_card hUsub).trans hker_ddiff)
      have hlt : 2 ^ (s - 1) < 2 ^ s := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    -- Hence P₁, P₂, P₃ are collinear: P(r) = P₁ + r • (da, dc) at r = 0, 1, lam
    have hdb_eq : ∀ i, db i = lam * da i := fun i =>
      (eq_iff_add_eq_zero _ _).mpr (congrFun hddiff0 i)
    have ha2_eq : ∀ i, a₂ i = a₁ i + da i := fun i => by
      dsimp only [da]; rw [add_comm (a₂ i), ← add_assoc, add_self', zero_add]
    have ha3_eq : ∀ i, a₃ i = a₁ i + lam * da i := fun i => by
      rw [← hdb_eq i]; dsimp only [db]; rw [add_comm (a₃ i), ← add_assoc, add_self', zero_add]
    have hc2_eq : c₂ = c₁ + dc := by dsimp only [dc]; rw [add_comm c₂, ← add_assoc, add_self', zero_add]
    have hc3_eq : c₃ = c₁ + lam * dc := by
      rw [div_mul_cancel₀ dc' hdc]; dsimp only [dc']
      rw [add_comm c₃, ← add_assoc, add_self', zero_add]
    -- Step 4: Artin–Schreier index-2 pigeonhole kills the collinear triple in the `quad` block
    obtain ⟨hHadd, hHidx⟩ := image_artinSchreier_props (F := F) dc
    set H := (Finset.univ : Finset F).image (fun u => u + dc * u ^ 2)
    have hsum0 : (0 + (1 : F)) + (0 + lam) + (1 + lam) = 0 := by
      calc (0 + (1 : F)) + (0 + lam) + (1 + lam) = (1 + 1) + (lam + lam) := by ring
        _ = 0 + 0 := by rw [add_self', add_self']
        _ = 0 := add_zero 0
    -- Generic contradiction builder: given permutation (r_i, r_j, r_k) of (0, 1, lam)
    -- with r_i + r_j ∈ H and corresponding rows Q_i, Q_j, Q_k
    have kill_collinear : ∀ (ri rj rk : F) (Qi Qj Qk : Fin (s + 1) → F),
        (∀ x, linEval (Fin.init Qi) x = linEval a₁ x + ri * linEval da x) →
        (∀ x, linEval (Fin.init Qj) x = linEval a₁ x + rj * linEval da x) →
        (∀ x, linEval (Fin.init Qk) x = linEval a₁ x + rk * linEval da x) →
        Qi (Fin.last s) = c₁ + ri * dc →
        Qj (Fin.last s) = c₁ + rj * dc →
        Qk (Fin.last s) = c₁ + rk * dc →
        ri ≠ rj → ri ≠ rk → rj ≠ rk →
        ri + rj ∈ H →
        stepRow prev W Qi ∩ stepRow prev W Qj = stepRow prev W Qi ∩ stepRow prev W Qk →
        False := by
      intro ri rj rk Qi Qj Qk hLi hLj hLk hci hcj hck hij hik hjk hmemH hQeq
      rcases Finset.mem_image.mp hmemH with ⟨v, _, hv⟩
      have hv0 : v ≠ 0 := by
        intro h; subst h; simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at hv
        exact hij ((eq_iff_add_eq_zero _ _).mpr hv.symm)
      set y : F := v⁻¹ + dc
      -- Find t ∈ W \ {0} and z ∈ F such that t⁻¹ * linEval da z = y
      have hex_tz : ∃ t ∈ W.erase 0, ∃ z : F, t⁻¹ * linEval da z = y := by
        by_cases hy0 : y = 0
        · have hWnz_ne : (W.erase 0).Nonempty := Finset.card_pos.mp (by
            rw [hWnz_card]; have : 4 ≤ 2 ^ s := by
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
            omega)
          obtain ⟨t, ht⟩ := hWnz_ne
          exact ⟨t, ht, 0, by rw [linEval_zero, mul_zero, hy0]⟩
        · obtain ⟨t, ht, z, _, htz⟩ :=
            exists_nonzero_subspace_hit (by omega) W hWadd hWcard hda hy0
          have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
          exact ⟨t, ht, z, by rw [htz, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]⟩
      obtain ⟨t, htW, z, htz⟩ := hex_tz
      have hquad_diff : ∀ (r r' : F) (Q Q' : Fin (s + 1) → F),
          (∀ x, linEval (Fin.init Q) x = linEval a₁ x + r * linEval da x) →
          (∀ x, linEval (Fin.init Q') x = linEval a₁ x + r' * linEval da x) →
          Q (Fin.last s) = c₁ + r * dc →
          Q' (Fin.last s) = c₁ + r' * dc →
          (t⁻¹ * linEval (Fin.init Q) z + (t⁻¹ * linEval (Fin.init Q) z) ^ 2 + Q (Fin.last s) ^ 2) +
          (t⁻¹ * linEval (Fin.init Q') z + (t⁻¹ * linEval (Fin.init Q') z) ^ 2 + Q' (Fin.last s) ^ 2) =
          (r + r') * (y + (r + r') * (y + dc) ^ 2) := by
        intro r r' Q Q' hLQ hLQ' hcQ hcQ'
        set u1 := t⁻¹ * linEval a₁ z
        have hQ : t⁻¹ * linEval (Fin.init Q) z = u1 + r * y := by
          rw [hLQ z, mul_add, mul_left_comm, htz]
        have hQ' : t⁻¹ * linEval (Fin.init Q') z = u1 + r' * y := by
          rw [hLQ' z, mul_add, mul_left_comm, htz]
        rw [hQ, hQ', hcQ, hcQ', CubicCapEight.add_sq', CubicCapEight.add_sq',
          CubicCapEight.add_sq', CubicCapEight.add_sq',
          mul_pow r y 2, mul_pow r dc 2, mul_pow r' y 2, mul_pow r' dc 2]
        calc u1 + r * y + (u1 ^ 2 + r ^ 2 * y ^ 2) + (c₁ ^ 2 + r ^ 2 * dc ^ 2) +
              (u1 + r' * y + (u1 ^ 2 + r' ^ 2 * y ^ 2) + (c₁ ^ 2 + r' ^ 2 * dc ^ 2))
            = (u1 + u1) + (u1 ^ 2 + u1 ^ 2) + (c₁ ^ 2 + c₁ ^ 2) +
              (r + r') * y + (r ^ 2 + r' ^ 2) * (y ^ 2 + dc ^ 2) := by ring
          _ = 0 + 0 + 0 + (r + r') * y + (r + r') ^ 2 * (y + dc) ^ 2 := by
              rw [add_self' u1, add_self' (u1 ^ 2), add_self' (c₁ ^ 2),
                CubicCapEight.add_sq' r r', CubicCapEight.add_sq' y dc]
          _ = (r + r') * (y + (r + r') * (y + dc) ^ 2) := by ring
      have hy_dc : y + dc = v⁻¹ := by
        dsimp only [y]; rw [add_assoc, add_self', add_zero]
      have hy_eq : y = (ri + rj) * (y + dc) ^ 2 := by
        rw [hy_dc, ← hv, inv_pow]
        dsimp only [y]
        field_simp [hv0]
      have hy_eq' : y = (ri + rj) * v⁻¹ ^ 2 := by rw [← hy_dc]; exact hy_eq
      have hmatch_ij :
          t⁻¹ * linEval (Fin.init Qi) z + (t⁻¹ * linEval (Fin.init Qi) z) ^ 2 + Qi (Fin.last s) ^ 2 =
          t⁻¹ * linEval (Fin.init Qj) z + (t⁻¹ * linEval (Fin.init Qj) z) ^ 2 + Qj (Fin.last s) ^ 2 := by
        rw [eq_iff_add_eq_zero, hquad_diff ri rj Qi Qj hLi hLj hci hcj, ← hy_eq, add_self', mul_zero]
      have hne_ik :
          t⁻¹ * linEval (Fin.init Qi) z + (t⁻¹ * linEval (Fin.init Qi) z) ^ 2 + Qi (Fin.last s) ^ 2 ≠
          t⁻¹ * linEval (Fin.init Qk) z + (t⁻¹ * linEval (Fin.init Qk) z) ^ 2 + Qk (Fin.last s) ^ 2 := by
        intro heq
        have h0 := (eq_iff_add_eq_zero _ _).mp heq
        rw [hquad_diff ri rk Qi Qk hLi hLk hci hck] at h0
        have hfac : (ri + rk) * (y + (ri + rk) * (y + dc) ^ 2) =
            (ri + rk) * (rj + rk) * v⁻¹ ^ 2 := by
          rw [hy_dc, hy_eq']
          have hrr : (ri + rj) + (ri + rk) = rj + rk := by
            calc (ri + rj) + (ri + rk) = (ri + ri) + (rj + rk) := by ring
              _ = rj + rk := by rw [add_self', zero_add]
          calc (ri + rk) * ((ri + rj) * v⁻¹ ^ 2 + (ri + rk) * v⁻¹ ^ 2)
              = (ri + rk) * (((ri + rj) + (ri + rk)) * v⁻¹ ^ 2) := by ring
            _ = (ri + rk) * (rj + rk) * v⁻¹ ^ 2 := by rw [hrr]; ring
        rw [hfac] at h0
        have hrik : ri + rk ≠ 0 := fun h => hik ((eq_iff_add_eq_zero _ _).mpr h)
        have hrjk : rj + rk ≠ 0 := fun h => hjk ((eq_iff_add_eq_zero _ _).mpr h)
        have hv2 : v⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hv0)
        exact mul_ne_zero (mul_ne_zero hrik hrjk) hv2 h0
      -- The quad element lies in Qi ∩ Qj but not in Qk
      have hmem_ij :
          StepGround.quad t z (t⁻¹ * linEval (Fin.init Qi) z + (t⁻¹ * linEval (Fin.init Qi) z) ^ 2 +
            Qi (Fin.last s) ^ 2) ∈ stepRow prev W Qi ∩ stepRow prev W Qj :=
        Finset.mem_inter.mpr ⟨(mem_stepRow_quad prev W Qi t z _).mpr ⟨htW, rfl⟩,
          (mem_stepRow_quad prev W Qj t z _).mpr ⟨htW, hmatch_ij.symm⟩⟩
      rw [hQeq] at hmem_ij
      have hmem_k := ((mem_stepRow_quad prev W Qk t z _).mp (Finset.mem_inter.mp hmem_ij).2).2
      exact hne_ik hmem_k.symm
    have hL1 : ∀ x, linEval (Fin.init P₁) x = linEval a₁ x + 0 * linEval da x := fun x => by simp [a₁]
    have hL2 : ∀ x, linEval (Fin.init P₂) x = linEval a₁ x + 1 * linEval da x := fun x => by
      have ha2f : Fin.init P₂ = fun i => a₁ i + da i := funext ha2_eq
      rw [ha2f, linEval_add_coeff, one_mul]
    have hL3 : ∀ x, linEval (Fin.init P₃) x = linEval a₁ x + lam * linEval da x := fun x => by
      have ha3f : Fin.init P₃ = fun i => a₁ i + lam * da i := funext ha3_eq
      rw [ha3f, linEval_add_coeff, linEval_smul_coeff]
    have hc1' : P₁ (Fin.last s) = c₁ + 0 * dc := by simp [c₁]
    have hc2' : P₂ (Fin.last s) = c₁ + 1 * dc := by simpa [c₂] using hc2_eq
    have hc3' : P₃ (Fin.last s) = c₁ + lam * dc := by simpa [c₃] using hc3_eq
    rcases mem_of_sum_eq_zero_index_two H hHadd hHidx hsum0 with hH12 | hH13 | hH23
    · exact kill_collinear 0 1 lam P₁ P₂ P₃ hL1 hL2 hL3 hc1' hc2' hc3'
        zero_ne_one hlam0.symm hlam1.symm hH12 hK123
    · exact kill_collinear 0 lam 1 P₁ P₃ P₂ hL1 hL3 hL2 hc1' hc3' hc2'
        hlam0.symm zero_ne_one hlam1 hH13 hK123.symm
    · exact kill_collinear 1 lam 0 P₂ P₃ P₁ hL2 hL3 hL1 hc2' hc3' hc1'
        hlam1.symm one_ne_zero hlam0 hH23 (by rw [← hK1223, Finset.inter_comm])
  · -- Max point multiplicity ≤ q^s
    intro z
    simp only [Nat.add_sub_cancel]
    cases z with
    | lin t x y =>
        have hinj : Set.InjOn (Fin.init : (Fin (s + 1) → F) → (Fin s → F))
            (((Finset.univ : Finset (Fin (s + 1) → F)).filter
              (fun P => StepGround.lin t x y ∈ stepRow prev W P)) : Set (Fin (s + 1) → F)) := by
          intro P₁ hP₁ P₂ hP₂ ha_eq
          have e1 := ((mem_stepRow_lin prev W P₁ t x y).mp (Finset.mem_filter.mp hP₁).2).2.2
          have e2 := ((mem_stepRow_lin prev W P₂ t x y).mp (Finset.mem_filter.mp hP₂).2).2.2
          rw [ha_eq] at e1
          exact fun_eq_of_init_last ha_eq (add_left_cancel (e1.trans e2.symm))
        calc ((Finset.univ : Finset (Fin (s + 1) → F)).filter _).card
            = (((Finset.univ : Finset (Fin (s + 1) → F)).filter _).image Fin.init).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ Fintype.card (Fin s → F) := Finset.card_le_univ _
          _ = (Fintype.card F) ^ s := by simp
    | quad t z y =>
        have hinj : Set.InjOn (Fin.init : (Fin (s + 1) → F) → (Fin s → F))
            (((Finset.univ : Finset (Fin (s + 1) → F)).filter
              (fun P => StepGround.quad t z y ∈ stepRow prev W P)) : Set (Fin (s + 1) → F)) := by
          intro P₁ hP₁ P₂ hP₂ ha_eq
          have e1 := ((mem_stepRow_quad prev W P₁ t z y).mp (Finset.mem_filter.mp hP₁).2).2
          have e2 := ((mem_stepRow_quad prev W P₂ t z y).mp (Finset.mem_filter.mp hP₂).2).2
          rw [ha_eq] at e1
          exact fun_eq_of_init_last ha_eq (sq_injective' (add_left_cancel (e1.trans e2.symm)))
        calc ((Finset.univ : Finset (Fin (s + 1) → F)).filter _).card
            = (((Finset.univ : Finset (Fin (s + 1) → F)).filter _).image Fin.init).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ Fintype.card (Fin s → F) := Finset.card_le_univ _
          _ = (Fintype.card F) ^ s := by simp
    | fib c elem =>
        have hinj : Set.InjOn (Fin.init : (Fin (s + 1) → F) → (Fin s → F))
            (((Finset.univ : Finset (Fin (s + 1) → F)).filter
              (fun P => StepGround.fib c elem ∈ stepRow prev W P)) : Set (Fin (s + 1) → F)) := by
          intro P₁ hP₁ P₂ hP₂ ha_eq
          have e1 := ((mem_stepRow_fib prev W P₁ c elem).mp (Finset.mem_filter.mp hP₁).2).1
          have e2 := ((mem_stepRow_fib prev W P₂ c elem).mp (Finset.mem_filter.mp hP₂).2).1
          exact fun_eq_of_init_last ha_eq (e1.trans e2.symm)
        calc ((Finset.univ : Finset (Fin (s + 1) → F)).filter _).card
            = (((Finset.univ : Finset (Fin (s + 1) → F)).filter _).image Fin.init).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ Fintype.card (Fin s → F) := Finset.card_le_univ _
          _ = (Fintype.card F) ^ s := by simp
    | vert a p =>
        have hsub : (Finset.univ : Finset (Fin (s + 1) → F)).filter
            (fun P => StepGround.vert a p ∈ stepRow prev W P) ⊆
            if h : p.card = 2 then
              p.image (fun c => Fin.snoc a c)
            else ∅ := by
          intro P hP
          obtain ⟨ha, c', hc', hp⟩ :=
            (mem_stepRow_vert prev W P a p).mp (Finset.mem_filter.mp hP).2
          have hcard2 : p.card = 2 := by rw [← hp]; exact Finset.card_pair hc'.symm
          rw [dite_eq_left_iff.mpr (fun h => absurd hcard2 h)]
          refine Finset.mem_image.mpr ⟨P (Fin.last s), by rw [← hp]; simp, ?_⟩
          rw [← ha]; exact Fin.snoc_init_self P
        refine (Finset.card_le_card hsub).trans ?_
        split_ifs with hcard2
        · refine (Finset.card_image_le).trans ?_
          rw [hcard2]
          calc 2 ≤ Fintype.card F := hq2
            _ = (Fintype.card F) ^ 1 := (pow_one _).symm
            _ ≤ (Fintype.card F) ^ s := Nat.pow_le_pow_right (by omega) (by omega)
        · simp

/-- Inductive builder for all `m ≥ 2` over any char-2 finite field with `2^{m-1} ≤ |F|`. -/
noncomputable def buildBinaryFamily :
    ∀ m : ℕ, 2 ≤ m → 2 ^ (m - 1) ≤ Fintype.card F →
      BinaryFamily F m (binWidth m (Fintype.card F)) (binCap m)
  | 0, hm, _ => by omega
  | 1, hm, _ => by omega
  | 2, _, hcard => baseBinaryFamily (by simpa using hcard)
  | s + 3, _, hcard => by
      have hcard_prev : 2 ^ (s + 1) ≤ Fintype.card F := by
        have : 2 ^ (s + 1) ≤ 2 ^ (s + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact this.trans (by simpa using hcard)
      have prev := buildBinaryFamily (s + 2) (by omega) hcard_prev
      have hWex := exists_addSubgroup_card_pow_two (F := F) (s + 2) (by simpa using hcard)
      exact liftBinaryFamily (by omega) prev (Classical.choose hWex)
        (Classical.choose_spec hWex).1 (Classical.choose_spec hWex).2.1
        (Classical.choose_spec hWex).2.2

/-- **Main Finite-Field Theorem (Binary Arbitrary Polynomial Degree):**
For every `m ≥ 2` and every finite field `F` of characteristic `2` with `q = |F| ≥ 2^{m - 1}`,
there exists a `binWidth m q`-uniform, `3`-sunflower-free family `G` of cardinality `q^m`
such that every pair of distinct sets intersects in `[1, binCap m]` (`binCap m < 2^{2m - 1}`)
and every ground point belongs to at most `q^{m - 1}` sets. -/
theorem exists_binary_poly_degree_field (m : ℕ) (hm : 2 ≤ m) (hcard : 2 ^ (m - 1) ≤ Fintype.card F) :
    ∃ (α : Type u) (_ : DecidableEq α) (G : Finset (Finset α)),
      Uniform (binWidth m (Fintype.card F)) G ∧
      (∀ A ∈ G, ∀ B ∈ G, A ≠ B → 1 ≤ (A ∩ B).card ∧ (A ∩ B).card ≤ binCap m) ∧
      PairCap (2 ^ (2 * m - 1)) G ∧
      SunflowerFree 3 G ∧
      G.card = (Fintype.card F) ^ m ∧
      (∀ z : α, (G.filter (fun A => z ∈ A)).card ≤ (Fintype.card F) ^ (m - 1)) := by
  let bf := buildBinaryFamily (F := F) m hm hcard
  let _ : DecidableEq bf.α := bf.dec
  let G : Finset (Finset bf.α) := (Finset.univ : Finset (Fin m → F)).image bf.row
  refine ⟨bf.α, bf.dec, G, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨P, _, rfl⟩
    exact bf.unif P
  · intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨P₁, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨P₂, _, rfl⟩
    have hp : P₁ ≠ P₂ := fun h => hAB (by rw [h])
    exact ⟨bf.inter_ge P₁ P₂ hp, bf.inter_le P₁ P₂ hp⟩
  · intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨P₁, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨P₂, _, rfl⟩
    have hp : P₁ ≠ P₂ := fun h => hAB (by rw [h])
    exact (bf.inter_le P₁ P₂ hp).trans (le_of_lt (binCap_lt_pow hm))
  · intro S hS hScard ⟨K, hK⟩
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
    rcases Finset.mem_image.mp (hS hA₁S) with ⟨P₁, _, rfl⟩
    rcases Finset.mem_image.mp (hS hA₂S) with ⟨P₂, _, rfl⟩
    rcases Finset.mem_image.mp (hS hA₃S) with ⟨P₃, _, rfl⟩
    have h12 : P₁ ≠ P₂ := fun h => hA₂₁ (by rw [h])
    have h13 : P₁ ≠ P₃ := fun h => hA₃₁ (by rw [h])
    have h23 : P₂ ≠ P₃ := fun h => hA₃₂ (by rw [h])
    have hK12 := hK _ hA₁S _ hA₂S hA₂₁.symm
    have hK13 := hK _ hA₁S _ hA₃S hA₃₁.symm
    have hK23 := hK _ hA₂S _ hA₃S hA₃₂.symm
    exact bf.sf P₁ P₂ P₃ h12 h13 h23 ⟨hK12.trans hK13.symm, hK12.trans hK23.symm⟩
  · rw [Finset.card_image_of_injective _ bf.inj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  · intro z
    have hfilt : G.filter (fun A => z ∈ A) =
        ((Finset.univ : Finset (Fin m → F)).filter (fun P => z ∈ bf.row P)).image bf.row := by
      ext A
      simp only [G, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨P, rfl⟩, hz⟩; exact ⟨P, hz, rfl⟩
      · rintro ⟨P, hz, rfl⟩; exact ⟨⟨P, rfl⟩, hz⟩
    rw [hfilt, Finset.card_image_of_injective _ bf.inj]
    exact bf.mult_le z

end StepConstruction

/-! ### Part 4: Instantiation on `𝔽_{2^e}` and Universal-Rank Corollary -/

/-- Instantiation on `GaloisField 2 e` (`e ≥ m - 1`). -/
theorem exists_binary_poly_degree_pow_two (m e : ℕ) (hm : 2 ≤ m) (he : m - 1 ≤ e) :
    ∃ (α : Type) (_ : DecidableEq α) (G : Finset (Finset α)),
      Uniform (binWidth m (2 ^ e)) G ∧
      PairCap (binCap m) G ∧
      PairCap (2 ^ (2 * m - 1)) G ∧
      SunflowerFree 3 G ∧
      G.card = (2 ^ e) ^ m ∧
      (∀ z : α, (G.filter (fun A => z ∈ A)).card ≤ (2 ^ e) ^ (m - 1)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  have : Fintype (GaloisField 2 e) := Fintype.ofFinite (GaloisField 2 e)
  have hcard : Fintype.card (GaloisField 2 e) = 2 ^ e := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 e (by omega)
  have hge : 2 ^ (m - 1) ≤ Fintype.card (GaloisField 2 e) := by
    rw [hcard]; exact Nat.pow_le_pow_right (by norm_num) he
  obtain ⟨α, hdec, G, hunif, hinter, hcap2, hsf, hGcard, hmult⟩ :=
    exists_binary_poly_degree_field (F := GaloisField 2 e) m hm hge
  rw [hcard] at hunif hGcard hmult
  exact ⟨α, hdec, G, hunif, fun A hA B hB hne => (hinter A hA B hB hne).2, hcap2, hsf, hGcard, hmult⟩

/-- **Universal Arbitrary-Polynomial-Degree Lower Bound with Exponential Cap (`D_m < 2^{2m-1}`):**
For every `r ≥ 3`, `m ≥ 2`, and `k ≥ 2^{2m}`, there exists a `k`-uniform, `r`-sunflower-free
family `F` with pair cap `binCap m < 2^{2m - 1}` and cardinality strictly exceeding
`(k / 2^{m + 2})^m`, i.e., `k^m < (2^{m + 2})^m * |F|`. -/
theorem exists_binary_poly_degree_all_ranks (r m k : ℕ) (hr : 3 ≤ r) (hm : 2 ≤ m)
    (hk : 2 ^ (2 * m) ≤ k) :
    ∃ (α : Type) (_ : DecidableEq α) (F : Finset (Finset α)),
      Uniform k F ∧
      PairCap (binCap m) F ∧
      PairCap (2 ^ (2 * m - 1)) F ∧
      SunflowerFree r F ∧
      k ^ m < (2 ^ (m + 2)) ^ m * F.card := by
  let e := Nat.log 2 (k / 2 ^ (m + 1))
  have h2m_split : 2 ^ (2 * m) = 2 ^ (m + 1) * 2 ^ (m - 1) := by
    rw [← pow_add]; congr 1; omega
  have hdiv_ge : 2 ^ (m - 1) ≤ k / 2 ^ (m + 1) := by
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by norm_num))]
    have : 2 ^ (m - 1) * 2 ^ (m + 1) = 2 ^ (2 * m) := by rw [h2m_split, mul_comm]
    omega
  have he : m - 1 ≤ e := by
    have hlog_pow : Nat.log 2 (2 ^ (m - 1)) = m - 1 := Nat.log_pow (by norm_num) (m - 1)
    rw [← hlog_pow]
    exact Nat.log_mono_right hdiv_ge
  have hdiv_pos : 0 < k / 2 ^ (m + 1) := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hdiv_ge
  have hq_le : 2 ^ e ≤ k / 2 ^ (m + 1) := Nat.pow_log_le_self 2 (Nat.ne_of_gt hdiv_pos)
  have hq_gt : k / 2 ^ (m + 1) < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hwidth_le : binWidth m (2 ^ e) ≤ k := by
    have h1 := binWidth_le m hm (2 ^ e) (Nat.one_le_pow _ _ (by norm_num))
    have h2 : (2 ^ (m + 1) - 5) * 2 ^ e ≤ 2 ^ (m + 1) * 2 ^ e :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ 5)
    have h3 : 2 ^ (m + 1) * 2 ^ e ≤ k := by
      have := (Nat.le_div_iff_mul_le (Nat.pow_pos (by norm_num))).mp hq_le
      linarith
    omega
  have hk_lt : k < 2 ^ (m + 2) * 2 ^ e := by
    have h1 : k < 2 ^ (m + 1) * 2 ^ (e + 1) := by
      have hdiv_lt : k / 2 ^ (m + 1) + 1 ≤ 2 ^ (e + 1) := hq_gt
      have hmod := Nat.div_add_mod k (2 ^ (m + 1))
      have hmod_lt := Nat.mod_lt k (Nat.pow_pos (a := 2) (n := m + 1) (by norm_num))
      nlinarith
    have h2 : 2 ^ (m + 1) * 2 ^ (e + 1) = 2 ^ (m + 2) * 2 ^ e := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    omega
  obtain ⟨α, hdec, G, hunif, hcap, hcap2, hsf3, hGcard, _⟩ :=
    exists_binary_poly_degree_pow_two m e hm he
  let _ : DecidableEq α := hdec
  let d := k - binWidth m (2 ^ e)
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
  refine ⟨α ⊕ (Finset α × Fin d), inferInstance, F, ?_, ?_, ?_, ?_, ?_⟩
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
    rw [hpad_inter A₁ A₂ hAne, Finset.card_image_of_injective _ Sum.inl_injective]
    exact hcap A₁ hA₁ A₂ hA₂ hAne
  · intro B₁ hB₁ B₂ hB₂ hne
    rcases Finset.mem_image.mp hB₁ with ⟨A₁, hA₁, rfl⟩
    rcases Finset.mem_image.mp hB₂ with ⟨A₂, hA₂, rfl⟩
    have hAne : A₁ ≠ A₂ := fun h => hne (by rw [h])
    rw [hpad_inter A₁ A₂ hAne, Finset.card_image_of_injective _ Sum.inl_injective]
    exact hcap2 A₁ hA₁ A₂ hA₂ hAne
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
  · have hFcard : F.card = (2 ^ e) ^ m := by
      rw [Finset.card_image_of_injective G hpad_inj, hGcard]
    rw [hFcard, ← mul_pow]
    exact Nat.pow_lt_pow_left hk_lt (by omega)

/-- **Growing-Cap Lower Bound Corollary (Intermediate-Cap Bridge):**
For every `r ≥ 3`, `d ≥ 8`, and `k ≥ 2 * d`, setting `m = Nat.log 2 (2 * d) / 2 ≥ 2` gives
`2^{2m-1} ≤ d < 2^{2m+1}` and a `k`-uniform `r`-sunflower-free family `F` with pair cap `d`
satisfying `k^m < (2^{m+2})^m * |F|` and `k^{2m} < (32 * d)^m * |F|^2`, i.e.,
`|F| > (k / (4 √(2 d)))^m`. In particular, any growing cap `d = d(k) → ∞` (`d ≤ k/2`) yields
superpolynomial lower bounds (e.g. `k^{Ω(log log k)}` at `d = polylog(k)`). -/
theorem exists_binary_growing_cap (r d k : ℕ) (hr : 3 ≤ r) (hd : 8 ≤ d) (hk : 2 * d ≤ k) :
    let m := Nat.log 2 (2 * d) / 2
    2 ≤ m ∧ 2 ^ (2 * m - 1) ≤ d ∧ d < 2 ^ (2 * m + 1) ∧
    ∃ (α : Type) (_ : DecidableEq α) (F : Finset (Finset α)),
      Uniform k F ∧
      PairCap d F ∧
      SunflowerFree r F ∧
      k ^ m < (2 ^ (m + 2)) ^ m * F.card ∧
      k ^ (2 * m) < (32 * d) ^ m * F.card ^ 2 := by
  intro m
  have hlog4 : 4 ≤ Nat.log 2 (2 * d) := by
    have h16 : 2 ^ 4 ≤ 2 * d := by omega
    have hlp : Nat.log 2 (2 ^ 4) = 4 := Nat.log_pow (by norm_num) 4
    rw [← hlp]
    exact Nat.log_mono_right h16
  have hm : 2 ≤ m := by dsimp only [m]; omega
  have h2m_le_log : 2 * m ≤ Nat.log 2 (2 * d) := by dsimp only [m]; omega
  have h2m_le_2d : 2 ^ (2 * m) ≤ 2 * d :=
    (Nat.pow_le_pow_right (by norm_num) h2m_le_log).trans (Nat.pow_log_le_self 2 (by omega))
  have hcap_le : 2 ^ (2 * m - 1) ≤ d := by
    have hsplit : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
      have h1 : 2 * m = (2 * m - 1) + 1 := by omega
      calc 2 ^ (2 * m) = 2 ^ ((2 * m - 1) + 1) := congrArg (2 ^ ·) h1
        _ = 2 * 2 ^ (2 * m - 1) := by rw [pow_succ]; ring
    omega
  have hd_lt : d < 2 ^ (2 * m + 1) := by
    have hlt_log : 2 * d < 2 ^ (Nat.log 2 (2 * d) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (2 * d)
    have hexp : Nat.log 2 (2 * d) + 1 ≤ 2 * m + 2 := by dsimp only [m]; omega
    have h2d_lt : 2 * d < 2 ^ (2 * m + 2) :=
      lt_of_lt_of_le hlt_log (Nat.pow_le_pow_right (by norm_num) hexp)
    have hsplit : 2 ^ (2 * m + 2) = 2 * 2 ^ (2 * m + 1) := by rw [pow_succ]; ring
    omega
  have hk_ge : 2 ^ (2 * m) ≤ k := h2m_le_2d.trans hk
  obtain ⟨α, hdec, F, hunif, _, hcap2, hsf, hcard⟩ :=
    exists_binary_poly_degree_all_ranks r m k hr hm hk_ge
  have hcap_d : PairCap d F := fun A hA B hB hne => (hcap2 A hA B hB hne).trans hcap_le
  have hsq : k ^ (2 * m) < (32 * d) ^ m * F.card ^ 2 := by
    have hsq1 : (k ^ m) ^ 2 < ((2 ^ (m + 2)) ^ m * F.card) ^ 2 :=
      Nat.pow_lt_pow_left hcard (by norm_num)
    have hkl : (k ^ m) ^ 2 = k ^ (2 * m) := by rw [← pow_mul, mul_comm]
    have hbase : (2 ^ (m + 2)) ^ 2 ≤ 32 * d := by
      have hpow : (2 ^ (m + 2)) ^ 2 = 16 * 2 ^ (2 * m) := by
        rw [← pow_mul]
        have h1 : (m + 2) * 2 = 2 * m + 4 := by ring
        rw [h1, pow_add]; norm_num; ring
      omega
    have hpow_le : ((2 ^ (m + 2)) ^ m) ^ 2 ≤ (32 * d) ^ m := by
      rw [← pow_mul, mul_comm m 2, pow_mul]
      exact Nat.pow_le_pow_left hbase m
    have hrhs : ((2 ^ (m + 2)) ^ m * F.card) ^ 2 ≤ (32 * d) ^ m * F.card ^ 2 := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ hpow_le
    omega
  exact ⟨hm, hcap_le, hd_lt, α, hdec, F, hunif, hcap_d, hsf, hcard, hsq⟩

/-- **Diagonal Superpolynomial Lower Bound at Half-Rank Cap (`d = k / 2`):**
For every `r ≥ 3` and `k ≥ 16`, with `m = Nat.log 2 k / 2 ≥ 2`, there exists a `k`-uniform
`r`-sunflower-free family `F` with pair cap `k / 2` satisfying `k^m < 16^m * |F|^2`, i.e.,
`|F| > (√k / 4)^{\lfloor (log_2 k) / 2 \rfloor} = 2^{(1/4 - o(1))(log_2 k)^2}`. -/
theorem exists_binary_diagonal_superpoly (r k : ℕ) (hr : 3 ≤ r) (hk : 16 ≤ k) :
    let m := Nat.log 2 k / 2
    2 ≤ m ∧ 2 ^ (2 * m) ≤ k ∧ k < 2 ^ (2 * m + 2) ∧
    ∃ (α : Type) (_ : DecidableEq α) (F : Finset (Finset α)),
      Uniform k F ∧
      PairCap (k / 2) F ∧
      SunflowerFree r F ∧
      k ^ m < 16 ^ m * F.card ^ 2 := by
  intro m
  have hlog4 : 4 ≤ Nat.log 2 k := by
    have h16 : 2 ^ 4 ≤ k := by omega
    have hlp : Nat.log 2 (2 ^ 4) = 4 := Nat.log_pow (by norm_num) 4
    rw [← hlp]
    exact Nat.log_mono_right h16
  have hm : 2 ≤ m := by dsimp only [m]; omega
  have h2m_le_log : 2 * m ≤ Nat.log 2 k := by dsimp only [m]; omega
  have h2m_le_k : 2 ^ (2 * m) ≤ k :=
    (Nat.pow_le_pow_right (by norm_num) h2m_le_log).trans (Nat.pow_log_le_self 2 (by omega))
  have hk_lt : k < 2 ^ (2 * m + 2) := by
    have hlt_log : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
    have hexp : Nat.log 2 k + 1 ≤ 2 * m + 2 := by dsimp only [m]; omega
    exact lt_of_lt_of_le hlt_log (Nat.pow_le_pow_right (by norm_num) hexp)
  have hcap_le : 2 ^ (2 * m - 1) ≤ k / 2 := by
    have hsplit : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
      have h1 : 2 * m = (2 * m - 1) + 1 := by omega
      calc 2 ^ (2 * m) = 2 ^ ((2 * m - 1) + 1) := congrArg (2 ^ ·) h1
        _ = 2 * 2 ^ (2 * m - 1) := by rw [pow_succ]; ring
    omega
  obtain ⟨α, hdec, F, hunif, _, hcap2, hsf, hcard⟩ :=
    exists_binary_poly_degree_all_ranks r m k hr hm h2m_le_k
  have hcap_half : PairCap (k / 2) F := fun A hA B hB hne => (hcap2 A hA B hB hne).trans hcap_le
  have hbound : k ^ m < 16 ^ m * F.card ^ 2 := by
    have hsq1 : (k ^ m) ^ 2 < ((2 ^ (m + 2)) ^ m * F.card) ^ 2 :=
      Nat.pow_lt_pow_left hcard (by norm_num)
    have hbase : (2 ^ (m + 2)) ^ 2 ≤ 16 * k := by
      have hpow : (2 ^ (m + 2)) ^ 2 = 16 * 2 ^ (2 * m) := by
        rw [← pow_mul]
        have h1 : (m + 2) * 2 = 2 * m + 4 := by ring
        rw [h1, pow_add]; norm_num; ring
      omega
    have hpow_le : ((2 ^ (m + 2)) ^ m) ^ 2 ≤ (16 * k) ^ m := by
      rw [← pow_mul, mul_comm m 2, pow_mul]
      exact Nat.pow_le_pow_left hbase m
    have hrhs : ((2 ^ (m + 2)) ^ m * F.card) ^ 2 ≤ k ^ m * (16 ^ m * F.card ^ 2) := by
      calc ((2 ^ (m + 2)) ^ m * F.card) ^ 2
          = ((2 ^ (m + 2)) ^ m) ^ 2 * F.card ^ 2 := mul_pow _ _ 2
        _ ≤ (16 * k) ^ m * F.card ^ 2 := Nat.mul_le_mul_right _ hpow_le
        _ = k ^ m * (16 ^ m * F.card ^ 2) := by rw [mul_pow]; ring
    have hkm_pos : 0 < k ^ m := Nat.pow_pos (by omega)
    have hlt2 : k ^ m * k ^ m < k ^ m * (16 ^ m * F.card ^ 2) := by
      calc k ^ m * k ^ m = (k ^ m) ^ 2 := (sq _).symm
        _ < ((2 ^ (m + 2)) ^ m * F.card) ^ 2 := hsq1
        _ ≤ k ^ m * (16 ^ m * F.card ^ 2) := hrhs
    exact (Nat.mul_lt_mul_left hkm_pos).mp hlt2
  exact ⟨hm, h2m_le_k, hk_lt, α, hdec, F, hunif, hcap_half, hsf, hbound⟩

end SunflowerCrownJewels.BinaryPolyDegree
