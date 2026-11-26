import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Basic Definitions for Restricted-Intersection Sunflower-Free Families

Shared definitions used across the four formalized theorems:
* `CapThree`: `M_r(k, 3) = O_r(k^2)` for every fixed `r ≥ 3`.
* `OverlapMoment`: Frequent-point theorem under `M ≤ 1` and `Var(J) ≤ M`.
* `RecurringPairs`: Cap-free recurring-pair clique bound (Eq. 38).
* `CubicCapEight`: Explicit cubic cap-8 construction `M_3(k, 8) = Ω(k^3)` over `𝔽_{2^m}`.
-/

namespace SunflowerCrownJewels

variable {α : Type*} [DecidableEq α]

/-- A finite collection `S` of sets is a sunflower (Δ-system) if all pairs of
distinct members share the same intersection `K` (empty core allowed). -/
def IsSunflower (S : Finset (Finset α)) : Prop :=
  ∃ K : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K

/-- A collection `S` is a sunflower with core of size at most `c`. -/
def IsSmallCoreSunflower (c : ℕ) (S : Finset (Finset α)) : Prop :=
  ∃ K : Finset α, K.card ≤ c ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K

/-- `F` contains no `r`-petal sunflower. -/
def SunflowerFree (r : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ S ⊆ F, S.card = r → ¬ IsSunflower S

/-- `F` contains no `r`-petal sunflower whose core has size at most `c`. -/
def SmallCoreSunflowerFree (r c : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ S ⊆ F, S.card = r → ¬ IsSmallCoreSunflower c S

/-- Every pair of distinct members of `F` intersects in at most `d` elements. -/
def PairCap (d : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ d

/-- Every member of `F` has cardinality at most `k`. -/
def RankLe (k : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, A.card ≤ k

/-- Every member of `F` has cardinality exactly `k`. -/
def Uniform (k : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, A.card = k

lemma sunflowerFree_mono {r : ℕ} {F G : Finset (Finset α)} (hsub : G ⊆ F)
    (hF : SunflowerFree r F) : SunflowerFree r G :=
  fun S hS hcard => hF S (hS.trans hsub) hcard

lemma pairCap_mono {d : ℕ} {F G : Finset (Finset α)} (hsub : G ⊆ F)
    (hF : PairCap d F) : PairCap d G :=
  fun A hA B hB hne => hF A (hsub hA) B (hsub hB) hne

omit [DecidableEq α] in
lemma rankLe_mono {k : ℕ} {F G : Finset (Finset α)} (hsub : G ⊆ F)
    (hF : RankLe k F) : RankLe k G :=
  fun A hA => hF A (hsub hA)

lemma isSunflower_of_pairwiseDisjoint {S : Finset (Finset α)}
    (hdisj : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) : IsSunflower S :=
  ⟨∅, fun A hA B hB hne => Finset.disjoint_iff_inter_eq_empty.mp (hdisj A hA B hB hne)⟩

end SunflowerCrownJewels
