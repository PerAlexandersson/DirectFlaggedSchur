/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SplitDegree
public import DirectFlaggedSchur.ColumnSaturation

/-! # Multiplicities in the two factors at a tight set -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D A S : Finset (Cell m w)} {γ : Fin n → ℕ} {Z : Finset (Fin n)}

theorem tight_content_lower (ht : Tight D γ Z) (hs : S ⊆ D) {T : S → Fin n}
    (hT : Semistandard T) (hg : γ ≤ multiplicity T) :
    ∀ z ∈ Z, (tallCols D Z.card).card ≤ γ z := by
  obtain ⟨he, _, _, h⟩ := tight_filling hs ht hT hg
  intro z hz
  rw [← he z hz]
  exact h.le_multiplicity hT hz

theorem short_add_tall (h : ∀ z ∈ Z, (tallCols D Z.card).card ≤ γ z) :
    shortContent D γ Z + tallContent D γ Z = γ := by
  funext i
  by_cases hi : i ∈ Z
  · simp [shortContent, tallContent, hi, Nat.sub_add_cancel (h i hi)]
  · simp [shortContent, tallContent, hi]

theorem short_letters {U : ↥(short D Z.card) → Fin n}
    (hu : multiplicity U = shortContent D γ Z) : ∀ y, U y ∈ Z := by
  intro y
  by_contra hn
  have hp : 0 < multiplicity U (U y) := card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  simp [hu, shortContent, hn] at hp

theorem tall_letters (ha : A ⊆ tall D Z.card) {T : A → Fin n}
    (ht : Semistandard T) (hm : multiplicity T = tallContent D γ Z) :
    HasLetters (tallCols D Z.card) Z T := by
  apply ht.hasLetters (fun x ↦ (mem_filter.mp (ha x.property)).2)
  intro z hz
  simp [hm, tallContent, hz]

/-- The tall multiplicities attain their upper bounds since their sum does.
Only the tall filling needs to be semistandard. -/
theorem Tight.split_counts (h : Tight D γ Z)
    {U : ↥(short D Z.card) → Fin n} {T : A → Fin n}
    (ha : A ⊆ tall D Z.card) (ht : Semistandard T)
    (hc : multiplicity U + multiplicity T = γ) :
    multiplicity U = shortContent D γ Z ∧ multiplicity T = tallContent D γ Z := by
  have bound (z : Fin n) : multiplicity T z ≤ tallContent D γ Z z := by
    by_cases hz : z ∈ Z
    · rw [tallContent, ite_eq_left hz]
      exact ht.multiplicity_le (fun x ↦ (mem_filter.mp (ha x.property)).2) z
    · rw [tallContent, ite_eq_right hz, ← hc, Pi.add_apply]
      exact Nat.le_add_left _ _
  have total : ∑ i, multiplicity T i = ∑ i, tallContent D γ Z i := by
    apply add_left_cancel (a := (short D Z.card).card)
    rw [h.sum_tallContent, ← sum_multiplicity U, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ congrFun hc i
  have he : multiplicity T = tallContent D γ Z :=
    funext fun i ↦ (sum_eq_sum_iff_of_le (fun z _ ↦ bound z)).mp total i (mem_univ i)
  refine ⟨?_, he⟩
  rw [he] at hc
  funext i
  have hi := congrFun hc i
  simp only [Pi.add_apply, shortContent, tallContent] at hi ⊢
  split at * <;> lia

theorem split_counts {U : ↥(short D Z.card) → Fin n} {T : A → Fin n}
    (ha : A ⊆ tall D Z.card) (ht : Semistandard T) (hz : ∀ x, U x ∈ Z)
    (hall : HasLetters (tallCols D Z.card) Z T)
    (hc : multiplicity U + multiplicity T = γ) :
    multiplicity U = shortContent D γ Z ∧ multiplicity T = tallContent D γ Z := by
  have he (z : Fin n) : multiplicity U z = shortContent D γ Z z ∧
      multiplicity T z = tallContent D γ Z z := by
    have hg : multiplicity U z + multiplicity T z = γ z := congrFun hc z
    by_cases h : z ∈ Z
    · have hle := ht.multiplicity_le (J := tallCols D Z.card)
        (fun x ↦ (mem_filter.mp (ha x.property)).2) z
      have hge := hall.le_multiplicity ht h
      simp only [shortContent, tallContent, h, ite_true]
      constructor <;> lia
    · have hu : multiplicity U z = 0 := by
        apply card_eq_zero.mpr
        exact eq_empty_iff_forall_notMem.mpr fun x hx ↦ h ((mem_filter.mp hx).2 ▸ hz x)
      simp [shortContent, tallContent, h, hu, ← hg]
  exact ⟨funext fun z ↦ (he z).1, funext fun z ↦ (he z).2⟩

end FlaggedSkewSchur
