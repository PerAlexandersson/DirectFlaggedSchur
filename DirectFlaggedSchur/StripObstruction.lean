/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Vacancy
import DirectFlaggedSchur.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic.ByContra

/-! # A tight capacity witness for a failed strip move -/

public section

namespace FlaggedSkewSchur

variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}

/-- If deleting one more cell in a tallest unselected column prevents the content from
fitting, some subset of the letters saturates its capacity after the strip is restored. -/
theorem strip_obstruction (H : J → ℕ) (T : Finset J) (hT : ∀ j ∈ T, 0 < H j)
    (i : J) (hi : i ∉ T) (hip : 0 < H i) (hmax : ∀ j ∉ T, H j ≤ H i)
    (α : Fin n →₀ ℕ) (hfit : Fits (fun j ↦ H j - if j ∈ T then 1 else 0) α)
    (hfail : ¬ Fits (fun j ↦ H j - if j ∈ insert i T then 1 else 0) α) :
    ∃ Z : Finset (Fin n), H i ≤ Z.card ∧
      (∑ z ∈ Z, α z) + T.card = ∑ j, min (Z.card + 1) (H j) := by
  have hfull (X : J → Finset (Fin n))
      (hX : ∀ j, (X j).card ≤ H j - if j ∈ T then 1 else 0) (hα : columnContent X = α) :
      (X i).card = H i - if i ∈ T then 1 else 0 := by
    rw [ite_eq_right hi, Nat.sub_zero]
    by_contra hc
    have hXi : (X i).card ≤ H i := by simpa [hi] using hX i
    have hlt : (X i).card < H i := lt_of_le_of_ne hXi hc
    apply hfail
    refine ⟨X, fun j ↦ ?_, hα⟩
    by_cases hj : j = i
    · subst j
      change (X i).card ≤ H i - (if i ∈ insert i T then 1 else 0)
      rw [ite_eq_left (Finset.mem_insert_self _ _)]
      rw [← Nat.sub_add_cancel hip] at hlt
      exact Nat.le_of_lt_succ hlt
    · simpa only [Finset.mem_insert, hj, false_or] using hX j
  obtain ⟨Z, hZ, hCapacity⟩ := vacancy _ α i hfit hfull
  have hz : H i ≤ Z.card := by simpa [hi] using hZ
  refine ⟨Z, hz, ?_⟩
  rw [hCapacity]
  exact strip_capacity H T Z.card hT (fun j hj ↦ (hmax j hj).trans hz)

/-- Adding the last letter to the witness gives a tight set for the original content,
with the newly selected column shorter than the tight set. -/
theorem strip_obstruction_tight (H : J → ℕ) (T : Finset J) (hT : ∀ j ∈ T, 0 < H j)
    (i : J) (hi : i ∉ T) (hip : 0 < H i) (hmax : ∀ j ∉ T, H j ≤ H i)
    (α : Fin n →₀ ℕ) (hfit : Fits (fun j ↦ H j - if j ∈ T then 1 else 0) α)
    (hfail : ¬ Fits (fun j ↦ H j - if j ∈ insert i T then 1 else 0) α)
    (γ : Fin (n + 1) →₀ ℕ) (hγ : ∀ z, γ z.castSucc = α z)
    (hlast : γ (Fin.last n) = T.card) :
    ∃ W : Finset (Fin (n + 1)), Fin.last n ∈ W ∧ H i < W.card ∧
      (∑ z ∈ W, γ z) = ∑ j, min W.card (H j) := by
  obtain ⟨Z, hZ, ht⟩ := strip_obstruction H T hT i hi hip hmax α hfit hfail
  let W := insert (Fin.last n) (Z.map Fin.castSuccEmb)
  have hn : Fin.last n ∉ Z.map Fin.castSuccEmb := by
    intro h
    obtain ⟨z, _, hz⟩ := Finset.mem_map.mp h
    exact Fin.castSucc_ne_last z hz
  have hc : W.card = Z.card + 1 := by
    dsimp only [W]
    rw [Finset.card_insert_of_notMem hn, Finset.card_map]
  refine ⟨W, Finset.mem_insert_self _ _, hc.symm ▸ Nat.lt_succ_of_le hZ, ?_⟩
  rw [hc]
  dsimp only [W]
  rw [Finset.sum_insert hn, Finset.sum_map, hlast, ← ht, add_comm T.card]
  simp only [Fin.castSuccEmb_apply, hγ]

end FlaggedSkewSchur
