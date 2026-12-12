/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.RankCounts
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Saturation at a tight set of letters -/

public section

namespace FlaggedSkewSchur

open Finset

/-- At a tight set of letters, every column uses all its capacity for those letters.
A short column is filled with tight letters, and a tall column contains all of them. -/
theorem tight_content {w n : ℕ} (X : Fin w → Finset (Fin n)) (H : Fin w → ℕ)
    (γ : Fin n → ℕ) (Z : Finset (Fin n))
    (hX : ∀ j, (X j).card ≤ H j) (hγ : ∀ i, γ i ≤ columnContent X i)
    (ht : (∑ z ∈ Z, γ z) = ∑ j, min Z.card (H j)) :
    (∀ z ∈ Z, columnContent X z = γ z) ∧
      (∀ j, H j ≤ Z.card → (X j).card = H j ∧ X j ⊆ Z) ∧
      (∀ j, Z.card ≤ H j → Z ⊆ X j) := by
  let B (j : Fin w) := Z.filter fun z ↦ z ∈ X j
  have hZ (j) : B j ⊆ Z := filter_subset _ _
  have hBX (j) : B j ⊆ X j := fun z hz ↦ (mem_filter.mp hz).2
  have hcap (j) : (B j).card ≤ min Z.card (H j) :=
    le_min (card_le_card (hZ j)) ((card_le_card (hBX j)).trans (hX j))
  have hcount : (∑ z ∈ Z, columnContent X z) = ∑ j, (B j).card := by
    simp only [columnContent_apply]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_filter]
    simp [B]
  have hup : (∑ z ∈ Z, columnContent X z) ≤ ∑ j, min Z.card (H j) :=
    hcount.le.trans (sum_le_sum fun j _ ↦ hcap j)
  have hγeq : (∑ z ∈ Z, γ z) = ∑ z ∈ Z, columnContent X z :=
    le_antisymm (sum_le_sum fun z _ ↦ hγ z) (hup.trans_eq ht.symm)
  have heq : (∑ j, (B j).card) = ∑ j, min Z.card (H j) :=
    hcount.symm.trans (hγeq.symm.trans ht)
  have hB (j) : (B j).card = min Z.card (H j) :=
    (sum_eq_sum_iff_of_le (fun j _ ↦ hcap j)).mp heq j (mem_univ j)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact ((sum_eq_sum_iff_of_le (fun z _ ↦ hγ z)).mp hγeq z hz).symm
  · intro j hj
    have hb := (hB j).trans (min_eq_right hj)
    have he : (X j).card = H j := le_antisymm (hX j) (hb ▸ card_le_card (hBX j))
    have he' : B j = X j := eq_of_subset_of_card_le (hBX j) (he.trans hb.symm).le
    exact ⟨he, he' ▸ hZ j⟩
  · intro j hj
    have he : B j = Z := eq_of_subset_of_card_le (hZ j) (by rw [hB, min_eq_left hj])
    exact he ▸ hBX j

end FlaggedSkewSchur
