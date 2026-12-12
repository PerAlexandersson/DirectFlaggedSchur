/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Retention
import DirectFlaggedSchur.RankCounts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.ByContra

/-! # A downward move from a retained prefix -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D S : Finset (Cell m w)}

/-- A maximal cell of a tallest column can be removed from a retained prefix
with more cells than the total multiplicity of the earlier letters. -/
theorem Retained.erase {γ : Fin (n + 1) → ℕ} (h : Retained D γ S)
    (hr : (∑ a, γ (Fin.castSucc a)) < S.card) {x : Cell m w}
    (hx : Extreme S false x) (ht : ∀ j, height S j ≤ height S x.2) :
    Retained D γ (S.erase x) := by
  have hsub : S.erase x ⊆ S := erase_subset _ _
  refine ⟨⟨hsub.trans h.1.1, ?_⟩, ?_, ?_⟩
  · intro y hy z hz hyz
    obtain ⟨hne, hzS⟩ := mem_erase.mp hz
    refine mem_erase.mpr ⟨?_, h.1.2 y hy z hzS hyz⟩
    intro he
    subst y
    exact hne (hx.2 z hzS hyz)
  · let u : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (γ ∘ Fin.castSucc)
    change Fits (height (S.erase x)) u
    by_contra hn
    have hmain : height (S.erase x) x.2 = height S x.2 - 1 := by
      change ((S.erase x).filter (fun y ↦ y.2 = x.2)).card =
        (S.filter (fun y ↦ y.2 = x.2)).card - 1
      rw [filter_erase]
      exact card_erase_of_mem (mem_filter.mpr ⟨hx.1, rfl⟩)
    have hother (j : Fin w) (hj : j ≠ x.2) : height (S.erase x) j = height S j := by
      have he : x ∉ S.filter (fun y ↦ y.2 = j) := fun hmem ↦ hj (mem_filter.mp hmem).2.symm
      change ((S.erase x).filter (fun y ↦ y.2 = j)).card = (S.filter (fun y ↦ y.2 = j)).card
      rw [filter_erase, erase_eq_of_notMem he]
    have hfull (X : Fin w → Finset (Fin n)) (hX : ∀ j, (X j).card ≤ height S j)
        (hXc : columnContent X = u) : (X x.2).card = height S x.2 := by
      by_contra he
      apply hn
      refine ⟨X, fun j ↦ ?_, hXc⟩
      by_cases hj : j = x.2
      · subst j
        rw [hmain]
        exact Nat.le_sub_one_of_lt (lt_of_le_of_ne (hX x.2) he)
      · exact (hother j hj).symm ▸ hX j
    obtain ⟨Z, hZ, hcap⟩ := vacancy (height S) u x.2 h.2.1 hfull
    have hsum : (∑ j, min Z.card (height S j)) = S.card := by
      rw [← sum_height S]
      exact sum_congr rfl fun j _ ↦ min_eq_right ((ht j).trans hZ)
    apply (not_le_of_gt hr)
    rw [← hsum, ← hcap]
    have hle : (∑ a ∈ Z, u a) ≤ ∑ a, u a := sum_le_sum_of_subset (subset_univ Z)
    simpa only [u, Finsupp.coe_equivFunOnFinite_symm, Function.comp_apply] using hle
  · exact h.2.2.trans (card_le_card (image_subset_image (sdiff_subset_sdiff Subset.rfl hsub)))

end FlaggedSkewSchur
