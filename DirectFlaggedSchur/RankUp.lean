/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Retention

/-! # Increasing the rank of a retained prefix -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D S : Finset (Cell m w)}

/-- Inserting a corner from a tallest remaining column preserves retention
when the right diagram has more cells than the last letter needs. -/
theorem Retained.insert {γ : Fin (n + 1) → ℕ} (h : Retained D γ S)
    (hr : γ (Fin.last n) < (D \ S).card) {x : Cell m w}
    (hx : Extreme (D \ S) true x) (ht : ∀ j, height (D \ S) j ≤ height (D \ S) x.2) :
    Retained D γ (insert x S) := by
  have hxD := (mem_sdiff.mp hx.1).1
  have hp : Prefix D (Insert.insert x S) := by
    refine ⟨insert_subset hxD h.1.1, fun a ha b hb hab ↦ ?_⟩
    rcases mem_insert.mp hb with rfl | hb
    · by_cases haS : a ∈ S
      · exact mem_insert_of_mem haS
      · exact mem_insert.mpr (Or.inl (hx.2 a (mem_sdiff.mpr ⟨ha, haS⟩) hab))
    · exact mem_insert_of_mem (h.1.2 a ha b hb hab)
  obtain ⟨Y, hY, hγ⟩ := h.2.1
  refine ⟨hp, ⟨Y, fun j ↦ (hY j).trans (height_mono (subset_insert x S) j), hγ⟩, ?_⟩
  rw [sdiff_insert]
  by_cases hcol : 1 < height (D \ S) x.2
  · obtain ⟨z, hz, hzx⟩ := exists_mem_ne hcol x
    obtain ⟨hzD, hzcol⟩ := mem_filter.mp hz
    have him : ((D \ S).erase x).image Prod.snd = (D \ S).image Prod.snd := by
      apply Subset.antisymm (image_subset_image (erase_subset _ _))
      intro j hj
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
      by_cases hyx : y = x
      · subst y
        exact mem_image.mpr ⟨z, mem_erase.mpr ⟨hzx, hzD⟩, hzcol⟩
      · exact mem_image.mpr ⟨y, mem_erase.mpr ⟨hyx, hy⟩, rfl⟩
    rw [him]
    exact h.2.2
  · have hsmall (j : Fin w) : height (D \ S) j ≤ 1 := (ht j).trans (not_lt.mp hcol)
    have hinj : Set.InjOn Prod.snd (↑((D \ S).erase x) : Set (Cell m w)) := by
      intro y hy z hz hyz
      exact card_le_one_iff.mp (hsmall y.2)
        (mem_filter.mpr ⟨(mem_erase.mp hy).2, rfl⟩)
        (mem_filter.mpr ⟨(mem_erase.mp hz).2, hyz.symm⟩)
    rw [card_image_of_injOn hinj, card_erase_of_mem hx.1]
    exact Nat.le_sub_one_of_lt hr

end FlaggedSkewSchur
