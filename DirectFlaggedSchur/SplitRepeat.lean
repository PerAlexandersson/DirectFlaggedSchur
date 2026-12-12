/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.ShortBoundary
public import DirectFlaggedSchur.SplitErasures
import Mathlib.Tactic.Ring

/-! # Repeated corner requests in the short-column factorization -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin n → ℕ} {Z : Finset (Fin n)}
  {q : Factors m w}

private theorem exposed_mem {p : Corner D} {y : Cell m w} (hy : y ∈ newlyExposed p) : y ∈ D := by
  classical
  exact mem_of_mem_erase (mem_filter.mp hy).1

private theorem zero_of_extra_corner (hD : Skew D) (hq : Admissible D n q)
    (p : Corner D) (hp : p.val.2 ∈ tall D Z.card) {y : Cell m w}
    (hy : y ∈ newlyExposed (tallCorner Z p hp)) (hn : y ∉ newlyExposed p) :
    fillingSum (short D Z.card) q (shortContent D γ Z) *
      fillingSum (((tall D Z.card).erase p.val.2).erase y) q (tallContent D γ Z) = 0 := by
  have ha : ((tall D Z.card).erase p.val.2).erase y ⊆ tall D Z.card :=
    (erase_subset _ _).trans (erase_subset _ _)
  have hs := hq.mono (show short D Z.card ⊆ D from filter_subset _ _)
  have ht := hq.mono (ha.trans (filter_subset _ _))
  by_contra h
  obtain ⟨hl, hr⟩ := mul_ne_zero_iff.mp h
  obtain ⟨U, hu, hmu⟩ := (fillingSum_pos_iff hs _).mp
    (lt_of_le_of_ne (fillingSum_nonneg hs _) (Ne.symm hl))
  obtain ⟨T, hv, hmv⟩ := (fillingSum_pos_iff ht _).mp
    (lt_of_le_of_ne (fillingSum_nonneg ht _) (Ne.symm hr))
  exact hn (mem_newlyExposed_of_tallCorner hD Z p hp hy hu (short_letters hmu)
    (tall_letters ha hv hmv))

theorem split_repeat (hD : Skew D) (ht : Tight D γ Z) (hq : Admissible D n q)
    (hl : ∀ z ∈ Z, (tallCols D Z.card).card ≤ γ z)
    (p : Corner D) (hp : p.val.2 ∈ tall D Z.card) :
    markedEntry D q γ (.inr p) (.inr p) =
      fillingSum (short D Z.card) q (shortContent D γ Z) *
        markedEntry (tall D Z.card) q (tallContent D γ Z)
          (.inr (tallCorner Z p hp)) (.inr (tallCorner Z p hp)) := by
  classical
  simp only [markedEntry, ite_true, tallCorner_val, mul_sum]
  let R := newlyExposed p ∩ newlyExposed (tallCorner Z p hp)
  refine Eq.trans (sum_subset (show R ⊆ newlyExposed p from inter_subset_left) ?_).symm ?_
  · intro y hy hn
    have hyt : y ∉ tall D Z.card := fun h ↦
      hn (mem_inter.mpr ⟨hy, newlyExposed_tallCorner_of_mem Z p hp hy h⟩)
    have hys := mem_short.mpr ⟨exposed_mem hy,
      le_of_not_gt fun h ↦ hyt (mem_tall.mpr ⟨exposed_mem hy, h⟩)⟩
    rw [zero_of_short_missing ht ((erase_subset y (D.erase p.val.2)).trans (erase_subset _ _))
      hq (fun h ↦ notMem_erase y _ (h hys)), mul_zero]
  · refine Eq.trans ?_ (sum_subset (show R ⊆ newlyExposed (tallCorner Z p hp)
        from inter_subset_right) ?_)
    · refine sum_congr rfl fun y hy ↦ ?_
      rw [split_erase_two hD ht hl hp (exposed_mem (mem_inter.mp hy).2) q]
      ring
    · intro y hy hn
      have he := zero_of_extra_corner (γ := γ) hD hq p hp hy
        (fun h ↦ hn (mem_inter.mpr ⟨h, hy⟩))
      rw [mul_left_comm, he, mul_zero]

end FlaggedSkewSchur
