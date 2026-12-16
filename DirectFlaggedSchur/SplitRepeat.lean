/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.ShortBoundary
public import DirectFlaggedSchur.SplitErasures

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
    fillingSum (((tall D Z.card).erase p.val.2).erase y) q (tallContent D γ Z) = 0 := by
  have ha : ((tall D Z.card).erase p.val.2).erase y ⊆ tall D Z.card :=
    (erase_subset _ _).trans (erase_subset _ _)
  have ht := hq.mono (ha.trans (filter_subset _ _))
  by_contra h
  obtain ⟨T, hv, hmv⟩ := (fillingSum_pos_iff ht _).mp
    (lt_of_le_of_ne (fillingSum_nonneg ht _) (Ne.symm h))
  exact hn (newlyExposed_of_tall_letters hD Z p hp hy (tall_letters ha hv hmv))

theorem split_repeat (hD : Skew D) (ht : Tight D γ Z) (hq : Admissible D n q)
    (hl : ∀ z ∈ Z, (tallCols D Z.card).card ≤ γ z)
    (p : Corner D) (hp : p.val.2 ∈ tall D Z.card) :
    markedEntry D q γ (.inr p) (.inr p) =
      fillingSum (short D Z.card) q (shortContent D γ Z) *
        markedEntry (tall D Z.card) q (tallContent D γ Z)
          (.inr (tallCorner Z p hp)) (.inr (tallCorner Z p hp)) := by
  classical
  simp only [markedEntry, ite_true, tallCorner_val, mul_sum]
  apply sum_congr_of_eq_on_inter
  · intro y hy hn
    have hyt : y ∉ tall D Z.card := fun h ↦ hn (newlyExposed_tallCorner_of_mem Z p hp hy h)
    have hys := mem_short.mpr ⟨exposed_mem hy,
      le_of_not_gt fun h ↦ hyt (mem_tall.mpr ⟨exposed_mem hy, h⟩)⟩
    rw [zero_of_short_missing ht ((erase_subset y (D.erase p.val.2)).trans (erase_subset _ _))
      hq (fun h ↦ notMem_erase y _ (h hys)), mul_zero]
  · intro y hy hn
    rw [zero_of_extra_corner (γ := γ) hD hq p hp hy hn, mul_zero, mul_zero]
  · intro y _ hy
    rw [split_erase_two hD ht hl hp (exposed_mem hy) q, mul_left_comm]

end FlaggedSkewSchur
