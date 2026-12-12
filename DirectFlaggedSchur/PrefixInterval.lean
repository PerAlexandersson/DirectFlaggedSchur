/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Prefix
import Mathlib.Data.Finset.SDiff

/-! # Intervals of prefixes -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w : ℕ} {A B D : Finset (Cell m w)}

/-- The portion between two prefixes of a skew diagram is skew. -/
theorem Prefix.sdiff_skew (ha : Prefix D A) (hb : Prefix D B) (hD : Skew D) :
    Skew (B \ A) := by
  intro x hx y hy z hxz hzy
  obtain ⟨hxB, hxA⟩ := mem_sdiff.mp hx
  have hzB := hb.skew hD x hxB y (mem_sdiff.mp hy).1 z hxz hzy
  exact mem_sdiff.mpr ⟨hzB, fun hzA ↦ hxA (ha.2 x (hb.1 hxB) z hzA hxz)⟩

open Classical in
/-- Prefixes of the difference correspond to intermediate prefixes of the full diagram. -/
theorem sum_prefix_interval (ha : Prefix D A) (hb : Prefix D B) (hab : A ⊆ B)
    (f : Finset (Cell m w) → ℝ) :
    ∑ U ∈ (B \ A).powerset, (if Prefix (B \ A) U then f (A ∪ U) else 0) =
      ∑ S ∈ D.powerset, (if Prefix D S ∧ A ⊆ S ∧ S ⊆ B then f S else 0) := by
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun U _ ↦ A ∪ U) (fun S _ ↦ S \ A) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro U hU
    have hp := (mem_filter.mp hU).2
    have hUb : U ⊆ B := fun x hx ↦ (mem_sdiff.mp (hp.1 hx)).1
    have hsub : A ∪ U ⊆ B := union_subset hab hUb
    have hd := hsub.trans hb.1
    refine mem_filter.mpr ⟨mem_powerset.mpr hd, ⟨hd, ?_⟩, subset_union_left, hsub⟩
    intro x hx y hy hxy
    rcases mem_union.mp hy with hyA | hyU
    · exact mem_union_left _ (ha.2 x hx y hyA hxy)
    · have hxB := hb.2 x hx y (hUb hyU) hxy
      by_cases hxA : x ∈ A
      · exact mem_union_left _ hxA
      · exact mem_union_right _ (hp.2 x (mem_sdiff.mpr ⟨hxB, hxA⟩) y hyU hxy)
  · intro S hS
    obtain ⟨hp, _, hSB⟩ := (mem_filter.mp hS).2
    have hsub : S \ A ⊆ B \ A := by
      intro x hx
      obtain ⟨hxS, hxA⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hSB hxS, hxA⟩
    refine mem_filter.mpr ⟨mem_powerset.mpr hsub, hsub, ?_⟩
    intro x hx y hy hxy
    obtain ⟨hxB, hxA⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hp.2 x (hb.1 hxB) y (mem_sdiff.mp hy).1 hxy, hxA⟩
  · intro U hU
    have hp := (mem_filter.mp hU).2
    apply union_sdiff_cancel_left
    apply Finset.disjoint_left.mpr
    intro x hxA hxU
    exact (mem_sdiff.mp (hp.1 hxU)).2 hxA
  · intro S hS
    exact union_sdiff_of_subset (mem_filter.mp hS).2.2.1

end FlaggedSkewSchur
