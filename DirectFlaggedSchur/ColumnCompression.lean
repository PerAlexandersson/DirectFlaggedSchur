/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.ColumnMap
import Mathlib.Data.Finset.Sort

/-! # Compressing a selected set of columns -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w : ℕ} {D : Finset (Cell m w)}

/-- The selected columns of a skew diagram form a skew diagram after reindexing
by their increasing enumeration. -/
theorem compress_columns (hD : Skew D) (J : Finset (Fin w)) :
    ∃ (e : Fin J.card ↪o Fin w) (S : Finset (Cell m J.card)),
      Skew S ∧ S.map (colMap e) = D.filter (fun x ↦ x.2 ∈ J) := by
  let e : Fin J.card ↪o Fin w := J.orderEmbOfFin rfl
  let S : Finset (Cell m J.card) := univ.filter fun x ↦ colMap e x ∈ D
  have hS (x : Cell m J.card) : x ∈ S ↔ colMap e x ∈ D := by
    simp only [S, mem_filter, mem_univ, true_and]
  refine ⟨e, S, ?_, ?_⟩
  · intro x hx y hy z hxz hzy
    exact (hS z).mpr (hD _ ((hS x).mp hx) _ ((hS y).mp hy) _
      ((colMap_le_iff e).mpr hxz) ((colMap_le_iff e).mpr hzy))
  · ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨(hS y).mp hy, J.orderEmbOfFin_mem rfl y.2⟩
    · intro hx
      obtain ⟨hxD, hxJ⟩ := mem_filter.mp hx
      have hxE : x.2 ∈ Set.range e := by
        change x.2 ∈ Set.range (J.orderEmbOfFin rfl)
        rw [range_orderEmbOfFin]
        exact hxJ
      obtain ⟨j, hj⟩ := hxE
      have he : colMap e (x.1, j) = x := Prod.ext rfl hj
      exact mem_map.mpr ⟨(x.1, j), (hS _).mpr (he.symm ▸ hxD), he⟩

end FlaggedSkewSchur
