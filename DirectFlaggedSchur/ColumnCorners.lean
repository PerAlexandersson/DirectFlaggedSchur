/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.ColumnMap

/-! # Reindexing corners and newly exposed cells -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w v : ℕ} (e : Fin v ↪o Fin w) (S : Finset (Cell m v))

private theorem extreme_colMap_iff (inner : Bool) (x : Cell m v) :
    Extreme (S.map (colMap e)) inner (colMap e x) ↔ Extreme S inner x := by
  have hle (y : Cell m v) :
      (if inner then colMap e y ≤ colMap e x else colMap e x ≤ colMap e y) ↔
        (if inner then y ≤ x else x ≤ y) := by
    cases inner <;> exact colMap_le_iff e
  constructor
  · intro hx
    refine ⟨(mem_map' (colMap e)).mp hx.1, ?_⟩
    intro y hy hyx
    exact (colMap e).injective (hx.2 _ (mem_map_of_mem (colMap e) hy) ((hle y).mpr hyx))
  · intro hx
    refine ⟨mem_map_of_mem (colMap e) hx.1, ?_⟩
    intro z hz hzx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
    exact congrArg (colMap e) (hx.2 y hy ((hle y).mp hzx))

/-- A column order embedding preserves and reflects inner and outer corners. -/
noncomputable def colCorner : Corner S ≃ Corner (S.map (colMap e)) := by
  let f (p : Corner S) : Corner (S.map (colMap e)) :=
    ⟨(p.val.1, colMap e p.val.2), (extreme_colMap_iff e S _ _).mpr p.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q hpq
    have he := Prod.mk.inj (congrArg (fun z : Corner (S.map (colMap e)) ↦ z.val) hpq)
    exact Subtype.ext (Prod.ext he.1 ((colMap e).injective he.2))
  · intro p
    obtain ⟨x, _, hxp⟩ := mem_map.mp p.property.1
    have h : Extreme (S.map (colMap e)) p.val.1 (colMap e x) := hxp.symm ▸ p.property
    exact ⟨⟨(p.val.1, x), (extreme_colMap_iff e S _ _).mp h⟩,
      Subtype.ext (Prod.ext rfl hxp)⟩

@[simp] theorem colCorner_kind (p : Corner S) : (colCorner e S p).val.1 = p.val.1 := by rfl

@[simp] theorem colCorner_cell (p : Corner S) :
    (colCorner e S p).val.2 = colMap e p.val.2 := by rfl

/-- Reindexing columns commutes with taking the cells newly exposed by a mark. -/
theorem newlyExposed_colCorner (p : Corner S) :
    newlyExposed (colCorner e S p) = (newlyExposed p).map (colMap e) := by
  classical
  simp only [newlyExposed, colCorner_kind, colCorner_cell]
  rw [← Finset.map_erase, Finset.filter_map]
  apply congrArg (fun A : Finset (Cell m v) ↦ A.map (colMap e))
  apply Finset.filter_congr
  intro x _
  simp only [Function.comp_apply, extreme_colMap_iff]

end FlaggedSkewSchur
