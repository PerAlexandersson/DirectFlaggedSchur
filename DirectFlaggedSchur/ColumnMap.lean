/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Marked
import Mathlib.Order.Hom.Basic

/-! # Reindexing the columns of a diagram -/

@[expose] public section

namespace FlaggedSkewSchur

variable {m w v : ℕ} (e : Fin v ↪o Fin w)

def colMap : Cell m v ↪ Cell m w where
  toFun x := (x.1, e x.2)
  inj' := fun _ _ h ↦ Prod.ext ((Prod.mk.inj h).1) (e.injective ((Prod.mk.inj h).2))

@[simp] theorem colMap_apply (x : Cell m v) : colMap e x = (x.1, e x.2) := rfl

theorem colMap_le_iff {x y : Cell m v} : colMap e x ≤ colMap e y ↔ x ≤ y :=
  and_congr Iff.rfl e.le_iff_le

def colFactors (q : Factors m w) : Factors m v := fun k x ↦ q k (colMap e x)

theorem col_admissible {n : ℕ} {S : Finset (Cell m v)} {q : Factors m w}
    (hq : Admissible (S.map (colMap e)) n q) : Admissible S n (colFactors e q) := by
  intro k hk
  obtain ⟨hp, ha⟩ := hq k hk
  exact ⟨fun x hx ↦ hp _ (Finset.mem_map_of_mem (colMap e) hx),
    fun _ hx _ hy h ↦ ha (Finset.mem_map_of_mem (colMap e) hx) (Finset.mem_map_of_mem (colMap e) hy)
      ((colMap_le_iff e).mpr h)⟩

end FlaggedSkewSchur
