/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Retention
import DirectFlaggedSchur.ColumnSaturation

/-! # Semistandard fillings give feasible column contents -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)} {T : D → Fin n}

/-- Every semistandard filling places its content within the column capacities. -/
theorem Semistandard.fits (h : Semistandard T) :
    Fits (height D) (Finsupp.equivFunOnFinite.symm (multiplicity T)) := by
  obtain ⟨X, hX, he⟩ := h.column_placement
  exact ⟨X, fun j ↦ (hX j).le, he⟩

end FlaggedSkewSchur
