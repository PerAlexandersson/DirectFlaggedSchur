/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SortPair
import Mathlib.Order.MinMax

/-! # Column strictness under pair sorting -/

public section

namespace FlaggedSkewSchur

variable {m w n : ℕ} {D : Finset (Cell m w)}

/-- Sorting the entries of two columns in their shared rows preserves
strict increase down the columns of a skew diagram. -/
theorem StrictColumns.sortPair {T : D → Fin n} (h : StrictColumns T) (hD : Skew D)
    {i j : Fin w} (hij : i < j) : StrictColumns (sortPair T i j) := by
  rintro ⟨⟨r, c⟩, hx⟩ ⟨⟨s, d⟩, hy⟩ (hc : c = d) (hr : r < s)
  subst d
  have hrs := h ⟨_, hx⟩ ⟨_, hy⟩ rfl hr
  by_cases hi : c = i
  · subst c
    -- A right neighbor in the lower row forces one in the upper row.
    by_cases hsj : (s, j) ∈ D
    · have hrj := hD _ hx _ hsj (r, j) ⟨le_rfl, hij.le⟩ ⟨hr.le, le_rfl⟩
      simpa only [FlaggedSkewSchur.sortPair, ite_true, dite_eq_left hsj, dite_eq_left hrj]
        using min_lt_min hrs (h ⟨_, hrj⟩ ⟨_, hsj⟩ rfl hr)
    simp only [FlaggedSkewSchur.sortPair, ite_true, dite_eq_right hsj]
    split <;> grind
  by_cases hj : c = j
  · subst c
    -- A left neighbor in the upper row forces one in the lower row.
    by_cases hri : (r, i) ∈ D
    · have hsi := hD _ hri _ hy (s, i) ⟨hr.le, le_rfl⟩ ⟨le_rfl, hij.le⟩
      simpa only [FlaggedSkewSchur.sortPair, ite_eq_right hi, ite_true,
        dite_eq_left hri, dite_eq_left hsi] using max_lt_max hrs (h ⟨_, hri⟩ ⟨_, hsi⟩ rfl hr)
    simp only [FlaggedSkewSchur.sortPair, ite_eq_right hi, ite_true, dite_eq_right hri]
    split <;> grind
  simpa only [FlaggedSkewSchur.sortPair, ite_eq_right hi, ite_eq_right hj] using hrs

end FlaggedSkewSchur
