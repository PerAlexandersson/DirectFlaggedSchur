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
  intro x y hc hr
  have hxy := h x y hc hr
  by_cases hxi : x.val.2 = i
  · have hyi : y.val.2 = i := hc.symm.trans hxi
    by_cases hyj : (y.val.1, j) ∈ D
    · have hleft : x.val.2 ≤ j := hxi.trans_le hij.le
      have hxj : (x.val.1, j) ∈ D :=
        hD x.val x.property (y.val.1, j) hyj _ ⟨le_rfl, hleft⟩ ⟨hr.le, le_rfl⟩
      have hright : T ⟨(x.val.1, j), hxj⟩ < T ⟨(y.val.1, j), hyj⟩ := h _ _ rfl hr
      simpa only [FlaggedSkewSchur.sortPair, ite_eq_left hxi, ite_eq_left hyi,
        dite_eq_left hxj, dite_eq_left hyj]
        using min_lt_min hxy hright
    · by_cases hxj : (x.val.1, j) ∈ D
      · simpa only [FlaggedSkewSchur.sortPair, ite_eq_left hxi, ite_eq_left hyi,
          dite_eq_left hxj, dite_eq_right hyj]
          using (min_le_left (T x) (T ⟨(x.val.1, j), hxj⟩)).trans_lt hxy
      · simpa only [FlaggedSkewSchur.sortPair, ite_eq_left hxi, ite_eq_left hyi,
          dite_eq_right hxj, dite_eq_right hyj]
          using hxy
  · have hyi : y.val.2 ≠ i := fun hi ↦ hxi (hc.trans hi)
    by_cases hxj : x.val.2 = j
    · have hyj : y.val.2 = j := hc.symm.trans hxj
      by_cases hxi' : (x.val.1, i) ∈ D
      · have hright : i ≤ y.val.2 := hij.le.trans hyj.symm.le
        have hyi' : (y.val.1, i) ∈ D :=
          hD (x.val.1, i) hxi' y.val y.property _ ⟨hr.le, le_rfl⟩ ⟨le_rfl, hright⟩
        have hleft : T ⟨(x.val.1, i), hxi'⟩ < T ⟨(y.val.1, i), hyi'⟩ := h _ _ rfl hr
        simpa only [FlaggedSkewSchur.sortPair, ite_eq_right hxi, ite_eq_right hyi,
          ite_eq_left hxj, ite_eq_left hyj, dite_eq_left hxi', dite_eq_left hyi']
          using max_lt_max hxy hleft
      · by_cases hyi' : (y.val.1, i) ∈ D
        · simpa only [FlaggedSkewSchur.sortPair, ite_eq_right hxi, ite_eq_right hyi,
            ite_eq_left hxj, ite_eq_left hyj, dite_eq_right hxi', dite_eq_left hyi']
            using hxy.trans_le (le_max_left (T y) (T ⟨(y.val.1, i), hyi'⟩))
        · simpa only [FlaggedSkewSchur.sortPair, ite_eq_right hxi, ite_eq_right hyi,
            ite_eq_left hxj, ite_eq_left hyj, dite_eq_right hxi', dite_eq_right hyi'] using hxy
    · have hyj : y.val.2 ≠ j := fun hj ↦ hxj (hc.trans hj)
      simpa only [FlaggedSkewSchur.sortPair, ite_eq_right hxi, ite_eq_right hyi,
        ite_eq_right hxj, ite_eq_right hyj] using hxy

end FlaggedSkewSchur
