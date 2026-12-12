/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Cells
import DirectFlaggedSchur.TwoExcess
import DirectFlaggedSchur.DoubleLetter
import DirectFlaggedSchur.StripLetter

/-!
# The one-letter marked inequality

For `oneplain` the only possible filling after the two requests is constant.
Column strictness therefore amounts to the strip test in `oneEntry`.
-/

public section

namespace FlaggedSkewSchur

/-- The marked one-letter matrix satisfies the reverse Cauchy–Schwarz
inequality for every skew diagram, including the empty diagram. -/
theorem oneBound_of_skew {m w : ℕ} (D : Finset (Cell m w)) (hD : Skew D) : OneBound D := by
  by_cases hs : Strip D
  · exact oneBound_of_strip D hD hs
  by_cases he : excess D ≤ 1
  · obtain ⟨u, hu, v, hv, hlt, hc, h⟩ :=
      exists_comparable_same_column_of_excess_le_one D hs he
    exact oneBound_of_pair D hD u v hu hv hlt hc h
  by_cases ht : excess D = 2
  · exact oneBound_of_excess_two D hD ht
  exact oneBound_of_excess_gt_two D (by lia)

end FlaggedSkewSchur
