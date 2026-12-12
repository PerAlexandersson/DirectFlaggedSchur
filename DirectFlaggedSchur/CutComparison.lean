/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SideCriterion
public import DirectFlaggedSchur.CutInduction
import DirectFlaggedSchur.LeftCut
import DirectFlaggedSchur.RightCut
import DirectFlaggedSchur.MixedCut

/-! # The expansion of the marked form and the two local tests -/

public section

namespace FlaggedSkewSchur

open Matrix

variable {m w n : ℕ} {D : Finset (Cell m w)} {q : Factors m w} {γ : Fin (n + 1) → ℕ}

theorem cut_blocks (hD : Skew D) (hn : 0 < n) (hq : Admissible D (n + 1) q)
    (hγ : (∑ i, γ i) + 2 = D.card) :
    markedMatrix D q γ = (∑ t : ↥(cutRank D γ 2), leftBlock q γ t) +
      (∑ i : ↥(cutRank D γ 1), middleBlock q γ i) +
      ∑ s : ↥(cutRank D γ 0), lowerMass q s • rightBlock q γ s :=
  cut_blocks_of_entries hD hn hq (cutEntry_left hγ q) (cutEntry_right hγ q) (cutEntry_mixed hγ q)

/-- The three-rank expansion has no remaining hypotheses on individual entries. -/
theorem cut_quadratic (hD : Skew D) (hn : 0 < n) (hq : Admissible D (n + 1) q)
    (hγ : (∑ i, γ i) + 2 = D.card) (x : Request D (n + 1) → ℝ) :
    x ⬝ᵥ markedMatrix D q γ *ᵥ x =
      (∑ t : ↥(cutRank D γ 2), x ⬝ᵥ leftBlock q γ t *ᵥ x) +
        2 * (∑ i : ↥(cutRank D γ 1), leftEval q γ i x * rightEval q γ i x) +
        ∑ s : ↥(cutRank D γ 0), lowerMass q s * (x ⬝ᵥ rightBlock q γ s *ᵥ x) :=
  cut_blocks_eval q γ (cut_blocks hD hn hq hγ) x

end FlaggedSkewSchur
