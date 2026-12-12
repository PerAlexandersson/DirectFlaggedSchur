/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.RankCounts
public import DirectFlaggedSchur.WeightedSupport
import DirectFlaggedSchur.CellColumns
import DirectFlaggedSchur.PlaceColumns
import DirectFlaggedSchur.SortContent
import DirectFlaggedSchur.SortScore
import DirectFlaggedSchur.SortStrict
import Mathlib.Data.Finset.Max

/-! # Realizing full column placements as semistandard fillings -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin n → ℕ} {q : Factors m w}

/-- Among the column-strict fillings with the prescribed content,
a maximizer of the column-weighted sum has no row inversion. -/
theorem Fits.exists_semistandard (h : Fits (height D) (Finsupp.equivFunOnFinite.symm γ))
    (hD : Skew D) (hc : (∑ i, γ i) = D.card) :
    ∃ T : D → Fin n, Semistandard T ∧ multiplicity T = γ := by
  classical
  let F := univ.filter fun T : D → Fin n ↦ StrictColumns T ∧ multiplicity T = γ
  obtain ⟨T, ht, hm⟩ := h.exists_strict hc
  obtain ⟨U, hu, hmax⟩ := F.exists_max_image score
    ⟨T, mem_filter.mpr ⟨mem_univ _, ht, hm⟩⟩
  obtain ⟨hs, he⟩ := (mem_filter.mp hu).2
  refine ⟨U, fun x y ↦ ⟨?_, hs x y⟩, he⟩
  intro hr hc
  rcases hc.eq_or_lt with hxy | hxy
  · exact le_of_eq (congrArg U (Subtype.ext (Prod.ext hr hxy)))
  by_contra! hlt
  have hp := multiplicity_sortPair U hxy
  exact (score_lt_of_inversion U x y hr hxy hlt hp).not_ge
    (hmax _ (mem_filter.mpr ⟨mem_univ _, hs.sortPair hD hxy, hp.trans he⟩))

theorem fillingSum_pos_iff_fits (hD : Skew D) (hq : Admissible D n q)
    (hc : (∑ i, γ i) = D.card) :
    0 < fillingSum D q γ ↔ Fits (height D) (Finsupp.equivFunOnFinite.symm γ) := by
  rw [fillingSum_pos_iff hq]
  exact ⟨fun ⟨_, ht, he⟩ ↦ he ▸ ht.fits, fun h ↦ h.exists_semistandard hD hc⟩

end FlaggedSkewSchur
