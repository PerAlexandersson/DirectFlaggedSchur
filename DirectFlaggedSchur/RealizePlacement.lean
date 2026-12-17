/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.RankCounts
public import DirectFlaggedSchur.WeightedSupport
public import DirectFlaggedSchur.SortContent
import DirectFlaggedSchur.CellColumns
import DirectFlaggedSchur.PlaceColumns
import DirectFlaggedSchur.SortScore
import DirectFlaggedSchur.SortStrict
import Mathlib.Data.Finset.Max

/-! # Realizing full column placements as semistandard fillings -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin n → ℕ} {q : Factors m w}

/-- Sorting each row of a column-strict filling preserves strict columns.
Maximize the column-weighted sum among row permutations with strict columns. -/
theorem StrictColumns.sort_rows {T : D → Fin n} (h : StrictColumns T) (hD : Skew D) :
    ∃ e : Equiv.Perm D, (∀ x, (e x).val.1 = x.val.1) ∧ Semistandard (T ∘ e) := by
  classical
  let F := univ.filter fun U : D → Fin n ↦ StrictColumns U ∧
    ∃ e : Equiv.Perm D, (∀ x, (e x).val.1 = x.val.1) ∧ U = T ∘ e
  have ht : T ∈ F := mem_filter.mpr ⟨mem_univ _, h, Equiv.refl _, fun _ ↦ rfl, rfl⟩
  obtain ⟨U, hu, hmax⟩ := F.exists_max_image score ⟨T, ht⟩
  obtain ⟨hs, e, he, rfl⟩ := (mem_filter.mp hu).2
  refine ⟨e, he, fun x y ↦ ⟨?_, hs x y⟩⟩
  intro hr hc
  rcases hc.eq_or_lt with hxy | hxy
  · exact le_of_eq (congrArg (T ∘ e) (Subtype.ext (Prod.ext hr hxy)))
  by_contra! hlt
  obtain ⟨p, hp, heq⟩ := sortPair_perm (T ∘ e) hxy
  have hsort := score_lt_of_inversion (T ∘ e) x y hr hxy hlt (multiplicity_sortPair _ hxy)
  exact hsort.not_ge (hmax _ (mem_filter.mpr ⟨mem_univ _, hs.sortPair hD hxy,
    p.trans e, fun z ↦ (he (p z)).trans (hp z), heq⟩))

/-- A full placement becomes semistandard by sorting its columns and then its rows. -/
theorem Fits.exists_semistandard (h : Fits (height D) (Finsupp.equivFunOnFinite.symm γ))
    (hD : Skew D) (hc : (∑ i, γ i) = D.card) :
    ∃ T : D → Fin n, Semistandard T ∧ multiplicity T = γ := by
  obtain ⟨T, ht, hm⟩ := h.exists_strict hc
  obtain ⟨e, _, he⟩ := ht.sort_rows hD
  exact ⟨T ∘ e, he, (multiplicity_perm T e).trans hm⟩

theorem fillingSum_pos_iff_fits (hD : Skew D) (hq : Admissible D n q)
    (hc : (∑ i, γ i) = D.card) :
    0 < fillingSum D q γ ↔ Fits (height D) (Finsupp.equivFunOnFinite.symm γ) := by
  rw [fillingSum_pos_iff hq]
  exact ⟨fun ⟨_, ht, he⟩ ↦ he ▸ ht.fits, fun h ↦ h.exists_semistandard hD hc⟩

end FlaggedSkewSchur
