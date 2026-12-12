/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Vacancy
public import DirectFlaggedSchur.Prefix

/-! # Feasible prefixes of a last-letter cut -/

@[expose] public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D S U : Finset (Cell m w)}

def height (S : Finset (Cell m w)) (j : Fin w) : ℕ :=
  (S.filter fun x ↦ x.2 = j).card

/-- The earlier letters fit in the prefix and the final letter has enough
columns outside it. -/
def Retained (D : Finset (Cell m w)) (γ : Fin (n + 1) → ℕ) (S : Finset (Cell m w)) : Prop :=
  Prefix D S ∧ Fits (height S) (Finsupp.equivFunOnFinite.symm (γ ∘ Fin.castSucc)) ∧
    γ (Fin.last n) ≤ ((D \ S).image Prod.snd).card

theorem height_mono (hs : S ⊆ U) : height S ≤ height U :=
  fun _ ↦ card_le_card (filter_subset_filter _ hs)

/-- Every prefix between retained endpoints is retained. -/
theorem retained_between {R : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ}
    (hs : Retained D γ S) (hu : Retained D γ U) (hr : Prefix D R)
    (hsr : S ⊆ R) (hru : R ⊆ U) : Retained D γ R := by
  obtain ⟨X, hX, hγ⟩ := hs.2.1
  refine ⟨hr, ⟨X, fun j ↦ (hX j).trans (height_mono hsr j), hγ⟩, hu.2.2.trans ?_⟩
  exact card_le_card (image_subset_image (sdiff_subset_sdiff Subset.rfl hru))

end FlaggedSkewSchur
