/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Retention
public import DirectFlaggedSchur.Reservation

/-! # Column capacity on the right of a cut -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ}

/-- A request can only increase ordinary content. -/
theorem addRequest_ge {D : Finset (Cell m w)} (γ : Fin n → ℕ) (i : Request D n) :
    γ ≤ addRequest γ i := by
  intro k
  cases i with
  | inl a => exact Nat.le_add_right (γ k) (extra a k)
  | inr _ => exact le_rfl

/-- A feasible last-letter strip after the requests fits the original
last-letter demand in the available columns. -/
theorem right_capacity {D B S : Finset (Cell m w)} (γ : Fin (n + 1) → ℕ)
    (i j : Request D (n + 1)) (hB : B ⊆ D) (hs : Strip (B \ S))
    (hc : (B \ S).card = addRequest (addRequest γ i) j (Fin.last n)) :
    γ (Fin.last n) ≤ ((D \ S).image Prod.snd).card := by
  have hcard : ((B \ S).image Prod.snd).card = (B \ S).card :=
    card_image_of_injOn fun x hx y hy hxy ↦ hs x hx y hy hxy
  calc
    γ (Fin.last n) ≤ addRequest (addRequest γ i) j (Fin.last n) :=
      ((addRequest_ge γ i).trans (addRequest_ge (addRequest γ i) j)) (Fin.last n)
    _ = (B \ S).card := hc.symm
    _ = ((B \ S).image Prod.snd).card := hcard.symm
    _ ≤ ((D \ S).image Prod.snd).card :=
      card_le_card (image_subset_image (sdiff_subset_sdiff hB Subset.rfl))

end FlaggedSkewSchur
