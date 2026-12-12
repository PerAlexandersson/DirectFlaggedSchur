/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.OneLetterBounds
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option

/-! # Corners and the one-letter marked count -/

@[expose] public section

namespace FlaggedSkewSchur

open Finset

abbrev Cell (m w : ℕ) := Fin m × Fin w

variable {m w : ℕ} (D : Finset (Cell m w))

/-- The order convexity of a skew diagram includes all rows and columns
between comparable cells. -/
def Skew : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ z, x ≤ z → z ≤ y → z ∈ D

/-- At most one cell per column. -/
def Strip : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x.2 = y.2 → x = y

/-- Inner corners are minimal and outer corners are maximal. -/
def Extreme (inner : Bool) (x : Cell m w) : Prop :=
  x ∈ D ∧ ∀ y ∈ D, (if inner then y ≤ x else x ≤ y) → y = x

abbrev Corner := {p : Bool × Cell m w // Extreme D p.1 p.2}

noncomputable instance : Fintype (Corner D) := by
  classical
  exact Fintype.ofFinite _

/-- The unique ordinary letter is represented by `none`. -/
abbrev OneIndex := Option (Corner D)

variable {D}

/-- Delete the requested corner, keeping all cells for a letter request. -/
def omitCell (i : OneIndex D) (S : Finset (Cell m w)) : Finset (Cell m w) :=
  match i with
  | none => S
  | some p => S.erase p.val.2

/-- A repeated corner allows a second deletion precisely at a newly exposed
corner of the same kind. The remaining diagram must be a horizontal strip. -/
noncomputable def seconds (p : Corner D) : Finset (Cell m w) := by
  classical
  exact (D.erase p.val.2).filter fun y ↦
    Extreme (D.erase p.val.2) p.val.1 y ∧ ¬ Extreme D p.val.1 y ∧
      Strip ((D.erase p.val.2).erase y)

variable (D)

/-- With one ordinary letter the residual filling, if it exists, is unique.
For a repeated corner we sum over the possible second cells. -/
noncomputable def oneEntry (i j : OneIndex D) : ℝ := by
  classical
  exact match i, j with
  | some p, some q =>
    if p = q then (seconds p).card
    else if p.val.2 ≠ q.val.2 ∧ Strip ((D.erase p.val.2).erase q.val.2) then 1 else 0
  | none, none => if Strip D then 1 else 0
  | none, some q => if Strip (D.erase q.val.2) then 1 else 0
  | some p, none => if Strip (D.erase p.val.2) then 1 else 0

noncomputable def oneMatrix : Matrix (OneIndex D) (OneIndex D) ℝ :=
  Matrix.of (oneEntry D)

/-- Number of cells in excess of one per occupied column. -/
def excess : ℕ := D.card - (D.image Prod.snd).card

open Matrix in
def OneBound : Prop := ∀ x y : OneIndex D → ℝ, 0 < x ⬝ᵥ oneMatrix D *ᵥ x →
  (x ⬝ᵥ oneMatrix D *ᵥ x) * (y ⬝ᵥ oneMatrix D *ᵥ y) ≤ (x ⬝ᵥ oneMatrix D *ᵥ y) ^ 2


open Classical in
theorem oneMatrix_none_none : oneMatrix D none none = if Strip D then (1 : ℝ) else 0 := rfl

open Classical in
theorem oneMatrix_none_some (p : Corner D) :
    oneMatrix D none (some p) = if Strip (D.erase p.val.2) then (1 : ℝ) else 0 := rfl

open Classical in
theorem oneMatrix_some_none (p : Corner D) :
    oneMatrix D (some p) none = if Strip (D.erase p.val.2) then (1 : ℝ) else 0 := rfl

end FlaggedSkewSchur
