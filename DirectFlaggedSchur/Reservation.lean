/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.ReservedCut

/-! # The cell choices for a pair of requests -/

@[expose] public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)}

/-- Add a requested letter to the ordinary content. -/
def addRequest (γ : Fin n → ℕ) (i : Request D n) : Fin n → ℕ :=
  match i with
  | .inl a => γ + extra a
  | .inr _ => γ

/-- Only a repeated corner involves a choice. We record the newly exposed
cell in that case, and use `none` for every other feasible pair. -/
noncomputable def choices (i j : Request D n) : Finset (Option (Cell m w)) := by
  classical
  exact match i, j with
  | .inr p, .inr r =>
    if p = r then (newlyExposed p).image some
    else if p.val.2 = r.val.2 then ∅ else {none}
  | _, _ => {none}

/-- The mark of the specified kind from one request, possibly moved to
the new cell on the second use. -/
def markSet (i : Request D n) (y : Option (Cell m w)) (inner : Bool) : Finset (Cell m w) :=
  match i with
  | .inl _ => ∅
  | .inr p => if p.val.1 = inner then {y.getD p.val.2} else ∅

def booked (i j : Request D n) (y : Option (Cell m w)) (inner : Bool) : Finset (Cell m w) :=
  markSet i none inner ∪ markSet j y inner

end FlaggedSkewSchur
