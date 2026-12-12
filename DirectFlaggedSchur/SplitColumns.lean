/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.TightContent
public import DirectFlaggedSchur.WeightedSupport

/-! # The short and tall columns at a tight set of letters -/

@[expose] public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ}

def tallCols (D : Finset (Cell m w)) (h : ℕ) : Finset (Fin w) :=
  univ.filter fun j ↦ h < height D j

def tall (D : Finset (Cell m w)) (h : ℕ) : Finset (Cell m w) :=
  D.filter fun x ↦ x.2 ∈ tallCols D h

def short (D : Finset (Cell m w)) (h : ℕ) : Finset (Cell m w) :=
  D.filter fun x ↦ height D x.2 ≤ h

def tallContent (D : Finset (Cell m w)) (γ : Fin n → ℕ) (Z : Finset (Fin n)) (i : Fin n) :=
  if i ∈ Z then (tallCols D Z.card).card else γ i

def shortContent (D : Finset (Cell m w)) (γ : Fin n → ℕ) (Z : Finset (Fin n)) (i : Fin n) :=
  if i ∈ Z then γ i - (tallCols D Z.card).card else 0

def Tight (D : Finset (Cell m w)) (γ : Fin n → ℕ) (Z : Finset (Fin n)) : Prop :=
  (∑ z ∈ Z, γ z) = ∑ j, min Z.card (height D j)

def HasLetters (J : Finset (Fin w)) (Z : Finset (Fin n))
    {S : Finset (Cell m w)} (T : S → Fin n) : Prop :=
  ∀ j ∈ J, ∀ z ∈ Z, ∃ x : S, x.val.2 = j ∧ T x = z

end FlaggedSkewSchur
