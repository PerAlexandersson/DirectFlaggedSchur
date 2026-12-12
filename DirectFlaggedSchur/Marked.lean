/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Cells
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Weighted marked counts at a last-letter cut -/

@[expose] public section

namespace FlaggedSkewSchur

open Finset Matrix

variable {m w n : ℕ}

abbrev Factors (m w : ℕ) := ℕ → Cell m w → ℝ

/-- At each internal cut the positive cell factors decrease weakly to the
east and to the south. The factors stay fixed when we erase cells. -/
def Admissible (D : Finset (Cell m w)) (n : ℕ) (q : Factors m w) : Prop :=
  ∀ k ∈ Ico 1 n, (∀ x ∈ D, 0 < q k x) ∧ AntitoneOn (q k) D

variable {D : Finset (Cell m w)}

/-- Ordinary fillings use zero-based letters. -/
def Semistandard (T : D → Fin n) : Prop :=
  ∀ x y : D, (x.val.1 = y.val.1 → x.val.2 ≤ y.val.2 → T x ≤ T y) ∧
    (x.val.2 = y.val.2 → x.val.1 < y.val.1 → T x < T y)

def multiplicity (T : D → Fin n) (i : Fin n) : ℕ :=
  (univ.filter fun x ↦ T x = i).card

/-- A cell contributes exactly at the cuts whose prefix contains its letter. -/
noncomputable def fillWeight (q : Factors m w) (T : D → Fin n) : ℝ :=
  ∏ x : D, ∏ k ∈ Ico (T x).val.succ n, q k x.val

/-- The weighted sum over ordinary semistandard fillings of the residual diagram. -/
noncomputable def fillingSum (D : Finset (Cell m w)) (q : Factors m w) (γ : Fin n → ℕ) :
    ℝ := by
  classical
  exact ∑ T : D → Fin n, if Semistandard T ∧ multiplicity T = γ then fillWeight q T else 0

/-- An inner mark is present at every cut. An outer mark is absent at every cut. -/
noncomputable def markFactor (n : ℕ) (q : Factors m w) (inner : Bool) (x : Cell m w) : ℝ :=
  if inner then ∏ k ∈ Ico 1 n, q k x else 1

/-- A repeated request can use any newly exposed corner of the same kind. -/
noncomputable def newlyExposed (p : Corner D) : Finset (Cell m w) := by
  classical
  exact (D.erase p.val.2).filter fun y ↦
    Extreme (D.erase p.val.2) p.val.1 y ∧ ¬ Extreme D p.val.1 y

abbrev Request (D : Finset (Cell m w)) (n : ℕ) := Fin n ⊕ Corner D

def extra (i : Fin n) (j : Fin n) : ℕ := if j = i then 1 else 0

/-- The two requests account for the two cells missing from the prescribed content.
Distinct corners cannot use the same cell. -/
noncomputable def markedEntry (D : Finset (Cell m w)) (q : Factors m w)
    (γ : Fin n → ℕ) (i j : Request D n) : ℝ := by
  classical
  exact match i, j with
  | .inl a, .inl b => fillingSum D q (γ + extra a + extra b)
  | .inl a, .inr p | .inr p, .inl a =>
    markFactor n q p.val.1 p.val.2 * fillingSum (D.erase p.val.2) q (γ + extra a)
  | .inr p, .inr r =>
    if p = r then
      ∑ y ∈ newlyExposed p, markFactor n q p.val.1 p.val.2 * markFactor n q p.val.1 y *
        fillingSum ((D.erase p.val.2).erase y) q γ
    else if p.val.2 = r.val.2 then 0
    else markFactor n q p.val.1 p.val.2 * markFactor n q r.val.1 r.val.2 *
      fillingSum ((D.erase p.val.2).erase r.val.2) q γ

noncomputable def markedMatrix (D : Finset (Cell m w)) (q : Factors m w)
    (γ : Fin n → ℕ) : Matrix (Request D n) (Request D n) ℝ :=
  Matrix.of (markedEntry D q γ)

def MarkedBound (D : Finset (Cell m w)) (q : Factors m w) (γ : Fin n → ℕ) : Prop :=
  ∀ x y : Request D n → ℝ, 0 < x ⬝ᵥ markedMatrix D q γ *ᵥ x →
    (x ⬝ᵥ markedMatrix D q γ *ᵥ x) * (y ⬝ᵥ markedMatrix D q γ *ᵥ y) ≤
      (x ⬝ᵥ markedMatrix D q γ *ᵥ y) ^ 2

end FlaggedSkewSchur
