/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.RankMoves
import Mathlib.Tactic.Linarith

/-! # The order on columns used to connect top ranks -/

@[expose] public section

namespace FlaggedSkewSchur

variable {m w : ℕ} (D : Finset (Cell m w))

def priority (j : Fin w) : ℕ := height D j * (w + 1) + j.val

theorem priority_lt_of_height {i j : Fin w} (h : height D i < height D j) :
    priority D i < priority D j := by
  unfold priority
  have hh := Nat.mul_le_mul_right (w + 1) h
  rw [Nat.succ_mul] at hh
  lia

theorem priority_lt_of_right {i j : Fin w} (h : height D i ≤ height D j) (hij : i < j) :
    priority D i < priority D j :=
  Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ h) hij

theorem priority_injective : Function.Injective (priority D) := by
  intro i j he
  rcases lt_trichotomy (height D i) (height D j) with h | h | h
  · exact False.elim ((priority_lt_of_height D h).ne he)
  · unfold priority at he
    rw [h] at he
    exact Fin.ext (Nat.add_left_cancel he)
  · exact False.elim ((priority_lt_of_height D h).ne he.symm)

end FlaggedSkewSchur
