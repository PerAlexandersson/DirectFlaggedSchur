/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.CutSupport
public import DirectFlaggedSchur.RankMoves

/-! # The empty retained graph -/

public section

namespace FlaggedSkewSchur

open Finset Matrix

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ} {q : Factors m w}

theorem leftRequest_le_one (i : Request D (n + 1)) : leftRequest i ≤ 1 := by
  cases i <;> simp only [leftRequest] <;> split <;> decide

theorem markedMatrix_cutRank (hD : Skew D) (hn : 0 < n) (hq : Admissible D (n + 1) q)
    (γ : Fin (n + 1) → ℕ) (i j : Request D (n + 1)) :
    markedMatrix D q γ i j =
      ∑ S ∈ cutRank D γ (leftRequest i + leftRequest j), cutEntry q γ i j S := by
  classical
  rw [markedMatrix_retained hD hn hq, cutRank, add_assoc]

/-- A nonzero marked matrix forces all three retained ranks to be nonempty. -/
theorem cutRank_nonempty (hD : Skew D) (hn : 0 < n) (hq : Admissible D (n + 1) q)
    (hγ : (∑ i, γ i) + 2 = D.card) (hne : markedMatrix D q γ ≠ 0) :
    Nonempty ↥(cutRank D γ 0) ∧ Nonempty ↥(cutRank D γ 1) ∧ Nonempty ↥(cutRank D γ 2) := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, markedMatrix D q γ i j ≠ 0 := by
    by_contra! h
    exact hne (Matrix.ext h)
  rw [markedMatrix_cutRank hD hn hq] at hij
  obtain ⟨S, hS, _⟩ := exists_ne_zero_of_sum_ne_zero hij
  have hm : Nonempty ↥(cutRank D γ 1) := by
    have hr := Nat.add_le_add (leftRequest_le_one i) (leftRequest_le_one j)
    generalize leftRequest i + leftRequest j = r at hS hr
    match r with
    | 0 => exact ⟨(upper_neighbor hD hγ (by decide : 0 < 2) ⟨S, hS⟩).choose⟩
    | 1 => exact ⟨⟨S, hS⟩⟩
    | 2 => exact ⟨(lower_neighbor (r := 1) hD ⟨S, hS⟩).choose⟩
    | _ + 3 => lia
  obtain ⟨s⟩ := hm
  exact ⟨⟨(lower_neighbor (r := 0) hD s).choose⟩, ⟨s⟩,
    ⟨(upper_neighbor hD hγ (by decide : 1 < 2) s).choose⟩⟩

end FlaggedSkewSchur
