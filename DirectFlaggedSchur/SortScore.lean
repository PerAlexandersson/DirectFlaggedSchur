/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SortPair
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Sorting a row inversion increases the column-weighted sum -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)}

@[expose] def score (T : D → Fin n) : ℕ :=
  ∑ x : D, x.val.2.val * (T x).val

private theorem total_letters (T : D → Fin n) :
    ∑ x : D, (T x).val = ∑ i, multiplicity T i * i.val := by
  calc
    _ = ∑ i : Fin n, ∑ x : D with T x = i, (T x).val :=
      (sum_fiberwise_of_maps_to (fun x _ ↦ mem_univ (T x)) _).symm
    _ = _ := by
      refine sum_congr rfl fun i _ ↦ ?_
      calc
        _ = ∑ _x ∈ univ.filter (fun x : D ↦ T x = i), i.val :=
          sum_congr rfl fun x hx ↦ congrArg Fin.val (mem_filter.mp hx).2
        _ = _ := by simp [multiplicity]

/-- At fixed content we can subtract the right column number from every
column weight. Then only the left column contributes to the change. -/
theorem score_lt_of_inversion (T : D → Fin n) (x y : D) (hr : x.val.1 = y.val.1)
    (hc : x.val.2 < y.val.2) (ht : T y < T x)
    (hm : multiplicity (sortPair T x.val.2 y.val.2) = multiplicity T) :
    score T < score (sortPair T x.val.2 y.val.2) := by
  let U := sortPair T x.val.2 y.val.2
  let j := y.val.2.val
  have he : ∑ z : D, (U z).val = ∑ z : D, (T z).val := by
    rw [total_letters, total_letters, show multiplicity U = _ from hm]
  have hlt : ∑ z : D, (z.val.2.val * (T z).val + j * (U z).val) <
      ∑ z : D, (z.val.2.val * (U z).val + j * (T z).val) := by
    refine sum_lt_sum (fun z _ ↦ ?_) ⟨x, mem_univ _, ?_⟩
    · by_cases hi : z.val.2 = x.val.2
      · have hu : (U z).val ≤ (T z).val := by
          apply Fin.le_def.mp
          simp only [U, sortPair, ite_eq_left hi]
          split
          · exact min_le_left _ _
          · exact le_rfl
        rw [hi]
        have h₁ := Fin.lt_def.mp hc
        dsimp [j]
        nlinarith
      by_cases hj : z.val.2 = y.val.2
      · rw [hj, add_comm]
      · simp [U, sortPair, hi, hj]
    · have hxy : (x.val.1, y.val.2) ∈ D := by rw [hr]; exact y.property
      have hy : (⟨(x.val.1, y.val.2), hxy⟩ : D) = y := Subtype.ext (Prod.ext hr rfl)
      have hu : U x = T y := by
        simp only [U, sortPair, ite_true, dite_eq_left hxy, hy, min_eq_right ht.le]
      rw [hu]
      have h₁ := Fin.lt_def.mp hc
      have h₂ := Fin.lt_def.mp ht
      dsimp [j]
      nlinarith
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, he] at hlt
  exact Nat.lt_of_add_lt_add_right hlt

end FlaggedSkewSchur
