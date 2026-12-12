/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Reservation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Lemmas

/-! # The reserved-sum expression for marked entries -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ}

private theorem reservedSum_single (D : Finset (Cell m w)) (q : Factors m w)
    (γ : Fin n → ℕ) (b : Bool) (x : Cell m w) :
    reservedSum (if b = true then {x} else ∅) (D \ (if b = false then {x} else ∅)) q γ =
      markFactor n q b x * fillingSum (D.erase x) q γ := by
  cases b <;> simp [reservedSum, innerWeight, markFactor, sdiff_singleton_eq_erase]

private theorem reservedSum_pair (D : Finset (Cell m w)) (q : Factors m w)
    (γ : Fin n → ℕ) (b c : Bool) (x y : Cell m w) (hne : x ≠ y) :
    reservedSum ((if b = true then {x} else ∅) ∪ (if c = true then {y} else ∅))
        (D \ ((if b = false then {x} else ∅) ∪ (if c = false then {y} else ∅))) q γ =
      markFactor n q b x * markFactor n q c y * fillingSum ((D.erase x).erase y) q γ := by
  let A : Finset (Cell m w) := (if b = true then {x} else ∅) ∪ (if c = true then {y} else ∅)
  let B : Finset (Cell m w) := (if b = false then {x} else ∅) ∪ (if c = false then {y} else ∅)
  change reservedSum A (D \ B) q γ = _
  have he : (D \ B) \ A = (D.erase x).erase y := by
    ext z
    cases b <;> cases c <;> simp [A, B, mem_erase, and_assoc, and_left_comm, and_comm]
  have hw : innerWeight n q A = markFactor n q b x * markFactor n q c y := by
    cases b <;> cases c <;> simp [A, innerWeight, markFactor, singleton_union, prod_pair hne]
  rw [reservedSum, he, hw]

/-- Every marked entry is a sum of ordinary filling counts with the
chosen inner and outer cells reserved. -/
theorem markedEntry_eq_reserved (D : Finset (Cell m w)) (q : Factors m w)
    (γ : Fin n → ℕ) (i j : Request D n) :
    markedEntry D q γ i j =
      ∑ y ∈ choices i j, reservedSum (booked i j y true) (D \ booked i j y false) q
        (addRequest (addRequest γ i) j) := by
  classical
  rcases i with a | p <;> rcases j with b | r
  · simp [markedEntry, choices, booked, markSet, addRequest, reservedSum, innerWeight]
  · simp only [markedEntry, choices, sum_singleton, booked, markSet, empty_union, addRequest]
    exact (reservedSum_single D q (γ + extra a) r.val.1 r.val.2).symm
  · simp only [markedEntry, choices, sum_singleton, booked, markSet, union_empty, addRequest]
    exact (reservedSum_single D q (γ + extra b) p.val.1 p.val.2).symm
  · by_cases hp : p = r
    · subst r
      simp only [markedEntry, choices, ite_true]
      rw [sum_image (Option.some_injective (Cell m w)).injOn]
      refine sum_congr rfl fun y hy ↦ ?_
      have he : p.val.2 ≠ y := ((mem_erase.mp ((mem_filter.mp hy).1)).1).symm
      exact (reservedSum_pair D q γ p.val.1 p.val.1 p.val.2 y he).symm
    · by_cases he : p.val.2 = r.val.2
      · simp only [markedEntry, choices, ite_eq_right hp, ite_eq_left he, sum_empty]
      · simp only [markedEntry, choices, ite_eq_right hp, ite_eq_right he, sum_singleton]
        exact (reservedSum_pair D q γ p.val.1 r.val.1 p.val.2 r.val.2 he).symm

end FlaggedSkewSchur
