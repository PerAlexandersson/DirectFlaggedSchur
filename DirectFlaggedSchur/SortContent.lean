/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SortPair
import Mathlib.Logic.Equiv.Basic

/-! # Column-pair sorting preserves content -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)}

private def sortRowPerm (T : D → Fin n) (i j : Fin w) (r : Fin m) : Equiv.Perm D :=
  if hi : (r, i) ∈ D then
    if hj : (r, j) ∈ D then
      if T ⟨(r, j), hj⟩ < T ⟨(r, i), hi⟩ then Equiv.swap ⟨(r, i), hi⟩ ⟨(r, j), hj⟩
      else Equiv.refl _
    else Equiv.refl _
  else Equiv.refl _

/-- Pair sorting is a permutation of the cells within each row. -/
theorem sortPair_perm (T : D → Fin n) {i j : Fin w} (hij : i < j) :
    ∃ e : Equiv.Perm D, (∀ x, (e x).val.1 = x.val.1) ∧ sortPair T i j = T ∘ e := by
  let f (x : D) := sortRowPerm T i j x.val.1 x
  have spec (x : D) : f (f x) = x ∧ (f x).val.1 = x.val.1 ∧ sortPair T i j x = T (f x) := by
    obtain ⟨⟨r, c⟩, hx⟩ := x
    by_cases hi : (r, i) ∈ D <;> by_cases hj : (r, j) ∈ D
    · by_cases h : T ⟨(r, j), hj⟩ < T ⟨(r, i), hi⟩
      · by_cases hci : c = i
        · subst c
          simp [f, sortRowPerm, sortPair, hi, hj, h, min_eq_right h.le]
        by_cases hcj : c = j
        · subst c
          simp [f, sortRowPerm, sortPair, hi, hj, h, hij.ne', max_eq_right h.le]
        simp [f, sortRowPerm, sortPair, hi, hj, h, hci, hcj, Equiv.swap_apply_def]
      · simp [f, sortRowPerm, sortPair, hi, hj, h]
        split_ifs <;> grind
    all_goals simp [f, sortRowPerm, sortPair, hi, hj]
    all_goals grind
  have hf : Function.Involutive f := fun x ↦ (spec x).1
  exact ⟨hf.toPerm, fun x ↦ (spec x).2.1, funext fun x ↦ (spec x).2.2⟩

theorem multiplicity_perm (T : D → Fin n) (e : Equiv.Perm D) :
    multiplicity (T ∘ e) = multiplicity T := by
  funext k
  apply card_bijective e e.bijective
  simp

/-- Sorting two columns preserves the number of copies of every letter. -/
theorem multiplicity_sortPair (T : D → Fin n) {i j : Fin w} (hij : i < j) :
    multiplicity (sortPair T i j) = multiplicity T := by
  obtain ⟨e, _, he⟩ := sortPair_perm T hij
  rw [he, multiplicity_perm]

end FlaggedSkewSchur
