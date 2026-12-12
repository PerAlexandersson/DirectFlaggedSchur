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

private theorem swap_preserves_row (x y z : D) (h : x.val.1 = y.val.1) :
    ((Equiv.swap x y) z).val.1 = z.val.1 := by
  rw [Equiv.swap_apply_def]
  split
  · rename_i hz
    exact h.symm.trans (congrArg (fun x : D ↦ x.val.1) hz).symm
  · split
    · rename_i hz
      exact h.trans (congrArg (fun x : D ↦ x.val.1) hz).symm
    · rfl

private theorem sortRowPerm_spec (T : D → Fin n) (i j : Fin w) (r : Fin m) :
    (∀ x, ((sortRowPerm T i j r) x).val.1 = x.val.1) ∧
      Function.Involutive (sortRowPerm T i j r) := by
  unfold sortRowPerm
  split
  · split
    · split
      · exact ⟨fun x ↦ swap_preserves_row _ _ x rfl, Equiv.swap_apply_self _ _⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem sortPair_eq_sortRowPerm (T : D → Fin n) {i j : Fin w} (hij : i < j)
    (x : D) : sortPair T i j x = T (sortRowPerm T i j x.val.1 x) := by
  by_cases hxj : x.val.2 = j
  · have hxi : x.val.2 ≠ i := fun h ↦ hij.ne (h.symm.trans hxj)
    have hj : (x.val.1, j) ∈ D := by
      rw [← hxj]
      exact x.property
    have he : (⟨(x.val.1, j), hj⟩ : D) = x := Subtype.ext (Prod.ext rfl hxj.symm)
    rw [sortPair, ite_eq_right hxi, ite_eq_left hxj, sortRowPerm]
    by_cases hi : (x.val.1, i) ∈ D
    · rw [dite_eq_left hi, dite_eq_left hi, dite_eq_left hj, he]
      split
      · rename_i hlt
        rw [max_eq_right hlt.le, Equiv.swap_apply_right]
      · rename_i hn
        rw [max_eq_left (le_of_not_gt hn)]
        rfl
    · rw [dite_eq_right hi, dite_eq_right hi]
      rfl
  · by_cases hxi : x.val.2 = i
    · have hi : (x.val.1, i) ∈ D := by
        rw [← hxi]
        exact x.property
      have he : (⟨(x.val.1, i), hi⟩ : D) = x := Subtype.ext (Prod.ext rfl hxi.symm)
      rw [sortPair, ite_eq_left hxi, sortRowPerm, dite_eq_left hi]
      by_cases hj : (x.val.1, j) ∈ D
      · rw [dite_eq_left hj, dite_eq_left hj, he]
        split
        · rename_i hlt
          rw [min_eq_right hlt.le, Equiv.swap_apply_left]
        · rename_i hn
          rw [min_eq_left (le_of_not_gt hn)]
          rfl
      · rw [dite_eq_right hj, dite_eq_right hj]
        rfl
    · rw [sortPair, ite_eq_right hxi, ite_eq_right hxj, sortRowPerm]
      split
      · split
        · split
          · rw [Equiv.swap_apply_of_ne_of_ne
              (fun h ↦ hxi (congrArg (fun x : D ↦ x.val.2) h))
              (fun h ↦ hxj (congrArg (fun x : D ↦ x.val.2) h))]
          · rfl
        · rfl
      · rfl

/-- Sorting two columns preserves the number of copies of every letter. -/
theorem multiplicity_sortPair (T : D → Fin n) {i j : Fin w} (hij : i < j) :
    multiplicity (sortPair T i j) = multiplicity T := by
  let f (x : D) := sortRowPerm T i j x.val.1 x
  have hf : Function.Involutive f := by
    intro x
    have hs := sortRowPerm_spec T i j x.val.1
    change sortRowPerm T i j (f x).val.1 (f x) = x
    rw [show (f x).val.1 = x.val.1 from hs.1 x]
    exact hs.2 x
  funext k
  apply card_bijective f hf.bijective
  intro x
  simp only [mem_filter, mem_univ, true_and, sortPair_eq_sortRowPerm T hij, f]

end FlaggedSkewSchur
