/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.FamilyExchange
public import DirectFlaggedSchur.RowSort
public import Mathlib.Order.Monotone.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Filter
import Mathlib.Order.Monotone.Basic

/-!
# Counting letters by columns and rows

Strict increase down a column lets its set of entries count each letter
once. Summing the resulting incidence indicators by rows gives the bag counts.
-/

public section

namespace FlaggedSkewSchur

open scoped BigOperators

/-- Rows containing a cell in a fixed column of the skew shape. -/
@[expose] def colRows {m w : ℕ} (lam mu : Fin m → ℕ) (j : Fin w) : Finset (Fin m) :=
  Finset.univ.filter fun r ↦ mu r ≤ j.val ∧ j.val < lam r

/-- The content from column sets agrees with the content from row bags. -/
theorem columnContent_eq {m n w : ℕ} (lam mu : Fin m → ℕ) (f : Fin w → Fin m → Fin n)
    (hf : ∀ j, StrictMonoOn (f j) (colRows lam mu j : Set (Fin m))) (i : Fin n) :
    columnContent (fun j ↦ (colRows lam mu j).image (f j)) i =
      ∑ r, (rowBag (mu r) (lam r) (fun j ↦ (f j r).val + 1)).count (i.val + 1) := by
  let g (j : Fin w) (r : Fin m) : ℕ := if r ∈ colRows lam mu j ∧ f j r = i then 1 else 0
  have hcol (j : Fin w) :
      (if i ∈ (colRows lam mu j).image (f j) then 1 else 0) = ∑ r, g j r := by
    by_cases hj : i ∈ (colRows lam mu j).image (f j)
    · obtain ⟨r, hr, hfi⟩ := Finset.mem_image.mp hj
      rw [ite_eq_left hj, Finset.sum_eq_single r]
      · simp [g, hr, hfi]
      · intro s _ hsr
        by_cases hs : s ∈ colRows lam mu j
        · have hsne : f j s ≠ i := fun he ↦ hsr ((hf j).injOn hs hr (he.trans hfi.symm))
          simp [g, hsne]
        · simp [g, hs]
      · simp
    · rw [ite_eq_right hj]
      symm
      apply Finset.sum_eq_zero
      intro r _
      have hn : ¬ (r ∈ colRows lam mu j ∧ f j r = i) :=
        fun h ↦ hj (Finset.mem_image.mpr ⟨r, h.1, h.2⟩)
      simp only [g, ite_eq_right hn]
  have hrow (r : Fin m) :
      (∑ j, g j r) = (rowBag (mu r) (lam r) (fun j ↦ (f j r).val + 1)).count (i.val + 1) := by
    have he (j : Fin w) : i.val + 1 = (f j r).val + 1 ↔ f j r = i := by
      rw [Nat.add_right_cancel_iff]
      exact ⟨fun h ↦ Fin.ext h.symm, fun h ↦ congrArg Fin.val h.symm⟩
    have hfilter :
        (rowCols (w := w) (mu r) (lam r)).filter (fun j ↦ i.val + 1 = (f j r).val + 1) =
          Finset.univ.filter (fun j ↦ r ∈ colRows lam mu j ∧ f j r = i) := by
      ext j
      simp only [rowCols, colRows, Finset.mem_filter, Finset.mem_univ, true_and, he]
    rw [rowBag, Multiset.count_map]
    change (∑ j, g j r) =
      ((rowCols (w := w) (mu r) (lam r)).filter (fun j ↦ i.val + 1 = (f j r).val + 1)).card
    rw [hfilter]
    simp only [g, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  rw [columnContent_apply]
  calc
    _ = ∑ j, ∑ r, g j r := Finset.sum_congr rfl fun j _ ↦ hcol j
    _ = ∑ r, ∑ j, g j r := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun r _ ↦ hrow r

end FlaggedSkewSchur
