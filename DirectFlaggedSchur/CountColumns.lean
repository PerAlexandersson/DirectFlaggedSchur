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
  -- Sum over the cells, changing the order of summation.
  have hcol (j : Fin w) :
      (∑ k ∈ (colRows lam mu j).image (f j), Finsupp.single k 1) i =
        ∑ r, if (mu r ≤ j.val ∧ j.val < lam r) ∧ f j r = i then 1 else 0 := by
    rw [Finset.sum_image (hf j).injOn, Finsupp.finsetSum_apply, colRows, Finset.sum_filter]
    simp only [Finsupp.single_apply, ite_and]
  rw [columnContent, Finsupp.finsetSum_apply]
  simp_rw [hcol]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [rowBag, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
    ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  congr 1
  ext j
  simp [rowCols, Fin.val_inj, eq_comm]

end FlaggedSkewSchur
