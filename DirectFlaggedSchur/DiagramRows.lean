/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Diagram
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! # Counting cells and letters row by row -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} (lam mu : Fin m → ℕ)

private theorem mem_rowCols_iff_mem_diagram (r : Fin m) (j : Fin w) :
    j ∈ rowCols (mu r) (lam r) ↔ (r, j) ∈ diagram lam mu w := by
  rw [mem_diagram]
  simp [rowCols]

private def rowsEquiv (w : ℕ) :
    (Σ r : Fin m, ↥(rowCols (w := w) (mu r) (lam r))) ≃ ↥(diagram lam mu w) where
  toFun x := ⟨(x.1, x.2.val), (mem_rowCols_iff_mem_diagram lam mu _ _).mp x.2.property⟩
  invFun x := ⟨x.val.1, ⟨x.val.2, (mem_rowCols_iff_mem_diagram lam mu _ _).mpr x.property⟩⟩
  left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private theorem cellValue_on_row (T : diagram lam mu w → Fin n) (r : Fin m)
    (j : ↥(rowCols (w := w) (mu r) (lam r))) :
    cellValue lam mu T r j.val = (T (rowsEquiv lam mu w ⟨r, j⟩)).val + 1 := by
  unfold cellValue
  exact dite_eq_left ((mem_rowCols_iff_mem_diagram lam mu r j.val).mp j.property)

/-- The number of cells is the sum of the row lengths. -/
theorem card_diagram (hw : ∀ r, lam r ≤ w) :
    (diagram lam mu w).card = ∑ r, (lam r - mu r) := by
  rw [← Fintype.card_coe (diagram lam mu w), ← Fintype.card_congr (rowsEquiv lam mu w),
    Fintype.card_sigma]
  exact Finset.sum_congr rfl fun r _ ↦ (Fintype.card_coe _).trans (card_rowCols (hw r))

-- Use the same change of indices for the entry counts and weights.
@[to_additive]
private theorem prod_cells {M : Type*} [CommMonoid M]
    (T : diagram lam mu w → Fin n) (g : Fin m → ℕ → M) :
    ∏ x : diagram lam mu w, g x.val.1 ((T x).val + 1) =
      ∏ r, ∏ j ∈ rowCols (w := w) (mu r) (lam r), g r (cellValue lam mu T r j) := by
  let F (x : diagram lam mu w) := g x.val.1 ((T x).val + 1)
  rw [← (rowsEquiv lam mu w).prod_comp F, Fintype.prod_sigma]
  refine prod_congr rfl fun r _ ↦ ?_
  rw [← prod_coe_sort (rowCols (w := w) (mu r) (lam r))]
  exact prod_congr rfl fun j _ ↦ congrArg (g r) (cellValue_on_row lam mu T r j).symm

/-- The multiplicity of a letter is the sum of its counts in the row bags. -/
theorem multiplicity_cellRows (hw : ∀ r, lam r ≤ w)
    (T : diagram lam mu w → Fin n) (i : Fin n) :
    multiplicity T i = ∑ r, (cellRows lam mu hw T r : Multiset ℕ).count (i.val + 1) := by
  have h := sum_cells lam mu T (fun _ k ↦ if i.val + 1 = k then 1 else (0 : ℕ))
  simpa only [cellRows, Sym.coe_mk, rowBag, Multiset.count_map, ← filter_val, ← card_def,
    multiplicity, Nat.add_right_cancel_iff, Fin.val_inj, eq_comm, sum_boole, Nat.cast_id] using h

/-- Products of cell factors can be taken row by row. -/
theorem prod_diagram (T : diagram lam mu w → Fin n) (g : Fin m → ℕ → ℝ) :
    ∏ x : diagram lam mu w, g x.val.1 ((T x).val + 1) =
      ∏ r, ∏ j ∈ rowCols (w := w) (mu r) (lam r), g r (cellValue lam mu T r j) :=
  prod_cells lam mu T g

end FlaggedSkewSchur
