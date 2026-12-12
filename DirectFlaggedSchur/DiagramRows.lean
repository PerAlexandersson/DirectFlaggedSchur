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

/-- The multiplicity of a letter is the sum of its counts in the row bags. -/
theorem multiplicity_cellRows (hw : ∀ r, lam r ≤ w)
    (T : diagram lam mu w → Fin n) (i : Fin n) :
    multiplicity T i = ∑ r, (cellRows lam mu hw T r : Multiset ℕ).count (i.val + 1) := by
  let F (x : diagram lam mu w) : ℕ := if T x = i then 1 else 0
  calc
    multiplicity T i = ∑ x, F x := by
      exact (Finset.sum_boole (fun x ↦ T x = i) univ).symm
    _ = ∑ z, F (rowsEquiv lam mu w z) := ((rowsEquiv lam mu w).sum_comp F).symm
    _ = ∑ r, ∑ j : ↥(rowCols (w := w) (mu r) (lam r)), F (rowsEquiv lam mu w ⟨r, j⟩) :=
      Fintype.sum_sigma _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      symm
      change (rowBag (mu r) (lam r) (cellValue lam mu T r)).count (i.val + 1) = _
      rw [rowBag, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
      let P (j : Fin w) : ℕ := if i.val + 1 = cellValue lam mu T r j then 1 else 0
      calc
        _ = ∑ j ∈ rowCols (mu r) (lam r), P j := (Finset.sum_boole (R := ℕ) _ _).symm
        _ = ∑ j : ↥(rowCols (w := w) (mu r) (lam r)), P j := (Finset.sum_coe_sort _ _).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          change (if i.val + 1 = cellValue lam mu T r j.val then 1 else 0) =
            F (rowsEquiv lam mu w ⟨r, j⟩)
          rw [cellValue_on_row lam mu T r j]
          have he : i.val + 1 = (T (rowsEquiv lam mu w ⟨r, j⟩)).val + 1 ↔
              T (rowsEquiv lam mu w ⟨r, j⟩) = i :=
            ⟨fun h ↦ Fin.ext (Nat.add_right_cancel h.symm),
              fun h ↦ congrArg (fun x : Fin n ↦ x.val + 1) h.symm⟩
          simp only [F, he]

/-- Products of cell factors can be taken row by row. -/
theorem prod_diagram (T : diagram lam mu w → Fin n) (g : Fin m → ℕ → ℝ) :
    ∏ x : diagram lam mu w, g x.val.1 ((T x).val + 1) =
      ∏ r, ∏ j ∈ rowCols (w := w) (mu r) (lam r), g r (cellValue lam mu T r j) := by
  let F (x : diagram lam mu w) := g x.val.1 ((T x).val + 1)
  calc
    _ = ∏ z, F (rowsEquiv lam mu w z) := ((rowsEquiv lam mu w).prod_comp F).symm
    _ = ∏ r, ∏ j : ↥(rowCols (w := w) (mu r) (lam r)), F (rowsEquiv lam mu w ⟨r, j⟩) :=
      Fintype.prod_sigma _
    _ = _ := by
      apply Finset.prod_congr rfl
      intro r _
      calc
        _ = ∏ j : ↥(rowCols (w := w) (mu r) (lam r)), g r (cellValue lam mu T r j) :=
          Finset.prod_congr rfl fun j _ ↦ congrArg (g r) (cellValue_on_row lam mu T r j).symm
        _ = _ := Finset.prod_coe_sort (rowCols (w := w) (mu r) (lam r))
          (fun j ↦ g r (cellValue lam mu T r j))

end FlaggedSkewSchur
