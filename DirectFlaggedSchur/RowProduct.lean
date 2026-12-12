/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Diagram
public import DirectFlaggedSchur.RowFactors
import DirectFlaggedSchur.DiagramRows
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Rewriting cell weights by prefix row sizes -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ}

private theorem prod_by_cuts (q : Factors m w) {D : Finset (Cell m w)} (T : D → Fin n) :
    fillWeight q T =
      ∏ k ∈ Ico 1 n, ∏ x : D, if (T x).val + 1 ≤ k then q k x.val else 1 := by
  rw [fillWeight, prod_comm (s := Ico 1 n)]
  apply prod_congr rfl
  intro x _
  rw [← prod_filter]
  have h : {k ∈ Ico 1 n | (T x).val + 1 ≤ k} = Ico (T x).val.succ n := by
    ext k
    simp only [mem_filter, mem_Ico]
    lia
  rw [h]

private theorem prod_row_ite (u p k : ℕ) (g : Fin w → ℕ) (q : ℝ) :
    (∏ j ∈ rowCols u p, if g j ≤ k then q else 1) =
      q ^ ((rowBag u p g).filter (· ≤ k)).card := by
  rw [← prod_filter, prod_const, rowBag, Multiset.filter_map, Multiset.card_map]
  rfl

variable (lam mu a b : Fin m → ℕ)

noncomputable def flagScale (n N : ℕ) : ℝ :=
  ∏ k ∈ Ico 1 n, ∏ r, rowConstant lam mu b N k r

theorem flagScale_pos (n N : ℕ) : 0 < flagScale lam mu b n N :=
  prod_pos fun k _ ↦ prod_pos (fun r _ ↦ rowConstant_pos lam mu b N k r)

/-- Each upper flag contributes the same prefactor for every filling.
The remaining dependence on the entries is a product of prefix weights. -/
theorem directWeight_cellRows (hw : ∀ r, lam r ≤ w) (hab : a ≤ b) (N : ℕ)
    (T : diagram lam mu w → Fin n) :
    directWeight lam mu a b n N (cellRows lam mu hw T) =
      flagScale lam mu b n N * fillWeight (fun k x ↦ rowFactor a b N k x.1) T := by
  rw [directWeight, flagScale, prod_by_cuts, ← prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  have he := prod_diagram lam mu T
    (fun r t ↦ if t ≤ k then rowFactor a b N k r else 1)
  rw [he, ← prod_mul_distrib, directPenalty, ← Finset.prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro r _
  rw [prod_row_ite]
  exact rowPenalty_split lam mu a b N k r hab (cellRows lam mu hw T r)

end FlaggedSkewSchur
