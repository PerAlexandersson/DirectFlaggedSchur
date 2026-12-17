/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SortPair
public import DirectFlaggedSchur.RankCounts
import DirectFlaggedSchur.ColumnSaturation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-! # Filling columns from a placement -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)}

/-- A feasible placement of the full content gives a filling increasing
strictly down each column. -/
theorem Fits.exists_strict {γ : Fin n → ℕ}
    (h : Fits (height D) (Finsupp.equivFunOnFinite.symm γ))
    (hc : (∑ i, γ i) = D.card) :
    ∃ T : D → Fin n, StrictColumns T ∧ multiplicity T = γ := by
  obtain ⟨X, hX, hγ⟩ := h
  have hsum : (∑ j, (X j).card) = ∑ j, height D j := by
    rw [sum_height, ← hc]
    have he (i : Fin n) : γ i = columnContent X i := (DFunLike.congr_fun hγ i).symm
    simp only [he, columnContent_apply]
    rw [sum_comm (f := fun i j ↦ if i ∈ X j then (1 : ℕ) else 0)]
    exact sum_congr rfl fun j _ ↦ by rw [← sum_filter, ← card_eq_sum_ones]; simp
  have hfull (j : Fin w) : (X j).card = height D j :=
    (sum_eq_sum_iff_of_le (fun j _ ↦ hX j)).mp hsum j (mem_univ j)
  let R (j : Fin w) := (D.filter fun x ↦ x.2 = j).image Prod.fst
  have hR (j : Fin w) : (R j).card = height D j := by
    apply card_image_of_injOn
    intro x hx y hy he
    exact Prod.ext he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  let e (j : Fin w) : ↥(R j) ≃o ↥(X j) :=
    ((R j).orderIsoOfFin (hR j)).symm.trans ((X j).orderIsoOfFin (hfull j))
  have hmem (x : D) (j : Fin w) (hj : x.val.2 = j) : x.val.1 ∈ R j :=
    mem_image.mpr ⟨x.val, mem_filter.mpr ⟨x.property, hj⟩, rfl⟩
  let T (x : D) : Fin n := (e x.val.2 ⟨x.val.1, hmem x x.val.2 rfl⟩).val
  have hval (x : D) (j : Fin w) (hj : x.val.2 = j) :
      T x = (e j ⟨x.val.1, hmem x j hj⟩).val := by
    subst j
    rfl
  have ht : StrictColumns T := by
    intro x y hj hrow
    rw [hval y x.val.2 hj.symm]
    exact (e x.val.2).strictMono hrow
  refine ⟨T, ht, ?_⟩
  have hm (x : D) : T x ∈ X x.val.2 := (e x.val.2 ⟨x.val.1, hmem x x.val.2 rfl⟩).property
  exact funext fun i ↦ (ht.content_of_mem hX hm i).trans (DFunLike.congr_fun hγ i)

end FlaggedSkewSchur
