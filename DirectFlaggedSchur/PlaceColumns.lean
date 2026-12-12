/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SortPair
public import DirectFlaggedSchur.RankCounts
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
  have hcontent (i : Fin n) : (univ.filter fun j ↦ i ∈ X j).card = γ i := by
    calc
      _ = ∑ j, if i ∈ X j then (1 : ℕ) else 0 := (Finset.sum_boole (R := ℕ) _ _).symm
      _ = columnContent X i := (columnContent_apply X i).symm
      _ = γ i := congrArg (fun a : Fin n →₀ ℕ ↦ a i) hγ
  have hsum : (∑ j, (X j).card) = D.card := by
    calc
      _ = ∑ j, ∑ i, if i ∈ X j then (1 : ℕ) else 0 :=
        sum_congr rfl fun j _ ↦ by
          rw [← sum_filter, ← card_eq_sum_ones]
          simp
      _ = ∑ i, ∑ j, if i ∈ X j then (1 : ℕ) else 0 := sum_comm
      _ = ∑ i, γ i := sum_congr rfl fun i _ ↦
        (Finset.sum_boole (R := ℕ) _ _).trans (hcontent i)
      _ = _ := hc
  have hfull (j : Fin w) : (X j).card = height D j := by
    by_contra hn
    have hlt : (∑ j, (X j).card) < ∑ j, height D j :=
      sum_lt_sum (fun k _ ↦ hX k) ⟨j, mem_univ j, lt_of_le_of_ne (hX j) hn⟩
    rw [hsum, sum_height] at hlt
    exact (lt_irrefl _ hlt).elim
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
  refine ⟨T, ?_, ?_⟩
  · intro x y hj hrow
    rw [hval y x.val.2 hj.symm]
    exact (e x.val.2).strictMono hrow
  · funext i
    refine Eq.trans ?_ (hcontent i)
    unfold multiplicity
    refine card_bij (fun x _ ↦ x.val.2) ?_ ?_ ?_
    · intro x hx
      have he := (mem_filter.mp hx).2
      have hm : T x ∈ X x.val.2 := (e x.val.2 ⟨x.val.1, hmem x x.val.2 rfl⟩).property
      exact mem_filter.mpr ⟨mem_univ _, he ▸ hm⟩
    · intro x hx y hy hj
      have hxy := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      rw [hval x x.val.2 rfl, hval y x.val.2 hj.symm] at hxy
      have he := (e x.val.2).injective (Subtype.ext hxy)
      exact Subtype.ext (Prod.ext (congrArg (fun r : R x.val.2 ↦ r.val) he) hj)
    · intro j hj
      let a : X j := ⟨i, (mem_filter.mp hj).2⟩
      let r : R j := (e j).symm a
      obtain ⟨x, hx, hr⟩ := mem_image.mp r.property
      obtain ⟨hxD, hxj⟩ := mem_filter.mp hx
      let z : D := ⟨x, hxD⟩
      have hz : T z = i := by
        rw [hval z j hxj]
        have he : (⟨z.val.1, hmem z j hxj⟩ : R j) = r := Subtype.ext hr
        rw [he]
        exact congrArg (fun y : X j ↦ y.val) ((e j).apply_symm_apply a)
      exact ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩, hxj⟩

end FlaggedSkewSchur
