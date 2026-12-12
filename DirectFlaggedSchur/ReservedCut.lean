/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.LastCut
public import DirectFlaggedSchur.MarkProduct
import DirectFlaggedSchur.PrefixInterval

/-! # The cut with reserved inner and outer cells -/

@[expose] public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D A B : Finset (Cell m w)}

/-- Reserve the cells of the prefix `A` at the inner boundary and those
outside `B` at the outer boundary. Only the cells of `B \ A` receive letters. -/
noncomputable def reservedSum (A B : Finset (Cell m w)) (q : Factors m w)
    (γ : Fin n → ℕ) : ℝ :=
  innerWeight n q A * fillingSum (B \ A) q γ

open Classical in
/-- The cut separates the two sets of marks. We multiply by the weight
of the full prefix, including all the inner marks. -/
theorem reservedSum_last (hD : Skew D) (ha : Prefix D A) (hb : Prefix D B) (hab : A ⊆ B)
    (hn : 0 < n) (q : Factors m w) (γ : Fin (n + 1) → ℕ) :
    reservedSum A B q γ = ∑ S ∈ D.powerset,
      if Prefix D S ∧ A ⊆ S ∧ S ⊆ B then
        if Strip (B \ S) ∧ (B \ S).card = γ (Fin.last n) then
          cutFactor n q S * reservedSum A S q (γ ∘ Fin.castSucc) else 0
      else 0 := by
  classical
  let f (S : Finset (Cell m w)) : ℝ :=
    if Strip (B \ S) ∧ (B \ S).card = γ (Fin.last n) then
      cutFactor n q S * reservedSum A S q (γ ∘ Fin.castSucc) else 0
  refine Eq.trans ?_ (sum_prefix_interval ha hb hab f)
  rw [reservedSum, fillingSum_last (ha.sdiff_skew hb hD), mul_sum]
  apply sum_congr rfl
  intro U hu
  have hd : Disjoint A U := by
    refine disjoint_left.mpr fun x hx hxU ↦ ?_
    exact (mem_sdiff.mp (mem_powerset.mp hu hxU)).2 hx
  have he : B \ (A ∪ U) = (B \ A) \ U := by
    ext x
    simp only [mem_sdiff, mem_union, not_or, and_assoc]
  have hu' : (A ∪ U) \ A = U := by
    rw [union_sdiff_left, sdiff_eq_self_of_disjoint hd.symm]
  by_cases hp : Prefix (B \ A) U
  · simp only [hp, true_and, ite_true, f, he, reservedSum, hu']
    split
    · rw [← mul_assoc, innerWeight_cut n hn q hd, mul_assoc]
    · exact mul_zero _
  · simp [hp]

end FlaggedSkewSchur
