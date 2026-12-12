/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SwitchMatrix
public import DirectFlaggedSchur.WeightedRestriction
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Ring

/-! # The orthogonal test on a block matrix -/

public section

namespace FlaggedSkewSchur

open Finset Matrix

variable {S M X : Type} [Fintype S] [Fintype M] [Fintype X]

private theorem blocks_eval (A : Matrix X X ℝ) (U : Matrix X M ℝ) (K : Matrix M M ℝ)
    (x y : X → ℝ) (a b : M → ℝ) :
    Sum.elim x a ⬝ᵥ fromBlocks A U Uᵀ K *ᵥ Sum.elim y b =
      x ⬝ᵥ A *ᵥ y + b ⬝ᵥ Uᵀ *ᵥ x + (a ⬝ᵥ Uᵀ *ᵥ y + a ⬝ᵥ K *ᵥ b) := by
  rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, dotProduct_add,
    dotProduct_transpose_mulVec]

/-- At fixed endpoints the switch block has the right row sums. Testing
against the all-ones vector in that block gives the orthogonality equation. -/
theorem localBlock_of_matrix
    (B : S → M → ℝ) (e : M → ℝ) (l : S → ℝ) (L : M → ℝ) (τ : S → Equiv.Perm M)
    (A : Matrix X X ℝ) (U : Matrix X M ℝ) (x : X → ℝ) (f : M → ℝ)
    (hL : ∀ i, ∑ s, B s i * l s = L i) (hp : 0 < ∑ i, e i * L i)
    (hU : ∀ i, (Uᵀ *ᵥ x) i = e i * f i)
    (hs : (switchMatrix B e l τ).IsSymm)
    (h : let H := fromBlocks A U Uᵀ (switchMatrix B e l τ)
         ∀ v w, 0 < v ⬝ᵥ H *ᵥ v →
           (v ⬝ᵥ H *ᵥ v) * (w ⬝ᵥ H *ᵥ w) ≤ (v ⬝ᵥ H *ᵥ w) ^ 2) :
    LocalBlock B e l L f τ (x ⬝ᵥ A *ᵥ x) := by
  let K := switchMatrix B e l τ
  let H := fromBlocks A U Uᵀ K
  let v : X ⊕ M → ℝ := Sum.elim 0 1
  have he (y : X → ℝ) (b : M → ℝ) :
      v ⬝ᵥ H *ᵥ Sum.elim y b = 1 ⬝ᵥ Uᵀ *ᵥ y + b ⬝ᵥ (fun i ↦ e i * L i) := by
    have hr : 1 ⬝ᵥ K *ᵥ b = b ⬝ᵥ K *ᵥ 1 := by
      simpa only [K, hs.eq] using dotProduct_transpose_mulVec K 1 b
    change Sum.elim 0 1 ⬝ᵥ fromBlocks A U Uᵀ K *ᵥ Sum.elim y b = _
    rw [blocks_eval, zero_dotProduct, mulVec_zero, dotProduct_zero, zero_add, zero_add, hr]
    rw [show K *ᵥ 1 = _ from switchMatrix_ones B e l τ L hL]
  have hv : 0 < v ⬝ᵥ H *ᵥ v := by
    rw [show v ⬝ᵥ H *ᵥ v = _ from he 0 1, mulVec_zero, dotProduct_zero, zero_add]
    simpa only [dotProduct, Pi.one_apply, one_mul] using hp
  intro a ha
  have ho : v ⬝ᵥ H *ᵥ Sum.elim x a = 0 := by
    rw [he, ← ha]
    simp only [dotProduct, Pi.one_apply, one_mul, hU, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hnon := nonpos_of_mul_nonpos_right
    (show (v ⬝ᵥ H *ᵥ v) * (Sum.elim x a ⬝ᵥ H *ᵥ Sum.elim x a) ≤ 0 by
      refine (h v (Sum.elim x a) hv).trans ?_
      change (v ⬝ᵥ H *ᵥ Sum.elim x a) ^ 2 ≤ 0
      simp [ho]) hv
  have hmix : a ⬝ᵥ Uᵀ *ᵥ x = ∑ i, e i * f i * a i := by
    simp only [dotProduct, hU, mul_comm (a _)]
  rw [show H = fromBlocks A U Uᵀ (switchMatrix B e l τ) from rfl, blocks_eval,
    hmix, switchMatrix_quad] at hnon
  convert hnon using 1
  ring

end FlaggedSkewSchur
