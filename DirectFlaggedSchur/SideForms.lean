/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SideRequests
public import DirectFlaggedSchur.Incidence
public import DirectFlaggedSchur.QuadraticBound
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-! # The two diagonal blocks and the product on the middle rank -/

@[expose] public section

namespace FlaggedSkewSchur

open Finset Matrix

variable {m w n : ℕ} {D : Finset (Cell m w)} (q : Factors m w) (γ : Fin (n + 1) → ℕ)

noncomputable def leftBlock (t : ↥(cutRank D γ 2)) :
    Matrix (Request D (n + 1)) (Request D (n + 1)) ℝ :=
  Matrix.of fun i j ↦ cutFactor n q t.val *
    twice t.val q (γ ∘ Fin.castSucc) (onLeft t.val i) (onLeft t.val j)

noncomputable def rightBlock (s : ↥(cutRank D γ 0)) :
    Matrix (Request D (n + 1)) (Request D (n + 1)) ℝ :=
  Matrix.of fun i j ↦ twice (D \ s.val) q (fun _ : Fin 1 ↦ γ (Fin.last n))
    (onRight s.val i) (onRight s.val j)

noncomputable def leftEval (i : ↥(cutRank D γ 1)) : (Request D (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
  dotProductBilin ℝ ℝ (leftOnce q γ i.val)

noncomputable def rightEval (i : ↥(cutRank D γ 1)) : (Request D (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
  dotProductBilin ℝ ℝ (rightOnce q γ i.val)

noncomputable def middleBlock (i : ↥(cutRank D γ 1)) :
    Matrix (Request D (n + 1)) (Request D (n + 1)) ℝ :=
  vecMulVec (leftOnce q γ i.val) (rightOnce q γ i.val) +
    vecMulVec (rightOnce q γ i.val) (leftOnce q γ i.val)

theorem middleBlock_eval (i : ↥(cutRank D γ 1)) (x : Request D (n + 1) → ℝ) :
    x ⬝ᵥ middleBlock q γ i *ᵥ x = 2 * (leftEval q γ i x * rightEval q γ i x) := by
  have he (a b : Request D (n + 1) → ℝ) :
      x ⬝ᵥ vecMulVec a b *ᵥ x = (a ⬝ᵥ x) * (b ⬝ᵥ x) := by
    rw [dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct, smul_eq_mul, dotProduct_comm x]
  rw [middleBlock, add_mulVec, dotProduct_add, he, he]
  change leftEval q γ i x * rightEval q γ i x + rightEval q γ i x * leftEval q γ i x = _
  ring

theorem cut_blocks_eval
    (he : markedMatrix D q γ = (∑ t : ↥(cutRank D γ 2), leftBlock q γ t) +
      (∑ i : ↥(cutRank D γ 1), middleBlock q γ i) +
      ∑ s : ↥(cutRank D γ 0), lowerMass q s • rightBlock q γ s)
    (x : Request D (n + 1) → ℝ) :
    x ⬝ᵥ markedMatrix D q γ *ᵥ x =
      (∑ t : ↥(cutRank D γ 2), x ⬝ᵥ leftBlock q γ t *ᵥ x) +
        2 * (∑ i : ↥(cutRank D γ 1), leftEval q γ i x * rightEval q γ i x) +
        ∑ s : ↥(cutRank D γ 0), lowerMass q s * (x ⬝ᵥ rightBlock q γ s *ᵥ x) := by
  rw [he]
  simp only [add_mulVec, dotProduct_add, sum_mulVec, dotProduct_sum, middleBlock_eval,
    smul_mulVec, dotProduct_smul, smul_eq_mul, mul_sum]

end FlaggedSkewSchur
