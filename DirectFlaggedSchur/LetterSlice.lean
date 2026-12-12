/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.WeightedSupport
public import RealRooted.MultivariateStability.Lorentzian

/-! # Restriction to pairs of ordinary letters -/

public section

namespace FlaggedSkewSchur

open Matrix RealRooted.Lorentzian

variable {m w n : ℕ} {D : Finset (Cell m w)} {q : Factors m w} {γ : Fin n → ℕ}

/-- The weighted last-letter induction statement, with positive internal cut factors.
The one-letter base case does not need any hypotheses on the factors. -/
@[expose] def WeightedMarkedTheorem : Prop :=
  ∀ {m w n : ℕ}, 0 < n → ∀ D : Finset (Cell m w), Skew D →
    ∀ q : Factors m w, Admissible D n q →
      ∀ γ : Fin n → ℕ, (∑ i, γ i) + 2 = D.card → MarkedBound D q γ

private theorem letter_eval (x y : Fin n → ℝ) :
    let extend (v : Fin n → ℝ) : Request D n → ℝ := Sum.elim v (fun _ ↦ 0)
    extend x ⬝ᵥ markedMatrix D q γ *ᵥ extend y =
      x ⬝ᵥ (Matrix.of fun i j ↦ fillingSum D q (γ + extra i + extra j)) *ᵥ y := by
  intro extend
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, extend, Sum.elim_inl, Sum.elim_inr,
    zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  rfl

/-- At the root we keep just the ordinary letter indices. The positive
scalar accounts for the common prefactor in the row penalties. -/
theorem MarkedBound.letters (h : MarkedBound D q γ) {c : ℝ} (hc : 0 < c) :
    HasAtMostOnePositiveEigenvalue
      (Matrix.of fun i j ↦ c * fillingSum D q (γ + extra i + extra j)) := by
  let H := Matrix.of fun i j ↦ fillingSum D q (γ + extra i + extra j)
  let extend (v : Fin n → ℝ) : Request D n → ℝ := Sum.elim v (fun _ ↦ 0)
  change ∀ x y, 0 < x ⬝ᵥ (c • H) *ᵥ x →
    (x ⬝ᵥ (c • H) *ᵥ x) * (y ⬝ᵥ (c • H) *ᵥ y) ≤ (x ⬝ᵥ (c • H) *ᵥ y) ^ 2
  intro x y hx
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hx ⊢
  have he (u v : Fin n → ℝ) :
      extend u ⬝ᵥ markedMatrix D q γ *ᵥ extend v = u ⬝ᵥ H *ᵥ v :=
    letter_eval u v
  have hp : 0 < x ⬝ᵥ H *ᵥ x := pos_of_mul_pos_right hx hc.le
  have hb := h (extend x) (extend y) ((he x x).symm ▸ hp)
  rw [he, he, he] at hb
  rw [mul_mul_mul_comm, mul_pow, ← pow_two]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

end FlaggedSkewSchur
