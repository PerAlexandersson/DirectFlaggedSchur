/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.LocalBlock
public import DirectFlaggedSchur.QuadraticBound
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Local blocks from a dominating pullback -/

public section

namespace FlaggedSkewSchur

open Matrix

/-- A symmetric form bounded by a linear pullback of a form satisfying reverse
Cauchy–Schwarz also satisfies reverse Cauchy–Schwarz. -/
theorem reverse_cauchy_schwarz_of_dominated_pullback {ι κ : Type*} [Fintype ι] [Fintype κ]
    (H : Matrix ι ι ℝ) (H' : Matrix κ κ ℝ) (hH' : H'.IsSymm)
    (T : (κ → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hH : ∀ x y, 0 < x ⬝ᵥ H *ᵥ x →
      (x ⬝ᵥ H *ᵥ x) * (y ⬝ᵥ H *ᵥ y) ≤ (x ⬝ᵥ H *ᵥ y) ^ 2)
    (hdom : ∀ z, z ⬝ᵥ H' *ᵥ z ≤ T z ⬝ᵥ H *ᵥ T z)
    (x y : κ → ℝ) (hx : 0 < x ⬝ᵥ H' *ᵥ x) :
    (x ⬝ᵥ H' *ᵥ x) * (y ⬝ᵥ H' *ᵥ y) ≤ (x ⬝ᵥ H' *ᵥ y) ^ 2 := by
  let L : (κ → ℝ) →ₗ[ℝ] ℝ := (dotProductBilin ℝ ℝ (T x)).comp (H.mulVecLin.comp T)
  have hp : 0 < T x ⬝ᵥ H *ᵥ T x := hx.trans_le (hdom x)
  apply reverse_cauchy_schwarz_of_nonpos_on_ker H' hH' L _ x y hx
  intro z hz
  change T x ⬝ᵥ H *ᵥ T z = 0 at hz
  have hnon : (T x ⬝ᵥ H *ᵥ T x) * (T z ⬝ᵥ H *ᵥ T z) ≤ 0 := by
    simpa [hz] using hH (T x) (T z) hp
  exact (hdom z).trans (nonpos_of_mul_nonpos_right hnon hp)

/-- A positive test vector and the local quadratic identities turn a dominating
pullback into the orthogonal bound required of a local block. -/
theorem LocalBlock.of_dominated_pullback {S M : Type} {ι κ : Type*}
    [Fintype S] [Fintype M] [Fintype ι] [Fintype κ]
    {B : S → M → ℝ} {e : M → ℝ} {l : S → ℝ} {L f : M → ℝ}
    {τ : S → Equiv.Perm M} {A : ℝ}
    (H : Matrix ι ι ℝ) (H' : Matrix κ κ ℝ) (hH' : H'.IsSymm)
    (T : (κ → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hH : ∀ x y, 0 < x ⬝ᵥ H *ᵥ x →
      (x ⬝ᵥ H *ᵥ x) * (y ⬝ᵥ H *ᵥ y) ≤ (x ⬝ᵥ H *ᵥ y) ^ 2)
    (hdom : ∀ z, z ⬝ᵥ H' *ᵥ z ≤ T z ⬝ᵥ H *ᵥ T z)
    (v : κ → ℝ) (z : (M → ℝ) → κ → ℝ) (hv : 0 < v ⬝ᵥ H' *ᵥ v)
    (horth : ∀ a, v ⬝ᵥ H' *ᵥ z a = ∑ i, e i * (f i + L i * a i))
    (hquad : ∀ a, z a ⬝ᵥ H' *ᵥ z a = A + 2 * (∑ i, e i * f i * a i) +
      ∑ s, l s * ∑ i, B s i * e i * (a i * a (τ s i))) : LocalBlock B e l L f τ A := by
  intro a ha
  have hnon : (v ⬝ᵥ H' *ᵥ v) * (z a ⬝ᵥ H' *ᵥ z a) ≤ 0 := by
    simpa [horth a, ha] using
      reverse_cauchy_schwarz_of_dominated_pullback H H' hH' T hH hdom v (z a) hv
  rw [← hquad a]
  exact nonpos_of_mul_nonpos_right hnon hv

end FlaggedSkewSchur
