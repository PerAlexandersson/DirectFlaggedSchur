/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.BlockCriterion
public import DirectFlaggedSchur.CutExpansion

/-! # A local test by comparison of the corner entries -/

public section

namespace FlaggedSkewSchur

open Finset Matrix

variable {m w n : ℕ} {D : Finset (Cell m w)} {q : Factors m w} {γ : Fin n → ℕ}
  {S M X : Type} [Fintype S] [Fintype M] [Fintype X]

/-- Pull back a smaller marked matrix along the original requests and
the extra corners. Only the diagonal of the corner block can decrease. -/
theorem localBlock_of_side (h : MarkedBound D q γ)
    (B : S → M → ℝ) (e : M → ℝ) (l : S → ℝ) (L : M → ℝ) (τ : S → Equiv.Perm M)
    (A : Matrix X X ℝ) (f : M → X → ℝ) (x : X → ℝ)
    (hL : ∀ i, ∑ s, B s i * l s = L i) (hp : 0 < ∑ i, e i * L i)
    (hs : (switchMatrix B e l τ).IsSymm) (ha : A.IsSymm)
    (r : X → Option (Request D n)) (u : M → Option (Request D n))
    (c : ℝ) (d : M → ℝ) (hc : 0 ≤ c)
    (hA : ∀ a b, A a b = c * twice D q γ (r a) (r b))
    (hF : ∀ a i, e i * f i a = c * twice D q γ (r a) (u i) * d i)
    (hK : ∀ i j, i ≠ j → switchMatrix B e l τ i j =
      d i * (c * twice D q γ (u i) (u j)) * d j)
    (hdiag : ∀ i, switchMatrix B e l τ i i ≤ d i * (c * twice D q γ (u i) (u i)) * d i) :
    LocalBlock B e l L (fun i ↦ f i ⬝ᵥ x) τ (x ⬝ᵥ A *ᵥ x) := by
  let U := Matrix.of fun a i ↦ e i * f i a
  have hU (i : M) : (Uᵀ *ᵥ x) i = e i * (f i ⬝ᵥ x) := by
    simp only [U, mulVec, dotProduct, transpose_apply, Matrix.of_apply, mul_sum, mul_assoc]
  apply localBlock_of_matrix B e l L τ A U x _ hL hp hU hs
  refine reverse_cauchy_schwarz_of_weighted_restriction (markedMatrix D q γ) _
    (Sum.elim r u) c (Sum.elim (fun _ ↦ 1) d) hc (ha.fromBlocks rfl hs) h ?_ ?_
  · rintro (a | i) (b | j) hne
    · change A a b = 1 * (c * twice D q γ (r a) (r b)) * 1
      rw [hA, mul_one, one_mul]
    · change e j * f j a = 1 * (c * twice D q γ (r a) (u j)) * d j
      rw [one_mul, hF]
    · change e i * f i b = d i * (c * twice D q γ (u i) (r b)) * 1
      rw [mul_one, twice_symm, hF, mul_comm (d i)]
    · exact hK i j (fun he ↦ hne (he ▸ rfl))
  · rintro (a | i)
    · change A a a ≤ 1 * (c * twice D q γ (r a) (r a)) * 1
      rw [one_mul, mul_one, hA]
    · exact hdiag i

end FlaggedSkewSchur
