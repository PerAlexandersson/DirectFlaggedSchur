/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.DominoFactor
import DirectFlaggedSchur.SingleFill
import DirectFlaggedSchur.WeightedSupport

/-! # Weights of the two corner deletions at a cut -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D G : Finset (Cell m w)} {q : Factors m w}

/-- Two distinct outer corners remove precisely the two incident factors. -/
theorem outer_twice (hq : Admissible D (n + 1) q) (hG : G ⊆ D) (hn : 0 < n)
    (α : Fin n → ℕ) (p r : Corner G) (hp : p.val.1 = false) (hr : r.val.1 = false)
    (hne : r.val.2 ≠ p.val.2) :
    fillingSum ((G.erase p.val.2).erase r.val.2) q α *
        cutFactor n q ((G.erase p.val.2).erase r.val.2) =
      (q n p.val.2)⁻¹ * (cutFactor n q G * twice G q α (some (.inr p)) (some (.inr r))) *
        (q n r.val.2)⁻¹ := by
  have hpr : p ≠ r := fun h ↦ hne (h ▸ rfl)
  rw [cutFactor_erase_erase hq hG hn p.property.1 (mem_erase.mpr ⟨hne, r.property.1⟩)]
  simp [twice, markedMatrix, markedEntry, hpr, Ne.symm hne, hp, hr, markFactor]
  ac_rfl

/-- For a repeated outer corner, monotonicity bounds the second inverse factor. -/
theorem outer_twice_le (hq : Admissible D (n + 1) q) (hG : G ⊆ D) (hn : 0 < n)
    (α : Fin n → ℕ) (p : Corner G) (hp : p.val.1 = false) :
    (∑ y ∈ newlyExposed p, fillingSum ((G.erase p.val.2).erase y) q α *
        cutFactor n q ((G.erase p.val.2).erase y)) ≤
      (q n p.val.2)⁻¹ * (cutFactor n q G * twice G q α (some (.inr p)) (some (.inr p))) *
        (q n p.val.2)⁻¹ := by
  simp only [twice, markedMatrix, Matrix.of_apply, markedEntry, markFactor, ite_mul, one_mul,
    mul_ite, mul_one, sum_ite_irrel, Option.elim_some, ↓reduceIte, hp, Bool.false_eq_true,
    mul_sum, sum_mul]
  apply sum_le_sum
  intro y hy
  have hsub := (erase_subset y _).trans ((erase_subset p.val.2 G).trans hG)
  have hnn := fillingSum_nonneg ((hq.of_le (Nat.le_succ n)).mono hsub) α
  apply (mul_le_mul_of_nonneg_left (cutFactor_erase_newlyExposed_le hq hG hn hp hy) hnn).trans
  exact le_of_eq (by ac_rfl)

/-- A one-letter filling has no mark factors. -/
theorem inner_twice (q : Factors m w) (β : Fin 1 → ℕ) (p r : Corner G)
    (hne : r.val.2 ≠ p.val.2) :
    fillingSum ((G.erase p.val.2).erase r.val.2) q β =
      twice G q β (some (.inr p)) (some (.inr r)) := by
  have hpr : p ≠ r := fun h ↦ hne (h ▸ rfl)
  simp [twice, markedMatrix, markedEntry, hpr, Ne.symm hne, markFactor_single]

theorem inner_twice_diag (q : Factors m w) (β : Fin 1 → ℕ) (p : Corner G) :
    (∑ y ∈ newlyExposed p, fillingSum ((G.erase p.val.2).erase y) q β) =
      twice G q β (some (.inr p)) (some (.inr p)) := by
  simp [twice, markedMatrix, markedEntry, markFactor_single]

end FlaggedSkewSchur
