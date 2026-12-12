/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Marked
import DirectFlaggedSchur.SingleLetter
import DirectFlaggedSchur.Collision
import DirectFlaggedSchur.SingleFill
import DirectFlaggedSchur.MarkedSymm

/-! # The initial step of the weighted induction -/

public section

namespace FlaggedSkewSchur

open Finset Matrix

variable {m w : ℕ} (D : Finset (Cell m w))

/-- The only ordinary request is for the unique available letter. -/
def singleRequestEquiv : Request D 1 ≃ OneIndex D where
  toFun := Sum.elim (fun _ ↦ none) some
  invFun
    | none => .inl 0
    | some p => .inr p
  left_inv := by
    rintro (a | p)
    · exact congrArg Sum.inl (Subsingleton.elim 0 a)
    · rfl
  right_inv := by
    rintro (_ | p) <;> rfl

variable {D}

private theorem exposed_mem (p : Corner D) {y : Cell m w} (hy : y ∈ newlyExposed p) :
    y ∈ D.erase p.val.2 := by
  classical
  exact (mem_filter.mp hy).1

open Classical in
private theorem seconds_filter (p : Corner D) :
    seconds p = {y ∈ newlyExposed p | Strip ((D.erase p.val.2).erase y)} := by
  classical
  ext y
  rw [mem_seconds]
  simp only [newlyExposed, mem_filter, and_assoc]

private theorem residual_card (p : Corner D) {y : Cell m w}
    (hy : y ∈ D.erase p.val.2) : ((D.erase p.val.2).erase y).card = D.card - 2 := by
  rw [card_erase_of_mem hy, card_erase_of_mem p.property.1]
  lia

private theorem repeat_count (q : Factors m w) (γ : Fin 1 → ℕ) (h : γ 0 + 2 = D.card)
    (p : Corner D) :
    (∑ y ∈ newlyExposed p, fillingSum ((D.erase p.val.2).erase y) q γ) =
      ((seconds p).card : ℝ) := by
  classical
  rw [seconds_filter, ← sum_boole]
  apply sum_congr rfl
  intro y hy
  exact fillingSum_single _ _ _ (by rw [residual_card p (exposed_mem p hy)]; lia)

/-- The weighted marked matrix specializes to the one-letter counts. -/
theorem markedMatrix_single (D : Finset (Cell m w)) (q : Factors m w) (γ : Fin 1 → ℕ)
    (h : γ 0 + 2 = D.card) :
    markedMatrix D q γ = (oneMatrix D).submatrix (singleRequestEquiv D) (singleRequestEquiv D) := by
  classical
  have hone (p : Corner D) (a : Fin 1) :
      (γ + extra a) 0 = (D.erase p.val.2).card := by
    rw [card_erase_of_mem p.property.1]
    simp only [Pi.add_apply, extra, Subsingleton.elim a 0, ite_true]
    lia
  apply Matrix.ext
  rintro (a | p) (b | r)
  · change fillingSum D q (γ + extra a + extra b) = oneMatrix D none none
    rw [oneMatrix_none_none, fillingSum_single]
    simp only [Pi.add_apply, extra, Subsingleton.elim a 0, Subsingleton.elim b 0, ite_true]
    lia
  · change markFactor 1 q r.val.1 r.val.2 * fillingSum (D.erase r.val.2) q (γ + extra a) =
      oneMatrix D none (some r)
    rw [oneMatrix_none_some, markFactor_single, one_mul, fillingSum_single _ _ _ (hone r a)]
  · change markFactor 1 q p.val.1 p.val.2 * fillingSum (D.erase p.val.2) q (γ + extra b) =
      oneMatrix D (some p) none
    rw [oneMatrix_some_none, markFactor_single, one_mul, fillingSum_single _ _ _ (hone p b)]
  change markedEntry D q γ (.inr p) (.inr r) = oneEntry D (some p) (some r)
  by_cases hpr : p = r
  · subst r
    simp only [markedEntry, oneEntry, ite_true, markFactor_single, one_mul, repeat_count q γ h]
  by_cases hc : p.val.2 = r.val.2
  · simp [markedEntry, oneEntry, hpr, hc]
  have hr : r.val.2 ∈ D.erase p.val.2 := mem_erase.mpr ⟨Ne.symm hc, r.property.1⟩
  have hcard : γ 0 = ((D.erase p.val.2).erase r.val.2).card := by
    rw [residual_card p hr]
    lia
  simp [markedEntry, oneEntry, hpr, hc, markFactor_single, fillingSum_single _ q γ hcard]

/-- Initial step of the weighted induction in `oneplain`. -/
theorem markedBound_single (D : Finset (Cell m w)) (hD : Skew D) (q : Factors m w)
    (γ : Fin 1 → ℕ) (h : (∑ i, γ i) + 2 = D.card) : MarkedBound D q γ := by
  have h0 : γ 0 + 2 = D.card := by simpa using h
  unfold MarkedBound
  rw [markedMatrix_single D q γ h0]
  exact reverse_cauchy_schwarz_submatrix_equiv _ _ (oneBound_of_skew D hD)

end FlaggedSkewSchur
