/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Retention
import Mathlib.Algebra.BigOperators.Fin

/-! # Sizes of the two parts of the last-letter cut -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ}

theorem sum_height (S : Finset (Cell m w)) : ∑ j, height S j = S.card := by
  calc
    ∑ j, height S j = (S.filter fun x ↦ x.2 ∈ (univ : Finset (Fin w))).card :=
      sum_card_fiberwise_eq_card_filter _ _ Prod.snd
    _ = S.card := by simp

theorem cut_size {D S : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ} {r : ℕ}
    (hγ : (∑ i, γ i) + 2 = D.card) (hS : S ⊆ D)
    (hr : S.card = (∑ a, γ (Fin.castSucc a)) + r) :
    (D \ S).card + r = γ (Fin.last n) + 2 := by
  have hc := card_le_card hS
  rw [card_sdiff_of_subset hS]
  rw [Fin.sum_univ_castSucc] at hγ
  lia

end FlaggedSkewSchur
