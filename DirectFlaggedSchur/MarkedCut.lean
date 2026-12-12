/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.ReservationSize
public import DirectFlaggedSchur.WeightedSupport
import DirectFlaggedSchur.ReservationEntry
import DirectFlaggedSchur.ReservationPrefix

/-! # The three ranks at a marked last-letter cut -/

@[expose] public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)} {q : Factors m w}

/-- The contribution from a fixed prefix, including all choices for a
second mark. The right filling has one available letter. -/
noncomputable def cutEntry (q : Factors m w) (γ : Fin (n + 1) → ℕ)
    (i j : Request D (n + 1)) (S : Finset (Cell m w)) : ℝ := by
  classical
  let δ := addRequest (addRequest γ i) j
  exact ∑ y ∈ choices i j,
    let A := booked i j y true
    let B := D \ booked i j y false
    if Prefix D S ∧ A ⊆ S ∧ S ⊆ B then
      if Strip (B \ S) ∧ (B \ S).card = δ (Fin.last n) then
        cutFactor n q S * reservedSum A S q (δ ∘ Fin.castSucc) else 0
    else 0

/-- Deleting all reserved cells before splitting off the largest letter
works for both orientations of a repeated corner. -/
theorem markedEntry_cut (hD : Skew D) (hn : 0 < n) (q : Factors m w) (γ : Fin (n + 1) → ℕ)
    (i j : Request D (n + 1)) :
    markedEntry D q γ i j = ∑ S ∈ D.powerset, cutEntry q γ i j S := by
  classical
  rw [markedEntry_eq_reserved]
  unfold cutEntry
  rw [sum_comm (s := D.powerset)]
  apply sum_congr rfl
  intro y hy
  obtain ⟨ha, hb, hab⟩ := booked_prefix i j hy
  exact reservedSum_last hD ha hb hab hn q _

/-- The earlier letters prescribe the base rank. Each left request adds one
cell to the prefix. All other ranks contribute zero. -/
theorem cutEntry_eq_zero_of_card (hq : Admissible D (n + 1) q) (γ : Fin (n + 1) → ℕ)
    (i j : Request D (n + 1)) (S : Finset (Cell m w))
    (h : S.card ≠ (∑ a, γ (Fin.castSucc a)) + leftRequest i + leftRequest j) :
    cutEntry q γ i j S = 0 := by
  classical
  unfold cutEntry
  apply sum_eq_zero
  intro y hy
  dsimp only
  split
  · rename_i hp
    split
    · have hq' := (hq.of_le (Nat.le_succ n)).mono
        ((sdiff_subset (s := S) (t := booked i j y true)).trans hp.1.1)
      rw [reservedSum, fillingSum_eq_zero_of_sum_ne_card hq'
        (γ := addRequest (addRequest γ i) j ∘ Fin.castSucc) (fun hs ↦
        h (prefix_size γ i j hy hp.2.1 hs)), mul_zero, mul_zero]
    · rfl
  · rfl

/-- The marked matrix splits over the three possible ranks of the cut. -/
theorem markedMatrix_last (hD : Skew D) (hn : 0 < n) (hq : Admissible D (n + 1) q)
    (γ : Fin (n + 1) → ℕ) (i j : Request D (n + 1)) :
    markedMatrix D q γ i j =
      ∑ S ∈ D.powersetCard ((∑ a, γ (Fin.castSucc a)) + leftRequest i + leftRequest j),
        cutEntry q γ i j S := by
  rw [markedMatrix, Matrix.of_apply, markedEntry_cut hD hn]
  symm
  apply sum_subset (fun S hS ↦ mem_powerset.mpr (mem_powersetCard.mp hS).1)
  intro S hs hnot
  exact cutEntry_eq_zero_of_card hq γ i j S
    (fun h ↦ hnot (mem_powersetCard.mpr ⟨mem_powerset.mp hs, h⟩))

end FlaggedSkewSchur
