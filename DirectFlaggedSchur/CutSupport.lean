/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Retention
public import DirectFlaggedSchur.MarkedCut
import DirectFlaggedSchur.CellColumns
import DirectFlaggedSchur.PlacementMono
import DirectFlaggedSchur.RightCapacity
import DirectFlaggedSchur.ReservationEntry

/-! # Discarded vertices contribute zero -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D S : Finset (Cell m w)} {q : Factors m w}

private theorem fits_of_reservedSum_ne_zero {A : Finset (Cell m w)} (hq : Admissible S n q)
    (γ δ : Fin n → ℕ) (hγ : γ ≤ δ) (h : reservedSum A S q δ ≠ 0) :
    Fits (height S) (Finsupp.equivFunOnFinite.symm γ) := by
  have hn : fillingSum (S \ A) q δ ≠ 0 := by
    intro hz
    exact h (by rw [reservedSum, hz, mul_zero])
  have hr : Admissible (S \ A) n q := hq.mono sdiff_subset
  obtain ⟨T, ht, he⟩ := (fillingSum_pos_iff hr δ).mp
    (lt_of_le_of_ne (fillingSum_nonneg hr δ) (Ne.symm hn))
  apply ht.fits.mono (height_mono sdiff_subset)
  intro i
  simp only [Finsupp.coe_equivFunOnFinite_symm, he]
  exact hγ i

/-- The prescribed letters of a nonzero marked entry fit in the original diagram. -/
theorem fits_of_marked_ne_zero (hq : Admissible D n q) {γ : Fin n → ℕ}
    {i j : Request D n} (h : markedMatrix D q γ i j ≠ 0) :
    Fits (height D) (Finsupp.equivFunOnFinite.symm γ) := by
  classical
  change markedEntry D q γ i j ≠ 0 at h
  rw [markedEntry_eq_reserved] at h
  obtain ⟨y, _, hn⟩ := exists_ne_zero_of_sum_ne_zero h
  have hs : D \ booked i j y false ⊆ D := sdiff_subset
  have hle := (addRequest_ge γ i).trans (addRequest_ge (addRequest γ i) j)
  exact (fits_of_reservedSum_ne_zero (hq.mono hs) γ _ hle hn).mono (height_mono hs) le_rfl

/-- A nonzero summand gives a placement on the left and enough distinct
columns for the copies of the final letter on the right. -/
theorem cutEntry_eq_zero_of_not_retained (hq : Admissible D (n + 1) q)
    {γ : Fin (n + 1) → ℕ} (i j : Request D (n + 1)) (h : ¬ Retained D γ S) :
    cutEntry q γ i j S = 0 := by
  classical
  unfold cutEntry
  apply sum_eq_zero
  intro y _
  dsimp only
  split
  · rename_i hp
    split
    · rename_i hr
      have hcap := right_capacity γ i j sdiff_subset hr.1 hr.2
      have hleft := (hq.of_le (Nat.le_succ n)).mono hp.1.1
      have hle := (addRequest_ge γ i).trans (addRequest_ge (addRequest γ i) j)
      suffices hz : reservedSum (booked i j y true) S q
          (addRequest (addRequest γ i) j ∘ Fin.castSucc) = 0 by rw [hz, mul_zero]
      by_contra hn
      exact h ⟨hp.1, fits_of_reservedSum_ne_zero hleft _ _
        (fun a ↦ hle a.castSucc) hn, hcap⟩
    · rfl
  · rfl

open Classical in
/-- Each marked entry is a sum on its retained rank. -/
theorem markedMatrix_retained (hD : Skew D) (hn : 0 < n) (hq : Admissible D (n + 1) q)
    (γ : Fin (n + 1) → ℕ) (i j : Request D (n + 1)) :
    markedMatrix D q γ i j =
      ∑ S ∈ (D.powersetCard ((∑ a, γ (Fin.castSucc a)) + leftRequest i +
        leftRequest j)).filter (Retained D γ), cutEntry q γ i j S := by
  classical
  rw [markedMatrix_last hD hn hq]
  symm
  apply sum_subset (filter_subset _ _)
  intro S hs hn
  exact cutEntry_eq_zero_of_not_retained hq i j (fun hr ↦ hn (mem_filter.mpr ⟨hs, hr⟩))

end FlaggedSkewSchur
