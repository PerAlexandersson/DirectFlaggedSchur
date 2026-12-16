/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.RankSwitch
public import DirectFlaggedSchur.TopConnected
public import DirectFlaggedSchur.RestrictedSquare
import DirectFlaggedSchur.IncidencePos
import DirectFlaggedSchur.MarkedSymm
import DirectFlaggedSchur.QuadraticBound
import Mathlib.Algebra.Module.BigOperators

/-! # The square inequality on the three actual ranks of the cut -/

public section

namespace FlaggedSkewSchur

open Finset Matrix

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ} {q : Factors m w}

/-- Every retained vertex has a path to the top rank. This also covers
an empty graph, when there are no vertices to compare. -/
theorem TopConnected.cutConnected (hc : TopConnected D γ) (hD : Skew D)
    (hγ : (∑ i, γ i) + 2 = D.card) :
    CutConnected (edge (D := D) (γ := γ) (r := 0)) (edge (r := 1)) := by
  by_cases ht : Nonempty ↥(cutRank D γ 2)
  · exact cutConnected_of_top edge edge (fun _ ↦ 1) rightTotal edge_nonneg edge_nonneg
      (fun _ ↦ by simp [rightTotal]) (rightTotal_pos hD hγ) (down_pos hD hγ)
      (fun h hh ↦ hc h fun i j k hj hk ↦ hh i j k ((edge_pos_iff _ _).mpr hj)
        ((edge_pos_iff _ _).mpr hk))
  have hm (i : ↥(cutRank D γ 1)) : False :=
    ht ⟨(upper_neighbor (r := 1) hD hγ (by decide) i).choose⟩
  rintro _ _ _ (i | s | t)
  · exact (hm i).elim
  · exact (hm (upper_neighbor (r := 0) hD hγ (by decide) s).choose).elim
  · exact (ht ⟨t⟩).elim

/-- In a disconnected retained graph one height threshold works for every
placement. With `k` tall columns, the last multiplicity truncates to `k`. -/
theorem counts_of_not_cutConnected (hD : Skew D) (hγ : (∑ i, γ i) + 2 = D.card)
    (hf : Fits (height D) (Finsupp.equivFunOnFinite.symm γ))
    (hc : ¬ CutConnected (edge (D := D) (γ := γ) (r := 0)) (edge (r := 1))) :
    ∃ h : ℕ,
      let J := univ.filter fun j ↦ h ≤ height D j
      min (γ (Fin.last n)) J.card = J.card ∧
      ∀ X : Fin w → Finset (Fin (n + 1)), (∀ j, (X j).card ≤ height D j) →
        columnContent X = Finsupp.equivFunOnFinite.symm γ →
        (∀ j, height D j < h → (X j).card = height D j) ∧
        ∀ i, (J.filter fun j ↦ i ∈ X j).card = min (γ i) J.card := by
  obtain ⟨Z, ht, hz, _⟩ := tight_of_not_topConnected hD hγ
    (fun h ↦ hc (h.cutConnected hD hγ))
  refine ⟨Z.card + 1, ?_, ?_⟩
  · obtain ⟨X, hX, hu⟩ := hf
    obtain ⟨_, hl, he⟩ := ht.placement_counts hz X hX hu
    exact (he (Fin.last n)).symm.trans (congrArg card (filter_eq_self.mpr hl))
  · intro X hX hu
    obtain ⟨hs, _, he⟩ := ht.placement_counts hz X hX hu
    exact ⟨fun j hj ↦ hs j (Nat.le_of_lt_succ hj), he⟩

/-- On a connected cut the two orthogonal tests imply the marked bound. -/
theorem markedBound_of_connected_cut (hD : Skew D) (hn : 0 < n) (hq : Admissible D (n + 1) q)
    (hγ : (∑ i, γ i) + 2 = D.card) (hc : TopConnected D γ)
    (f g : ↥(cutRank D γ 1) → (Request D (n + 1) → ℝ) →ₗ[ℝ] ℝ)
    (hlocal : ∀ x : Request D (n + 1) → ℝ,
      ∃ (A : ↥(cutRank D γ 2) → ℝ) (B : ↥(cutRank D γ 0) → ℝ),
        x ⬝ᵥ markedMatrix D q γ *ᵥ x =
          (∑ t, A t) + 2 * (∑ i, f i x * g i x) + (∑ s, lowerMass q s * B s) ∧
        (∀ t, LocalBlock edge (fun i ↦ edge i t) (lowerMass q) (leftTotal q)
          (fun i ↦ f i x) (fun s ↦ rankSwitch s t) (A t)) ∧
        ∀ s, LocalBlock (fun t i ↦ edge i t) (edge s) (fun _ ↦ 1) rightTotal
          (fun i ↦ g i x) (rankSwitch s) (B s)) :
    MarkedBound D q γ := by
  by_cases hz : markedMatrix D q γ = 0
  · intro x y hx
    simp [hz] at hx
  obtain ⟨_, hm, ht⟩ := cutRank_nonempty hD hn hq hγ hz
  let L : (Request D (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
    ∑ i, (rightTotal i • f i + leftTotal q i • g i)
  apply reverse_cauchy_schwarz_of_nonpos_on_ker _ (markedMatrix_isSymm D q γ) L
  intro x hx
  obtain ⟨A, B, he, ha, hb⟩ := hlocal x
  have hs := restricted_square edge edge (lowerMass q) (fun _ ↦ 1)
    (leftTotal q) rightTotal rankSwitch edge_nonneg edge_nonneg
    (bottom_mass_pos hD hn hq) (fun _ ↦ zero_lt_one) (fun _ ↦ rfl)
    (fun _ ↦ by simp [rightTotal]) (leftTotal_pos hD hn hq)
    (rightTotal_pos hD hγ) (down_pos hD hγ) (cutWeight_pos hD hn hq hγ)
    (fun h hh ↦ hc h fun i j k hj hk ↦ hh i j k ((edge_pos_iff _ _).mpr hj)
      ((edge_pos_iff _ _).mpr hk)) edge_switch A B (fun i ↦ f i x) (fun i ↦ g i x) ha hb
  simp only [L, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul] at hx
  rw [he]
  simpa only [one_mul, hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] using hs

/-- Orthogonal tests on the two smaller marked problems imply the full
bound for this cut. The bottom and top need no connectivity assumption
beyond the upper connectivity proved for diagrams without a tight split. -/
theorem markedBound_of_cut (hD : Skew D) (hn : 0 < n) (hq : Admissible D (n + 1) q)
    (hγ : (∑ i, γ i) + 2 = D.card) (hnt : ¬ TightSplit D γ)
    (f g : ↥(cutRank D γ 1) → (Request D (n + 1) → ℝ) →ₗ[ℝ] ℝ)
    (hlocal : ∀ x : Request D (n + 1) → ℝ,
      ∃ (A : ↥(cutRank D γ 2) → ℝ) (B : ↥(cutRank D γ 0) → ℝ),
        x ⬝ᵥ markedMatrix D q γ *ᵥ x =
          (∑ t, A t) + 2 * (∑ i, f i x * g i x) + (∑ s, lowerMass q s * B s) ∧
        (∀ t, LocalBlock edge (fun i ↦ edge i t) (lowerMass q) (leftTotal q)
          (fun i ↦ f i x) (fun s ↦ rankSwitch s t) (A t)) ∧
        ∀ s, LocalBlock (fun t i ↦ edge i t) (edge s) (fun _ ↦ 1) rightTotal
          (fun i ↦ g i x) (rankSwitch s) (B s)) :
    MarkedBound D q γ := by
  exact markedBound_of_connected_cut hD hn hq hγ (top_connected hD hγ hnt) f g hlocal

end FlaggedSkewSchur
