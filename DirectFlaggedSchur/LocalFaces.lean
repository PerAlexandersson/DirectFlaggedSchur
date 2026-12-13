/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.IncidentBlock
public import DirectFlaggedSchur.CutComparison
public import DirectFlaggedSchur.CutInduction
public import DirectFlaggedSchur.GreedyCut
import DirectFlaggedSchur.MarkedSingle
import DirectFlaggedSchur.OuterRow
import DirectFlaggedSchur.InnerRow
import DirectFlaggedSchur.SwitchKernel
import DirectFlaggedSchur.CornerWeights

/-! # Comparison of the two faces of a last-letter cut -/

public section

namespace FlaggedSkewSchur

open Finset Matrix

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ} {q : Factors m w}

private theorem outer_off (hn : 0 < n) (hq : Admissible D (n + 1) q) (t : ↥(cutRank D γ 2))
    (i j : ↥(cutRank D γ 1)) (hij : i ≠ j) :
    switchMatrix edge (fun k ↦ edge k t) (lowerMass q) (fun s ↦ rankSwitch s t) i j =
      outerScale q t i *
        (cutFactor n q t.val * twice t.val q (γ ∘ Fin.castSucc) (outerRequest t i)
          (outerRequest t j)) * outerScale q t j := by
  by_cases hi : i.val ⊆ t.val
  · by_cases hj : j.val ⊆ t.val
    · have hne : stepCell j t hj ≠ stepCell i t hi := by
        intro h
        apply hij
        exact Subtype.ext (by rw [← erase_stepCell i t hi, ← h, erase_stepCell])
      rw [(outerRow hq i t hi).offDiagonal hij (outerCorner j t hj) ⟨hj, rfl⟩ rfl hne]
      have h := outer_twice hq (mem_cutRank.mp t.property).1.1.1 hn (γ ∘ Fin.castSucc)
        (outerCorner i t hi) (outerCorner j t hj) rfl rfl hne
      simpa only [outerRequest, outerScale, dite_eq_left hi, dite_eq_left hj, outerCorner,
        erase_stepCell] using h
    · rw [(outerSwitch_symm q t).apply j i]
      simp [switchMatrix, edge, hj, hi, outerRequest, twice]
  · simp [switchMatrix, edge, hi, outerRequest, twice]

private theorem outer_diag (hn : 0 < n) (hq : Admissible D (n + 1) q) (t : ↥(cutRank D γ 2))
    (i : ↥(cutRank D γ 1)) :
    switchMatrix edge (fun k ↦ edge k t) (lowerMass q) (fun s ↦ rankSwitch s t) i i ≤
      outerScale q t i *
        (cutFactor n q t.val * twice t.val q (γ ∘ Fin.castSucc) (outerRequest t i)
          (outerRequest t i)) * outerScale q t i := by
  by_cases hi : i.val ⊆ t.val
  · rw [(outerRow hq i t hi).diagonal]
    have h := outer_twice_le hq (mem_cutRank.mp t.property).1.1.1 hn (γ ∘ Fin.castSucc)
      (outerCorner i t hi) rfl
    simpa only [outerRequest, outerScale, dite_eq_left hi, outerCorner, erase_stepCell] using h
  · simp [switchMatrix, edge, hi, outerRequest, twice]

private theorem inner_off (hγ : (∑ a, γ a) + 2 = D.card) (q : Factors m w)
    (s : ↥(cutRank D γ 0)) (i j : ↥(cutRank D γ 1)) (hij : i ≠ j) :
    switchMatrix (fun t k ↦ edge k t) (edge s) (fun _ ↦ 1) (rankSwitch s) i j =
      twice (D \ s.val) q (fun _ : Fin 1 ↦ γ (Fin.last n)) (innerRequest s i)
        (innerRequest s j) := by
  by_cases hi : s.val ⊆ i.val
  · by_cases hj : s.val ⊆ j.val
    · have hne : stepCell s j hj ≠ stepCell s i hi := by
        intro h
        apply hij
        exact Subtype.ext (by rw [← insert_stepCell s i hi, ← h, insert_stepCell])
      rw [(innerRow hγ q s i hi).offDiagonal hij (innerCorner s j hj) ⟨hj, rfl⟩ rfl hne]
      have h := inner_twice q (fun _ : Fin 1 ↦ γ (Fin.last n))
        (innerCorner s i hi) (innerCorner s j hj) hne
      have he : (D \ s.val).erase (stepCell s i hi) = D \ i.val := by
        rw [← sdiff_insert, insert_stepCell]
      simpa only [innerRequest, dite_eq_left hi, dite_eq_left hj, innerCorner, he] using h
    · rw [(innerSwitch_symm s).apply j i]
      simp [switchMatrix, edge, hj, hi, innerRequest, twice]
  · simp [switchMatrix, edge, hi, innerRequest, twice]

private theorem inner_diag (hγ : (∑ a, γ a) + 2 = D.card) (q : Factors m w)
    (s : ↥(cutRank D γ 0)) (i : ↥(cutRank D γ 1)) :
    switchMatrix (fun t k ↦ edge k t) (edge s) (fun _ ↦ 1) (rankSwitch s) i i ≤
      twice (D \ s.val) q (fun _ : Fin 1 ↦ γ (Fin.last n)) (innerRequest s i)
        (innerRequest s i) := by
  by_cases hi : s.val ⊆ i.val
  · rw [(innerRow hγ q s i hi).diagonal]
    have he : (D \ s.val).erase (stepCell s i hi) = D \ i.val := by
      rw [← sdiff_insert, insert_stepCell]
    have h := inner_twice_diag q (fun _ : Fin 1 ↦ γ (Fin.last n)) (innerCorner s i hi)
    simpa only [innerRequest, dite_eq_left hi, innerCorner, he] using h.le
  · simp [switchMatrix, edge, hi, innerRequest, twice]

/-- The entry comparisons hold even when there is a tight set of letters. -/
theorem localCutComparison_all :
  ∀ {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ} {q : Factors m w},
    Skew D → 0 < n → Admissible D (n + 1) q → (∑ i, γ i) + 2 = D.card →
    (∀ t : ↥(cutRank D γ 2), MarkedBound t.val q (γ ∘ Fin.castSucc)) →
    (∀ s : ↥(cutRank D γ 0), MarkedBound (D \ s.val) q (fun _ : Fin 1 ↦ γ (Fin.last n))) →
    ∃ f g : ↥(cutRank D γ 1) → (Request D (n + 1) → ℝ) →ₗ[ℝ] ℝ,
      ∀ x : Request D (n + 1) → ℝ,
      ∃ (A : ↥(cutRank D γ 2) → ℝ) (B : ↥(cutRank D γ 0) → ℝ),
        x ⬝ᵥ markedMatrix D q γ *ᵥ x =
          (∑ t, A t) + 2 * (∑ i, f i x * g i x) + (∑ s, lowerMass q s * B s) ∧
        (∀ t, LocalBlock edge (fun i ↦ edge i t) (lowerMass q) (leftTotal q)
          (fun i ↦ f i x) (fun s ↦ rankSwitch s t) (A t)) ∧
        ∀ s, LocalBlock (fun t i ↦ edge i t) (edge s) (fun _ ↦ 1) rightTotal
          (fun i ↦ g i x) (rankSwitch s) (B s) := by
  intro m w n D γ q hD hn hq hγ hl hr
  refine ⟨leftEval q γ, rightEval q γ, fun x ↦ ⟨fun t ↦ x ⬝ᵥ leftBlock q γ t *ᵥ x,
    fun s ↦ x ⬝ᵥ rightBlock q γ s *ᵥ x, cut_quadratic hD hn hq hγ x, ?_, ?_⟩⟩
  · exact fun t ↦ leftLocalBlock hD hn hq t (hl t) (outer_off hn hq t) (outer_diag hn hq t) x
  · exact fun s ↦ rightLocalBlock hD hγ q s (hr s) (inner_off hγ q s) (inner_diag hγ q s) x

/-- The local comparison for cuts without a tight split. -/
theorem localCutComparison : LocalCutComparison := by
  intro m w n D γ q hD hn hq hγ _
  exact localCutComparison_all hD hn hq hγ

/-- We induct only on the alphabet size. If the last letter saturates the
tall columns, the top strip is unique and the same cut argument applies. -/
theorem weightedMarked : WeightedMarkedTheorem := by
  intro m w n hn
  induction n generalizing w with
  | zero => lia
  | succ n ih =>
    intro D hD q hq γ hγ
    by_cases hn' : 0 < n
    · apply markedBound_of_greedy hD hq hγ
      intro u B p δ hB hp hδ hc
      have hl (t : ↥(cutRank B δ 2)) : MarkedBound t.val p (δ ∘ Fin.castSucc) := by
        obtain ⟨hr, ht⟩ := mem_cutRank.mp t.property
        exact ih hn' t.val (hr.1.skew hB) p ((hp.of_le (Nat.le_succ n)).mono hr.1.1)
          _ ht.symm
      have hr (s : ↥(cutRank B δ 0)) :
          MarkedBound (B \ s.val) p (fun _ : Fin 1 ↦ δ (Fin.last n)) := by
        obtain ⟨hs, he⟩ := mem_cutRank.mp s.property
        apply markedBound_single _ (hs.1.complement_skew hB)
        simpa using (cut_size hδ hs.1.1 he).symm
      obtain ⟨f, g, hfg⟩ := localCutComparison_all hB hn' hp hδ hl hr
      exact markedBound_of_connected_cut hB hn' hp hδ hc f g hfg
    · obtain rfl : n = 0 := by lia
      exact markedBound_single D hD q γ hγ

end FlaggedSkewSchur
