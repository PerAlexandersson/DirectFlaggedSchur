/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SplitMatrix
public import DirectFlaggedSchur.CutSquare
public import DirectFlaggedSchur.LetterSlice
import DirectFlaggedSchur.MarkedSingle

/-! # Induction on alphabet size and then on diagram size -/

public section

namespace FlaggedSkewSchur

open Finset Matrix

/-- The outstanding local comparison uses the smaller alphabets on the
two sides of the retained cut. The upper endpoint indexes the left
problem, and the lower endpoint indexes the one-letter right problem. -/
@[expose] def LocalCutComparison : Prop :=
  ∀ {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ} {q : Factors m w},
    Skew D → 0 < n → Admissible D (n + 1) q → (∑ i, γ i) + 2 = D.card →
    ¬ TightSplit D γ →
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
          (fun i ↦ g i x) (rankSwitch s) (B s)

/-- Tight sets strictly reduce the number of cells, with no restriction
on how many columns become empty or how many rows remain occupied. -/
theorem weightedMarked_of_localCut (h : LocalCutComparison) : WeightedMarkedTheorem := by
  intro m w n hn
  induction n generalizing w with
  | zero => lia
  | succ n ih =>
    intro D hD q hq γ hγ
    by_cases hn' : 0 < n
    · induction hd : D.card using Nat.strong_induction_on generalizing w D q γ with
      | h k smaller =>
        by_cases ht : TightSplit D γ
        · apply markedBound_of_tight hD hγ hq ht
          intro u B hb hlt p hp δ hδ
          exact smaller B.card (hlt.trans_eq hd) B hb p hp δ hδ rfl
        have hl (t : ↥(cutRank D γ 2)) : MarkedBound t.val q (γ ∘ Fin.castSucc) := by
          obtain ⟨hr, hc⟩ := mem_cutRank.mp t.property
          exact ih hn' t.val (hr.1.skew hD) q ((hq.of_le (Nat.le_succ n)).mono hr.1.1)
            _ hc.symm
        have hr (s : ↥(cutRank D γ 0)) :
            MarkedBound (D \ s.val) q (fun _ : Fin 1 ↦ γ (Fin.last n)) := by
          obtain ⟨hs, hc⟩ := mem_cutRank.mp s.property
          apply markedBound_single _ (hs.1.complement_skew hD)
          simpa using (cut_size hγ hs.1.1 hc).symm
        obtain ⟨f, g, hfg⟩ := h hD hn' hq hγ ht hl hr
        exact markedBound_of_cut hD hn' hq hγ ht f g hfg
    · obtain rfl : n = 0 := by lia
      exact markedBound_single D hD q γ hγ

end FlaggedSkewSchur
