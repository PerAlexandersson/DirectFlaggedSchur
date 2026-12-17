/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.ColumnCorners
public import DirectFlaggedSchur.ColumnCompression
import DirectFlaggedSchur.ColumnFillings
import DirectFlaggedSchur.MarkedSymm
import DirectFlaggedSchur.WeightedSupport

/-! # The marked bound after closing gaps between columns -/

public section

namespace FlaggedSkewSchur

open Finset Matrix

variable {m w v n : ℕ} (e : Fin v ↪o Fin w) (S : Finset (Cell m v))
  (q : Factors m w) (γ : Fin n → ℕ)

@[expose] noncomputable def colRequest :
    Request S n ≃ Request (S.map (colMap e)) n :=
  Equiv.sumCongr (Equiv.refl _) (colCorner e S)

theorem markedMatrix_colMap (i j : Request S n) :
    markedMatrix (S.map (colMap e)) q γ (colRequest e S i) (colRequest e S j) =
      markedMatrix S (colFactors e q) γ i j := by
  classical
  have hw (b : Bool) (x : Cell m v) :
      markFactor n q b (colMap e x) = markFactor n (colFactors e q) b x := rfl
  rcases i with a | p <;> rcases j with b | r <;>
    simp only [markedMatrix, Matrix.of_apply, colRequest, Equiv.sumCongr_apply,
      Equiv.refl_apply, Sum.map_inl, Sum.map_inr, markedEntry, colCorner_cell, colCorner_kind,
      ← map_erase, fillingSum_colMap, hw]
  by_cases he : p = r
  · subst r
    simp only [ite_true, newlyExposed_colCorner, sum_map, ← map_erase, fillingSum_colMap, hw]
  · simp only [Equiv.apply_eq_iff_eq, he, ite_false, (colMap (m := m) e).injective.eq_iff]

theorem MarkedBound.colMap (h : MarkedBound S (colFactors e q) γ) :
    MarkedBound (S.map (FlaggedSkewSchur.colMap e)) q γ := by
  let E := colRequest (n := n) e S
  have he : markedMatrix (S.map (FlaggedSkewSchur.colMap e)) q γ =
      (markedMatrix S (colFactors e q) γ).submatrix E.symm E.symm := by
    refine Matrix.ext fun i j ↦ ?_
    obtain ⟨i, rfl⟩ := E.surjective i
    obtain ⟨j, rfl⟩ := E.surjective j
    simpa only [submatrix_apply, Equiv.symm_apply_apply] using markedMatrix_colMap e S q γ i j
  unfold MarkedBound
  rw [he]
  exact reverse_cauchy_schwarz_submatrix_equiv _ _ h

/-- Apply the induction hypothesis to an arbitrary subfamily of columns.
The smaller diagram is skew after compressing the column indices. -/
theorem markedBound_filter_columns {D : Finset (Cell m w)} (hD : Skew D)
    (hq : Admissible D n q) (J : Finset (Fin w))
    (ih : ∀ {u : ℕ} (B : Finset (Cell m u)), Skew B →
      B.card = (D.filter (fun x ↦ x.2 ∈ J)).card →
      ∀ p : Factors m u, Admissible B n p → MarkedBound B p γ) :
    MarkedBound (D.filter (fun x ↦ x.2 ∈ J)) q γ := by
  obtain ⟨f, B, hb, he⟩ := compress_columns hD J
  rw [← he]
  apply MarkedBound.colMap
  apply ih B hb (by rw [← he, card_map])
  apply col_admissible
  rw [he]
  exact hq.mono (filter_subset _ _)

end FlaggedSkewSchur
