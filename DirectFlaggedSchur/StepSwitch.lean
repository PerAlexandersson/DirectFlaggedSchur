/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.NeighborCells
public import DirectFlaggedSchur.RankSwitch

/-! # The two cells of a rank switch -/

public section

namespace FlaggedSkewSchur

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ}
variable {s : ↥(cutRank D γ 0)} {t : ↥(cutRank D γ 2)} {i j : ↥(cutRank D γ 1)}

/-- The switch preserves both incidences of a middle cut. -/
theorem switched_between (hsi : s.val ⊆ i.val) (hit : i.val ⊆ t.val) :
    RankBetween s t (rankSwitch s t i) := by
  have hp : 0 < edge s (rankSwitch s t i) * edge (rankSwitch s t i) t := by
    rw [edge_switch]
    exact mul_pos ((edge_pos_iff s i).mpr hsi) ((edge_pos_iff i t).mpr hit)
  exact ⟨(edge_pos_iff _ _).mp (pos_of_mul_pos_left hp (edge_nonneg _ _)),
    (edge_pos_iff _ _).mp (pos_of_mul_pos_right hp (edge_nonneg _ _))⟩

private theorem cross_step (hi : RankBetween s t i) (hj : RankBetween s t j)
    (hne : j ≠ i) : stepCell s j hj.1 = stepCell i t hi.2 := by
  apply stepCell_unique i t hi.2 (hj.2 (stepCell_mem s j hj.1))
  intro hx
  have he := stepCell_unique s i hi.1 hx (stepCell_notMem s j hj.1)
  apply hne
  apply Subtype.ext
  rw [← insert_stepCell s j hj.1, ← insert_stepCell s i hi.1, he]

/-- A nontrivial switch adds the same two cells in the opposite order. -/
theorem switched_stepCells (hsi : s.val ⊆ i.val) (hit : i.val ⊆ t.val)
    (hne : rankSwitch s t i ≠ i) :
    stepCell s (rankSwitch s t i) (switched_between hsi hit).1 = stepCell i t hit ∧
      stepCell (rankSwitch s t i) t (switched_between hsi hit).2 = stepCell s i hsi :=
  ⟨cross_step ⟨hsi, hit⟩ (switched_between hsi hit) hne,
    (cross_step (switched_between hsi hit) ⟨hsi, hit⟩ hne.symm).symm⟩

/-- Applying the same switch twice restores the original prefix. -/
theorem rankSwitch_twice (s : ↥(cutRank D γ 0)) (t : ↥(cutRank D γ 2))
    (i : ↥(cutRank D γ 1)) : rankSwitch s t (rankSwitch s t i) = i := by
  classical
  by_cases hi : RankBetween s t i
  · by_cases he : rankSwitch s t i = i
    · simp only [he]
    · exact rankSwitch_apply_of_two (switched_between hi.1 hi.2) hi he
  · simp only [rankSwitch_apply_of_not_between hi]

end FlaggedSkewSchur
