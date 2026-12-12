/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.RankMass

/-! # The weighted incidences at a cut -/

@[expose] public section

namespace FlaggedSkewSchur

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ} {r : ℕ}

noncomputable def edge (s : ↥(cutRank D γ r)) (t : ↥(cutRank D γ (r + 1))) : ℝ :=
  if s.val ⊆ t.val then 1 else 0

noncomputable def lowerMass (q : Factors m w) (s : ↥(cutRank D γ 0)) : ℝ :=
  fillingSum s.val q (γ ∘ Fin.castSucc) * cutFactor n q s.val

noncomputable def leftTotal (q : Factors m w) (i : ↥(cutRank D γ 1)) : ℝ :=
  ∑ s : ↥(cutRank D γ 0), edge s i * lowerMass q s

noncomputable def rightTotal (i : ↥(cutRank D γ 1)) : ℝ :=
  ∑ t : ↥(cutRank D γ 2), edge i t

theorem edge_nonneg (s : ↥(cutRank D γ r)) (t : ↥(cutRank D γ (r + 1))) :
    0 ≤ edge s t := by unfold edge; split <;> simp

theorem edge_pos_iff (s : ↥(cutRank D γ r)) (t : ↥(cutRank D γ (r + 1))) :
    0 < edge s t ↔ s.val ⊆ t.val := by by_cases h : s.val ⊆ t.val <;> simp [edge, h]

end FlaggedSkewSchur
