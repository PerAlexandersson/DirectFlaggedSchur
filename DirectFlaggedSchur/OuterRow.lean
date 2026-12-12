/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.CornerKernel
public import DirectFlaggedSchur.LowerStrip

/-! # The row indexed by an outer corner -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ} {q : Factors m w}

/-- The retained lower neighbors index the second outer cells of nonzero weight. -/
noncomputable def outerRow (hq : Admissible D (n + 1) q) (i : ↥(cutRank D γ 1))
    (t : ↥(cutRank D γ 2)) (hit : i.val ⊆ t.val) :
    CornerRow edge (fun j ↦ edge j t) (lowerMass q) (fun s ↦ rankSwitch s t) i
      (outerCorner i t hit)
      (fun y ↦ fillingSum (i.val.erase y) q (γ ∘ Fin.castSucc) *
        cutFactor n q (i.val.erase y))
      (fun j z ↦ ∃ hj : j.val ⊆ t.val, stepCell j t hj = z) := by
  classical
  let C : Finset ↥(cutRank D γ 0) := univ.filter fun s ↦ s.val ⊆ i.val
  let y (s : ↥(cutRank D γ 0)) : Cell m w :=
    if h : s.val ⊆ i.val then stepCell s i h else stepCell i t hit
  have hC (s : ↥(cutRank D γ 0)) : s ∈ C ↔ s.val ⊆ i.val := by simp [C]
  have hy (s : ↥(cutRank D γ 0)) (hsi : s.val ⊆ i.val) : y s = stepCell s i hsi :=
    dite_eq_left hsi
  have herase (s : ↥(cutRank D γ 0)) (hsi : s.val ⊆ i.val) :
      i.val.erase (y s) = s.val := by rw [hy s hsi, erase_stepCell s i hsi]
  refine ⟨C, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hsi := (hC s).mp hs
    rw [herase s hsi]
    simp [lowerMass, edge, hsi, hit]
  · intro s hs
    have hn : ¬ s.val ⊆ i.val := fun h ↦ hs ((hC s).mpr h)
    simp [edge, hn]
  · intro s hs r hr he
    exact Subtype.ext ((herase s ((hC s).mp hs)).symm.trans
      ((congrArg (fun z ↦ i.val.erase z) he).trans (herase r ((hC r).mp hr))))
  · intro s hs
    have hsi := (hC s).mp hs
    change Extreme (t.val.erase (stepCell i t hit)) false (y s)
    rw [erase_stepCell i t hit, hy s hsi]
    exact stepCell_outer s i hsi
  · intro z hz hmass
    change Extreme (t.val.erase (stepCell i t hit)) false z at hz
    rw [erase_stepCell i t hit] at hz
    have hfill : fillingSum (i.val.erase z) q (γ ∘ Fin.castSucc) ≠ 0 := by
      intro he
      apply hmass
      rw [he, zero_mul]
    let s : ↥(cutRank D γ 0) :=
      ⟨i.val.erase z, erase_mem_cutRank_zero_of_fillingSum_ne_zero i hz hq hfill⟩
    have hsi : s.val ⊆ i.val := erase_subset z i.val
    refine ⟨s, (hC s).mpr hsi, ?_⟩
    rw [hy s hsi]
    exact (stepCell_unique s i hsi hz.1 (notMem_erase z i.val)).symm
  · intro s hs
    have hsi := (hC s).mp hs
    change rankSwitch s t i = i ↔ ¬ Extreme t.val false (y s)
    rw [hy s hsi]
    exact rankSwitch_apply_eq_self_iff s i t hsi hit
  · rintro j hne z ⟨hjt, hz⟩ s hs
    have hsi := (hC s).mp hs
    rw [hy s hsi]
    constructor
    · intro he
      have hsw : rankSwitch s t i ≠ i := fun hf ↦ hne (hf.symm.trans he)
      have hnot := stepCell_notMem (rankSwitch s t i) t (switched_between hsi hit).2
      rw [(switched_stepCells hsi hit hsw).2, he] at hnot
      exact (stepCell_unique j t hjt (hit (stepCell_mem s i hsi)) hnot).trans hz
    · intro he
      have hext : Extreme t.val false (stepCell s i hsi) := by
        rw [he, ← hz]
        exact stepCell_outer j t hjt
      have hsw : rankSwitch s t i ≠ i :=
        fun hf ↦ (rankSwitch_apply_eq_self_iff s i t hsi hit).mp hf hext
      have heq := erase_stepCell (rankSwitch s t i) t (switched_between hsi hit).2
      rw [(switched_stepCells hsi hit hsw).2, he, ← hz, erase_stepCell j t hjt] at heq
      exact Subtype.ext heq.symm

end FlaggedSkewSchur
