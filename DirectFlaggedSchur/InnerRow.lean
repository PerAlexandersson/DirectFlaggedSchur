/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.CornerKernel
public import DirectFlaggedSchur.UpperStrip

/-! # The row indexed by an inner corner below a middle prefix -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ}

private theorem erase_stepCell_complement {r : ℕ} (u : ↥(cutRank D γ r))
    (v : ↥(cutRank D γ (r + 1))) (h : u.val ⊆ v.val) :
    (D \ u.val).erase (stepCell u v h) = D \ v.val := by
  rw [← sdiff_insert, insert_stepCell u v h]

/-- Retained upper neighbors index the second inner corners of a row. -/
noncomputable def innerRow (hγ : (∑ a, γ a) + 2 = D.card) (q : Factors m w)
    (s : ↥(cutRank D γ 0)) (i : ↥(cutRank D γ 1)) (hsi : s.val ⊆ i.val) :
    CornerRow (fun t j ↦ edge j t) (edge s) (fun _ ↦ 1) (rankSwitch s) i
      (innerCorner s i hsi)
      (fun y ↦ fillingSum ((D \ i.val).erase y) q (fun _ : Fin 1 ↦ γ (Fin.last n)))
      (fun j z ↦ ∃ hj : s.val ⊆ j.val, stepCell s j hj = z) := by
  classical
  let C : Finset ↥(cutRank D γ 2) := univ.filter (fun t ↦ i.val ⊆ t.val)
  let y (t : ↥(cutRank D γ 2)) : Cell m w :=
    if h : i.val ⊆ t.val then stepCell i t h else stepCell s i hsi
  have memC (t : ↥(cutRank D γ 2)) : t ∈ C ↔ i.val ⊆ t.val := by simp [C]
  have hy (t : ↥(cutRank D γ 2)) (h : i.val ⊆ t.val) : y t = stepCell i t h :=
    dite_eq_left h
  refine ⟨C, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hit := (memC t).mp ht
    change 1 * (edge i t * edge s i) = fillingSum ((D \ i.val).erase (y t)) q _
    rw [hy t hit, erase_stepCell_complement, top_mass hγ t q]
    simp [edge, hit, hsi]
  · intro t ht
    have hit : ¬ i.val ⊆ t.val := fun h ↦ ht ((memC t).mpr h)
    simp [edge, hit]
  · intro t ht u hu he
    have hit := (memC t).mp ht
    have hiu := (memC u).mp hu
    have htu : stepCell i t hit = stepCell i u hiu :=
      (hy t hit).symm.trans (he.trans (hy u hiu))
    apply Subtype.ext
    calc
      t.val = insert (stepCell i t hit) i.val := (insert_stepCell i t hit).symm
      _ = insert (stepCell i u hiu) i.val := congrArg (fun z ↦ insert z i.val) htu
      _ = u.val := insert_stepCell i u hiu
  · intro t ht
    have hit := (memC t).mp ht
    change Extreme ((D \ s.val).erase (stepCell s i hsi)) true (y t)
    rw [erase_stepCell_complement s i hsi, hy t hit]
    exact stepCell_inner i t hit
  · intro z hz hn
    change Extreme ((D \ s.val).erase (stepCell s i hsi)) true z at hz
    rw [erase_stepCell_complement s i hsi] at hz
    let t : ↥(cutRank D γ 2) := ⟨insert z i.val, upper_of_strip_mass hγ q i hz hn⟩
    have hit : i.val ⊆ t.val := subset_insert z i.val
    have hzt : z ∈ t.val := mem_insert_self z i.val
    exact ⟨t, (memC t).mpr hit, (hy t hit).trans
      (stepCell_unique i t hit hzt (mem_sdiff.mp hz.1).2).symm⟩
  · intro t ht
    have hit := (memC t).mp ht
    change rankSwitch s t i = i ↔ ¬ Extreme (D \ s.val) true (y t)
    rw [hy t hit]
    exact rankSwitch_eq_self_iff_not_inner s t i hsi hit
  · intro j hij z hz t ht
    obtain ⟨hsj, hz⟩ := hz
    have hit := (memC t).mp ht
    change rankSwitch s t i = j ↔ y t = z
    rw [hy t hit]
    constructor
    · intro he
      have hne : rankSwitch s t i ≠ i := fun h ↦ hij (h.symm.trans he)
      have hs := (switched_stepCells hsi hit hne).1
      have hj : stepCell s (rankSwitch s t i) (switched_between hsi hit).1 = z := by
        subst j
        exact hz
      exact hs.symm.trans hj
    · intro he
      have hne : rankSwitch s t i ≠ i := by
        intro hf
        have hn := (rankSwitch_eq_self_iff_not_inner s t i hsi hit).mp hf
        have hh : stepCell s j hsj = stepCell i t hit := hz.trans he.symm
        exact hn (hh ▸ stepCell_inner s j hsj)
      have hs := (switched_stepCells hsi hit hne).1
      apply Subtype.ext
      calc
        (rankSwitch s t i).val = insert (stepCell s (rankSwitch s t i)
            (switched_between hsi hit).1) s.val :=
          (insert_stepCell s (rankSwitch s t i) (switched_between hsi hit).1).symm
        _ = insert (stepCell s j hsj) s.val :=
          congrArg (fun x ↦ insert x s.val) (hs.trans (he.trans hz.symm))
        _ = j.val := insert_stepCell s j hsj

end FlaggedSkewSchur
