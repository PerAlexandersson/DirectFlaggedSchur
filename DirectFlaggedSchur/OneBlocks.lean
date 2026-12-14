/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Collision
public import DirectFlaggedSchur.ExcessLetter

/-! # Column blocks in the one-letter matrix -/

public section

namespace FlaggedSkewSchur

open Finset Matrix

variable {m w : ℕ} {D : Finset (Cell m w)}

/-- For zero or two vertical pairs the eligible indices give an all-ones
matrix with zero blocks within columns. A corner is in a zero block
exactly when it is eligible but has no second deletion. -/
theorem oneBound_of_columns (D : Finset (Cell m w)) (eligible : Corner D → Prop)
    (hletter : ∀ p : Corner D, Strip (D.erase p.val.2) ↔ Strip D ∧ eligible p)
    (hdiag : ∀ p : Corner D, (seconds p).card ≤ 1)
    (hact : ∀ p : Corner D, (seconds p).Nonempty → eligible p)
    (hsame : ∀ p q : Corner D, p ≠ q → p.val.2.2 = q.val.2.2 →
      ((seconds p).Nonempty ↔
        (p.val.2 ≠ q.val.2 ∧ Strip ((D.erase p.val.2).erase q.val.2))))
    (hdiff : ∀ p q : Corner D, p.val.2.2 ≠ q.val.2.2 →
      (Strip ((D.erase p.val.2).erase q.val.2) ↔ eligible p ∧ eligible q)) :
    OneBound D := by
  classical
  let a (p : Corner D) : ℝ := if eligible p then 1 else 0
  let b (p : Corner D) : ℝ := if (seconds p).Nonempty then 0 else a p
  let A (i : OneIndex D) : ℝ := i.elim (if Strip D then 1 else 0) a
  let B (c : Fin w) (i : OneIndex D) : ℝ :=
    i.elim 0 fun p ↦ if p.val.2.2 = c then b p else 0
  have hmatrix : oneMatrix D = vecMulVec A A - ∑ c, vecMulVec (B c) (B c) := by
    apply Matrix.ext
    intro i j
    simp only [oneMatrix, Matrix.of_apply, Matrix.sub_apply, Matrix.sum_apply, vecMulVec_apply]
    rcases i with _ | p <;> rcases j with _ | q
    · simp [oneEntry, A, B]
    · simp [oneEntry, A, B, a, hletter, ← ite_and, and_comm]
    · simp [oneEntry, A, B, a, hletter, mul_ite, ← ite_and]
    simp only [B, A, Option.elim_some, ite_mul, zero_mul, Fintype.sum_ite_eq]
    by_cases hpq : p = q
    · subst q
      by_cases h : (seconds p).Nonempty
      · have hc : (seconds p).card = 1 := le_antisymm (hdiag p) (card_pos.mpr h)
        simp [oneEntry, a, b, h, hc, hact p h]
      · simp [oneEntry, b, not_nonempty_iff_eq_empty.mp h]
    simp only [oneEntry, ite_eq_right hpq]
    by_cases hc : q.val.2.2 = p.val.2.2
    · have hp := hsame p q hpq hc.symm
      have hq := hsame q p (Ne.symm hpq) hc
      rw [erase_right_comm, ne_comm (a := q.val.2)] at hq
      by_cases h : (seconds p).Nonempty
      · simp [hc, ← hp, a, b, h, hact p h, hact q (hq.mpr (hp.mp h))]
      · simp [hc, b, h, ← hp, hq.trans hp.symm]
    · have hn : p.val.2 ≠ q.val.2 := fun hh ↦ hc (congrArg Prod.snd hh).symm
      simp [hc, hn, hdiff p q (Ne.symm hc), a, ← ite_and, and_comm]
  intro x y hx
  rw [hmatrix] at hx ⊢
  exact reverse_cauchy_schwarz_sub_outer_products A B x y hx

private theorem image_erase_erase_of_crowded_iff {x y : Cell m w} (hx : x ∈ D) (hy : y ∈ D)
    (hcol : x.2 ≠ y.2) :
    ((D.erase x).erase y).image Prod.snd = D.image Prod.snd ↔ Crowded D x ∧ Crowded D y := by
  -- Only the two deleted cells can lose their columns.
  constructor
  · intro h
    have h₁ := mem_image_of_mem Prod.snd hx
    have h₂ := mem_image_of_mem Prod.snd hy
    rw [← h] at h₁ h₂
    simp only [mem_image, mem_erase, Crowded] at h₁ h₂ ⊢
    grind
  · intro h
    apply Subset.antisymm (image_subset_image ((erase_subset _ _).trans (erase_subset _ _)))
    intro c hc
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
    simp only [Crowded, mem_image, mem_erase] at h ⊢
    grind

/-- In the two-excess case the crowded corners give one square outer product.
Each column with no second deletion contributes a block to subtract. -/
theorem oneBound_of_crowded (D : Finset (Cell m w)) (he : excess D = 2)
    (hdiag : ∀ p : Corner D, (seconds p).card ≤ 1)
    (hact : ∀ p : Corner D, (seconds p).Nonempty → Crowded D p.val.2)
    (heq : ∀ p q : Corner D, p ≠ q → p.val.2.2 = q.val.2.2 → Crowded D p.val.2 →
      ((seconds p).Nonempty ↔
        (p.val.2 ≠ q.val.2 ∧ Strip ((D.erase p.val.2).erase q.val.2)))) :
    OneBound D := by
  refine oneBound_of_columns D (fun p ↦ Crowded D p.val.2) ?_ hdiag hact ?_ ?_
  · intro p
    simp [not_strip_erase_of_two D he, strip_iff_excess_zero D, he]
  · intro p q hpq hc
    exact ⟨fun h ↦ (heq p q hpq hc (hact p h)).mp h, fun h ↦
      (heq p q hpq hc ⟨_, q.property.1, h.1.symm, hc.symm⟩).mpr h⟩
  · intro p q hc
    have hn : p.val.2 ≠ q.val.2 := fun h ↦ hc (congrArg Prod.snd h)
    exact (strip_erase_iff D _ _ p.property.1 q.property.1 hn he).trans
      (image_erase_erase_of_crowded_iff p.property.1 q.property.1 hc)

end FlaggedSkewSchur
