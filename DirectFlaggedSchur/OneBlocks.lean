/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Collision
public import DirectFlaggedSchur.ExcessLetter

/-! # The matrix of crowded corners -/

public section

namespace FlaggedSkewSchur

open Finset Matrix

variable {m w : ℕ} {D : Finset (Cell m w)}

private theorem image_erase_erase_of_crowded_iff {x y : Cell m w} (hx : x ∈ D) (hy : y ∈ D)
    (hcol : x.2 ≠ y.2) :
    ((D.erase x).erase y).image Prod.snd = D.image Prod.snd ↔ Crowded D x ∧ Crowded D y := by
  have hxy : y ∈ D.erase x := mem_erase.mpr ⟨fun h ↦ hcol (congrArg Prod.snd h.symm), hy⟩
  let C := ((D.erase x).erase y).image Prod.snd
  -- Restoring the two cells adds only their two columns.
  have hi : insert x.2 (insert y.2 C) = D.image Prod.snd := by
    unfold C
    rw [← image_insert, ← image_insert, insert_erase hxy, insert_erase hx]
  have restored : C = D.image Prod.snd ↔ x.2 ∈ C ∧ y.2 ∈ C := by
    rw [← hi]
    constructor
    · intro h
      rw [h]
      exact ⟨mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
    · rintro ⟨hx', hy'⟩
      rw [insert_eq_of_mem hy', insert_eq_of_mem hx']
  rw [restored]
  simp only [C, mem_image, mem_erase, Crowded]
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
  classical
  let a (p : Corner D) : ℝ := if Crowded D p.val.2 then 1 else 0
  let b (p : Corner D) : ℝ := if (seconds p).Nonempty then 0 else a p
  let A (i : OneIndex D) : ℝ := i.elim 0 a
  let B (c : Fin w) (i : OneIndex D) : ℝ :=
    i.elim 0 fun p ↦ if p.val.2.2 = c then b p else 0
  have hsum (p q : Corner D) :
      (∑ c, B c (some p) * B c (some q)) =
        b p * (if q.val.2.2 = p.val.2.2 then b q else 0) := by
    simp only [B, Option.elim_some, ite_mul, zero_mul, Fintype.sum_ite_eq]
  have hnone : ¬ Strip D := fun hh ↦ by
    have hzero := (strip_iff_excess_zero D).mp hh
    lia
  have hmatrix : oneMatrix D = vecMulVec A A - ∑ c, vecMulVec (B c) (B c) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.sub_apply, Matrix.sum_apply, vecMulVec_apply]
    cases i with
    | none =>
      cases j with
      | none =>
        rw [oneMatrix_none_none, ite_eq_right hnone]
        simp [A, B]
      | some q =>
        rw [oneMatrix_none_some, ite_eq_right (not_strip_erase_of_two D he q.val.2)]
        simp [A, B]
    | some p =>
      cases j with
      | none =>
        rw [oneMatrix_some_none, ite_eq_right (not_strip_erase_of_two D he p.val.2)]
        simp [A, B]
      | some q =>
        change oneEntry D (some p) (some q) =
          a p * a q - ∑ c, B c (some p) * B c (some q)
        rw [hsum]
        by_cases hpq : p = q
        · subst q
          by_cases h : (seconds p).Nonempty
          · have hc : (seconds p).card = 1 := le_antisymm (hdiag p) (card_pos.mpr h)
            simp [oneEntry, a, b, h, hc, hact p h]
          · simp [oneEntry, b, not_nonempty_iff_eq_empty.mp h]
        simp only [oneEntry, ite_eq_right hpq]
        by_cases hc : q.val.2.2 = p.val.2.2
        · -- In one column the mixed entry agrees with both diagonal entries.
          by_cases h : p.val.2 ≠ q.val.2 ∧ Strip ((D.erase p.val.2).erase q.val.2)
          · have hp : Crowded D p.val.2 := ⟨_, q.property.1, h.1.symm, hc⟩
            have hq : Crowded D q.val.2 := ⟨_, p.property.1, h.1, hc.symm⟩
            simp [b, a, hc, hp, hq, h, (heq p q hpq hc.symm hp).mpr h]
          · have zero (r s : Corner D) (hne : r ≠ s) (hcol : r.val.2.2 = s.val.2.2)
                (hn : ¬ (r.val.2 ≠ s.val.2 ∧ Strip ((D.erase r.val.2).erase s.val.2))) :
                b r = a r := by
              have hempty := fun ht ↦ hn ((heq r s hne hcol (hact r ht)).mp ht)
              exact ite_eq_right hempty
            rw [zero p q hpq hc.symm h, zero q p (Ne.symm hpq) hc (by
              simpa only [ne_comm, erase_right_comm] using h)]
            simp [hc, h]
        · have hn : p.val.2 ≠ q.val.2 := fun hh ↦ hc (congrArg Prod.snd hh).symm
          have hsq : Strip ((D.erase p.val.2).erase q.val.2) ↔
              Crowded D p.val.2 ∧ Crowded D q.val.2 :=
            (strip_erase_iff D _ _ p.property.1 q.property.1 hn he).trans
              (image_erase_erase_of_crowded_iff p.property.1 q.property.1 (Ne.symm hc))
          by_cases hp : Crowded D p.val.2 <;> by_cases hq : Crowded D q.val.2 <;>
            simp [a, hn, hsq, hp, hq, hc]
  intro x y hx
  rw [hmatrix] at hx ⊢
  exact reverse_cauchy_schwarz_sub_outer_products A B x y hx

end FlaggedSkewSchur
