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
  constructor
  · intro h
    have find_cell (z : Cell m w) (hz : z ∈ D) : ∃ t ∈ (D.erase x).erase y, t.2 = z.2 := by
      apply mem_image.mp
      rw [h]
      exact mem_image.mpr ⟨z, hz, rfl⟩
    obtain ⟨u, hu, huc⟩ := find_cell x hx
    obtain ⟨v, hv, hvc⟩ := find_cell y hy
    have hu' := mem_erase.mp (mem_of_mem_erase hu)
    have hv' := mem_erase.mp hv
    exact ⟨⟨u, hu'.2, hu'.1, huc⟩, ⟨v, mem_of_mem_erase hv'.2, hv'.1, hvc⟩⟩
  · rintro ⟨⟨u, hu, hux, huc⟩, ⟨v, hv, hvy, hvc⟩⟩
    apply Subset.antisymm
      (image_subset_image ((erase_subset y (D.erase x)).trans (erase_subset x D)))
    intro c hc
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
    by_cases hzx : z = x
    · subst z
      have huy : u ≠ y := fun hh ↦ hcol (huc.symm.trans (congrArg Prod.snd hh))
      exact mem_image.mpr ⟨u, mem_erase.mpr ⟨huy, mem_erase.mpr ⟨hux, hu⟩⟩, huc⟩
    by_cases hzy : z = y
    · subst z
      have hvx : v ≠ x := fun hh ↦ hcol ((congrArg Prod.snd hh).symm.trans hvc)
      exact mem_image.mpr ⟨v, mem_erase.mpr ⟨hvy, mem_erase.mpr ⟨hvx, hv⟩⟩, hvc⟩
    exact mem_image.mpr ⟨z, mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, hz⟩⟩, rfl⟩

private theorem crowded_same_col_iff {x y : Cell m w} (hx : x ∈ D) (hy : y ∈ D)
    (hc : x.2 = y.2) : Crowded D x ↔ Crowded D y := by
  by_cases hxy : x = y
  · rw [hxy]
  · exact ⟨fun _ ↦ ⟨x, hx, hxy, hc⟩, fun _ ↦ ⟨y, hy, Ne.symm hxy, hc.symm⟩⟩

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
  let b (p : Corner D) : ℝ := if Crowded D p.val.2 ∧ seconds p = ∅ then 1 else 0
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
            simp [oneEntry, a, b, h.ne_empty, hc, hact p h]
          · have hz := not_nonempty_iff_eq_empty.mp h
            by_cases hp : Crowded D p.val.2 <;> simp [oneEntry, a, b, hp, hz]
        simp only [oneEntry, ite_eq_right hpq]
        by_cases hc : q.val.2.2 = p.val.2.2
        · have hsame := crowded_same_col_iff p.property.1 q.property.1 hc.symm
          by_cases hp : Crowded D p.val.2
          · have hq := hsame.mp hp
            let R := p.val.2 ≠ q.val.2 ∧ Strip ((D.erase p.val.2).erase q.val.2)
            have hr := heq p q hpq hc.symm hp
            have hr' : (seconds q).Nonempty ↔ R := by
              simpa only [R, ne_comm, erase_right_comm] using heq q p (Ne.symm hpq) hc hq
            by_cases ht : R
            · have hq' := (hr'.mpr ht).ne_empty
              change p.val.2 ≠ q.val.2 ∧ Strip ((D.erase p.val.2).erase q.val.2) at ht
              simp [a, b, hp, hq, hq', hc, ht]
            · have hp' := not_nonempty_iff_eq_empty.mp (mt hr.mp ht)
              have hq' := not_nonempty_iff_eq_empty.mp (mt hr'.mp ht)
              change ¬ (p.val.2 ≠ q.val.2 ∧ Strip ((D.erase p.val.2).erase q.val.2)) at ht
              simp [a, b, hp, hq, hp', hq', hc, ht]
          · have hq : ¬ Crowded D q.val.2 := mt hsame.mpr hp
            have hn : ¬ (p.val.2 ≠ q.val.2 ∧ Strip ((D.erase p.val.2).erase q.val.2)) :=
              fun hh ↦ hp ⟨q.val.2, q.property.1, hh.1.symm, hc⟩
            simp [a, b, hp, hq, hc, hn]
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
