/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Collision
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The one-letter bound for a single doubled column -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w : ℕ} {D : Finset (Cell m w)} {u v : Cell m w}

private theorem strip_subset {S T : Finset (Cell m w)} (h : Strip T) (hle : S ⊆ T) :
    Strip S := fun x hx y hy he ↦ h x (hle hx) y (hle hy) he

-- Outside the doubled column every comparable cell lies in the same row.
private theorem same_row (hD : Skew D) (hs : Strip (D.erase u))
    {i : Bool} {x y : Cell m w} (hx : x ∈ D) (hy : y ∈ D) (h : Before i x y)
    (hc : y.2 ≠ u.2) : x.1 = y.1 := by
  have hm := (h.box hD hx hy).2.2.1
  have hn : (x.1, y.2) ≠ u := fun e ↦ by have h := congrArg Prod.snd e; exact hc h
  have he := congrArg Prod.fst (hs _ (mem_erase.mpr ⟨hn, hm⟩) y
    (mem_erase.mpr ⟨fun e ↦ hc (congrArg Prod.snd e), hy⟩) rfl)
  exact he

private theorem pair_extreme (hD : Skew D) (hu : u ∈ D) (hv : v ∈ D)
    {i : Bool} (h : Before i u v) (hne : u ≠ v) (hc : u.2 = v.2)
    (hs : Strip (D.erase u)) : Extreme D i u := by
  refine ⟨hu, fun y hy hyu ↦ ?_⟩
  change Before i y u at hyu
  by_contra hn
  have hyv := hyu.trans h
  have hr : v.1 = y.1 := by
    by_cases hcol : y.2 = u.2
    · exact congrArg Prod.fst (hs v (mem_erase.mpr ⟨hne.symm, hv⟩) y
        (mem_erase.mpr ⟨hn, hy⟩) (hc.symm.trans hcol.symm))
    · have hrev : Before (!i) v y := by cases i <;> exact hyv
      exact same_row hD hs hv hy hrev hcol
  exact hne (Prod.ext (hyu.fst_eq h hr.symm) hc)

private theorem before_total {x y : Cell m w} (i : Bool) (h : x.1 = y.1) :
    Before i x y ∨ Before i y x := by
  cases i <;> simp [Before, Prod.le_def, h, le_total]

/-- At one end of the doubled column we can extend a horizontal domino
exactly when the other end cannot start a vertical domino. -/
theorem paired_seconds (hD : Skew D) (p q : Corner D) (hd : p.val.1 ≠ q.val.1)
    (hne : p.val.2 ≠ q.val.2) (hc : p.val.2.2 = q.val.2.2)
    (hs : Strip (D.erase p.val.2)) (ht : Strip (D.erase q.val.2)) :
    ((seconds p).erase q.val.2).card + (if p.val.2 ∈ seconds q then 1 else 0) = 1 := by
  classical
  let i := p.val.1
  let a := p.val.2
  let b := q.val.2
  have ha : a ∈ D := p.property.1
  have hb : b ∈ D := q.property.1
  have hab : Before i a b := p.property.before hb hc
  have rev (x y : Cell m w) : Before q.val.1 x y ↔ Before i y x := by
    unfold i
    generalize p.val.1 = j at hd ⊢
    generalize q.val.1 = k at hd ⊢
    cases j <;> cases k <;> first | exact Iff.rfl | exact (hd rfl).elim
  -- Read the row from a in the direction determined by the corner.
  let S := (D.erase b).filter fun z ↦ z ≠ a ∧ Before i a z
  have row {z : Cell m w} (hz : z ∈ S) : z.1 = a.1 := by
    obtain ⟨hm, hza, haz⟩ := mem_filter.mp hz
    obtain ⟨hzb, hzD⟩ := mem_erase.mp hm
    have hcol : z.2 ≠ a.2 := fun h ↦ hzb
      (hs z (mem_erase.mpr ⟨hza, hzD⟩) b (mem_erase.mpr ⟨hne.symm, hb⟩) (h.trans hc))
    exact (same_row hD hs ha hzD haz hcol).symm
  let A := (seconds p).erase b
  have sub : A ⊆ S := by
    intro z hz
    obtain ⟨hzb, hy⟩ := mem_erase.mp hz
    obtain ⟨hza, hzD⟩ := mem_erase.mp ((mem_seconds p z).mp hy).1
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hzb, hzD⟩, hza, second_after hy⟩
  -- The vertical choice at b is available precisely when this row ends at a.
  have vert : a ∈ seconds q ↔ ¬ S.Nonempty := by
    rw [mem_seconds]
    constructor
    · rintro ⟨_, he, _, _⟩ ⟨z, hz⟩
      obtain ⟨hm, hn, h⟩ := mem_filter.mp hz
      exact hn (he.2 z hm ((rev z a).mpr h))
    · intro h
      have hm := mem_erase.mpr ⟨hne, ha⟩
      refine ⟨hm, ⟨hm, fun z hz hza ↦ ?_⟩, ?_, strip_subset ht (erase_subset _ _)⟩
      · exact Classical.byContradiction fun hn ↦ h ⟨z, mem_filter.mpr ⟨hz, hn, (rev z a).mp hza⟩⟩
      · exact fun he ↦ hne (he.2 b hb ((rev b a).mpr hab)).symm
  change A.card + (if a ∈ seconds q then 1 else 0) = 1
  by_cases hn : S.Nonempty
  · rw [ite_eq_right (fun h ↦ (vert.mp h) hn), add_zero]
    have hle : A.card ≤ 1 := by
      refine card_le_one.mpr fun x hx y hy ↦ ?_
      have he := ((mem_seconds p x).mp (mem_of_mem_erase hx)).2.1
      have hf := ((mem_seconds p y).mp (mem_of_mem_erase hy)).2.1
      rcases before_total i ((row (sub hx)).trans (row (sub hy)).symm) with h | h
      · exact hf.2 _ he.1 h
      · exact (he.2 _ hf.1 h).symm
    apply le_antisymm hle
    -- The first cell in the row after a is the unique horizontal choice.
    obtain ⟨y, hy, hmin⟩ := S.exists_min_image
      (fun z ↦ if i then z.2.val else w - z.2.val) hn
    obtain ⟨hm, hya, hay⟩ := mem_filter.mp hy
    obtain ⟨hyb, hyD⟩ := mem_erase.mp hm
    have hm' := mem_erase.mpr ⟨hya, hyD⟩
    refine card_pos.mpr ⟨y, mem_erase.mpr ⟨hyb, (mem_seconds p y).mpr
      ⟨hm', ⟨hm', ?_⟩, fun h ↦ hya (h.2 a ha hay).symm, strip_subset hs (erase_subset _ _)⟩⟩⟩
    intro z hz hzy
    change Before i z y at hzy
    obtain ⟨hza, hzD⟩ := mem_erase.mp hz
    have hcol : y.2 ≠ a.2 := fun h ↦ hyb
      (hs y hm' b (mem_erase.mpr ⟨hne.symm, hb⟩) (h.trans hc))
    have hr := same_row hD hs hzD hyD hzy hcol
    have haz := (before_total i (hr.trans (row hy))).resolve_left
      (fun h ↦ hza (p.property.2 z hzD h))
    have hzb : z ≠ b := fun e ↦ hne (Prod.ext
      ((row hy).symm.trans (hr.symm.trans (congrArg Prod.fst e))) hc)
    have h := hmin z (mem_filter.mpr ⟨mem_erase.mpr ⟨hzb, hzD⟩, hza, haz⟩)
    apply Prod.ext hr
    apply Fin.ext
    cases i <;> simp [Before, Prod.le_def] at hzy h <;> lia
  · rw [ite_eq_left (vert.mpr hn), card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp
      (fun h ↦ hn (h.mono sub))), zero_add]

private theorem corner_at_upper (hu : Extreme D true u) (hv : v ∈ D) (hlt : u < v)
    (p : Corner D) (hp : p.val.2 = u) : p = ⟨(true, u), hu⟩ := by
  rcases p with ⟨⟨b, x⟩, hx⟩
  change x = u at hp
  subst x
  cases b
  · exact (hlt.ne.symm (hx.2 v hv hlt.le)).elim
  · rfl

private theorem corner_at_lower (hu : u ∈ D) (hv : Extreme D false v) (hlt : u < v)
    (p : Corner D) (hp : p.val.2 = v) : p = ⟨(false, v), hv⟩ := by
  rcases p with ⟨⟨b, x⟩, hx⟩
  change x = v at hp
  subst x
  cases b
  · rfl
  · exact (hlt.ne (hx.2 u hu hlt.le)).elim

private theorem matrix_diag (p : Corner D) :
    oneMatrix D (some p) (some p) = (seconds p).card := by
  classical
  change (if p = p then ((seconds p).card : ℝ) else _) = _
  rw [ite_eq_left rfl]

open Classical in
private theorem matrix_offdiag (p q : Corner D) (hne : p ≠ q) :
    oneMatrix D (some p) (some q) =
      if p.val.2 ≠ q.val.2 ∧ Strip ((D.erase p.val.2).erase q.val.2) then 1 else 0 := by
  change (if p = q then ((seconds p).card : ℝ) else _) = _
  rw [ite_eq_right hne]

private theorem matrix_comm (i j : OneIndex D) : oneMatrix D i j = oneMatrix D j i := by
  classical
  cases i with
  | none => cases j <;> rfl
  | some p =>
    cases j with
    | none => rfl
    | some q =>
      by_cases hp : p = q
      · subst q
        rfl
      · rw [matrix_offdiag p q hp, matrix_offdiag q p (fun h ↦ hp h.symm)]
        rw [erase_right_comm]
        simp only [ne_comm]

private theorem matrix_row_one (p : Corner D) (hs : Strip (D.erase p.val.2))
    (hcell : ∀ q : Corner D, q.val.2 = p.val.2 → q = p)
    (j : OneIndex D) (hj : some p ≠ j) : oneMatrix D (some p) j = 1 := by
  classical
  cases j with
  | none => rw [oneMatrix_some_none, ite_eq_left hs]
  | some q =>
    have hpq : p ≠ q := fun h ↦ hj (congrArg some h)
    have hne : p.val.2 ≠ q.val.2 := fun h ↦ hpq (hcell q h.symm).symm
    have hstrip := strip_subset hs (erase_subset q.val.2 (D.erase p.val.2))
    rw [matrix_offdiag p q hpq, ite_eq_left (And.intro hne hstrip)]

private theorem other_seconds_empty (hu : Extreme D true u) (hv : Extreme D false v)
    (hlt : u < v) (hc : u.2 = v.2) (p : Corner D) (hpu : p.val.2 ≠ u) (hpv : p.val.2 ≠ v) :
    seconds p = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨_, hnew, hold, hstrip⟩ := mem_filter.mp hy
  have hu' : u ∈ D.erase p.val.2 := mem_erase.mpr ⟨hpu.symm, hu.1⟩
  have hv' : v ∈ D.erase p.val.2 := mem_erase.mpr ⟨hpv.symm, hv.1⟩
  have he : y = u ∨ y = v := by
    by_contra hn
    have hyu : u ≠ y := fun he ↦ hn (Or.inl he.symm)
    have hyv : v ≠ y := fun he ↦ hn (Or.inr he.symm)
    exact hlt.ne (hstrip u (mem_erase.mpr ⟨hyu, hu'⟩)
      v (mem_erase.mpr ⟨hyv, hv'⟩) hc)
  rcases he with rfl | rfl
  · cases h : p.val.1
    · exact hlt.ne.symm (hnew.2 v hv' (by rw [h]; exact hlt.le))
    · exact hold (by simpa only [h] using hu)
  · cases h : p.val.1
    · exact hold (by simpa only [h] using hv)
    · exact hlt.ne (hnew.2 u hu' (by rw [h]; exact hlt.le))

/-- If a skew diagram has a single doubled column, its one-letter matrix
satisfies the reverse Cauchy–Schwarz bound. -/
theorem oneBound_of_pair (D : Finset (Cell m w)) (hD : Skew D)
    (u v : Cell m w) (hu : u ∈ D) (hv : v ∈ D)
    (hlt : u < v) (hc : u.2 = v.2) (hs : Strip (D.erase u)) : OneBound D := by
  classical
  have ht := hs.swap_erase hv hc
  have hu' := pair_extreme hD hu hv (i := true) hlt.le hlt.ne hc hs
  have hv' := pair_extreme hD hv hu (i := false) hlt.le hlt.ne.symm hc.symm ht
  let p : Corner D := ⟨(true, u), hu'⟩
  let q : Corner D := ⟨(false, v), hv'⟩
  have hpu (r : Corner D) (hr : r.val.2 = u) : r = p := corner_at_upper hu' hv hlt r hr
  have hpv (r : Corner D) (hr : r.val.2 = v) : r = q := corner_at_lower hu hv' hlt r hr
  have hdiag : oneMatrix D (some p) (some p) + oneMatrix D (some q) (some q) = 2 := by
    have h₁ := paired_seconds hD p q (by simp [p, q]) hlt.ne hc hs ht
    have h₂ := paired_seconds hD q p (by simp [p, q]) hlt.ne.symm hc.symm ht hs
    have hsum : (seconds p).card + (seconds q).card = 2 := by
      have count (s : Finset (Cell m w)) (x : Cell m w) :
          (s.erase x).card + (if x ∈ s then 1 else 0) = s.card := by
        by_cases hx : x ∈ s
        · rw [ite_eq_left hx, card_erase_add_one hx]
        · rw [ite_eq_right hx, erase_eq_of_notMem hx, add_zero]
      have hp := count (seconds p) q.val.2
      have hq := count (seconds q) p.val.2
      lia
    rw [matrix_diag, matrix_diag]
    exact_mod_cast hsum
  have hrowP := matrix_row_one p hs hpu
  have hrowQ := matrix_row_one q ht hpv
  have hmeet (i j : OneIndex D) (hne : i ≠ j)
      (hm : i = some p ∨ i = some q ∨ j = some p ∨ j = some q) :
      oneMatrix D i j = 1 := by
    rcases hm with rfl | rfl | rfl | rfl
    · exact hrowP j hne
    · exact hrowQ j hne
    · rw [matrix_comm]
      exact hrowP i hne.symm
    · rw [matrix_comm]
      exact hrowQ i hne.symm
  have avoids (r : Corner D) (hr : some r ≠ some p) (hr' : some r ≠ some q) :
      u ∈ D.erase r.val.2 ∧ v ∈ D.erase r.val.2 := by
    exact ⟨mem_erase.mpr ⟨fun h ↦ hr (congrArg some (hpu r h.symm)), hu⟩,
      mem_erase.mpr ⟨fun h ↦ hr' (congrArg some (hpv r h.symm)), hv⟩⟩
  have zero {S : Finset (Cell m w)} (h : u ∈ S ∧ v ∈ S) : ¬ Strip S :=
    fun ht ↦ hlt.ne (ht u h.1 v h.2 hc)
  have hout (i j : OneIndex D) (hip : i ≠ some p) (hiq : i ≠ some q)
      (hjp : j ≠ some p) (hjq : j ≠ some q) : oneMatrix D i j = 0 := by
    rcases i with _ | r <;> rcases j with _ | s
    · rw [oneMatrix_none_none, ite_eq_right (zero ⟨hu, hv⟩)]
    · rw [oneMatrix_none_some, ite_eq_right (zero (avoids s hjp hjq))]
    · rw [oneMatrix_some_none, ite_eq_right (zero (avoids r hip hiq))]
    obtain ⟨hr, hr'⟩ := avoids r hip hiq
    obtain ⟨hs, hs'⟩ := avoids s hjp hjq
    by_cases h : r = s
    · subst s
      rw [matrix_diag, other_seconds_empty hu' hv' hlt hc r
        (mem_erase.mp hr).1.symm (mem_erase.mp hr').1.symm, card_empty, Nat.cast_zero]
    rw [matrix_offdiag r s h, ite_eq_right]
    exact fun hh ↦ zero ⟨mem_erase.mpr ⟨(mem_erase.mp hs).1, hr⟩,
      mem_erase.mpr ⟨(mem_erase.mp hs').1, hr'⟩⟩ hh.2
  exact reverse_cauchy_schwarz_two_special _ (some p) (some q) hdiag hmeet hout

end FlaggedSkewSchur
