/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Cells
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The one-letter bound for a single doubled column -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w : ℕ} {D : Finset (Cell m w)} {u v : Cell m w}

private theorem unique_column (hs : Strip (D.erase u)) {x y : Cell m w}
    (hx : x ∈ D) (hy : y ∈ D) (hc : x.2 = y.2) (hne : x.2 ≠ u.2) : x = y := by
  exact hs x (mem_erase.mpr ⟨fun h ↦ hne (congrArg Prod.snd h), hx⟩)
    y (mem_erase.mpr ⟨fun h ↦ hne (hc.trans (congrArg Prod.snd h)), hy⟩) hc

private theorem mem_double_column (hv : v ∈ D) (huv : u ≠ v) (hc : u.2 = v.2)
    (hs : Strip (D.erase u)) {x : Cell m w} (hx : x ∈ D) (hxcol : x.2 = u.2) :
    x = u ∨ x = v := by
  by_cases he : x = u
  · exact Or.inl he
  · exact Or.inr (hs x (mem_erase.mpr ⟨he, hx⟩)
      v (mem_erase.mpr ⟨huv.symm, hv⟩) (hxcol.trans hc))

private theorem strip_subset {S T : Finset (Cell m w)} (h : Strip T) (hle : S ⊆ T) :
    Strip S := fun x hx y hy he ↦ h x (hle hx) y (hle hy) he

private theorem strip_erase_other (hv : v ∈ D) (huv : u ≠ v)
    (hc : u.2 = v.2) (hs : Strip (D.erase u)) :
    Strip (D.erase v) := by
  intro x hx y hy hxy
  by_cases h : x.2 = u.2
  · have hb {z : Cell m w} (hz : z ∈ D.erase v) (hzcol : z.2 = u.2) : z = u := by
      exact (mem_double_column hv huv hc hs (mem_erase.mp hz).2 hzcol).resolve_right
        (mem_erase.mp hz).1
    exact (hb hx h).trans (hb hy (hxy.symm.trans h)).symm
  · exact unique_column hs (mem_erase.mp hx).2 (mem_erase.mp hy).2 hxy h

private theorem row_succ (hD : Skew D) (hu : u ∈ D) (hv : v ∈ D)
    (hlt : u < v) (hc : u.2 = v.2) (hs : Strip (D.erase u))
    {y : Cell m w} (hy : y ∈ D) (huy : u ≤ y) (hyu : y ≠ u) (hyv : y ≠ v) :
    y.1 = u.1 ∧ u.2 < y.2 := by
  have hn : y.2 ≠ u.2 := fun h ↦
    (mem_double_column hv hlt.ne hc hs hy h).elim hyu hyv
  let z : Cell m w := (u.1, y.2)
  have hz : z ∈ D := hD u hu y hy z ⟨le_rfl, huy.2⟩ ⟨huy.1, le_rfl⟩
  have he := congrArg Prod.fst (unique_column hs hy hz rfl hn)
  exact ⟨he, lt_of_le_of_ne huy.2 hn.symm⟩

private theorem row_pred (hD : Skew D) (hv : v ∈ D)
    (hlt : u < v) (hc : u.2 = v.2) (hs : Strip (D.erase u))
    {y : Cell m w} (hy : y ∈ D) (hyv : y ≤ v) (hyu : y ≠ u) (hne : y ≠ v) :
    y.1 = v.1 ∧ y.2 < v.2 := by
  have hn : y.2 ≠ u.2 := fun h ↦
    (mem_double_column hv hlt.ne hc hs hy h).elim hyu hne
  let z : Cell m w := (v.1, y.2)
  have hz : z ∈ D := hD y hy v hv z ⟨hyv.1, le_rfl⟩ ⟨le_rfl, hyv.2⟩
  have he := congrArg Prod.fst (unique_column hs hy hz rfl hn)
  exact ⟨he, lt_of_le_of_ne hyv.2 (fun h ↦ hn (h.trans hc.symm))⟩

private theorem inner_outer (hD : Skew D) (hu : u ∈ D) (hv : v ∈ D)
    (hlt : u < v) (hc : u.2 = v.2) (hs : Strip (D.erase u)) :
    Extreme D true u ∧ Extreme D false v := by
  have hr : u.1 < v.1 := lt_of_le_of_ne hlt.le.1 fun h ↦ hlt.ne (Prod.ext h hc)
  constructor
  · refine ⟨hu, fun y hy hyu ↦ ?_⟩
    by_contra hne
    have hnv : y ≠ v := fun h ↦ hlt.not_ge (h ▸ hyu)
    have h := (row_pred hD hv hlt hc hs hy (hyu.trans hlt.le) hne hnv).1
    exact hr.not_ge (h ▸ hyu.1)
  · refine ⟨hv, fun y hy hyv ↦ ?_⟩
    by_contra hne
    have hnu : y ≠ u := fun h ↦ hlt.not_ge (h ▸ hyv)
    have h := (row_succ hD hu hv hlt hc hs hy (hlt.le.trans hyv) hnu hne).1
    exact hr.not_ge (h ▸ hyv.1)

private theorem row_between (hD : Skew D) {x y : Cell m w}
    (hx : x ∈ D) (hy : y ∈ D) (hr : x.1 = y.1)
    (j : ℕ) (hl : x.2.val ≤ j) (hh : j ≤ y.2.val) :
    ∃ z ∈ D, z.1 = x.1 ∧ z.2.val = j := by
  let z : Cell m w := (x.1, ⟨j, hh.trans_lt y.2.isLt⟩)
  exact ⟨z, hD x hx y hy z ⟨le_rfl, hl⟩ ⟨hr.le, hh⟩, rfl, rfl⟩

private def east (D : Finset (Cell m w)) (u : Cell m w) : Finset (Cell m w) :=
  D.filter fun y ↦ y.1 = u.1 ∧ y.2.val = u.2.val + 1

private def west (D : Finset (Cell m w)) (v : Cell m w) : Finset (Cell m w) :=
  D.filter fun y ↦ y.1 = v.1 ∧ y.2.val + 1 = v.2.val

private theorem east_card_le : (east D u).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨_, hx₁, hx₂⟩ := mem_filter.mp hx
  obtain ⟨_, hy₁, hy₂⟩ := mem_filter.mp hy
  exact Prod.ext (hx₁.trans hy₁.symm) (Fin.ext (hx₂.trans hy₂.symm))

private theorem west_card_le : (west D v).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨_, hx₁, hx₂⟩ := mem_filter.mp hx
  obtain ⟨_, hy₁, hy₂⟩ := mem_filter.mp hy
  exact Prod.ext (hx₁.trans hy₁.symm) (Fin.ext (by lia))

private theorem lower_inner_iff (hD : Skew D) (hv : v ∈ D) (hlt : u < v)
    (hc : u.2 = v.2) (hs : Strip (D.erase u)) :
    Extreme (D.erase u) true v ↔ ¬ (west D v).Nonempty := by
  constructor
  · intro he h
    obtain ⟨y, hy⟩ := h
    obtain ⟨hyD, hrow, hcol⟩ := mem_filter.mp hy
    have hneq (z : Cell m w) (hz : z.2 = v.2) : y ≠ z := by
      intro h
      have hh := congrArg (fun c : Cell m w ↦ c.2.val) h
      change y.2.val = z.2.val at hh
      rw [hz] at hh
      lia
    exact hneq v rfl (he.2 y (mem_erase.mpr ⟨hneq u hc, hyD⟩)
      ⟨hrow.le, show y.2.val ≤ v.2.val by lia⟩)
  · intro h
    refine ⟨mem_erase.mpr ⟨hlt.ne.symm, hv⟩, fun y hy hyv ↦ ?_⟩
    obtain ⟨hyu, hyD⟩ := mem_erase.mp hy
    by_contra hyne
    obtain ⟨hrow, hcol⟩ := row_pred hD hv hlt hc hs hyD hyv hyu hyne
    have hcol' : y.2.val < v.2.val := hcol
    obtain ⟨z, hz, hzrow, hzcol⟩ :=
      row_between hD hyD hv hrow (v.2.val - 1) (by lia) (by lia)
    exact h ⟨z, mem_filter.mpr ⟨hz, hzrow.trans hrow, by lia⟩⟩

private theorem upper_outer_iff (hD : Skew D) (hu : u ∈ D) (hv : v ∈ D)
    (hlt : u < v) (hc : u.2 = v.2) (hs : Strip (D.erase u)) :
    Extreme (D.erase v) false u ↔ ¬ (east D u).Nonempty := by
  constructor
  · intro he h
    obtain ⟨y, hy⟩ := h
    obtain ⟨hyD, hrow, hcol⟩ := mem_filter.mp hy
    have hneq (z : Cell m w) (hz : z.2 = u.2) : y ≠ z := by
      intro h
      have hh := congrArg (fun c : Cell m w ↦ c.2.val) h
      change y.2.val = z.2.val at hh
      rw [hz] at hh
      lia
    exact hneq u rfl (he.2 y (mem_erase.mpr ⟨hneq v hc.symm, hyD⟩)
      ⟨hrow.ge, show u.2.val ≤ y.2.val by lia⟩)
  · intro h
    refine ⟨mem_erase.mpr ⟨hlt.ne, hu⟩, fun y hy huy ↦ ?_⟩
    obtain ⟨hyv, hyD⟩ := mem_erase.mp hy
    by_contra hyne
    obtain ⟨hrow, hcol⟩ := row_succ hD hu hv hlt hc hs hyD huy hyne hyv
    have hcol' : u.2.val < y.2.val := hcol
    obtain ⟨z, hz, hzrow, hzcol⟩ :=
      row_between hD hu hyD hrow.symm (u.2.val + 1) (by lia) (by lia)
    exact h ⟨z, mem_filter.mpr ⟨hz, hzrow, hzcol⟩⟩

private theorem seconds_inner (hD : Skew D) (hu : Extreme D true u) (hv : v ∈ D)
    (hlt : u < v) (hc : u.2 = v.2) (hs : Strip (D.erase u)) (y : Cell m w) :
    y ∈ seconds (⟨(true, u), hu⟩ : Corner D) ↔
      y ∈ east D u ∨ y = v ∧ ¬ (west D v).Nonempty := by
  classical
  constructor
  · intro hm
    obtain ⟨hy, hnew, hold, _⟩ := mem_filter.mp hm
    obtain ⟨hyu, hyD⟩ := mem_erase.mp hy
    by_cases hyv : y = v
    · exact Or.inr ⟨hyv, (lower_inner_iff hD hv hlt hc hs).mp (hyv ▸ hnew)⟩
    · have huy : u ≤ y := by
        by_contra hn
        refine hold ⟨hyD, fun z hz hzy ↦ hnew.2 z (mem_erase.mpr ⟨?_, hz⟩) hzy⟩
        intro h
        change z = u at h
        exact hn (h ▸ hzy)
      obtain ⟨hrow, hltcol⟩ := row_succ hD hu.1 hv hlt hc hs hyD huy hyu hyv
      have hcol : u.2.val < y.2.val := hltcol
      refine Or.inl (mem_filter.mpr ⟨hyD, hrow, ?_⟩)
      obtain ⟨z, hz, hzrow, hzcol⟩ :=
        row_between hD hu.1 hyD hrow.symm (u.2.val + 1) (by lia) (by lia)
      have hzu : z ≠ u := fun h ↦ by
        have h' := congrArg (fun c : Cell m w ↦ c.2.val) h
        change z.2.val = u.2.val at h'
        lia
      have he := hnew.2 z (mem_erase.mpr ⟨hzu, hz⟩)
        ⟨(hzrow.trans hrow.symm).le, show z.2.val ≤ y.2.val by lia⟩
      exact he ▸ hzcol
  · rintro (he | ⟨rfl, hw⟩)
    · obtain ⟨hyD, hrow, hcol⟩ := mem_filter.mp he
      have hnc : y.2 ≠ u.2 := by
        intro h
        have h' := congrArg Fin.val h
        lia
      have hyu : y ≠ u := fun h ↦ hnc (congrArg Prod.snd h)
      have hy : y ∈ D.erase u := mem_erase.mpr ⟨hyu, hyD⟩
      have hnew : Extreme (D.erase u) true y := by
        refine ⟨hy, fun z hz hzy ↦ ?_⟩
        by_cases hc' : z.2 = y.2
        · exact unique_column hs (mem_erase.mp hz).2 hyD hc' (hc'.trans_ne hnc)
        · have hzcol : z.2 < y.2 := lt_of_le_of_ne hzy.2 hc'
          have hzcol' : z.2.val < y.2.val := hzcol
          have hzu : z ≤ u :=
            ⟨hzy.1.trans hrow.le, show z.2.val ≤ u.2.val by lia⟩
          exact ((mem_erase.mp hz).1 (hu.2 z (mem_erase.mp hz).2 hzu)).elim
      have hold : ¬ Extreme D true y := fun h ↦ hyu.symm
        (h.2 u hu.1 ⟨hrow.ge, show u.2.val ≤ y.2.val by lia⟩)
      exact mem_filter.mpr ⟨hy, hnew, hold, strip_subset hs (erase_subset y _)⟩
    · have hnew := (lower_inner_iff hD hv hlt hc hs).mpr hw
      exact mem_filter.mpr ⟨hnew.1, hnew, fun h ↦ hlt.ne (h.2 u hu.1 hlt.le),
        strip_subset hs (erase_subset _ _)⟩

private theorem seconds_outer (hD : Skew D) (hu : u ∈ D) (hv : Extreme D false v)
    (hlt : u < v) (hc : u.2 = v.2) (hs : Strip (D.erase u)) (y : Cell m w) :
    y ∈ seconds (⟨(false, v), hv⟩ : Corner D) ↔
      y ∈ west D v ∨ y = u ∧ ¬ (east D u).Nonempty := by
  classical
  have hs' := strip_erase_other hv.1 hlt.ne hc hs
  constructor
  · intro hm
    obtain ⟨hy, hnew, hold, _⟩ := mem_filter.mp hm
    obtain ⟨hyv, hyD⟩ := mem_erase.mp hy
    by_cases hyu : y = u
    · exact Or.inr ⟨hyu, (upper_outer_iff hD hu hv.1 hlt hc hs).mp (hyu ▸ hnew)⟩
    · have hyv' : y ≤ v := by
        by_contra hn
        refine hold ⟨hyD, fun z hz hyz ↦ hnew.2 z (mem_erase.mpr ⟨?_, hz⟩) hyz⟩
        intro h
        change z = v at h
        exact hn (h ▸ hyz)
      obtain ⟨hrow, hltcol⟩ := row_pred hD hv.1 hlt hc hs hyD hyv' hyu hyv
      have hcol : y.2.val < v.2.val := hltcol
      refine Or.inl (mem_filter.mpr ⟨hyD, hrow, ?_⟩)
      obtain ⟨z, hz, hzrow, hzcol⟩ :=
        row_between hD hyD hv.1 hrow (v.2.val - 1) (by lia) (by lia)
      have hzv : z ≠ v := fun h ↦ by
        have h' := congrArg (fun c : Cell m w ↦ c.2.val) h
        change z.2.val = v.2.val at h'
        lia
      have he := hnew.2 z (mem_erase.mpr ⟨hzv, hz⟩)
        ⟨hzrow.ge, show y.2.val ≤ z.2.val by lia⟩
      rw [← he]
      lia
  · rintro (he | ⟨rfl, hw⟩)
    · obtain ⟨hyD, hrow, hcol⟩ := mem_filter.mp he
      have hnc : y.2 ≠ u.2 := by
        intro h
        have h' := congrArg Fin.val (h.trans hc)
        lia
      have hyv : y ≠ v := fun h ↦ hnc ((congrArg Prod.snd h).trans hc.symm)
      have hy : y ∈ D.erase v := mem_erase.mpr ⟨hyv, hyD⟩
      have hnew : Extreme (D.erase v) false y := by
        refine ⟨hy, fun z hz hyz ↦ ?_⟩
        by_cases hc' : z.2 = y.2
        · exact unique_column hs (mem_erase.mp hz).2 hyD hc' (hc'.trans_ne hnc)
        · have hzcol : y.2 < z.2 := lt_of_le_of_ne hyz.2 (fun h ↦ hc' h.symm)
          have hzcol' : y.2.val < z.2.val := hzcol
          have hvz : v ≤ z :=
            ⟨hrow.ge.trans hyz.1, show v.2.val ≤ z.2.val by lia⟩
          exact ((mem_erase.mp hz).1 (hv.2 z (mem_erase.mp hz).2 hvz)).elim
      have hold : ¬ Extreme D false y := fun h ↦ hyv.symm
        (h.2 v hv.1 ⟨hrow.le, show y.2.val ≤ v.2.val by lia⟩)
      exact mem_filter.mpr ⟨hy, hnew, hold, strip_subset hs' (erase_subset y _)⟩
    · have hnew := (upper_outer_iff hD hu hv.1 hlt hc hs).mpr hw
      exact mem_filter.mpr ⟨hnew.1, hnew, fun h ↦ hlt.ne.symm (h.2 v hv.1 hlt.le),
        strip_subset hs' (erase_subset _ _)⟩

private theorem card_optional {α : Type*} {A B C : Finset α} {x : α}
    (hx : x ∉ A) (hB : B.card ≤ 1)
    (h : ∀ y, y ∈ C ↔ y ∈ A ∨ y = x ∧ ¬ B.Nonempty) :
    C.card + B.card = A.card + 1 := by
  classical
  by_cases hb : B.Nonempty
  · have hc : C = A := by
      ext y
      simp only [h, hb, not_true_eq_false, and_false, or_false]
    have hn : 0 < B.card := card_pos.mpr hb
    rw [hc]
    lia
  · have hc : C = insert x A := by
      ext y
      rw [h, mem_insert, or_comm]
      simp only [hb, not_false_eq_true, and_true]
    have hn : B.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hb)
    rw [hc, card_insert_of_notMem hx, hn, add_zero]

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

private theorem erase_erase_comm (D : Finset (Cell m w)) (x y : Cell m w) :
    (D.erase x).erase y = (D.erase y).erase x := by
  ext z
  simp only [mem_erase, and_left_comm]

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
        rw [erase_erase_comm D q.val.2 p.val.2]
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
  obtain ⟨hu', hv'⟩ := inner_outer hD hu hv hlt hc hs
  let p : Corner D := ⟨(true, u), hu'⟩
  let q : Corner D := ⟨(false, v), hv'⟩
  have hpu (r : Corner D) (hr : r.val.2 = u) : r = p := corner_at_upper hu' hv hlt r hr
  have hpv (r : Corner D) (hr : r.val.2 = v) : r = q := corner_at_lower hu hv' hlt r hr
  have hdiag : oneMatrix D (some p) (some p) + oneMatrix D (some q) (some q) = 2 := by
    have he : v ∉ east D u := by
      intro h
      have hh := (mem_filter.mp h).2.2
      rw [← hc] at hh
      lia
    have hw : u ∉ west D v := by
      intro h
      have hh := (mem_filter.mp h).2.2
      rw [hc] at hh
      lia
    have h₁ := card_optional he west_card_le (seconds_inner hD hu' hv hlt hc hs)
    have h₂ := card_optional hw east_card_le (seconds_outer hD hu hv' hlt hc hs)
    have hsum : (seconds p).card + (seconds q).card = 2 := by
      change (seconds p).card + (west D v).card = (east D u).card + 1 at h₁
      change (seconds q).card + (east D u).card = (west D v).card + 1 at h₂
      lia
    rw [matrix_diag, matrix_diag]
    exact_mod_cast hsum
  have hrowP := matrix_row_one p hs hpu
  have hrowQ := matrix_row_one q (strip_erase_other hv hlt.ne hc hs) hpv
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
  have hkeep (i : OneIndex D) (hip : i ≠ some p) (hiq : i ≠ some q)
      {S : Finset (Cell m w)} (hS : u ∈ S ∧ v ∈ S) :
      u ∈ omitCell i S ∧ v ∈ omitCell i S := by
    cases i with
    | none => exact hS
    | some r =>
      exact ⟨mem_erase.mpr ⟨fun h ↦ hip (congrArg some (hpu r h.symm)), hS.1⟩,
        mem_erase.mpr ⟨fun h ↦ hiq (congrArg some (hpv r h.symm)), hS.2⟩⟩
  have hout (i j : OneIndex D) (hip : i ≠ some p) (hiq : i ≠ some q)
      (hjp : j ≠ some p) (hjq : j ≠ some q) : oneMatrix D i j = 0 := by
    have hm := hkeep i hip hiq (hkeep j hjp hjq ⟨hu, hv⟩)
    have hno : ¬ Strip (omitCell i (omitCell j D)) := fun h ↦
      hlt.ne (h u hm.1 v hm.2 hc)
    cases i with
    | none =>
      cases j with
      | none => rw [oneMatrix_none_none, ite_eq_right (show ¬ Strip D from hno)]
      | some s =>
        rw [oneMatrix_none_some, ite_eq_right (show ¬ Strip (D.erase s.val.2) from hno)]
    | some r =>
      cases j with
      | none =>
        rw [oneMatrix_some_none, ite_eq_right (show ¬ Strip (D.erase r.val.2) from hno)]
      | some s =>
        by_cases hr : r = s
        · subst s
          have he := other_seconds_empty hu' hv' hlt hc r
            (fun h ↦ hip (congrArg some (hpu r h))) (fun h ↦ hiq (congrArg some (hpv r h)))
          simp only [matrix_diag, he, card_empty, Nat.cast_zero]
        · have hn : ¬ (r.val.2 ≠ s.val.2 ∧ Strip ((D.erase r.val.2).erase s.val.2)) := by
            intro hh
            apply hno
            change Strip ((D.erase s.val.2).erase r.val.2)
            rw [erase_erase_comm]
            exact hh.2
          rw [matrix_offdiag r s hr, ite_eq_right hn]
  exact reverse_cauchy_schwarz_two_special _ (some p) (some q) hdiag hmeet hout

end FlaggedSkewSchur
