/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Collision
import DirectFlaggedSchur.StripLetter
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The one-letter bound for a single doubled column -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w : ℕ} {D : Finset (Cell m w)} {u v : Cell m w}

-- Deleting an opposite corner cannot expose a new corner of our kind.
private theorem extreme_erase_iff {S : Finset (Cell m w)} (hS : S ⊆ D)
    {i : Bool} (q : Corner D) (hd : i ≠ q.val.1) {x : Cell m w} (hx : x ≠ q.val.2) :
    Extreme (S.erase q.val.2) i x ↔ Extreme S i x := by
  constructor
  · rintro ⟨hm, he⟩
    refine ⟨mem_of_mem_erase hm, fun y hy h ↦ he y (mem_erase.mpr ⟨?_, hy⟩) h⟩
    rintro rfl
    exact hx (q.property.2 x (hS (mem_of_mem_erase hm)) ((Before.flip hd _ _).mpr h))
  · exact fun h ↦ ⟨mem_erase.mpr ⟨hx, h.1⟩, fun y hy ↦ h.2 y (mem_of_mem_erase hy)⟩

/-- At one end of the doubled column we can extend a horizontal domino
exactly when the other end cannot start a vertical domino. -/
theorem paired_seconds (hD : Skew D) (p q : Corner D) (hd : p.val.1 ≠ q.val.1)
    (hne : p.val.2 ≠ q.val.2) (hc : p.val.2.2 = q.val.2.2)
    (hs : Strip (D.erase p.val.2)) (ht : Strip (D.erase q.val.2)) :
    ((seconds p).erase q.val.2).card + (if p.val.2 ∈ seconds q then 1 else 0) = 1 := by
  classical
  let r : Corner (D.erase q.val.2) :=
    ⟨p.val, (extreme_erase_iff (Subset.refl D) q hd hne).mpr p.property⟩
  have horizontal : (seconds p).erase q.val.2 = seconds r := by
    ext x
    by_cases hx : x = q.val.2
    · simp [hx, mem_seconds, r]
    simp only [mem_erase, mem_seconds, r, hs.erase x, (ht.erase p.val.2).erase x, and_true]
    rw [erase_right_comm, extreme_erase_iff (erase_subset _ D) q hd hx,
      extreme_erase_iff (Subset.refl D) q hd hx]
    simp [hx]
  have vertical : p.val.2 ∈ seconds q ↔ Extreme (D.erase q.val.2) q.val.1 p.val.2 := by
    have hm := mem_erase.mpr (And.intro hne p.property.1)
    have hn : ¬ Extreme D q.val.1 p.val.2 := fun h ↦
      hne (extreme_same _ h q.property hc)
    simp [mem_seconds, hm, hn, ht.erase p.val.2]
  rw [horizontal, if_congr vertical rfl rfl]
  exact strip_domino (hD.erase_extreme q.property) ht r hd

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
    have hstrip := hs.erase q.val.2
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
  have hu' := Extreme.of_pair hD hu hv (i := true) hlt.le hlt.ne hc hs
  have hv' := Extreme.of_pair hD hv hu (i := false) hlt.le hlt.ne.symm hc.symm ht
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
