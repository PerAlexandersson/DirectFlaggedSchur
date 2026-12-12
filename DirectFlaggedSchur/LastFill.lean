/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Prefix
import Mathlib.Data.Fin.SuccPred

/-! # Semistandard fillings at the last-letter cut -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D S : Finset (Cell m w)}

/-- In a skew diagram, the row and column inequalities compare every
pair of comparable cells. -/
theorem Semistandard.mono {T : S → Fin n} (h : Semistandard T) (hS : Skew S) :
    Monotone T := by
  intro x y hxy
  change x.val ≤ y.val at hxy
  by_cases hr : x.val.1 = y.val.1
  · exact (h x y).1 hr hxy.2
  · let z : Cell m w := (x.val.1, y.val.2)
    have hz : z ∈ S := hS x.val x.property y.val y.property z
      ⟨le_rfl, hxy.2⟩ ⟨hxy.1, le_rfl⟩
    let p : S := ⟨z, hz⟩
    exact ((h x p).1 rfl hxy.2).trans ((h p y).2 rfl (lt_of_le_of_ne hxy.1 hr)).le

private theorem joinLast_mem (T : S → Fin n) (x : D) (hx : x.val ∈ S) :
    joinLast D T x = (T ⟨x.val, hx⟩).castSucc := by
  rw [joinLast, dite_eq_left hx]

private theorem joinLast_notMem (T : S → Fin n) (x : D) (hx : x.val ∉ S) :
    joinLast D T x = Fin.last n := by
  rw [joinLast, dite_eq_right hx]

/-- A semistandard filling extends by the last letter precisely over a
horizontal strip outside a prefix. -/
theorem semistandard_joinLast_iff (hD : Skew D) (hs : S ⊆ D) (T : S → Fin n) :
    Semistandard (joinLast D T) ↔ Prefix D S ∧ Strip (D \ S) ∧ Semistandard T := by
  constructor
  · intro h
    have hm := h.mono hD
    have hp : Prefix D S := by
      refine ⟨hs, fun x hx y hy hxy ↦ ?_⟩
      by_contra hxS
      have hh := hm (show (⟨x, hx⟩ : D) ≤ ⟨y, hs hy⟩ from hxy)
      rw [joinLast_notMem T ⟨x, hx⟩ hxS, joinLast_mem T ⟨y, hs hy⟩ hy] at hh
      exact (Fin.castSucc_lt_last _).not_ge hh
    have hstrip : Strip (D \ S) := by
      have hno (x y : Cell m w) (hx : x ∈ D \ S) (hy : y ∈ D \ S)
          (hc : x.2 = y.2) (hr : x.1 < y.1) : False := by
        obtain ⟨hxD, hxS⟩ := mem_sdiff.mp hx
        obtain ⟨hyD, hyS⟩ := mem_sdiff.mp hy
        have hlt := (h ⟨x, hxD⟩ ⟨y, hyD⟩).2 hc hr
        rw [joinLast_notMem T ⟨x, hxD⟩ hxS, joinLast_notMem T ⟨y, hyD⟩ hyS] at hlt
        exact (lt_irrefl _) hlt
      intro x hx y hy hc
      by_contra hne
      rcases lt_or_gt_of_ne (fun he ↦ hne (Prod.ext he hc)) with hr | hr
      · exact hno x y hx hy hc hr
      · exact hno y x hy hx hc.symm hr
    refine ⟨hp, hstrip, fun x y ↦ ?_⟩
    have hh := h ⟨x.val, hs x.property⟩ ⟨y.val, hs y.property⟩
    rw [joinLast_mem T (⟨x.val, hs x.property⟩ : D) x.property,
      joinLast_mem T (⟨y.val, hs y.property⟩ : D) y.property] at hh
    exact hh
  · rintro ⟨hp, hstrip, hT⟩ x y
    by_cases hx : x.val ∈ S
    · by_cases hy : y.val ∈ S
      · rw [joinLast_mem T x hx, joinLast_mem T y hy]
        exact hT ⟨x.val, hx⟩ ⟨y.val, hy⟩
      · rw [joinLast_mem T x hx, joinLast_notMem T y hy]
        exact ⟨fun _ _ ↦ (Fin.castSucc_lt_last _).le, fun _ _ ↦ Fin.castSucc_lt_last _⟩
    · by_cases hy : y.val ∈ S
      · constructor
        · intro hr hc
          exact (hx (hp.2 x.val x.property y.val hy ⟨hr.le, hc⟩)).elim
        · intro hc hr
          exact (hx (hp.2 x.val x.property y.val hy ⟨hr.le, hc.le⟩)).elim
      · rw [joinLast_notMem T x hx, joinLast_notMem T y hy]
        refine ⟨fun _ _ ↦ le_rfl, fun hc hr ↦ ?_⟩
        have he := hstrip x.val (mem_sdiff.mpr ⟨x.property, hx⟩)
          y.val (mem_sdiff.mpr ⟨y.property, hy⟩) hc
        exact (hr.ne (congrArg Prod.fst he)).elim

end FlaggedSkewSchur
