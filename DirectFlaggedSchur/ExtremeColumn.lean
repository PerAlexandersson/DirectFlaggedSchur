/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Retention
import Mathlib.Data.Finset.Max
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Prod.Lex.Basic

/-! # Corners of maximal column height -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w : ℕ} {S : Finset (Cell m w)}

private theorem height_le_of_move {j k : Fin w}
    (h : ∀ z ∈ S, z.2 = j → (z.1, k) ∈ S) : height S j ≤ height S k := by
  unfold height
  apply card_le_card_of_injOn (fun z : Cell m w ↦ (z.1, k))
  · intro z hz
    obtain ⟨hzS, hc⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨h z hzS hc, rfl⟩
  · intro x hx y hy hxy
    exact Prod.ext (Prod.mk.inj hxy).1
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

private theorem exists_cell_max_height {β : Type*} [LinearOrder β]
    (hne : S.Nonempty) (key : Cell m w → β) :
    ∃ x ∈ S, (∀ j, height S j ≤ height S x.2) ∧
      ∀ y ∈ S, height S y.2 = height S x.2 → key y ≤ key x := by
  obtain ⟨x, hx, hmax⟩ :=
    S.exists_max_image (fun x ↦ toLex (height S x.2, key x)) hne
  have hcmp (y : Cell m w) (hy : y ∈ S) :
      height S y.2 < height S x.2 ∨ height S y.2 = height S x.2 ∧ key y ≤ key x :=
    Prod.Lex.toLex_le_toLex.mp (hmax y hy)
  refine ⟨x, hx, ?_, ?_⟩
  · intro j
    by_contra hn
    have hpos : 0 < height S j := (Nat.zero_le _).trans_lt (lt_of_not_ge hn)
    obtain ⟨y, hy⟩ := card_pos.mp hpos
    obtain ⟨hyS, hyj⟩ := mem_filter.mp hy
    exact hn (hyj ▸ (hcmp y hyS).elim (fun h ↦ h.le) (fun h ↦ h.1.le))
  · intro y hy he
    exact ((hcmp y hy).resolve_left (fun h ↦ h.ne he)).2

/-- The bottom cell in the rightmost tallest column is an outer corner. -/
theorem exists_tall_outer (hS : Skew S) (hne : S.Nonempty) :
    ∃ x, Extreme S false x ∧ ∀ j, height S j ≤ height S x.2 := by
  obtain ⟨x, hx, htall, hmax⟩ := exists_cell_max_height hne (fun x ↦ toLex (x.2, x.1))
  have hrow (z : Cell m w) (hz : z ∈ S) (hc : z.2 = x.2) : z.1 ≤ x.1 :=
    ((Prod.Lex.toLex_le_toLex.mp (hmax z hz (congrArg (height S) hc))).resolve_left
      (fun hh ↦ hh.ne hc)).2
  refine ⟨x, ⟨hx, ?_⟩, htall⟩
  intro y hy hxy
  change x ≤ y at hxy
  by_cases hc : y.2 = x.2
  · exact Prod.ext (le_antisymm (hrow y hy hc) hxy.1) hc
  have hmove : height S x.2 ≤ height S y.2 := by
    apply height_le_of_move
    intro z hz hzc
    exact hS z hz y hy (z.1, y.2) ⟨le_rfl, hzc.trans_le hxy.2⟩
      ⟨(hrow z hz hzc).trans hxy.1, le_rfl⟩
  have hcol : y.2 ≤ x.2 :=
    Prod.Lex.monotone_fst _ _ (hmax y hy (le_antisymm (htall _) hmove))
  exact (hc (le_antisymm hcol hxy.2)).elim

/-- The top cell in the leftmost tallest column is an inner corner. -/
theorem exists_tall_inner (hS : Skew S) (hne : S.Nonempty) :
    ∃ x, Extreme S true x ∧ ∀ j, height S j ≤ height S x.2 := by
  obtain ⟨x, hx, htall, hmax⟩ :=
    exists_cell_max_height hne (fun x ↦ toLex (x.2.rev, x.1.rev))
  have hrow (z : Cell m w) (hz : z ∈ S) (hc : z.2 = x.2) : x.1 ≤ z.1 :=
    Fin.rev_le_rev.mp
      (((Prod.Lex.toLex_le_toLex.mp (hmax z hz (congrArg (height S) hc))).resolve_left
        (fun hh ↦ hh.ne (congrArg Fin.rev hc))).2)
  refine ⟨x, ⟨hx, ?_⟩, htall⟩
  intro y hy hyx
  change y ≤ x at hyx
  by_cases hc : y.2 = x.2
  · exact Prod.ext (le_antisymm hyx.1 (hrow y hy hc)) hc
  have hmove : height S x.2 ≤ height S y.2 := by
    apply height_le_of_move
    intro z hz hzc
    exact hS y hy z hz (z.1, y.2) ⟨hyx.1.trans (hrow z hz hzc), le_rfl⟩
      ⟨le_rfl, hyx.2.trans_eq hzc.symm⟩
  have hcol : y.2.rev ≤ x.2.rev :=
    Prod.Lex.monotone_fst _ _ (hmax y hy (le_antisymm (htall _) hmove))
  exact (hc (le_antisymm hyx.2 (Fin.rev_le_rev.mp hcol))).elim

end FlaggedSkewSchur
