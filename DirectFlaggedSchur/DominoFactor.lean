/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.SideRequests

/-! # Cut factors after deleting outer marks -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D t : Finset (Cell m w)} {q : Factors m w}

private theorem cut_cell_pos (hq : Admissible D (n + 1) q) (hn : 0 < n)
    {x : Cell m w} (hx : x ∈ D) : 0 < q n x :=
  (hq n (mem_Ico.mpr ⟨hn, Nat.lt_succ_self n⟩)).1 x hx

/-- Erasing a cell removes its factor from the cut weight. -/
theorem cutFactor_erase (hq : Admissible D (n + 1) q) (ht : t ⊆ D) (hn : 0 < n)
    {x : Cell m w} (hx : x ∈ t) :
    cutFactor n q (t.erase x) = cutFactor n q t * (q n x)⁻¹ := by
  have hprod : cutFactor n q (t.erase x) * q n x = cutFactor n q t :=
    Finset.prod_erase_mul t (q n) hx
  rw [← hprod]
  exact (mul_inv_cancel_right₀ (cut_cell_pos hq hn (ht hx)).ne' _).symm

/-- Erasing two distinct cells removes both factors from the cut weight. -/
theorem cutFactor_erase_erase (hq : Admissible D (n + 1) q) (ht : t ⊆ D) (hn : 0 < n)
    {x y : Cell m w} (hx : x ∈ t) (hy : y ∈ t.erase x) :
    cutFactor n q ((t.erase x).erase y) =
      (q n x)⁻¹ * cutFactor n q t * (q n y)⁻¹ := by
  rw [cutFactor_erase hq ((erase_subset x t).trans ht) hn hy, cutFactor_erase hq ht hn hx]
  ac_rfl

/-- A newly exposed outer corner is northwest of the outer corner erased. -/
theorem newlyExposed_le_outer {p : Corner t} (hp : p.val.1 = false)
    {y : Cell m w} (hy : y ∈ newlyExposed p) : y ≤ p.val.2 := by
  classical
  obtain ⟨hyMem, hyExt, hyNot⟩ := mem_filter.mp hy
  by_contra hn
  apply hyNot
  refine ⟨mem_of_mem_erase hyMem, ?_⟩
  intro z hz hzy
  refine hyExt.2 z (mem_erase.mpr ⟨?_, hz⟩) hzy
  rintro rfl
  exact hn (by simpa [hp] using hzy)

/-- For a repeated outer mark, the newly exposed cell's inverse factor is
at most that of the original outer cell. -/
theorem cutFactor_erase_newlyExposed_le (hq : Admissible D (n + 1) q)
    (ht : t ⊆ D) (hn : 0 < n) {p : Corner t} (hp : p.val.1 = false)
    {y : Cell m w} (hy : y ∈ newlyExposed p) :
    cutFactor n q ((t.erase p.val.2).erase y) ≤
      (q n p.val.2)⁻¹ * cutFactor n q t * (q n p.val.2)⁻¹ := by
  classical
  have hye : y ∈ t.erase p.val.2 := (mem_filter.mp hy).1
  have hx : p.val.2 ∈ D := ht p.property.1
  have hyD : y ∈ D := ht (mem_of_mem_erase hye)
  have hpos := cut_cell_pos hq hn hx
  have hle : q n p.val.2 ≤ q n y :=
    (hq n (mem_Ico.mpr ⟨hn, Nat.lt_succ_self n⟩)).2 hyD hx (newlyExposed_le_outer hp hy)
  rw [cutFactor_erase_erase hq ht hn p.property.1 hye]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos hle)
    (mul_nonneg (inv_nonneg.mpr hpos.le) (cutFactor_pos hq ht hn).le)

end FlaggedSkewSchur
