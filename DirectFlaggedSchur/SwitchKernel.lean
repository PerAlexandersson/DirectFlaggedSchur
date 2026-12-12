/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.CornerKernel

/-! # The diagonal and off-diagonal entries of a corner row -/

public section

namespace FlaggedSkewSchur.CornerRow

open Finset

variable {m w : ℕ} {D : Finset (Cell m w)} {S M : Type} [Fintype S]
  {B : S → M → ℝ} {e : M → ℝ} {l : S → ℝ} {τ : S → Equiv.Perm M}
  {i : M} {p : Corner D} {F : Cell m w → ℝ} {cell : M → Cell m w → Prop}

private theorem sum_over (R : CornerRow B e l τ i p F cell) (j : M)
    (T : Finset (Cell m w))
    (hsub : ∀ s ∈ R.C, τ s i = j → R.y s ∈ T)
    (hsurj : ∀ z ∈ T, F z ≠ 0 → ∃ s ∈ R.C, τ s i = j ∧ R.y s = z) :
    switchMatrix B e l τ i j = ∑ z ∈ T, F z := by
  classical
  let A := R.C.filter fun s ↦ τ s i = j
  have ha : A.image R.y ⊆ T := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
    exact hsub s (mem_filter.mp hs).1 (mem_filter.mp hs).2
  calc
    _ = ∑ s ∈ R.C, if τ s i = j then l s * (B s i * e i) else 0 := by
      simp only [switchMatrix, Matrix.of_apply]
      exact (sum_subset (subset_univ R.C) fun s _ hs ↦ by simp [R.outside s hs]).symm
    _ = ∑ s ∈ A, F (R.y s) := by
      rw [← sum_filter]
      exact sum_congr rfl fun s hs ↦ R.weight s (mem_filter.mp hs).1
    _ = ∑ z ∈ A.image R.y, F z :=
      (sum_image (R.inj.mono (show (A : Set S) ⊆ ↑R.C from
        fun _ hs ↦ (mem_filter.mp hs).1))).symm
    _ = _ := by
      apply sum_subset ha
      intro z hz hn
      by_contra hf
      obtain ⟨s, hs, he, rfl⟩ := hsurj z hz hf
      exact hn (mem_image.mpr ⟨s, mem_filter.mpr ⟨hs, he⟩, rfl⟩)

/-- Fixed chains account exactly for newly exposed corners of nonzero mass. -/
theorem diagonal (R : CornerRow B e l τ i p F cell) :
    switchMatrix B e l τ i i = ∑ z ∈ newlyExposed p, F z := by
  classical
  refine R.sum_over i _ ?_ ?_
  · intro s hs he
    have h := R.extreme s hs
    exact mem_filter.mpr ⟨h.1, h, (R.fixed s hs).mp he⟩
  · intro z hz hf
    obtain ⟨_, he, hn⟩ := mem_filter.mp hz
    obtain ⟨s, hs, rfl⟩ := R.cover z he hf
    exact ⟨s, hs, (R.fixed s hs).mpr hn, rfl⟩

/-- Distinct corners give a single possible second deletion. -/
theorem offDiagonal (R : CornerRow B e l τ i p F cell) {j : M} (hij : i ≠ j)
    (r : Corner D) (hc : cell j r.val.2) (hb : r.val.1 = p.val.1)
    (hne : r.val.2 ≠ p.val.2) : switchMatrix B e l τ i j = F r.val.2 := by
  have he : Extreme (D.erase p.val.2) p.val.1 r.val.2 := by
    rw [← hb]
    exact ⟨mem_erase.mpr ⟨hne, r.property.1⟩,
      fun z hz ↦ r.property.2 z (mem_of_mem_erase hz)⟩
  rw [← sum_singleton (f := F)]
  refine R.sum_over j _ ?_ ?_
  · exact fun s hs h ↦ mem_singleton.mpr ((R.off j hij _ hc s hs).mp h)
  · intro z hz hf
    obtain rfl := mem_singleton.mp hz
    obtain ⟨s, hs, h⟩ := R.cover _ he hf
    exact ⟨s, hs, (R.off j hij _ hc s hs).mpr h, h⟩

end FlaggedSkewSchur.CornerRow
