/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Incidence

/-! # The cell added between adjacent retained ranks -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)} {γ : Fin (n + 1) → ℕ} {r : ℕ}
variable (s : ↥(cutRank D γ r)) (t : ↥(cutRank D γ (r + 1))) (h : s.val ⊆ t.val)

include h in
private theorem stepCell_exists : ∃ x : Cell m w, t.val \ s.val = {x} := by
  apply card_eq_one.mp
  rw [card_sdiff_of_subset h, (mem_cutRank.mp s.property).2, (mem_cutRank.mp t.property).2]
  lia

/-- Adjacent retained prefixes differ by this single cell. -/
noncomputable def stepCell (s : ↥(cutRank D γ r)) (t : ↥(cutRank D γ (r + 1)))
    (h : s.val ⊆ t.val) : Cell m w :=
  (stepCell_exists s t h).choose

private theorem sdiff_eq_stepCell : t.val \ s.val = {stepCell s t h} :=
  (stepCell_exists s t h).choose_spec

private theorem stepCell_mem_sdiff : stepCell s t h ∈ t.val \ s.val := by
  rw [sdiff_eq_stepCell s t h]
  exact mem_singleton_self _

theorem stepCell_mem : stepCell s t h ∈ t.val :=
  (mem_sdiff.mp (stepCell_mem_sdiff s t h)).1

theorem stepCell_notMem : stepCell s t h ∉ s.val :=
  (mem_sdiff.mp (stepCell_mem_sdiff s t h)).2

theorem stepCell_unique {x : Cell m w} (hx : x ∈ t.val) (ht : x ∉ s.val) :
    x = stepCell s t h := by
  have hz : x ∈ t.val \ s.val := mem_sdiff.mpr ⟨hx, ht⟩
  rw [sdiff_eq_stepCell s t h] at hz
  exact mem_singleton.mp hz

theorem erase_stepCell : t.val.erase (stepCell s t h) = s.val := by
  ext x
  rw [mem_erase]
  constructor
  · rintro ⟨hn, hx⟩
    by_contra ht
    exact hn (stepCell_unique s t h hx ht)
  · intro hx
    exact ⟨fun he ↦ stepCell_notMem s t h (he ▸ hx), h hx⟩

theorem insert_stepCell : insert (stepCell s t h) s.val = t.val := by
  calc
    insert (stepCell s t h) s.val = insert (stepCell s t h) (t.val.erase (stepCell s t h)) :=
      congrArg (insert (stepCell s t h)) (erase_stepCell s t h).symm
    _ = t.val := insert_erase (stepCell_mem s t h)

theorem stepCell_outer : Extreme t.val false (stepCell s t h) := by
  have hs := (mem_cutRank.mp s.property).1.1
  have ht := (mem_cutRank.mp t.property).1.1
  refine ⟨stepCell_mem s t h, fun y hy hxy ↦ stepCell_unique s t h hy ?_⟩
  intro hy'
  exact stepCell_notMem s t h (hs.2 _ (ht.1 (stepCell_mem s t h)) y hy' hxy)

theorem stepCell_inner : Extreme (D \ s.val) true (stepCell s t h) := by
  have ht := (mem_cutRank.mp t.property).1.1
  refine ⟨mem_sdiff.mpr ⟨ht.1 (stepCell_mem s t h), stepCell_notMem s t h⟩, ?_⟩
  intro y hy hyx
  obtain ⟨hyD, hyS⟩ := mem_sdiff.mp hy
  exact stepCell_unique s t h (ht.2 y hyD _ (stepCell_mem s t h) hyx) hyS

end FlaggedSkewSchur
