/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Data.Finset.Image
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Monotone

/-! # Exchange for the letters of a column -/

public section

namespace FlaggedSkewSchur

open Finset

variable {m n : ℕ}

/-- The letters in `A` can fill the rows of a column in increasing order and within their flags. -/
@[expose] def ColumnFits (I : Finset (Fin m)) (a b : Fin m → ℕ) (A : Finset (Fin n)) : Prop :=
  ∃ f : Fin m → Fin n, StrictMonoOn f (I : Set (Fin m)) ∧
    (∀ r ∈ I, a r ≤ (f r).val + 1 ∧ (f r).val + 1 ≤ b r) ∧ A = I.image f

section Orders

variable {ρ α : Type*} [LinearOrder ρ] [DecidableEq α] [LinearOrder α]

-- Take the last row s with f s < g s. If g s occurred in the first
-- column, its row would be a later row with the same inequality.
private theorem last_gap {I : Finset ρ} {f g : ρ → α}
    (hf : StrictMonoOn f (I : Set ρ)) (hg : StrictMonoOn g (I : Set ρ))
    {r : ρ} (hr : r ∈ I) (h : f r < g r) :
    ∃ s ∈ I, f r < g s ∧ g s ∉ I.image f := by
  let R := I.filter fun s ↦ f s < g s
  have hrR : r ∈ R := mem_filter.mpr ⟨hr, h⟩
  obtain ⟨s, hs, hmax⟩ := R.exists_max_image id ⟨r, hrR⟩
  obtain ⟨hsI, hsg⟩ := mem_filter.mp hs
  refine ⟨s, hsI, h.trans_le (hg.monotoneOn hr hsI (hmax r hrR)), ?_⟩
  intro hm
  obtain ⟨t, ht, he⟩ := mem_image.mp hm
  have hst := (hf.lt_iff_lt hsI ht).mp (hsg.trans_eq he.symm)
  exact hst.not_ge (hmax t (mem_filter.mpr ⟨ht, he.trans_lt (hg hsI ht hst)⟩))

/-- Exchange upward by shifting a consecutive set of letters to their successors. -/
private theorem exchange_up (I : Finset ρ) (f g : ρ → α)
    (hf : StrictMonoOn f (I : Set ρ)) (hg : StrictMonoOn g (I : Set ρ))
    {r : ρ} (hr : r ∈ I) (h : f r < g r) :
    ∃ j ∈ I.image g, j ∉ I.image f ∧
      ∃ k : ρ → α, StrictMonoOn k (I : Set ρ) ∧
        (∀ s ∈ I, k s = f s ∨ f s ≤ k s ∧ k s ≤ g s) ∧
        I.image k = insert j ((I.image f).erase (f r)) := by
  let J := (I.image g).filter fun j ↦ f r < j ∧ j ∉ I.image f
  have hJ : J.Nonempty := by
    obtain ⟨s, hs, hsg, hn⟩ := last_gap hf hg hr h
    exact ⟨g s, mem_filter.mpr ⟨mem_image_of_mem g hs, hsg, hn⟩⟩
  let j := J.min' hJ
  obtain ⟨hjB, hrj, hjA⟩ := mem_filter.mp (show j ∈ J from J.min'_mem hJ)
  let T (s : ρ) := (insert j (I.image f)).filter (f s < ·)
  let next (s : ρ) (hs : f s < j) :=
    (T s).min' ⟨j, mem_filter.mpr ⟨mem_insert_self _ _, hs⟩⟩
  have hn (s : ρ) (hs : f s < j) : next s hs ∈ insert j (I.image f) ∧ f s < next s hs :=
    mem_filter.mp (Finset.min'_mem _ _)
  have hnle (s : ρ) (hs : f s < j) (z : α) (hz : z ∈ insert j (I.image f))
      (hsz : f s < z) : next s hs ≤ z :=
    (T s).min'_le _ (mem_filter.mpr ⟨hz, hsz⟩)
  let k (s : ρ) := if hs : f r ≤ f s ∧ f s < j then next s hs.2 else f s
  -- Apply the same argument to the prefix ending at s. Its new letter
  -- either occurs later in f or is at least j.
  have fits (s : ρ) (hs : s ∈ I) (hrs : f r ≤ f s) (hsj : f s < j) : next s hsj ≤ g s := by
    let L := I.filter (· ≤ s)
    have hLI : (L : Set ρ) ⊆ I := filter_subset _ _
    have hrL : r ∈ L := mem_filter.mpr ⟨hr, (hf.le_iff_le hr hs).mp hrs⟩
    obtain ⟨u, hu, hru, hn⟩ := last_gap (hf.mono hLI) (hg.mono hLI) hrL h
    obtain ⟨huI, hus⟩ := mem_filter.mp hu
    apply le_trans _ (hg.monotoneOn huI hs hus)
    by_cases hm : g u ∈ I.image f
    · refine hnle s hsj _ (mem_insert_of_mem hm) (lt_of_not_ge fun hle ↦ hn ?_)
      obtain ⟨t, ht, he⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨t, mem_filter.mpr ⟨ht, (hf.le_iff_le ht hs).mp (he.trans_le hle)⟩, he⟩
    · exact (hnle s hsj j (mem_insert_self _ _) hsj).trans
        (J.min'_le _ (mem_filter.mpr ⟨mem_image_of_mem g huI, hru, hm⟩))
  have hk : StrictMonoOn k (I : Set ρ) := by
    intro s hs t ht hst
    have hfst := hf hs ht hst
    have hft : f t ∈ I.image f := mem_image_of_mem f ht
    unfold k
    split
    next hm =>
      have h₁ := hnle s hm.2 (f t) (mem_insert_of_mem hft) hfst
      have h₂ := hnle s hm.2 j (mem_insert_self _ _) hm.2
      split
      next hm' => exact h₁.trans_lt (hn t hm'.2).2
      next => grind
    next =>
      split
      next hm => exact hfst.trans (hn t hm.2).2
      next => exact hfst
  refine ⟨j, hjB, hjA, k, hk, ?_, eq_of_subset_of_card_le ?_ ?_⟩
  · intro s hs
    unfold k
    split
    next hm => exact Or.inr ⟨(hn s hm.2).2.le, fits s hs hm.1 hm.2⟩
    next => exact Or.inl rfl
  · apply image_subset_iff.mpr
    intro s hs
    unfold k
    split
    next hm =>
      have hnext := hn s hm.2
      simp only [mem_insert, mem_erase] at hnext ⊢
      grind
    next =>
      simp only [mem_insert, mem_erase, mem_image_of_mem f hs]
      grind
  · rw [card_insert_of_notMem (fun hj ↦ hjA (mem_erase.mp hj).2),
      card_erase_add_one (mem_image_of_mem f hr), card_image_of_injOn hf.injOn,
      card_image_of_injOn hk.injOn]

end Orders

/-- The feasible letter sets of a column satisfy the basis exchange axiom. -/
theorem column_exchange (I : Finset (Fin m)) (a b : Fin m → ℕ) (A B : Finset (Fin n))
    (ha : ColumnFits I a b A) (hb : ColumnFits I a b B) (i : Fin n) (hi : i ∈ A) (hni : i ∉ B) :
    ∃ j ∈ B, j ∉ A ∧ ColumnFits I a b (insert j (A.erase i)) := by
  obtain ⟨f, hf, hfa, rfl⟩ := ha
  obtain ⟨g, hg, hga, rfl⟩ := hb
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hi
  have hfg : f r ≠ g r := fun he ↦ hni (he.symm ▸ mem_image_of_mem g hr)
  rcases lt_or_gt_of_ne hfg with hup | hdown
  · obtain ⟨j, hj, hja, k, hk, hbound, himage⟩ := exchange_up I f g hf hg hr hup
    refine ⟨j, hj, hja, k, hk, ?_, himage.symm⟩
    intro s hs
    rcases hbound s hs with he | ⟨hfk, hkg⟩
    · rw [he]
      exact hfa s hs
    · exact ⟨(hfa s hs).1.trans (Nat.succ_le_succ hfk),
        (Nat.succ_le_succ hkg).trans (hga s hs).2⟩
  · let I' : Finset (Fin m)ᵒᵈ := I
    let f' : (Fin m)ᵒᵈ → (Fin n)ᵒᵈ := f
    let g' : (Fin m)ᵒᵈ → (Fin n)ᵒᵈ := g
    have hf' : StrictMonoOn f' (I' : Set (Fin m)ᵒᵈ) := hf.dual
    have hg' : StrictMonoOn g' (I' : Set (Fin m)ᵒᵈ) := hg.dual
    obtain ⟨j, hj, hja, k, hk, hbound, himage⟩ :=
      exchange_up I' f' g' hf' hg' hr (show f' r < g' r from hdown)
    refine ⟨j, hj, hja, k, hk.dual, ?_, himage.symm⟩
    intro s hs
    rcases hbound s hs with he | ⟨hkf, hgk⟩
    · rw [he]
      exact hfa s hs
    · exact ⟨(hga s hs).1.trans (Nat.succ_le_succ hgk),
        (Nat.succ_le_succ hkf).trans (hfa s hs).2⟩

end FlaggedSkewSchur
