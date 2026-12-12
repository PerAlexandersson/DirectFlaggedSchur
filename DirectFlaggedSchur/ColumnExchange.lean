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

/-- A larger letter in row `r` forces a new letter somewhere in the suffix starting at `r`. -/
private theorem exists_new_above (I : Finset ρ) (f g : ρ → α)
    (hf : StrictMonoOn f (I : Set ρ)) (hg : StrictMonoOn g (I : Set ρ))
    {r : ρ} (hr : r ∈ I) (h : f r < g r) :
    ∃ j ∈ I.image g, f r < j ∧ j ∉ I.image f := by
  by_contra hn
  let S := I.filter (r ≤ ·)
  let T := I.filter (r < ·)
  have hsub : S.image g ⊆ T.image f := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    obtain ⟨hsI, hrs⟩ := mem_filter.mp hs
    have hrg : f r < g s := h.trans_le (hg.monotoneOn hr hsI hrs)
    have hgs : g s ∈ I.image f := by
      by_contra hgs
      exact hn ⟨g s, mem_image_of_mem g hsI, hrg, hgs⟩
    obtain ⟨t, htI, htg⟩ := mem_image.mp hgs
    have hrt : r < t := (hf.lt_iff_lt hr htI).mp (htg.symm ▸ hrg)
    exact mem_image.mpr ⟨t, mem_filter.mpr ⟨htI, hrt⟩, htg⟩
  have hlt : T.card < S.card := by
    have hTS : T ⊆ S := by
      intro s hs
      exact mem_filter.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2.le⟩
    apply Finset.card_lt_card ((ssubset_iff_of_subset hTS).mpr ?_)
    refine ⟨r, mem_filter.mpr ⟨hr, le_rfl⟩, fun hT ↦ ?_⟩
    exact (lt_irrefl r) (mem_filter.mp hT).2
  have hfT : Set.InjOn f (T : Set ρ) := hf.injOn.mono (by
    intro s hs
    exact (mem_filter.mp hs).1)
  have hgS : Set.InjOn g (S : Set ρ) := hg.injOn.mono (by
    intro s hs
    exact (mem_filter.mp hs).1)
  have hle := card_le_card hsub
  rw [card_image_of_injOn hgS, card_image_of_injOn hfT] at hle
  exact hlt.not_ge hle

/-- Exchange upward by shifting a consecutive set of letters to their successors. -/
private theorem exchange_up (I : Finset ρ) (f g : ρ → α)
    (hf : StrictMonoOn f (I : Set ρ)) (hg : StrictMonoOn g (I : Set ρ))
    {r : ρ} (hr : r ∈ I) (h : f r < g r) :
    ∃ j ∈ I.image g, j ∉ I.image f ∧
      ∃ k : ρ → α, StrictMonoOn k (I : Set ρ) ∧
        (∀ s ∈ I, k s = f s ∨ f s ≤ k s ∧ k s ≤ g s) ∧
        I.image k = insert j ((I.image f).erase (f r)) := by
  let J := (I.image g).filter (fun j ↦ f r < j ∧ j ∉ I.image f)
  have hJ : J.Nonempty := by
    obtain ⟨j, hj, hjr, hja⟩ := exists_new_above I f g hf hg hr h
    exact ⟨j, mem_filter.mpr ⟨hj, hjr, hja⟩⟩
  let j := J.min' hJ
  have hjJ : j ∈ J := J.min'_mem hJ
  obtain ⟨hjB, hrj, hjA⟩ := mem_filter.mp hjJ
  have hbelow {z : α} (hz : z ∈ I.image g) (hrz : f r < z) (hzj : z < j) : z ∈ I.image f := by
    by_contra hzA
    exact hzj.not_ge (J.min'_le z (mem_filter.mpr ⟨hz, hrz, hzA⟩))
  have hgap (s : ρ) (hs : s ∈ I) (hrs : f r ≤ f s) (hsj : f s < j) : f s < g s := by
    by_contra hsg
    have hgs : g s ≤ f s := le_of_not_gt hsg
    let L := I.filter (· ≤ s)
    have hLI : (L : Set ρ) ⊆ I := by intro t ht; exact (mem_filter.mp ht).1
    have hrL : r ∈ L := mem_filter.mpr ⟨hr, (hf.le_iff_le hr hs).mp hrs⟩
    obtain ⟨z, hz, hrz, hzL⟩ := exists_new_above L f g (hf.mono hLI) (hg.mono hLI) hrL h
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
    obtain ⟨htI, hts⟩ := mem_filter.mp ht
    have hgf : g t ≤ f s := (hg.monotoneOn htI hs hts).trans hgs
    obtain ⟨u, hu, he⟩ := mem_image.mp
      (hbelow (mem_image_of_mem g htI) hrz (hgf.trans_lt hsj))
    have hus : u ≤ s := (hf.le_iff_le hu hs).mp (he.symm ▸ hgf)
    exact hzL (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, hus⟩, he⟩)
  let T (s : ρ) := (insert j (I.image f)).filter (f s < ·)
  let next (s : ρ) (hs : f s < j) :=
    (T s).min' ⟨j, mem_filter.mpr ⟨mem_insert_self _ _, hs⟩⟩
  have hn (s : ρ) (hs : f s < j) : next s hs ∈ insert j (I.image f) ∧ f s < next s hs :=
    mem_filter.mp (Finset.min'_mem _ _)
  have hnle (s : ρ) (hs : f s < j) (z : α) (hz : z ∈ insert j (I.image f))
      (hsz : f s < z) : next s hs ≤ z :=
    (T s).min'_le _ (mem_filter.mpr ⟨hz, hsz⟩)
  let k (s : ρ) := if hs : f r ≤ f s ∧ f s < j then next s hs.2 else f s
  have hchange (s : ρ) (hs : f r ≤ f s ∧ f s < j) : k s = next s hs.2 := dite_eq_left hs
  have hstill (s : ρ) (hs : ¬ (f r ≤ f s ∧ f s < j)) : k s = f s := dite_eq_right hs
  have hfk (s : ρ) : f s ≤ k s := by
    by_cases hm : f r ≤ f s ∧ f s < j
    · rw [hchange s hm]
      exact (hn s hm.2).2.le
    · rw [hstill s hm]
  have hk : StrictMonoOn k (I : Set ρ) := by
    intro s hs t ht hst
    have hfst := hf hs ht hst
    by_cases hms : f r ≤ f s ∧ f s < j
    · have hrt : f r ≤ f t := hms.1.trans hfst.le
      rw [hchange s hms]
      by_cases htj : f t < j
      · rw [hchange t ⟨hrt, htj⟩]
        exact (hnle s hms.2 _ (mem_insert_of_mem (mem_image_of_mem f ht)) hfst).trans_lt
          (hn t htj).2
      · rw [hstill t (fun hmt ↦ htj hmt.2)]
        have hjt : j < f t := lt_of_le_of_ne (le_of_not_gt htj)
          (fun he ↦ hjA (he.symm ▸ mem_image_of_mem f ht))
        exact (hnle s hms.2 j (mem_insert_self _ _) hms.2).trans_lt hjt
    · rw [hstill s hms]
      exact hfst.trans_le (hfk t)
  refine ⟨j, hjB, hjA, k, hk, ?_, ?_⟩
  · intro s hs
    by_cases hm : f r ≤ f s ∧ f s < j
    · refine Or.inr ⟨hfk s, ?_⟩
      have hsg := hgap s hs hm.1 hm.2
      rw [hchange s hm]
      by_cases hjg : g s < j
      · exact hnle s hm.2 _
          (mem_insert_of_mem (hbelow (mem_image_of_mem g hs) (hm.1.trans_lt hsg) hjg)) hsg
      · exact (hnle s hm.2 j (mem_insert_self _ _) hm.2).trans (le_of_not_gt hjg)
    · exact Or.inl (hstill s hm)
  · apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
      by_cases hm : f r ≤ f s ∧ f s < j
      · rw [hchange s hm]
        rcases mem_insert.mp (hn s hm.2).1 with he | hmem
        · exact mem_insert.mpr (Or.inl he)
        · exact mem_insert_of_mem (mem_erase.mpr ⟨(hm.1.trans_lt (hn s hm.2).2).ne', hmem⟩)
      · rw [hstill s hm]
        have hne : f s ≠ f r := fun he ↦ hm ⟨he.ge, he.symm ▸ hrj⟩
        exact mem_insert_of_mem (mem_erase.mpr ⟨hne, mem_image_of_mem f hs⟩)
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
