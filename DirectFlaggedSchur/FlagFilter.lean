/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Basic

/-! # Row-bound filters on flagged tableaux -/

public section

namespace FlaggedSkewSchur

open LatticePath

private theorem mem_rowChoices {m : ℕ} (lam mu a b : Fin m → ℕ)
    (T : ∀ i, Sym ℕ (lam i - mu i)) :
    T ∈ (Fintype.piFinset fun i ↦ (Finset.Icc (a i) (b i)).sym (lam i - mu i)) ↔
      ∀ i, ∀ x ∈ (T i : Multiset ℕ), a i ≤ x ∧ x ≤ b i := by
  simp only [Fintype.mem_piFinset, Finset.mem_sym_iff, Finset.mem_Icc, Sym.mem_coe]

/-- Every entry in a flagged tableau belongs to its row's flag interval. -/
theorem mem_tableau_bounds {m : ℕ} {lam mu a b : Fin m → ℕ}
    {T : ∀ i, Sym ℕ (lam i - mu i)} (h : T ∈ flaggedTableaux lam mu a b) :
    ∀ i, ∀ x ∈ (T i : Multiset ℕ), a i ≤ x ∧ x ≤ b i := by
  rw [flaggedTableaux] at h
  exact (mem_rowChoices lam mu a b T).mp (Finset.mem_filter.mp h).1

/-- Flags inside `[1,n]` select tableaux by filtering their rows. -/
theorem flaggedTableaux_filter {m n : ℕ} (lam mu a b : Fin m → ℕ)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, b i ≤ n) :
    flaggedTableaux lam mu a b =
      (flaggedTableaux lam mu (fun _ ↦ 1) (fun _ ↦ n)).filter
        (fun T ↦ ∀ i, ∀ x ∈ (T i : Multiset ℕ), a i ≤ x ∧ x ≤ b i) := by
  apply Finset.ext
  intro T
  simp only [flaggedTableaux, Finset.mem_filter, mem_rowChoices]
  constructor
  · rintro ⟨hbounds, hcolumns⟩
    refine ⟨⟨?_, hcolumns⟩, hbounds⟩
    intro i x hx
    obtain ⟨hax, hxb⟩ := hbounds i x hx
    exact ⟨(ha i).trans hax, hxb.trans (hb i)⟩
  · rintro ⟨⟨_, hcolumns⟩, hbounds⟩
    exact ⟨hbounds, hcolumns⟩

end FlaggedSkewSchur
