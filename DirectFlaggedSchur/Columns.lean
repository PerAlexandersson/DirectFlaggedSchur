/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Content
public import DirectFlaggedSchur.ColumnExchange
public import DirectFlaggedSchur.CountColumns
public import DirectFlaggedSchur.ReadRows
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort
import Mathlib.Order.SuccPred.Fin
import Mathlib.Order.SuccPred.Nat

/-! # The support as sums of column contents -/

public section

namespace FlaggedSkewSchur

open Finset LatticePath

variable {m n w : ℕ}

/-- Reading the sorted rows of a flagged tableau gives increasing columns
and recovers the original multiset in every row. -/
theorem tableau_columns {lam mu a b : Fin m → ℕ} (hn : 0 < n)
    (hl : Antitone lam) (hm : Antitone mu) (ha : ∀ r, 1 ≤ a r) (hb : ∀ r, b r ≤ n)
    (hw : ∀ r, lam r ≤ w) {T : ∀ r, Sym ℕ (lam r - mu r)} (hT : T ∈ flaggedTableaux lam mu a b) :
    ∃ f : Fin w → Fin m → Fin n,
      (∀ j, StrictMonoOn (f j) (colRows lam mu j : Set (Fin m))) ∧
      (∀ j, ∀ r ∈ colRows lam mu j, a r ≤ (f j r).val + 1 ∧ (f j r).val + 1 ≤ b r) ∧
      (∀ r, MonotoneOn (fun j ↦ f j r) (rowCols (w := w) (mu r) (lam r) : Set (Fin w))) ∧
      ∀ r, rowBag (mu r) (lam r) (fun j ↦ (f j r).val + 1) = (T r : Multiset ℕ) := by
  let L (r : Fin m) := (T r : Multiset ℕ).sort (· ≤ ·)
  let x (j : Fin w) (r : Fin m) := (L r).getD (j.val - mu r) 0
  have hlen (j : Fin w) (r) (hr : r ∈ colRows lam mu j) : j.val - mu r < (L r).length := by
    obtain ⟨hu, hp⟩ := (mem_filter.mp hr).2
    simp only [L, Multiset.length_sort, Sym.card_coe]
    lia
  have hx (j : Fin w) (r) (hr : r ∈ colRows lam mu j) : a r ≤ x j r ∧ x j r ≤ b r := by
    apply mem_tableau_bounds hT
    unfold x
    rw [List.getD_eq_getElem _ _ (hlen j r hr), ← Multiset.mem_sort (· ≤ ·)]
    exact List.getElem_mem _
  let f (j : Fin w) (r : Fin m) : Fin n := ⟨min (x j r - 1) (n - 1), by lia⟩
  have he (j : Fin w) (r) (hr : r ∈ colRows lam mu j) : (f j r).val + 1 = x j r := by
    obtain ⟨hu, hp⟩ := hx j r hr
    have := ha r
    have := hb r
    change min (x j r - 1) (n - 1) + 1 = _
    lia
  refine ⟨f, fun j ↦ ?_, fun j r hr ↦ by rw [he j r hr]; exact hx j r hr, ?_, ?_⟩
  · -- Every row between two cells of a column also contains that column.
    apply strictMonoOn_of_lt_succ
    · constructor
      intro r hr s hs t ht
      exact mem_filter.mpr ⟨mem_univ _, (hm ht.1).trans (mem_filter.mp hr).2.1,
        (mem_filter.mp hs).2.2.trans_le (hl ht.2)⟩
    intro r hmax hr hs
    have hrs := (Nat.covBy_iff_add_one_eq.mp (Order.covBy_succ_of_not_isMax hmax).coe_fin).symm
    obtain ⟨hr₁, hr₂⟩ := (mem_filter.mp hr).2
    obtain ⟨hs₁, hs₂⟩ := (mem_filter.mp hs).2
    have hlt : x j r < x j (Order.succ r) := (mem_filter.mp hT).2 r _ hrs j.val hs₂ hr₁ hr₂ hs₁
    rw [← he j r hr, ← he j _ hs] at hlt
    exact Nat.lt_of_succ_lt_succ hlt
  · intro r j hj k hk hjk
    have hj' : r ∈ colRows lam mu j := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
    have hk' : r ∈ colRows lam mu k := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩
    suffices (f j r).val + 1 ≤ (f k r).val + 1 from Nat.le_of_succ_le_succ this
    rw [he j r hj', he k r hk']
    unfold x
    rw [List.getD_eq_getElem _ _ (hlen j r hj'), List.getD_eq_getElem _ _ (hlen k r hk')]
    exact List.SortedLE.getElem_le_getElem_of_le (Multiset.pairwise_sort _ _).sortedLE
      (Nat.sub_le_sub_right hjk _)
  · exact fun r ↦ read_rowBag (T r) (hw r) _ fun j h₁ h₂ ↦
      he j r (mem_filter.mpr ⟨mem_univ _, h₁, h₂⟩)

/-- Reading columns and sorting rows preserve the content in opposite directions. -/
theorem mem_support_iff_columns (lam mu a b : Fin m → ℕ) (u : Fin n →₀ ℕ)
    (hn : 0 < n) (hl : Antitone lam) (hm : Antitone mu)
    (ha : ∀ r, 1 ≤ a r) (hb : ∀ r, b r ≤ n) (hw : ∀ r, lam r ≤ w) :
    u ∈ (flaggedSkewSchurFin ℝ n lam mu a b).support ↔
      ∃ X : Fin w → Finset (Fin n), (∀ j, ColumnFits (colRows lam mu j) a b (X j)) ∧
        u = columnContent X := by
  rw [mem_support_iff_tableau lam mu a b u ha hb]
  constructor
  · rintro ⟨T, hT, hu⟩
    obtain ⟨f, hf, hflag, _, hrow⟩ := tableau_columns hn hl hm ha hb hw hT
    refine ⟨fun j ↦ (colRows lam mu j).image (f j), fun j ↦ ⟨f j, hf j, hflag j, rfl⟩, ?_⟩
    ext i
    rw [hu, columnContent_eq lam mu f hf i]
    simp_rw [hrow]
  · rintro ⟨X, hX, rfl⟩
    unfold ColumnFits at hX
    choose f hf hflag he using hX
    let g (r : Fin m) (j : Fin w) := (f j r).val + 1
    let T (r : Fin m) : Sym ℕ (lam r - mu r) :=
      ⟨rowBag (mu r) (lam r) (g r), by
        rw [rowBag, Multiset.card_map]
        exact card_rowCols (hw r)⟩
    refine ⟨T, mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · simp only [Fintype.mem_piFinset, Finset.mem_sym_iff, Finset.mem_Icc]
      intro r y hy
      change y ∈ (rowCols (mu r) (lam r)).val.map (g r) at hy
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hy
      exact hflag j r (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_val.mp hj)).2⟩)
    · intro r s hrs c hc hu _ _
      have hrs' : r < s := Fin.lt_def.mpr (by lia)
      apply sort_rows_lt (g r) (g s) (hm hrs'.le) (hl hrs'.le) (hw r) hu hc
      intro j hj hj'
      have hr : r ∈ colRows lam mu j :=
        mem_filter.mpr ⟨mem_univ _, hj, hj'.trans_le (hl hrs'.le)⟩
      have hs : s ∈ colRows lam mu j :=
        mem_filter.mpr ⟨mem_univ _, (hm hrs'.le).trans hj, hj'⟩
      exact Nat.succ_lt_succ (hf j hr hs hrs')
    · intro i
      rw [show X = _ from funext he]
      exact columnContent_eq lam mu f hf i

/-- The support exchange axiom for any skew shape with row intervals. -/
theorem flagged_support_exchange (lam mu a b : Fin m → ℕ)
    (hn : 0 < n) (hl : Antitone lam) (hm : Antitone mu)
    (ha : ∀ r, 1 ≤ a r) (hb : ∀ r, b r ≤ n) :
    RealRooted.Lorentzian.IsMConvex
      ((flaggedSkewSchurFin ℝ n lam mu a b).support : Set (Fin n →₀ ℕ)) := by
  have hw (r) : lam r ≤ ∑ t, lam t := single_le_sum (f := lam) (by simp) (mem_univ r)
  have he (u) := mem_support_iff_columns lam mu a b u hn hl hm ha hb hw
  intro u hu v hv i hi
  obtain ⟨X, hx, rfl⟩ := (he u).mp hu
  obtain ⟨Y, hy, rfl⟩ := (he v).mp hv
  obtain ⟨j, hj, Z, hz, heq⟩ := family_exchange (fun c ↦ ColumnFits (colRows lam mu c) a b)
    (fun c ↦ column_exchange _ a b) X Y hx hy i hi
  exact ⟨j, hj, (he _).mpr ⟨Z, hz, heq.symm⟩⟩

/-- The same pair of letters works for both contents. We first move the
second content closer to the first, then undo the auxiliary exchange. -/
theorem symmetric_exchange {S : Set (Fin n →₀ ℕ)} (h : RealRooted.Lorentzian.IsMConvex S)
    {α β : Fin n →₀ ℕ} (hα : α ∈ S) (hβ : β ∈ S) {i : Fin n} (hi : β i < α i) :
    ∃ j, α j < β j ∧ α - Finsupp.single i 1 + Finsupp.single j 1 ∈ S ∧
      β - Finsupp.single j 1 + Finsupp.single i 1 ∈ S := by
  obtain ⟨j, hj, hjα⟩ := h α hα β hβ i hi
  obtain ⟨k, hk, hkβ⟩ := h β hβ α hα j hj
  by_cases hki : k = i
  · exact ⟨j, hj, hjα, hki ▸ hkβ⟩
  let γ := β - Finsupp.single j 1 + Finsupp.single k 1
  have hγ (a : Fin n) : γ a = β a - (if j = a then 1 else 0) + (if k = a then 1 else 0) := by
    simp [γ, Finsupp.single_apply]
  have hi' : γ i < α i := by rw [hγ]; grind
  obtain ⟨l, hl, hlα, hlγ⟩ := symmetric_exchange h hα hkβ hi'
  have hlβ : α l < β l := by rw [hγ] at hl; grind
  let δ := γ - Finsupp.single l 1 + Finsupp.single i 1
  have hδ (a : Fin n) : δ a = γ a - (if l = a then 1 else 0) + (if i = a then 1 else 0) := by
    simp [δ, Finsupp.single_apply]
  have hk' : β k < δ k := by rw [hδ, hγ]; grind
  obtain ⟨r, hr, hrδ⟩ := h δ hlγ β hβ k hk'
  have hr' : r = j ∨ r = l := by rw [hδ, hγ] at hr; grind
  -- Restoring the k-th coordinate fills one of the two deficits.
  rcases hr' with rfl | rfl
  case' inl => refine ⟨l, hlβ, hlα, ?_⟩
  case' inr => refine ⟨j, hj, hjα, ?_⟩
  all_goals
    convert hrδ using 1
    ext a
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, hδ, hγ]
    grind
termination_by ∑ a, (β a - α a)
decreasing_by
  refine sum_lt_sum (fun a _ ↦ ?_) ⟨j, mem_univ _, ?_⟩ <;> rw [hγ] <;> grind

/-- Simultaneous exchange for the contents of two flagged tableaux. -/
theorem flagged_symmetric_exchange (lam mu a b : Fin m → ℕ)
    (hn : 0 < n) (hl : Antitone lam) (hm : Antitone mu)
    (ha : ∀ r, 1 ≤ a r) (hb : ∀ r, b r ≤ n)
    {α β : Fin n →₀ ℕ} {i : Fin n} :
    let S := (flaggedSkewSchurFin ℝ n lam mu a b).support
    α ∈ S → β ∈ S → β i < α i →
      ∃ j, α j < β j ∧ α - Finsupp.single i 1 + Finsupp.single j 1 ∈ S ∧
        β - Finsupp.single j 1 + Finsupp.single i 1 ∈ S :=
  fun hα hβ hi ↦ symmetric_exchange (flagged_support_exchange lam mu a b hn hl hm ha hb) hα hβ hi

end FlaggedSkewSchur
