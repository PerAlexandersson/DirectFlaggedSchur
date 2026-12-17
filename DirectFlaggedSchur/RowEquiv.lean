/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Diagram
import DirectFlaggedSchur.Columns
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD

/-! # Equivalence of cell and row tableaux -/

public section

namespace FlaggedSkewSchur

open Finset LatticePath

private theorem getD_monotone_rowBag {w u p : ℕ} (hw : p ≤ w) (f : Fin w → ℕ)
    (hf : MonotoneOn f (rowCols (w := w) u p : Set (Fin w)))
    (j : Fin w) (hj₁ : u ≤ j.val) (hj₂ : j.val < p) :
    ((rowBag u p f).sort (· ≤ ·)).getD (j.val - u) 0 = f j := by
  refine eq_of_forall_ge_iff fun k ↦ ?_
  rw [rowBag_rank f hw hj₁ hj₂ (· ≤ k) (fun a b ↦ a.trans b),
    Fin.lt_card_filter_univ_iff_apply_of_imp]
  · simp [hj₁.not_gt, hj₂]
  intro a b hba ha
  by_cases hbu : b.val < u
  · exact Or.inl hbu
  have hua := (not_lt.mp hbu).trans (Fin.le_def.mp hba)
  obtain ⟨hap, hak⟩ := ha.resolve_left hua.not_gt
  have hbp := (Fin.le_def.mp hba).trans_lt hap
  exact Or.inr ⟨hbp, (hf (mem_filter.mpr ⟨mem_univ _, not_lt.mp hbu, hbp⟩)
    (mem_filter.mpr ⟨mem_univ _, hua, hap⟩) hba).trans hak⟩

private theorem getD_cellRows {m w n : ℕ} (lam mu : Fin m → ℕ) (hw : ∀ r, lam r ≤ w)
    {T : diagram lam mu w → Fin n} (hT : Semistandard T) {r : Fin m} {j : Fin w}
    (hj : (r, j) ∈ diagram lam mu w) :
    ((cellRows lam mu hw T r : Multiset ℕ).sort (· ≤ ·)).getD (j.val - mu r) 0 =
      (T ⟨(r, j), hj⟩).val + 1 := by
  obtain ⟨hlo, hhi⟩ := (mem_diagram lam mu _).mp hj
  change ((rowBag (mu r) (lam r) (cellValue lam mu T r)).sort (· ≤ ·)).getD
    (j.val - mu r) 0 = _
  rw [getD_monotone_rowBag (hw r) _ ?_ j hlo hhi, cellValue, dite_eq_left hj]
  intro x hx y hy hxy
  change x ∈ rowCols (mu r) (lam r) at hx
  change y ∈ rowCols (mu r) (lam r) at hy
  have hxD := (mem_diagram lam mu (r, x)).mpr (mem_filter.mp hx).2
  have hyD := (mem_diagram lam mu (r, y)).mpr (mem_filter.mp hy).2
  rw [cellValue, dite_eq_left hxD, cellValue, dite_eq_left hyD]
  exact Nat.succ_le_succ ((hT ⟨(r, x), hxD⟩ ⟨(r, y), hyD⟩).1 rfl hxy)

/-- The row multiset model and the cell model for the same diagram are equivalent. -/
theorem cellRows_equiv {m w : ℕ} (lam mu : Fin m → ℕ) (hl : Antitone lam)
    (hm : Antitone mu) (hw : ∀ r, lam r ≤ w) (n : ℕ) (hn : 0 < n) :
    ∃ e : {T : diagram lam mu w → Fin n // Semistandard T} ≃
        ↥(LatticePath.flaggedTableaux lam mu (fun _ ↦ 1) (fun _ ↦ n)),
      ∀ T, (e T).val = cellRows lam mu hw T.val := by
  let E := diagram lam mu w
  let F := flaggedTableaux lam mu (fun _ ↦ 1) (fun _ ↦ n)
  let toRows (T : {T : E → Fin n // Semistandard T}) : ↥F := by
    refine ⟨cellRows lam mu hw T.val, mem_filter.mpr ⟨?_, ?_⟩⟩
    · simp only [Fintype.mem_piFinset, Finset.mem_sym_iff, Finset.mem_Icc]
      intro r x hx
      change x ∈ (rowCols (mu r) (lam r)).val.map (cellValue lam mu T.val r) at hx
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
      have hjD := (mem_diagram lam mu (r, j)).mpr (mem_filter.mp (mem_val.mp hj)).2
      rw [cellValue, dite_eq_left hjD]
      exact ⟨Nat.succ_pos _, (T.val ⟨(r, j), hjD⟩).isLt⟩
    · intro r s hrs c hc hru hrp hsu
      let j : Fin w := ⟨c, hc.trans_le (hw s)⟩
      have hr := (mem_diagram lam mu (r, j)).mpr ⟨hru, hrp⟩
      have hs := (mem_diagram lam mu (s, j)).mpr ⟨hsu, hc⟩
      have hlt : r < s := Fin.lt_def.mpr (by lia)
      change ((cellRows lam mu hw T.val r : Multiset ℕ).sort (· ≤ ·)).getD (j.val - mu r) 0 <
        ((cellRows lam mu hw T.val s : Multiset ℕ).sort (· ≤ ·)).getD (j.val - mu s) 0
      rw [getD_cellRows lam mu hw T.property hr, getD_cellRows lam mu hw T.property hs]
      exact Nat.succ_lt_succ ((T.property ⟨(r, j), hr⟩ ⟨(s, j), hs⟩).2 rfl hlt)
  have hinj : Function.Injective toRows := by
    intro T U h
    apply Subtype.ext
    funext x
    obtain ⟨⟨r, j⟩, hj⟩ := x
    have hr : cellRows lam mu hw T.val r = cellRows lam mu hw U.val r :=
      congrFun (congrArg Subtype.val h) r
    have he := getD_cellRows lam mu hw T.property hj
    rw [hr, getD_cellRows lam mu hw U.property hj] at he
    exact Fin.ext (Nat.succ.inj he.symm)
  have hsurj : Function.Surjective toRows := by
    intro T
    obtain ⟨f, hcol, _, hrow, hread⟩ :=
      tableau_columns hn hl hm (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hw T.property
    let U : E → Fin n := fun x ↦ f x.val.2 x.val.1
    have hU : Semistandard U := by
      rintro ⟨⟨r, j⟩, hj⟩ ⟨⟨s, k⟩, hk⟩
      have hj' := (mem_diagram lam mu _).mp hj
      have hk' := (mem_diagram lam mu _).mp hk
      constructor
      · rintro (rfl : r = s) hjk
        exact hrow r (mem_filter.mpr ⟨mem_univ _, hj'⟩) (mem_filter.mpr ⟨mem_univ _, hk'⟩) hjk
      · rintro (rfl : j = k) hrs
        exact hcol j (mem_filter.mpr ⟨mem_univ _, hj'⟩) (mem_filter.mpr ⟨mem_univ _, hk'⟩) hrs
    refine ⟨⟨U, hU⟩, Subtype.ext (funext fun r ↦ Subtype.ext ?_)⟩
    refine Eq.trans ?_ (hread r)
    change rowBag (mu r) (lam r) (cellValue lam mu U r) = _
    unfold rowBag
    refine Multiset.map_congr rfl fun j hj ↦ ?_
    have hjD := (mem_diagram lam mu (r, j)).mpr (mem_filter.mp (mem_val.mp hj)).2
    exact dite_eq_left hjD
  exact ⟨Equiv.ofBijective toRows ⟨hinj, hsurj⟩, fun _ ↦ rfl⟩

end FlaggedSkewSchur
