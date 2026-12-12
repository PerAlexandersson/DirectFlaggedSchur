/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.Diagram
import all DirectFlaggedSchur.Columns
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort

/-! # Equivalence of cell and row tableaux -/

public section

namespace FlaggedSkewSchur

open Finset LatticePath

private theorem getD_monotone_rowBag {w u p : ℕ} (hw : p ≤ w) (f : Fin w → ℕ)
    (hf : MonotoneOn f (rowCols (w := w) u p : Set (Fin w)))
    (j : Fin w) (hj₁ : u ≤ j.val) (hj₂ : j.val < p) :
    ((rowBag u p f).sort (· ≤ ·)).getD (j.val - u) 0 = f j := by
  let e (i : Fin (p - u)) : Fin w := ⟨u + i.val, by have hi := i.isLt; lia⟩
  have he (i : Fin (p - u)) : e i ∈ rowCols u p := by
    have hi := i.isLt
    simp only [rowCols, mem_filter, mem_univ, true_and, e]
    lia
  have hmono : Monotone (f ∘ e) := by
    intro a b hab
    exact hf (he a) (he b) (Nat.add_le_add_left hab u)
  let L := List.ofFn (f ∘ e)
  let B : Sym ℕ (p - u) := ⟨L, by simp [L]⟩
  have hsort : ((B : Multiset ℕ).sort (· ≤ ·)) = L := by
    change ((L : Multiset ℕ).sort (· ≤ ·)) = L
    rw [Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hmono.sortedLE_ofFn.pairwise
  have hread (k : Fin w) (hk₁ : u ≤ k.val) (hk₂ : k.val < p) :
      f k = ((B : Multiset ℕ).sort (· ≤ ·)).getD (k.val - u) 0 := by
    rw [hsort]
    have hk : k.val - u < L.length := by
      rw [show L.length = p - u from List.length_ofFn]
      lia
    rw [List.getD_eq_getElem _ _ hk]
    simp only [L, List.getElem_ofFn, Function.comp_apply]
    congr 1
    exact Fin.ext (Nat.add_sub_of_le hk₁).symm
  rw [read_rowBag B hw f hread]
  exact (hread j hj₁ hj₂).symm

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
    let L (r : Fin m) := (T.val r : Multiset ℕ).sort (· ≤ ·)
    let v (j : Fin w) (r : Fin m) := (L r).getD (j.val - mu r) 0
    let f (j : Fin w) (r : Fin m) : Fin n := ⟨min (v j r - 1) (n - 1), by lia⟩
    have hlen (r : Fin m) (j : Fin w) (hlo : mu r ≤ j.val) (hhi : j.val < lam r) :
        j.val - mu r < (L r).length := by
      simp only [L, Multiset.length_sort, Sym.card_coe]
      lia
    have hf (r : Fin m) (j : Fin w) (hlo : mu r ≤ j.val) (hhi : j.val < lam r) :
        (f j r).val + 1 = v j r := by
      have hb : 1 ≤ v j r ∧ v j r ≤ n := by
        apply mem_tableau_bounds T.property r
        dsimp only [v]
        rw [List.getD_eq_getElem _ _ (hlen r j hlo hhi), ← Multiset.mem_sort (· ≤ ·)]
        exact List.getElem_mem _
      change min (v j r - 1) (n - 1) + 1 = _
      lia
    have hcol (j : Fin w) : StrictMonoOn (f j) (colRows lam mu j : Set (Fin m)) := by
      apply strict_column lam mu hl hm
      intro r hr s hs hrs
      obtain ⟨hru, hrp⟩ := (mem_filter.mp hr).2
      obtain ⟨hsu, hsp⟩ := (mem_filter.mp hs).2
      have hlt : v j r < v j s :=
        (mem_filter.mp T.property).2 r s hrs j.val hsp hru hrp hsu
      rw [← hf r j hru hrp, ← hf s j hsu hsp] at hlt
      exact Nat.lt_of_succ_lt_succ hlt
    let U : E → Fin n := fun x ↦ f x.val.2 x.val.1
    have hU : Semistandard U := by
      rintro ⟨⟨r, j⟩, hj⟩ ⟨⟨s, k⟩, hk⟩
      obtain ⟨hju, hjp⟩ := (mem_diagram lam mu _).mp hj
      obtain ⟨hku, hkp⟩ := (mem_diagram lam mu _).mp hk
      constructor
      · intro hrs hjk
        change r = s at hrs
        subst s
        have hv : v j r ≤ v k r := by
          dsimp only [v]
          rw [List.getD_eq_getElem _ _ (hlen r j hju hjp),
            List.getD_eq_getElem _ _ (hlen r k hku hkp)]
          exact List.SortedLE.getElem_le_getElem_of_le (Multiset.pairwise_sort _ _).sortedLE
            (Nat.sub_le_sub_right hjk _)
        rw [← hf r j hju hjp, ← hf r k hku hkp] at hv
        exact Nat.le_of_succ_le_succ hv
      · intro hjk hrs
        change j = k at hjk
        subst k
        exact hcol j (mem_filter.mpr ⟨mem_univ _, hju, hjp⟩)
          (mem_filter.mpr ⟨mem_univ _, hku, hkp⟩) hrs
    refine ⟨⟨U, hU⟩, ?_⟩
    apply Subtype.ext
    funext r
    apply Subtype.ext
    apply read_rowBag (T.val r) (hw r)
    intro j hju hjp
    have hj := (mem_diagram lam mu (r, j)).mpr ⟨hju, hjp⟩
    rw [cellValue, dite_eq_left hj]
    exact hf r j hju hjp
  exact ⟨Equiv.ofBijective toRows ⟨hinj, hsurj⟩, fun _ ↦ rfl⟩

end FlaggedSkewSchur
