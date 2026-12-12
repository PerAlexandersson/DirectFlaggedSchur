/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import DirectFlaggedSchur.RankMass

/-! # Restricting requests to the two sides of the last-letter cut -/

@[expose] public section

namespace FlaggedSkewSchur

open Finset

variable {m w n : ℕ} {D : Finset (Cell m w)}

open Classical in
noncomputable def cornerOn (S : Finset (Cell m w)) (p : Corner D) : Option (Corner S) :=
  if h : Extreme S p.val.1 p.val.2 then some ⟨p.val, h⟩ else none

noncomputable def onLeft (S : Finset (Cell m w)) :
    Request D (n + 1) → Option (Request S n)
  | .inl a => Fin.lastCases none (fun i ↦ some (.inl i)) a
  | .inr p => if p.val.1 then (cornerOn S p).map Sum.inr else none

noncomputable def onRight (S : Finset (Cell m w)) :
    Request D (n + 1) → Option (Request (D \ S) 1)
  | .inl a => if a = Fin.last n then some (.inl 0) else none
  | .inr p => if p.val.1 then none else (cornerOn (D \ S) p).map Sum.inr

noncomputable def once (D : Finset (Cell m w)) (q : Factors m w)
    (γ : Fin n → ℕ) : Option (Request D n) → ℝ
  | none => 0
  | some (.inl i) => fillingSum D q (γ + extra i)
  | some (.inr p) => markFactor n q p.val.1 p.val.2 * fillingSum (D.erase p.val.2) q γ

noncomputable def twice (D : Finset (Cell m w)) (q : Factors m w)
    (γ : Fin n → ℕ) (i j : Option (Request D n)) : ℝ :=
  i.elim 0 fun a ↦ j.elim 0 fun b ↦ markedMatrix D q γ a b

noncomputable def leftOnce (q : Factors m w) (γ : Fin (n + 1) → ℕ)
    (S : Finset (Cell m w)) (i : Request D (n + 1)) : ℝ :=
  cutFactor n q S * once S q (γ ∘ Fin.castSucc) (onLeft S i)

noncomputable def rightOnce (q : Factors m w) (γ : Fin (n + 1) → ℕ)
    (S : Finset (Cell m w)) (i : Request D (n + 1)) : ℝ :=
  once (D \ S) q (fun _ : Fin 1 ↦ γ (Fin.last n)) (onRight S i)

end FlaggedSkewSchur
