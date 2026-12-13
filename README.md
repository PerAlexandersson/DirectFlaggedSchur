# Doubly flagged skew Schur polynomials in Lean 4

**Main theorem.** Let $n\ge 1$ and let $a,b$ be weakly increasing row
flags with $1\le a_r\le b_r\le n$ for every row $r$. For every skew
shape $\lambda/\mu$, the factorial normalization of the doubly flagged
skew Schur polynomial is **Lorentzian**. Explicitly, we have

$$
\mathcal{N}\left(s^{a,b}_{\lambda/\mu}\right)
= \sum_{\alpha} K_\alpha
  \frac{x_1^{\alpha_1}\cdots x_n^{\alpha_n}}{\alpha_1!\cdots\alpha_n!}.
$$

Here $K_\alpha$ counts semistandard tableaux of shape $\lambda/\mu$
and content $\alpha$ whose entries in row $r$
lie in $[a_r,b_r]$.

[Standalone challenge](Challenge.lean) ·
[Lean statement](DirectFlaggedSchur/Basic.lean#L269-L274) ·
[Proof](DirectFlaggedSchur.lean#L68-L71) ·
[Proof outline](PROOF.md)

The challenge needs only Mathlib. Prove `FlaggedChallenge.statement` in
that file. The audit checks that it agrees definitionally with the main theorem.

```lean
import DirectFlaggedSchur

example : FlaggedSkewSchur.WeakFlagTheorem :=
  FlaggedSkewSchur.weakFlagTheorem_direct
```

## Verify the proof

With [Elan](https://github.com/leanprover/elan) installed, run these
commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean check_axioms.lean
```

The [audit](check_axioms.lean) allows only `propext`, `Classical.choice`
and `Quot.sound`. It also checks that the earlier proof by padding is absent.

---

We formalize Per Alexandersson’s direct proof, which builds on
Erik Barkeling’s marked-matrix argument.
[Sources and credits](PROOF.md#sources-and-credits) · [License](LICENSE)
