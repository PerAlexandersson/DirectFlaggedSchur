# DirectFlaggedSchur

A standalone Lean formalization of the direct last-letter argument for
Lorentzian normalization of doubly flagged skew Schur polynomials.

**Work in progress.** The library states `FlaggedSkewSchur.WeakFlagTheorem`
and proves a conditional reduction. The unconditional witness
`FlaggedSkewSchur.weakFlagTheorem_direct` is still open.

For a skew shape λ/μ and weakly increasing row bounds a ≤ b in {1,…,n},
we sum the weights of semistandard tableaux respecting the bounds.
A letter j + 1 contributes the variable with Lean index j. The goal is
to prove that dividing each monomial coefficient by the product of its
exponent factorials gives a Lorentzian polynomial.

## Check the library

The package pins Lean and Mathlib v4.35.0. With [Elan](https://github.com/leanprover/elan)
installed, run the following from the repository root.

```sh
lake exe cache get
lake build
lake env lean check_axioms.lean
```

The audit accepts only `propext`, `Classical.choice` and `Quot.sound`.
The default target depends on Mathlib and the Lorentzian predicate
from [RealRooted](https://github.com/PerAlexandersson/RealRooted).
LeanLGV is also pinned in the dependency graph.

## Proof status

We prove homogeneity, coefficient nonnegativity, the strip capacity
identity and `normalization_of_direct_slices`. The latter requires
three further results.

- Symmetric exchange for the support of the flagged polynomial.
- Coefficientwise convergence of the weighted ordinary tableau sums.
- The quadratic bound for the letter slices, via the restricted switch
  inequality and the marked cut induction.

## Sources and credits

The mathematics builds on Erik Barkeling’s marked-matrix argument
and Per Alexandersson’s *A tableau proof of Lorentzianity for doubly
flagged skew Schur polynomials*. See the
[direct proof plan](https://github.com/PerAlexandersson/FlaggedSkewSchurLorentzian/issues/2)
and the [standalone extraction](https://github.com/PerAlexandersson/FlaggedSkewSchurLorentzian/issues/3).

The starting module adapts the tableau definitions from
`Shared/LatticePaths/JacobiTrudi.lean` and `Shared/LatticePaths/FlaggedSkewSchur.lean`,
the statement from `FlaggedSkewSchur/Statement.lean`, and the coefficient
criterion from `Shared/Polynomials` at
[revision cc3150d](https://github.com/PerAlexandersson/FlaggedSkewSchurLorentzian/tree/cc3150d864e180d0928df3cb62655810404ec12c).
This package includes neither bundled upstream source tree and has no
dependency on the proof by padding. See [LICENSE](LICENSE).
