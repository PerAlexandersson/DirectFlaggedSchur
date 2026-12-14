# Proof outline

[Main theorem and build instructions](README.md)

We prove homogeneity, coefficient nonnegativity and the strip capacity
identity in [Basic](DirectFlaggedSchur/Basic.lean).
In [Convergence](DirectFlaggedSchur/Convergence.lean) we weight ordinary
tableaux by a product over the internal cuts. Each factor is a power
of 1/(N+1). The total exponent is zero precisely for tableaux satisfying
both row flags. The theorem `tendsto_directPolynomial_coeff` proves
coefficientwise convergence, including the empty shape and the one-letter
alphabet.

We prove support exchange in [Columns](DirectFlaggedSchur/Columns.lean).
A tableau gives a set of letters for each column. Conversely, after we
fill columns independently, sorting each row preserves the strict
column inequalities. This identifies the support with sums of column
contents. We prove exchange first for one column and then for a family.

The theorem `weakFlagTheorem_of_marked` reduces the goal to
`WeightedMarkedTheorem` in [LetterSlice](DirectFlaggedSchur/LetterSlice.lean).
We prove this reduction by identifying the cell fillings with row tableaux
in [RowEquiv](DirectFlaggedSchur/RowEquiv.lean). At each cut, a row that
must be full contributes a common factor and an inverse factor for every
cell in the prefix. This gives the coefficient identity in
[CellCoefficients](DirectFlaggedSchur/CellCoefficients.lean).
We prove the marked inequality by induction on the alphabet size.

## The last-letter cut

* In [Vacancy](DirectFlaggedSchur/Vacancy.lean) we choose a placement
  with a vacancy in a shortest possible column. One transfer then makes
  room in any column that can have a vacancy. The letters common to all
  such columns form a tight set. If all columns are full, we use the
  whole alphabet.
* [StripObstruction](DirectFlaggedSchur/StripObstruction.lean) treats an
  obstruction to moving the last-letter strip. If taking a cell from
  a tallest unselected column prevents the earlier letters from fitting,
  we obtain a tight set containing the last letter and a short column.
* In [Greedy](DirectFlaggedSchur/Greedy.lean) we prove both assertions
  for an extra copy of the largest letter. If it fits, `greedy_room`
  keeps the existing copies fixed and makes room in a tallest unselected
  column. Otherwise, `greedy_counts` gives one threshold for every
  placement. The short columns are full. The $k$ tall columns contain
  $\min(\gamma_i,k)$ copies of each letter $i$, including $k$ copies
  of the largest letter.
* [OneLetterBounds](DirectFlaggedSchur/OneLetterBounds.lean) proves the
  matrix inequalities for the three nonzero cases of the one-letter
  argument. In [SingleLetter](DirectFlaggedSchur/SingleLetter.lean)
  we prove `oneBound_of_skew` for the marked counts on every skew
  diagram. With one available letter, a filling exists precisely when
  the remaining cells occupy distinct columns. We count vertically
  adjacent pairs. Each deletion lowers the column excess by at most
  one, so three or more pairs give the zero matrix.
  With zero or two pairs we use the same
  [column argument](DirectFlaggedSchur/OneBlocks.lean) in
  `oneBound_of_columns`. With zero pairs we keep all indices.
  With two pairs we keep only corners in columns of height at least
  two, since each column must retain one cell. In both cases we start
  with the all-ones matrix on the retained indices. In each column
  we subtract the all-ones block on corners with no legal domino.
  For one pair, let $p$ and $q$ be its upper and lower cells.
  Delete $q$. In the resulting horizontal strip, $p$ starts a unique
  inner domino or is alone in its row by
  [`strip_domino`](DirectFlaggedSchur/StripLetter.lean). Restoring the
  maximal cell $q$ preserves the horizontal choice. In the singleton
  case $p,q$ form an outer domino. In
  [`oneBound_of_pair`](DirectFlaggedSchur/DoubleLetter.lean) we apply
  `paired_seconds` at both ends to obtain $M_{pp}+M_{qq}=2$.
  In [TwoExcess](DirectFlaggedSchur/TwoExcess.lean) we reuse the
  one-pair corner lemma after exchanging which end of a column
  we delete. This proves that when both ends are corners, their
  mixed entry equals each diagonal entry.
  In [MarkedSingle](DirectFlaggedSchur/MarkedSingle.lean) we identify
  the one-letter counts with the general weighted matrix and prove
  `markedBound_single`, the base case of `WeightedMarkedTheorem`.
  [WeightedSupport](DirectFlaggedSchur/WeightedSupport.lean) shows that
  positive filling sums detect feasible content. In [LetterSlice](DirectFlaggedSchur/LetterSlice.lean)
  we restrict the marked bound to pairs of ordinary letters and allow
  a common positive scalar.
* [MarkedCut](DirectFlaggedSchur/MarkedCut.lean) splits every matrix
  entry at the last letter. A prefix is an order ideal. The last letter
  occupies a horizontal strip after the reserved cells are removed.
  The earlier content fixes the prefix size up to the number of earlier
  letter requests and inner marks. This gives three consecutive ranks,
  including repeated marks in either orientation.
* In [VertexLabels](DirectFlaggedSchur/VertexLabels.lean) only label
  differences appear, so one label can serve as the extra coordinate
  $z$. In the homogeneous system we may change signs so that $z\ge 0$.
  A largest label then propagates to every neighbor. All labels agree
  by connectivity, and the equation at the chosen vertex forces $z=0$.
  The square system therefore has a solution for every right-hand side.
  For symmetric weights [Poisson](DirectFlaggedSchur/Poisson.lean)
  gives a second proof for loads of sum zero. Testing a linear relation
  on the label changes against its own coefficients gives a sum of squares.
* In [CutLabels](DirectFlaggedSchur/CutLabels.lean) one equation at
  each vertex makes the corresponding local form nonpositive. Summing
  the weighted equations gives $C+zW=0$ by `cut_balance`.
* [SwitchExcess](DirectFlaggedSchur/SwitchExcess.lean) closes each chain
  into the walk $t,n,s,n^*,t$. The four products of incident coordinates
  sum to $z^2+(z-a-b^*)^2$. A domino visits the same middle vertex twice.
* In [RestrictedSquare](DirectFlaggedSchur/RestrictedSquare.lean)
  `cut_remainder` keeps the square from every walk. Dropping these
  nonnegative terms gives $Q+2zC+z^2W\le 0$ at $z=-C/W$ by
  `vertex_minimum`. Thus $WQ\le C^2$. We use this estimate in
  [CutSquare](DirectFlaggedSchur/CutSquare.lean).
* [QuadraticBound](DirectFlaggedSchur/QuadraticBound.lean) deduces the
  matrix criterion from an upper bound by the square of a linear form
  divided by a fixed scalar. In [LocalRestriction](DirectFlaggedSchur/LocalRestriction.lean)
  we also show that a symmetric form dominated by a linear pullback
  inherits the criterion. This allows a decrease of diagonal entries
  when we check the local orthogonal tests.

## Feasible cuts and column factorization

In [CutSupport](DirectFlaggedSchur/CutSupport.lean) we restrict each entry
to prefixes that can hold the earlier letters and leave enough columns
for the final letter. Every intermediate prefix between two retained
endpoints also satisfies these conditions.
In [RankMoves](DirectFlaggedSchur/RankMoves.lean) we choose a corner of
a tallest column to move to either adjacent rank. Thus if any rank is
empty, the entire marked matrix vanishes.

In [RealizePlacement](DirectFlaggedSchur/RealizePlacement.lean) we fill
each column in increasing order and maximize the sum of letter values
weighted by their column numbers. An inversion in a row would allow us
to sort the two columns on their shared rows and increase the sum. This
proves positivity of the bottom masses. At the top, the remaining cells
form a horizontal strip and the one-letter mass is one.

In [TopConnected](DirectFlaggedSchur/TopConnected.lean) we order columns
by decreasing height and break ties from right to left. We exchange
the first omitted and last selected columns through a common middle
prefix. Either the upper two ranks are connected or a tight set of
letters saturates a nonempty short column. This includes the case of
zero copies of the final letter. In particular, `top_connected_of_extra`
gives connectivity whenever one more copy of the final letter fits.

In [GreedyCut](DirectFlaggedSchur/GreedyCut.lean) we reduce both cases
to a connected cut. If an extra copy fits, we use the strip moves above.
Otherwise, [SplitMatrix](DirectFlaggedSchur/SplitMatrix.lean) factors
out the weighted filling count of the short columns. We check the row
inequalities between the two kinds of columns and prove that any extra
newly exposed corner contributes zero. Closing the gaps between tall
columns preserves the whole matrix, including repeated corners, by
[ColumnMatrix](DirectFlaggedSchur/ColumnMatrix.lean).

After compression the diagram has width $k$ and the largest letter has
multiplicity $k$. Each top strip must therefore use every column. Its
columns determine the strip, so there is at most one top vertex. Thus
the same connectivity test holds even if we removed no columns.

## Completing the induction

We apply [CutSquare](DirectFlaggedSchur/CutSquare.lean) in both cases.
In [LocalFaces](DirectFlaggedSchur/LocalFaces.lean) we check the local
blocks even in the presence of tight sets. At a top vertex we invoke
induction on the smaller alphabet. At a bottom vertex we use the
one-letter theorem. This proves `FlaggedSkewSchur.weightedMarked`
for all admissible factors and skew diagrams. We then apply
[`weakFlagTheorem_of_marked`](DirectFlaggedSchur.lean#L59-L71) to obtain the main theorem.

In [CutComparison](DirectFlaggedSchur/CutComparison.lean) we prove the
quadratic expansion. [SideCriterion](DirectFlaggedSchur/SideCriterion.lean)
reduces the two local tests to entry comparisons.
In [SwitchKernel](DirectFlaggedSchur/SwitchKernel.lean) we count the
possible second deletions. A switch that moves the middle prefix gives
a distinct second corner. A fixed prefix contributes a newly exposed
corner. In [CornerWeights](DirectFlaggedSchur/CornerWeights.lean)
we use monotonicity of the factors to bound the diagonal for a repeated
outer corner. On the one-letter side the diagonal agrees exactly.

The theorem allows empty rows and degree zero or one. The marked
inequality needs two requests, so in these low degrees there is no
content satisfying its size condition. The one-letter proof handles
the base of the alphabet induction. [RankEmpty](DirectFlaggedSchur/RankEmpty.lean)
handles missing feasible ranks. The tight split covers disconnected
upper ranks.

## Verification

The package pins Lean and Mathlib v4.35.0. We use the Lorentzian
predicate from [RealRooted](https://github.com/PerAlexandersson/RealRooted).
LeanLGV is also pinned in the dependency graph.

The [audit](check_axioms.lean) checks that the challenge statement agrees
with the proved statement by reflexivity. It checks the transitive axioms
of the final theorem, the weighted marked bound, the restricted square
inequality, support exchange and convergence. It rejects imports of the
earlier proof modules and checks that the padded theorem is absent from
the imported environment.

The [clean one-module baseline](https://github.com/PerAlexandersson/DirectFlaggedSchur/actions/runs/49019418569)
at `ac2c462` took 82 seconds for Lean and dependency setup, 15 seconds
for the default build and 3 seconds for the audit on GitHub Actions.
The [clean run of the complete proof](https://github.com/PerAlexandersson/DirectFlaggedSchur/actions/runs/49038265859)
at `c59c8ea` took 98 seconds for pinned dependencies and the Mathlib
cache, 105 seconds for the default build and 3 seconds for the audit.
It checked all 128 Lean library modules, including the root. Both
`weakFlagTheorem_direct` and `weightedMarked` use exactly the three
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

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
