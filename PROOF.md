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
Each column of a tableau gives a set of letters. Conversely, we can
fill the columns independently in strictly increasing order within
the row flags, then sort each row. This preserves the flags and the
content. Why do the columns still increase strictly?

In [RowSort](DirectFlaggedSchur/RowSort.lean) we fix a letter $k$ and
shade the inner shape in two consecutive rows. We also shade entries
less than $k$ in the upper row and at most $k$ in the lower row.
By strict increase down columns, every shaded cell below has a shaded
cell above it. Sorting preserves the two counts and makes the shaded
cells in each row an initial segment. The upper segment is at least
as long as the lower one, so any entry above a $k$ is still less
than $k$. Thus the support consists of all sums of feasible column
contents.

For [one column](DirectFlaggedSchur/ColumnExchange.lean), let $f,g$ be
strictly increasing fillings satisfying the row flags. Suppose we wish
to replace a letter $f(r)$ absent from $g$. We may assume $f(r)<g(r)$
by reversing both orders if necessary. Take the last row $s$ with
$f(s)<g(s)$. Then $g(s)$ is absent from $f$. Indeed, if $f(t)=g(s)$,
then $s<t$ and $f(t)=g(s)<g(t)$, contradicting our choice of $s$.

We can therefore take the least letter $j>f(r)$ in $g$ absent from $f$.
Replace $f(r)$ by $j$ and sort the column. Each changed row $u$ receives
the successor of $f(u)$ among the old letters together with $j$.
Why is this successor at most $g(u)$? Apply the same last-row argument
through row $u$. It gives a letter $g(s)$ with $f(r)<g(s)\le g(u)$
absent from the first column through row $u$. Either $g(s)$ occurs
farther down that column or $j\le g(s)$. In both cases the successor
is at most $g(s)$, so the new entry lies within the flags.

For [a family of columns](DirectFlaggedSchur/FamilyExchange.lean),
let $X,Y$ have contents $\alpha,\beta$ with $\alpha_i>\beta_i$.
Consider all feasible families $Z$ of content $\alpha-e_i+e_j$,
where $j$ may vary. We can take $Z=X$ and $j=i$. Choose $Z$ and $j$
to minimize $\sum_s |Z_s\setminus Y_s|$.

If $\alpha_j\geq\beta_j$, then $Z$ contains more copies of $j$ than
$Y$ does, even when $j=i$. Hence $j\in Z_s\setminus Y_s$ for some
column $s$. By exchange in that column we can replace $j$ with a
letter in $Y_s\setminus Z_s$. This decreases the sum, a contradiction.
Thus $\alpha_j<\beta_j$.

This proves the exchange condition used by the main theorem.
In `flagged_symmetric_exchange` we prove the stronger statement that
for some $j$ with $\alpha_j<\beta_j$, both $\alpha-e_i+e_j$ and
$\beta-e_j+e_i$ belong to the support.

The theorem `weakFlagTheorem_of_marked` reduces the goal to
`WeightedMarkedTheorem` in [LetterSlice](DirectFlaggedSchur/LetterSlice.lean).
In [RowEquiv](DirectFlaggedSchur/RowEquiv.lean) we identify a tableau
with its sequence of row multisets. We recover the filling by
reading the sorted rows, just as in the support proof (`tableau_columns`).
At each cut, a row that must be full contributes a common factor and
an inverse factor for every cell in the prefix. This gives the
coefficient identity in
[CellCoefficients](DirectFlaggedSchur/CellCoefficients.lean).
We prove the marked inequality by induction on the alphabet size.

## The last-letter cut

* In [Vacancy](DirectFlaggedSchur/Vacancy.lean) we choose a placement
  with a vacancy in a shortest possible column. One transfer then makes
  room in any column that can have a vacancy. The letters common to all
  such columns form a tight set. If all columns are full, we use the
  whole alphabet.
* In [StripObstruction](DirectFlaggedSchur/StripObstruction.lean)
  we keep the last letter fixed and try to leave a vacancy in a tallest
  unselected column. If this fails, we obtain a tight set of letters
  containing the last letter. A set is tight if its letters together
  occupy as many cells as the column heights allow.
* In [Greedy](DirectFlaggedSchur/Greedy.lean) we count the letters in
  every placement. For a tight set $Z$, call a column tall if its
  height exceeds $|Z|$. Every short column is full and uses only letters
  in $Z$. Every tall column contains all of $Z$. Thus the $k$ tall
  columns together contain $\min(\gamma_i,k)$ copies of each letter $i$.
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
* Suppose the cut consists of one chain with endpoint masses $l,r>0$.
  The two local tests give $lA\le x^2$ and $rD\le y^2$, where $A,D$
  are the endpoint values and $x,y$ are the two middle values.
  We multiply by $r^2$ and $l^2$, respectively, and add $2lrxy$
  to both sides of the sum. This gives
  $lr(lD+2xy+Ar)\le(ly+xr)^2$. We prove this special case in
  [RestrictedSquare](DirectFlaggedSchur/RestrictedSquare.lean)
  as `single_chain_square`. When chains share edges we need a common
  choice of coordinates for all the local tests.
* In [SwitchExcess](DirectFlaggedSchur/SwitchExcess.lean) let $a,b$
  be the two endpoint coordinates of a chain and $c,d$ those of the
  switched chain, in the same order. The middle coordinates are their
  complements with respect to $z$. In `switch_table` we add the four products

  $$
  ac+bd+(z-a)(z-b)+(z-c)(z-d)=z^2+(a+d-z)(b+c-z).
  $$

  The diagonal sums agree, so the last product is a square. For a domino
  the two chains coincide and we count both middle products.
* In `cut_expansion` we sum to obtain the global quadratic $Q+2zC+z^2W$ plus squares independent
  of $z$. Here $W$ is the total weight of the chains. At $z=-C/W$ the
  local slopes sum to zero. We choose vertex labels to make each slope zero.
* In [Poisson](DirectFlaggedSchur/Poisson.lean) we raise one label by one.
  Each neighbor loses the weight of the joining edge and the chosen vertex
  gains their sum. Consider a linear combination of slopes unchanged by
  every such move. At a vertex of largest coefficient, `slope_transfer`
  forces every neighbor to have that coefficient too. By connectivity
  all coefficients agree, so the combination vanishes. This proves
  solvability by linear duality in `balance_slopes`.
* In [CutLabels](DirectFlaggedSchur/CutLabels.lean) we multiply each
  endpoint equation by its positive mass. The two ends of each edge
  then have equal weights. We apply `cut_labels_at` at the prescribed
  minimum. We absorb $z/2$ into each endpoint label, so that the
  endpoint coordinates are differences of labels.
* In [RestrictedSquare](DirectFlaggedSchur/RestrictedSquare.lean)
  `cut_remainder` keeps the square from every chain. Dropping these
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
each column in increasing order and sort each row. We can prove
strictness by finding a single pair of entries that were in the same
column before sorting.

Fix two rows sharing column $c$. Take the upper row from $c$ to the
right and the lower row from $c$ to the left, including $c$ both times.
In a skew shape these two segments cover every column occupied by
either row and count $c$ twice. Trace their entries back to the original
columns. The two sets of columns must meet (`shared_column`).
If $a,b$ were the entries in such a column, the sorted entries $x,y$
in column $c$ satisfy $x\le a<b\le y$. In fact, any uniform lower
bound on the gaps $b-a$ survives sorting. This proves
`StrictColumns.sort_rows`. Row flags are preserved since no entry
changes rows.

This construction proves positivity of the bottom masses. At the top,
the remaining cells form a horizontal strip and the one-letter mass is one.

In [TopConnected](DirectFlaggedSchur/TopConnected.lean) we order columns
by decreasing height and break ties from right to left. To prove
connectivity, we take a function on top vertices that agrees on pairs
with a common middle neighbor. For each value of this function we
choose a strip covering the longest initial segment of the order
(see `initial_strip` in [StripMaximum](DirectFlaggedSchur/StripMaximum.lean)).

Suppose this strip skips a column before its last one. We try to exchange
the first omitted column with the last selected one. The two strips
would share a middle neighbor and hence have the same value. Since the
new strip would cover a longer initial segment, the exchange must fail.
This gives a tight set containing the last letter. If no exchange fails,
each value occurs on the same initial strip, so the function is constant.

In [GreedyCut](DirectFlaggedSchur/GreedyCut.lean) we apply the cut bound
directly when the upper two ranks are connected. Every bottom vertex
has a middle neighbor, so the entire graph is then connected. For a
disconnected graph, `counts_of_not_cutConnected` in
[CutSquare](DirectFlaggedSchur/CutSquare.lean) gives the common height
threshold and the multiplicities on the tall columns.

To factor the marked matrix, we first determine the contents of the
two parts. Let $Z$ be the tight set, with $k$ tall columns and $s$
cells in short columns. Fix the two requests in a nonzero entry.
The marks lie in tall columns and the extra letters lie outside $Z$.
Thus the ordinary filling contains exactly $s+k|Z|$ letters from $Z$.
Each letter in $Z$ occurs at most $k$ times in the tall part. Each other
letter occurs there at most as often as in the entire filling.
The sum of these bounds is the total number of letters minus $s$,
exactly the number of letters in tall columns. Thus every bound
is attained, as we prove in
[`Tight.split_counts`](DirectFlaggedSchur/SplitCounts.lean).

We factor out the weighted count on the short columns in
[SplitMatrix](DirectFlaggedSchur/SplitMatrix.lean).
By [ShortBoundary](DirectFlaggedSchur/ShortBoundary.lean), removing
the short columns creates no new corners. In `markedMatrix_delete` we
keep every letter and exactly the corner indices in tall columns.
The common factor is positive if the original matrix is nonzero.

To check the row inequalities in
[ShortComparison](DirectFlaggedSchur/ShortComparison.lean), suppose
a tall column lies to the left of a short one. Fix a row where both
have entries. From the top of the original tall column through this
row, the short column has a cell in every row. Its letters are distinct
and belong to $Z$, so each occurs in the tall column. They cannot all
occur strictly above the chosen row. Thus the tall entry in that row
is at most the short entry. For a tall column on the right we count
from the bottom.

For a repeated mark we apply the corner argument twice. After both
marked cells are removed, the column of the second cell must still
contain every letter of $Z$ in any contributing filling.
Just before we remove that cell, its column therefore has more than
$|Z|$ cells. It is still tall, so `newlyExposed_of_tall_letters` shows
that the second cell is also a corner when we restore the short columns.

We close the gaps between tall columns in increasing order and keep all
row numbers. In [ColumnMatrix](DirectFlaggedSchur/ColumnMatrix.lean)
we show that this preserves every marked matrix entry, including repeated
corners.

The remaining diagram has width $k$ and the largest letter has
multiplicity $k$. Each top strip must use every column. Its columns
determine the strip, so there is at most one top vertex. We can now
apply the same cut bound.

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
