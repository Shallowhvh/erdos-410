# How to review the growth argument

**Erdős #410 remains open in this work.** The bound below is a research
claim awaiting independent review. It does not depend on the earlier
degree-14 result. The [research index](README.md) lists the supporting
notes and verification commands. The [audit](AUDIT.md) addresses
specific objections from two AI reviews.

## Shortest route to the new growth claim

The proposed unconditional bound is
```math
  \forall b>0\quad\exists K(b)\quad\forall n\ge2\quad
          \forall k\ge K(b),\qquad \sigma^k(n)>k^b .
```
It is a written proof requiring review. Read
[superpolynomial.md](growth/superpolynomial.md) with
[series.md](growth/series.md) and [linear-paths.md](growth/linear-paths.md).
The separate [rough-window proof](growth/rough.md) obtains a stronger
local statement, at the expense of using more arithmetic geometry.
The two proofs share the latter algebraic lemmas.

Key points to check in the shorter proof are as follows.

1. In a dyadic interval of values the sum of log gains up to the
   last term is at most $`\log 2`$. Each input with a prime through
   $`X^\delta`$ costs at least $`X^{-\delta}/2`$. Charge each
   of these inputs to at most $`\lceil\sqrt{\log X}\rceil+2`$
   windows and discard incomplete windows. The other starts
   are distinct integers with a long word of odd squares.
2. Suppose there are $`X^\epsilon`$ such integers for arbitrarily
   large $`X`$, for fixed $`\epsilon,\delta>0`$. The factor count is
   bounded. There are $`X^{o(1)}`$ allocation words. On a common word
   and a small box of final logarithms the inverse equations are
   analytic with a uniform radius. Column-stochastic matrices keep
   the inverse perturbations bounded over the whole word. Taylor
   approximation gives integer minors of absolute value less than
   one, bounding the rank independently of $`X`$.
3. After reducing to a bounded number of variables and equations,
   real quantifier elimination supplies a moving algebraic arc through
   a small neighborhood of an actual sample. The prime values there
   are positive real numbers satisfying the equations. The series at
   infinity have bounded orders. Evaluation at the positive point is
   recovered by a single real-linear functional on sufficiently many
   coefficients, without evaluating the series outside their domains.
4. Total pole order with multiplicity is bounded and nondecreasing.
   On a long interval of constancy, any interaction still possible
   with a nonpole costs a fixed fraction of $`\log X`$ in the bounded
   nonpole log sum. After removing these interactions the pole
   subsystem is independent. Heights and contraction under averaging
   give an unbounded run on which a rescaling makes all leading
   coefficients belong to a fixed finite set of roots of unity.
5. Truncated series yield a finite graph of linear maps with polynomial
   readouts. Distinguishing the individual units of pole order ensures
   that a closed product has only 1 on the unit circle, by orthogonal
   projection. A minimal frequent Zariski closed set gives a word
   observed with positive values whose map has dense image on that set.
   Repeating the word preserves its equations. Positivity is needed
   only on the original observation.
6. In the exponential-polynomial expressions for the repeated word,
   taking top parts by modulus rules out the decaying bases. The
   remaining nonconstant polynomials have no real root. The top two
   coefficients in the product then preclude translation by one.
   Eventual constancy pulls back by density, contradicting strict
   change of the product on the positive traversal.
7. Thus there are fewer than $`X^\epsilon`$ remaining starts.
   Sum over dyadic intervals, choosing both exponents small relative
   to $`1/b`$. This gives fewer than $`k+1`$ orbit terms below or
   equal to $`k^b`$, uniformly for all sufficiently large $`k`$.

## Two checks on the exponential-scale gap

* [blocks.md](orbits/blocks.md) and [SlowPrefixes.lean](formal/SlowPrefixes.lean)
  handle the quantifiers. For $`b=\log B`$, it suffices for disjoint
  completed blocks to pay $`c`$ per step **including all gaps**, with
  $`c>b`$ and successive endpoints satisfying $`t_{i+1}\le Lt_i`$
  for $`L<c/b`$. At an unfinished step $`k`$, the earlier completed
  total already exceeds $`bk`$ eventually. The polynomial proof
  only gives a gain on a scale tending to zero.
* [exceptional-runs.md](orbits/exceptional-runs.md) gives an equivalent
  test on a rare set of starts, via [slow-trees.md](support/slow-trees.md).
  With $`y=\log\log X,\ z=\log\log y`$, the set has count at most
  $`X\exp(-(1-o(1))y^2 z^{1/3})`$. At arbitrarily late slow record
  endpoints $`X`$ it must contain consecutive runs starting at
  almost all of the previous $`\lfloor\log X/(2C)\rfloor`$ orbit
  positions. Even this upper bound permits all these visits.
  [balance.md](orbits/balance.md) shows how even exact one-step local
  balance can fail to persist at the following step.

## Verification boundary

The [verification guide](README.md) distinguishes complete theorems,
conditional steps and finite tests. [Sixth.lean](formal/Sixth.lean) proves the
recurrence of prime sixth-power divisors independently of the growth claim.

For the shorter proof, Lean checks the [selection and pullback](formal/Selection.lean)
in step 5, the [projection argument](formal/Projection.lean) given finite overlap
data, and the [polynomial contradiction](formal/PolynomialShift.lean) in step 6.
The analytic and algebraic reductions in steps 2–4, construction of the
overlaps, passage to the weighted monomial action and elimination of
decaying bases still require written proofs. For the local route,
[BlockGrowth.lean](formal/BlockGrowth.lean) assumes the window estimate.

For the sparse-set argument, [SlowPrefixes.lean](formal/SlowPrefixes.lean) and
[Maximal.lean](formal/Maximal.lean) cover the record and maximal inequalities.
The counting estimates and their application at a scale varying with
the endpoint are written arguments.
