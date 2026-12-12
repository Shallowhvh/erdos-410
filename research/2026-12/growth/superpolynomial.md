# A uniform superpolynomial lower bound for full divisor-sum iteration

**Research draft. Written proof subject to review.** This result is
weaker than Erdős #410. It addresses the changing allocations left over
by a finite search on exponent profiles. It uses two algebraic lemmas,
proved in [linear-paths.md](linear-paths.md) and [series.md](series.md).

**Theorem.** Let $`a_0=n\ge2`$, $`a_{j+1}=\sigma(a_j)`$. For every
$`B>0`$ there is $`K(B)`$, independent of $`n`$, such that
```math
 a_k>k^B\qquad(k\ge K(B)).
```
In fact the number of terms of any orbit in $`[X/2,X]`$ is
$`X^{o(1)}`$ as an upper bound, uniformly in the initial integer.

The main point is a sparsity assertion for starting values. For fixed
$`0<\delta<1`$, put $`l=\lceil\sqrt{\log X}\rceil`$.
Consider the integers $`a>1`$ for which all terms
```math
 a,\sigma(a),\ldots,\sigma^{l+1}(a)
```
are at most $`X`$ and have **all** prime factors greater than
$`X^\delta`$. For every $`\epsilon>0`$ there are fewer than
$`X^\epsilon`$ such integers for all sufficiently large $`X`$.
Here powers of the function mean composition.

The proof supposes there are many such integers. It first turns their
prime values into linear forms in a bounded number of coordinates,
using a determinant estimate. A varying family of solutions of the
factorization equations then gives Laurent series with bounded pole
orders. After controlling the leading coefficients, long stretches of
these series would give the forbidden paths of [series.md](series.md).
The bounds are ineffective as presented. Logs are natural.

## 1. Factoring a common word

Fix $`\delta,\epsilon`$ and suppose at least $`X^\epsilon`$ starting
values qualify for arbitrarily large $`X`$. Work along such a sequence.
There are at most $`E=\lceil 1/\delta\rceil`$ prime factors counted
with multiplicity at each time. All terms are odd for large $`X`$.
An odd integer has odd divisor sum if and only if it is a square, by
the prime-power formula. Discard the last term to retain $`l`$
transitions between odd squares.

At each time order the prime factors without repetitions. For a
transition let $`p_i,e_i`$ be the primes and their positive even
exponents at its input and $`q_j,f_j`$ those at its output.
Record the exponents and all the allocations
```math
 F_{e_i}(p_i)=1+p_i+\cdots+p_i^{e_i}=\prod_j q_j^{c_{ij}},
 \qquad \sum_i c_{ij}=f_j.                                      \tag{1}
```
These nonnegative integers exist by multiplicativity, and together
with the exponent lists take only boundedly many possibilities.
There are $`\exp(O_E(l))=X^{o(1)}`$ words. Retain many starts with
the same entire word.

For an input vector write $`x_i=e_i\log p_i`$, and for its successor
$`y_j=f_j\log q_j`$. With $`A_{ij}=c_{ij}/f_j`$, (1) implies
```math
 x_i+b_{e_i}(x_i)=(Ay)_i,\qquad
 b_e(x)=\log\left(1+\sum_{s=1}^e\exp(-s x/e)\right).            \tag{2}
```
All matrices $`A`$ are nonnegative with column sums 1. In particular
their operator 1-norms, even on complex vectors, are 1.

## 2. A uniform bound on the linear dimension

Partition the final log vectors into boxes of side $`X^{-\eta}`$
where $`0<\eta<\epsilon/(4E)`$. There are
$`O_E((1+X^\eta\log X)^E)`$ boxes. By the preceding word count we
can retain at least $`X^{\epsilon/2}`$ different starts sharing
a word and a box. Form a matrix with these starts as rows, taking
as columns the **ordinary primes** at all the places of the word.
The number of columns grows with $`l`$.

**Analytic estimate.** All these prime columns are evaluations of
analytic functions of the last log vector, on a polydisc of radius
bounded below in terms of $`E`$, bounded there by $`O_E(X)`$.
To see this, use one row as reference. Within complex distance 2
of any reference log coordinate, $`b_e`$ and its derivative are
$`O_E(X^{-\delta})`$ by the series for the logarithm near 1.
At a reverse step solve (2) about the reference solution. For
a perturbation $`u`$ of $`y`$ with $`\|u\|_1\le1`$, the equation
for the perturbation $`v`$ of $`x`$ is
```math
 v_i=(Au)_i-(b_{e_i}(x_i+v_i)-b_{e_i}(x_i)).
```
This is a contraction of the closed 1-norm ball of radius 2 into
itself for large $`X`$. Iteration gives a holomorphic solution with
$`\|v\|_1\le(1-O_E(X^{-\delta}))^{-1}\|u\|_1`$, where the
subtracted quantity is a nonnegative derivative bound.
Starting with final 1-norm less than $`1/2`$, all perturbations
remain below 1 because $`lX^{-\delta}\to0`$. The local solutions
agree with every real sample row: the function $`x+b_e(x)`$ is
strictly increasing on the real line, being
$`\log F_e(\exp(x/e))`$. Exponentiating the resulting log
coordinates divided by their exponents proves the estimate.

Fix $`r`$ with $`(r+1)\eta>3`$. By Taylor expansion at the
reference final log vector and the Cauchy estimates, every column is
approximated by a polynomial of degree at most $`r`$ with absolute
errors $`O_{E,r}(X^{1-(r+1)\eta})`$ on the chosen samples.
The approximate columns have rank at most
$`m=\binom{E+r}{r}`$. Every $`2m`$-rowed square minor of the
original matrix has determinant
```math
 O_{E,r}\big(X^{2m-m(r+1)\eta}\big)=o(1).
```
Indeed expand by multilinearity in the columns. At least $`m`$
columns must be error columns for a nonzero term. The determinants
are integers, so **all** these minors vanish, with uniformity coming
from the analytic bound. Hence the prime matrix has rank $`b<2m`$.

Use $`b`$ independent columns as coordinates $`Y_1,\ldots,Y_b`$.
Every place in the entire word is a rational linear form in these
coordinates. Its coefficients have numerator and denominator at most
$`X^{O(1)}`$ by Cramer's rule using a nonsingular minor of the basis
columns. Substituting in (1) gives real polynomial equations of bounded
degree (at most $`E`$) and, after clearing denominators, integer
coefficients at most $`X^{O(1)}`$ in absolute value. Only a bounded
number of equations are needed. Take a basis from their list in
the space of polynomials of degree at most $`E`$ in $`b`$ variables.
Write $`V`$ for their common real zero set. It contains all sample
points; the initial places on them distinguish the different starts.
All bounds called fixed or bounded henceforth are independent of
$`X`$ and of the word.

## 3. An algebraic family and one place over infinity

We give details of the dependence on coefficients in this step.
Use [quantifier elimination for real closed fields, Theorem 3.1](https://tboege.de/teaching/real-aalto/real-3.pdf#page=1).
A fixed first-order formula in ordered rings, with the coefficients
as **parameters**, is equivalent to a fixed Boolean combination of
polynomial sign tests. For integer parameters of magnitude
$`X^{O(1)}`$, these tests after specialization have bounded degrees
and integer coefficients of magnitude $`X^{O(1)}`$, clearing fixed
denominators. Rational parameters of bounded numerator and denominator
in the same sense are handled by clearing denominators or by treating
the two integers as separate parameters. There are only boundedly
many formats for the equations just obtained.

Some initial place, a linear form $`L`$, takes unboundedly many
distinct sample values as $`X`$ grows, by the bound on the number
of initial places. The set of values taken at points where $`L`$
is locally constant on $`V`$ has bounded cardinality. Indeed this set
is countable, since each such fiber contains a nonempty relatively
open subset and $`V`$ has a countable base. The condition is expressed
by quantifying a point, a positive radius, and all points of $`V`$
in that ball. Hence it is semialgebraic of fixed format in the value.
A countable such subset of the line consists of boundedly many points,
by the bound on the number of real roots of the nonzero test polynomials.
Thus there is an actual sample point $`Y^*`$ at which $`L`$ is
not locally constant.

Take a closed ball about $`Y^*`$ of radius $`1/\lceil X\rceil^C`$
with $`C`$ fixed sufficiently large. By the coefficient bounds every
prime form on the ball is between $`X^\delta/2`$ and $`2X`$.
For some choice of sign, for every sufficiently small $`t>0`$ there
is a point of $`V`$ in this ball with
```math
 L(Y)=L(Y^*)\pm t.                                               \tag{3}
```
Indeed the set of allowable signed differences is semialgebraic
and has 0 as a limit point of nonzero values. Choose the lexicographically
least such $`Y=Y(t)`$ for that sign, possible by compactness.
It is a semialgebraic function by its defining formula.

For every rational prime form $`P`$ in the word, the graph of
$`P(Y(t))`$ is given by a fixed-format collection of polynomial
tests in $`t,u`$, with coefficients as bounded above. Apart from zero
polynomials, at least one test polynomial must vanish at each graph
point, else the graph would have interior. Taking the product of the
nonzero test polynomials gives a nonzero equation
```math
 Q_P(t,P(Y(t)))=0,                                               \tag{4}
```
where $`Q_P\in\mathbb Z[t,u]`$ has bounded degree and coefficient
size $`X^{O(1)}`$. This applies in particular to each basis variable.
For **every real linear combination** of the basis variables it gives
a nonzero equation of bounded degree over the reals, since arbitrary
coefficients can be included as additional parameters. No size estimate
is needed for the latter equations.

Take the field generated by these germs at $`0^+`$ over
$`\mathbb C(t)`$. This is a finite algebraic extension by (4).
To see that the field description is legitimate, semialgebraic
functions with real and imaginary parts semialgebraic form a field
of germs: a nonzero germ is eventually nonzero by the one-variable
sign description. Use the
[Newton–Puiseux theorem in characteristic zero](https://www.csd.uwo.ca/~mmorenom/Publications/Polynomials_over_power_series_and_their_applications_tutorial.PDF#page=35)
to embed the extension into formal Puiseux series at $`t=\infty`$
over $`\mathbb C`$, fixing $`\mathbb C(t)`$.
The common denominator of exponents can be bounded. In lowest terms
an individual series with denominator $`d`$ in powers of $`1/t`$
has $`d`$ distinct rotations by roots of unity, all satisfying its
polynomial over $`\mathbb C(t)`$. Thus each basis variable has
denominator bounded by its degree in (4). Use a fixed factorial
multiple $`N`$ of all possible denominators and set $`t=z^{-N}`$.
We now have Laurent series in $`z`$, satisfying (1), with at least
one **initial** pole by (3).

There is a fixed integer $`D\ge1`$ such that every nonzero real linear
combination of the basis functions has order in $`[-D,D]`$. Indeed
if the order is $`s`$, the lowest order in its polynomial equation
is attained at least twice among the terms with orders $`-Ni+sj`$
from distinct monomials $`t^i u^j`$. The tied monomials have different
$`j`$, giving the bound by the uniform degree. For any actual place
the leading coefficient of its series is algebraic of bounded degree
and logarithmic height $`O(\log X)`$. It solves the nonzero integer
equation obtained by taking the terms of lowest order in (4), whose
coefficients are bounded by $`X^{O(1)}`$. The height bound follows
for example by the Mahler measure bound for a factor of an integer
polynomial, or by bounding all roots and the leading coefficient
of its primitive minimal polynomial.

Finally the slice of coefficients of orders $`-D,\ldots,D`$
is injective on the real vector space of the function germs spanned
by the basis. Evaluation on that space at a common sufficiently small
real $`t>0`$ is well-defined on the germs: take a finite basis for
the linear relations among the basis functions and go below all
their thresholds. At that evaluation all readouts still lie between
$`X^\delta/2`$ and $`2X`$, and satisfy (1). It follows by linear
extension that a single real-linear functional of the indicated
Laurent coefficients gives those readouts. The same remains true
if a common nonzero constant rescales the local variable $`z`$.
This argument does not require evaluating the series at infinity
to recover a real point near zero.

## 4. Isolating the poles

At any edge use $`d_i,h_j`$ for the pole orders of $`p_i,q_j`$
respectively, with 0 for no pole. From (1),
```math
 e_i d_i\le\sum_j c_{ij}h_j.
```
For a pole this follows because the left side of (1) has pole order
$`e_i d_i`$ and zeros in the product can only reduce pole order.
For a nonpole the inequality is automatic. Hence the mass
$`W=\sum_i e_i d_i`$ is nondecreasing along the original direction,
using the column sums. It is a positive integer by the initial pole
and is bounded by $`ED`$. There is a consecutive interval of
$`\gg l`$ edges on which it is constant. On every such edge equality
holds in every row.

A row with $`d_i=0`$ now uses only columns with $`h_j=0`$. We must
also exclude the opposite interaction. Use the positive real
evaluations from Section 3 in the log identity (2). The sum of their
log coordinates over nonpoles is nondecreasing on this interval.
In fact its increase equals
```math
 \sum_{i:d_i=0} b_{e_i}(x_i)
 + \sum_{j:h_j=0}\sum_{i:d_i>0} A_{ij} y_j .
```
Both terms are nonnegative. If a pole row uses a nonpole column,
this is at least $`\log(X^\delta/2)`$, since
$`A_{ij}y_j=c_{ij}\log q_j`$ for the evaluated positive numbers.
The total nonpole log sum is at most $`E\log(2X)`$.
Only boundedly many such edges occur. Take a further interval still
of length $`\gg l`$ with none. Retain just the poles. This nonempty
subsystem satisfies (1) on its own, both in the series and in the
positive real evaluations. Now all labels $`d_i,h_j`$ are positive.

## 5. Controlling leading coefficients

Write $`a_i,b_j`$ for the leading coefficients at an edge. They are
nonzero algebraic numbers of bounded degree and logarithmic height
$`O(\log X)`$. By the exact leading terms in (1),
```math
 a_i^{e_i}=\prod_j b_j^{c_{ij}},\qquad
 e_i d_i=\sum_j c_{ij}h_j.                                    \tag{5}
```
Pass to the multiplicative group of nonzero algebraic numbers modulo
roots of unity, written additively with class $`[a]`$. It is a rational
vector space by taking roots. The absolute logarithmic Weil height
is a norm there, by homogeneity, subadditivity and Kronecker's theorem.
By Northcott's theorem distinct elements among
$`[a_i]/d_i,[b_j]/h_j`$, over the whole interval, are separated by
a fixed positive distance $`\kappa`$. Indeed the difference is
represented by a quotient of roots of algebraic numbers with both
degrees and root indices bounded, so has bounded degree. The height
of such a nontorsion number is bounded below away from 0.
See [Pottmeyer, Theorem 2.3.8 and Lemma 2.3.9](https://esaga.uni-due.de/f/lukas.pottmeyer/DioApp.pdf#page=56).

Use $`W`$ distinguishable labels, with $`e_i d_i`$ labels per
place, matching $`c_{ij}h_j`$ labels across each pair of places.
The row and column sums in (5) and (1) permit this successively.
Give each label in a block the value $`[a_i]/d_i`$ or
$`[b_j]/h_j`$ of its place. In **reverse** time (5) says exactly
that every step replaces the values in each new block by their
arithmetic mean. All diameters are $`O(\log X)`$.

Here is the counting fact we need. For $`W`$ labels in a normed
rational vector space, start with diameter at most $`H`$, and replace
values by block averages according to arbitrary successive partitions.
Suppose at all times distinct values are separated by at least
$`\kappa>0`$. Then the number of steps at which any value changes is
```math
 O_W\big((1+\log(1+H/\kappa))^{W-1}\big).                     \tag{6}
```
To prove this, take consecutive minimal intervals of steps in which
the union of the graphs joining labels averaged together is connected.
An unfinished last interval is allowed. Over $`W-1`$ complete such
intervals, every final value is a convex combination containing
at least $`W^{-(W-1)}`$ of one fixed original label, say label 1
(for $`W=1`$ there is nothing to prove). Track its coefficient:
the set with positive coefficient can only expand, and the least
positive coefficient can drop by a factor at most $`W`$ each time
it expands. Without expansion it cannot drop. Each connected interval
expands this set at least once until it is full. Thus the diameter is
multiplied by at most $`1-W^{-(W-1)}`$ over those intervals. This
uses the triangle inequality for differences of convex combinations
after removing the common part. Once the diameter is below
$`\kappa`$, no value can change. Up to that point the number of
complete intervals is $`O_W(1+\log(1+H/\kappa))`$. Delete the last
step of each minimal connected interval. The remaining pieces, and
any unfinished interval, split into independent systems of strictly
fewer labels. Induct on $`W`$, bounding changes in all those systems
and adding back the deleted steps. This proves (6).

It follows that all but $`O((1+\log\log X)^{ED})`$ of the edges
in our interval preserve every label value. As the length is
$`\gg\sqrt{\log X}`$, there is a contiguous subinterval of length
tending to infinity without any changes. Along it, each incidence
$`c_{ij}>0`$ gives $`[a_i]/d_i=[b_j]/h_j`$.

Take one connected component in the undirected graph of places with
these incidences, keeping the time indices separate. Every row and
column has an incidence, so the component runs through all times of
the subinterval. The equations and positive readouts still restrict
to it. There is one nonzero algebraic number $`C`$ of bounded degree
such that the leading coefficients at all its places are of the
form $`\zeta_i C^{d_i}`$ with $`\zeta_i`$ roots of unity. Take
$`C`$ to be a $`d_i`$-th root at one place and use connectedness.
All $`\zeta_i`$ have bounded degree, hence belong to a fixed finite set.
Replace $`z`$ by $`C z`$ in every series, making those roots of unity
the leading coefficients. Section 3 shows that the common real-linear
functional giving positive readouts still exists.

We have exactly the data of [series.md](series.md), with $`R=D`$
and all bounds fixed, on a path of unbounded length. That lemma gives
a contradiction. This proves the sparsity assertion.

## 6. Returning to one orbit, including incomplete windows

The terms in $`[X/2,X]`$ of any one orbit form a consecutive segment
without repetitions, since $`\sigma(a)>a`$ for $`a>1`$. All but
possibly the last have their immediate successor in the segment, and
the sum of their log gains is at most $`\log 2`$. If a prime
$`p\le X^\delta`$ divides such an input, its gain is at least
$`\log(1+X^{-\delta})\ge X^{-\delta}/2`$. There are therefore at
most $`1+2X^\delta\log 2`$ terms with such a prime, counting also
the possible last one.

Each such term spoils at most $`l+2`$ of the length-$`(l+2)`$
windows in the sparsity assertion. The number of starting positions
with an incomplete final window is at most $`l+1`$. For every other
position the starting integer is counted by sparsity, and these
integers are distinct. Thus the whole segment has length at most
```math
 X^\epsilon+(l+2)(1+2X^\delta\log 2)+l+1.
```
Choosing $`\delta,\epsilon`$ arbitrarily small proves the claimed
uniform $`X^{o(1)}`$ upper bound. For any fixed $`B>0`$ the number
of orbit terms at most $`Y`$ is consequently $`O_B(Y^{1/(2B)})`$
by summing dyadically and bounding the finitely many small terms by
their number of possible integer values. Taking $`Y=k^B`$ gives
$`O_B(\sqrt k)< k+1`$ for all sufficiently large $`k`$. If
$`a_k\le k^B`$ the first $`k+1`$ terms would all be in this count.
This proves the theorem for all sufficiently large $`k`$, uniformly
in the start.

## What this leaves open

This proof is on a power scale in $`X`$. It spends a fixed positive
power on selecting a word and nearby final coordinates. It also needs
a fixed bound on the number of prime factors to make the dimension
and pole orders bounded. A prefix with $`\log a_k\le Ck`$ need not
spend even two steps in each dyadic interval. The proof gives no
contradiction from that hypothesis, and does not prove an exponential
lower bound.
