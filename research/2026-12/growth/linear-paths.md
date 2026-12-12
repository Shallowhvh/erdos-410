# Positive divisor-sum equations in a finite system of linear maps

This lemma is used by [superpolynomial.md](superpolynomial.md).
It is a statement about finite-dimensional real algebra and does not
require integrality of the values. The direction of the maps is **backward**
in divisor-sum time.

## Statement

Take a finite directed graph. At each vertex there is a finite-dimensional
real vector space with fixed real polynomial functions $`P_i`$, a nonempty
list, and positive **even** integer exponents $`e_i`$. Each place also has a positive label $`d_i`$. Each edge has a real
linear map from its source space to its destination space. Assume every
nonempty closed word gives a composite linear map whose eigenvalues are
1 or have modulus strictly less than 1. Zero eigenvalues are allowed.

At a reverse edge, write $`q_j,f_j`$ for the source readouts and exponents,
and $`p_i,e_i`$ for those at its destination. There is a fixed matrix
of nonnegative integers $`c_{ij}`$ with column sums $`f_j`$. Require
also the fixed label identities $`e_i d_i=\sum_j c_{ij} h_j`$, where
$`h_j`$ are the labels at the source. Require
the following identities on a path:
```math
 F_{e_i}(p_i):=1+p_i+\cdots+p_i^{e_i}=\prod_j q_j^{c_{ij}}.    \tag{1}
```
The argument for $`p_i`$ is the image of the state that gives $`q_j`$.
The equations are therefore polynomial conditions on the source state.

**Lemma.** There is a finite bound, depending only on this system, on
the length of a path satisfying (1) and having **strictly positive**
readouts at all its vertices. Real initial states are unrestricted.

Two facts are important. We may not assume the same vector returns
when a vertex repeats. Also a polynomial identity obtained after many
iterations of a singular map need not hold at the initial vector.

## 1. Selecting a word with dense image on an algebraic set

Take the disjoint union of the vertex spaces with their Zariski
topologies on **real points**. This is Noetherian: descending chains
of closed subsets stabilize, by the Hilbert basis theorem and finiteness
of the graph. For the topological terminology see the
[Stacks Project, Section 5.9](https://stacks.math.columbia.edu/tag/0050).
Each word has closed conditions consisting of its source vertex and
all equalities (1) along it. Its linear map on the source vertex
extends continuously to the disjoint union, for example by the identity
elsewhere.

Suppose the positive paths satisfying (1) have unbounded length. Call
a set frequent if for some fixed positive integer $`A`$ arbitrarily
long such paths have at least $`n/A`$ of their $`n`$ states in it.
A finite union of infrequent sets is infrequent, by pigeonholing.
Choose a minimal frequent closed set $`U`$, possible by the descending
chain condition. Fix a witnessing $`A`$.

For every word of length from 1 through $`4A`$, with map $`M`$
and closed conditions $`G`$, consider
```math
 C=U\cap G\cap M^{-1}U.
```
If $`C\ne U`$, record $`C`$ as an exception set. If $`C=U`$ but the
closure of $`M(U)`$ is proper in $`U`$, record that closure instead.
All recorded sets are infrequent by minimality, so their finite
union is infrequent. After removing these exceptions there are still
arbitrarily long positive paths with at least $`n/(2A)`$ visits to
what remains of $`U`$. Two such visits have positive gap at most
$`4A`$, by partitioning times into blocks of length $`4A`$.

For the intervening word neither the departure nor the arrival is
exceptional. Thus $`U\subseteq G`$ and $`\overline{M(U)}=U`$.
In particular this is a closed word, since the nonempty $`U`$ lies
in its source vertex and the image lies in its destination.
The word can now be repeated from *any* real point of $`U`$ with
all equalities valid. Positivity is known only on the observed first
traversal from the particular departure point $`x`$.

This selection argument is formalized for arbitrary Noetherian spaces
in [Selection.lean](../formal/Selection.lean), theorem `SigmaSelection.select`.
Its finite segment families here are the words of bounded positive length,
with the additional observed condition that the readouts through the
whole word are positive.

## 2. The readouts of a repeated word must eventually be constant in time

Fix a real point of $`U`$ and follow repetitions of the word.
At each fixed phase, every readout after $`s`$ traversals has, for
$`s\ge s_0`$, the form
```math
 \sum_{\lambda\ne0} A_\lambda(s)\lambda^s                     \tag{2}
```
with polynomial coefficients and finitely many bases. Each base is 1
or has modulus strictly less than 1. This follows by Jordan form for
$`M`$, followed by the fixed linear maps to the phase and polynomial
evaluation. We may take $`s_0`$ to be the dimension of the initial
space plus one, independent of the point. All eigenvalues zero have
then disappeared. No readout is identically zero on this tail, since
it occurs in some product in (1) with positive exponent and every
$`F_{e_i}`$ is strictly positive on the real line.

Here are details that prevent cancellations between exponentially
decaying terms from giving a spurious periodic solution. The nonzero
bases generate a finitely generated subgroup of $`\mathbb C^*`$.
Pass to a positive power of the word killing its finite torsion
subgroup, keeping **all** intervening phases. Equivalently take all
residue classes of $`s`$ modulo that power. The new bases lie in a
free abelian group with generators $`\gamma_1,\ldots,\gamma_l`$.
In the new traversal variable $`t`$ the expressions belong to the ring
```math
 \mathcal R=\mathbb C[t][X_1^{\pm1},\ldots,X_l^{\pm1}],
 \qquad X_i=\gamma_i^t.
```
This represents sequences on sufficiently late integers injectively.
Indeed distinct nonzero exponentials are linearly independent over
polynomials in $`t`$. To isolate one, apply for each other base $`b`$
the difference operator $`(S-b)^{1+\deg A_b}`$, where $`S`$ is
forward shift. This kills its term and preserves the degree and
nonvanishing of the term being isolated. Thus (1) holds in the ring,
using $`S(t)=t+1,\ S(X_i)=\gamma_i X_i`$ across the phase boundary.

For a nonzero term with monomial $`X^a`$, define its weight to be
$`-\log|\gamma^a|`$, ignoring the polynomial in $`t`$.
The weight of a nonzero expression is the maximum weight of its terms.
Top parts multiply and weights add, since this Laurent polynomial ring
is an integral domain. Shift preserves weight. All readouts have
nonnegative weight. If $`P`$ has positive weight $`w`$, then
$`F_e(P)`$ has weight $`ew`$ and top part equal to the $`e`$-th
power of the top part of $`P`$. If the weight is zero, the readout
is a polynomial in $`t`$, since the only base of modulus 1 occurring
in it is 1. Its image under $`F_e`$ is nonzero and also has weight zero.

Consequently for each edge the weights satisfy
```math
 e_i w(p_i)=\sum_j c_{ij}w(q_j).
```
The places of positive weight are isolated from those of weight zero.
To check this, a zero-weight row uses only zero-weight columns. The sum of
the masses $`e_i d_i`$ over zero-weight rows is therefore no larger
than the sum of $`f_j h_j`$ over zero-weight columns. Around a cycle
all these inequalities are equalities. As all labels are positive,
no positive-weight row can use a zero-weight column either.

If there are positive weights, multiply the top-part identities
on this isolated subsystem, first within each edge and then around
the word, using the column sums. At the initial phase this gives
$`G=S(G)`$ for the nonzero product $`G`$ of the top parts of the
positive-weight readouts, raised to their respective exponents.
But $`G`$ is homogeneous of strictly positive weight. No such
expression can be fixed under shift: each nonzero polynomial
coefficient would satisfy $`A(t)=\gamma^a A(t+1)`$ with
$`|\gamma^a|<1`$, impossible by its leading coefficient.
This excludes all positive weights.

All readouts are now polynomials, real because they are real on
all sufficiently large integers. Apply the same isolation argument
to polynomial degrees. Indeed the degrees satisfy
$`e_i\deg p_i=\sum_j c_{ij}\deg q_j`$, also for constants by
positivity of $`F_e`$. No polynomial readout can have a real zero,
since it occurs with positive exponent on the right of (1).
This argument is at the level of polynomial identities and includes
the edge between the last and first phases. Every nonconstant
readout thus has degree at least 2.

If this nonconstant subsystem is nonempty, at each of its edges
multiply (1) over the subsystem. As $`t\to+\infty`$ on the real line,
```math
 \frac{\prod_j q_j(t)^{f_j}}{\prod_i p_i(t)^{e_i}}
    =\prod_i \frac{F_{e_i}(p_i(t))}{p_i(t)^{e_i}}
    =1+O(t^{-2})
```
with the argument shifted by one at the boundary where appropriate.
Around the full traversal this gives
$`G(t)/G(t+1)=1+O(t^{-2})`$ for the product of the nonconstant
readouts with their exponents at the initial phase. A polynomial
$`G`$ of degree $`D>0`$ has this ratio
$`1-D/t+O(t^{-2})`$, a contradiction.

The last polynomial comparison is formalized in
[PolynomialShift.lean](../formal/PolynomialShift.lean), theorem
`SigmaPolynomial.no_traversal`. It compares the top two coefficients
directly. For an edge the difference of the two products has degree at
most the common degree minus two. This persists under concatenation.
But for degree $`D>0`$ the coefficient of degree $`D-1`$ increases
by $`D`$ times the leading coefficient on translating by one.
The proof applies to nonempty products of nonconstant polynomials
having no real zeros. Isolating this subsystem is a written step.

The readouts are therefore constant along each residue class of
the original traversal variable. Returning to (2), a bounded periodic
tail there must be constant: the polynomial for base 1 is bounded
and hence constant, and all other terms tend to zero. In fact the
readout is constant for **all** $`s\ge s_0`$, since (2) holds from
that point and a difference from a constant vanishing eventually
has all coefficients zero by the difference-operator argument.

## 3. Returning to the observed positive traversal

Let $`P`$ be any readout of the initial vertex. We have proved
$`P(M^{s_0+1}y)=P(M^{s_0}y)`$ for every $`y\in U`$. Since
$`M^{s_0}(U)`$ is dense in $`U`$, the polynomial equality
$`P(My)=P(y)`$ holds throughout $`U`$, including the actual state
$`x`$ selected in Section 1. This is where dense image is needed.

On the positive traversal from $`x`$, each reverse step strictly
decreases the product of the readouts with their exponents:
```math
 \prod_j q_j^{f_j}=\prod_i F_{e_i}(p_i)>\prod_i p_i^{e_i}.
```
It cannot return to the same list of readouts. This proves the lemma.

The eigenvalue condition for the application will come from a finite
labelling of individual units of pole order. It rules out an unobserved
longer period with changing signs on later traversals.

[Selection.lean](../formal/Selection.lean) also proves the dense pullback step
and the abstract implication from eventual membership in a closed set
disjoint from observed states to bounded path lengths, as
`SigmaSelection.pullback` and `SigmaSelection.bounded`. In this use
the closed set is equality of the initial and returned readouts.
The construction of the Zariski example, spectrum calculations and
the reduction to polynomials in Section 2 remain written arguments.
