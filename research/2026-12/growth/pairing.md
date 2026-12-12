# A restriction on matching two sets of inverse branches

Write $`F(X)=1+X+\cdots+X^e`$, with $`e\ge4`$ even. Use the
convergent Laurent expansion at infinity
```math
 z(W)=W-\frac1e+\sum_{i\ge1} a_i W^{-i},\qquad F(z(W))=W^e .
```
This is obtained by the implicit function theorem after dividing by
$`W^e`$, selecting the root with leading coefficient 1. Its coefficients
are rational. For large positive integers $`p,q`$ put
$`P=F(p)^{1/e}, Q=F(q)^{1/e}`$, using positive roots.
Let $`\mu_e`$ be the $`e`$-th roots of unity.

**Proposition.** Fix $`0<\delta<1`$. For all sufficiently large $`X`$
there do not exist distinct integers $`p,q\in[X^\delta,X]`$ and a
unit $`u\bmod e`$ such that
```math
 \big\{(z(\zeta P),z(\zeta^u Q)):\zeta\in\mu_e\big\}             \tag{1}
```
is invariant under every automorphism of $`\overline{\mathbb Q}`$
over $`\mathbb Q`$. The invariance is of the set of **pairs**.
The assertion would fail at $`e=2`$, where both lists consist of
integers.

This is useful when local monodromy couples two rows even after
some of the other rows have been fixed. The following proof requires
no assertion on irreducibility after integer specialization.

## 1. A polynomial curve containing the points

Suppose there is an infinite sequence of counterexamples, with
$`X\to\infty`$. Pass to a subsequence with fixed $`u`$ and
$`\log p/\log X\to b,\ \log q/\log X\to c`$, so $`b,c>0`$.
Every mixed moment
```math
 T_{ij}(p,q)=\sum_{\zeta\in\mu_e} z(\zeta P)^i z(\zeta^u Q)^j
 \quad(0\le i,j< e)
```
is a rational algebraic integer and hence an integer. As functions
of independent variables $`p,q`$ near infinity these moments are
algebraic, with rational Laurent coefficients in powers of $`1/p,1/q`$
and only bounded initial poles in each variable. Indeed
$`P=p(1+p^{-1}+\cdots+p^{-e})^{1/e}`$ and similarly for $`Q`$;
summing the powers of $`\zeta`$ preserves rationality. The moments
are integral over $`\mathbb Q[p,q]`$, by the monic equations for the roots.

Together these functions generate an extension of $`\mathbb C(p,q)`$
of degree at least $`(e-1)!>2`$. For clarity, the monodromy of
$`F(Z)=V`$ is $`S_e`$, by the simple and distinct critical values
argument in [concentration.md](../support/concentration.md). Continue around
loops fixing the marked root $`p`$. Every permutation of the other
$`e-1`$ roots is realized by such a loop, which lifts to a closed
loop of $`p`$ with $`F(p)=V`$. Keep $`q`$ fixed. The resulting
pairings give distinct moment lists by the two invertible Vandermonde
matrices of the two lists of roots. In matrix notation the moments
are the product of the first Vandermonde, the matching permutation,
and the transpose of the second Vandermonde. Analytic continuation
preserves identities of germs, giving the degree assertion.

Choose three monomials in the moments linearly independent over
$`\mathbb C(p,q)`$. Multiply each by $`p^i q^j`$ with
$`0\le i\le T/b,\ 0\le j\le T/c`$, for a large fixed integer $`T`$.
These are $`3T^2/(bc)+O(T)`$ independent functions. In their convergent
expansions the exponents $`(i,j)`$, now possibly negative, satisfy
$`i\le T/b+O(1),\ j\le T/c+O(1)`$.
There are at most $`2T^2/(bc)+O(T)`$ possible exponents in this box
with $`bi+cj\ge0`$, by the area of the resulting triangle
and a boundary error of order $`T`$. An integer linear combination
kills all those terms and gives a nonzero algebraic function.
Its value tends to zero along the subsequence. To see this first
truncate both Laurent expansions sufficiently far, since $`T`$ is
fixed and $`p,q\ge X^\delta`$. The analytic remainders then tend
to zero even after multiplication by all the allowed positive powers.
Every remaining term in the finite sum tends to zero by the strict
inequality $`bi+cj<0`$.

This value is integral, so eventually vanishes. Clearing denominators
in a minimal polynomial of the nonzero function over $`\mathbb Q(p,q)`$
shows that the pairs lie on a fixed plane algebraic curve, by taking
the nonzero constant term. Since the moments are integral over
$`\mathbb Q[p,q]`$ there is an irreducible algebraic curve carrying
an infinite subsequence of the integer points $`(p,q,(T_{ij}))`$.
Indeed take their Zariski closure, finite over the plane curve as
a closed subset of the variety given by the monic equations.
One can take the component geometrically irreducible and defined
over $`\mathbb Q`$, since distinct conjugate curves intersect in at
most finitely many points. Both $`p,q`$ are nonconstant on it.

## 2. The degrees on that curve are comparable

Let $`C`$ be the smooth projective model. By
[Siegel's integral-point theorem, as recalled by Zannier, §1.2](https://link.springer.com/article/10.1007/s00209-022-03030-7),
the genus is zero and there are at most two points at infinity.
The statement applies to the normalization since its generators
over the affine coordinate ring are integral and thus take rational
values of bounded denominator at nonsingular integral points.
Here and below finitely many singular points can be discarded.
If there are two poles in the union of the pole sets of $`p,q`$,
they are conjugate over $`\mathbb Q`$. Otherwise both would be rational
and a rational parameter with zero and pole at those two points,
together with its reciprocal, would be regular on the affine
normalization. Each then has bounded denominators at the points in
question by integrality, giving only finitely many possible parameter
values. This uses the elementary description of a smooth genus-zero
curve with a rational point as a projective line.

Thus $`p,q`$ both have poles at all points of this union, with
the orders for any one function equal if there are two points.
Consequently, with $`d_p,d_q`$ their degrees as maps to the projective
line, we have
```math
 b/c=d_p/d_q.                                                 \tag{2}
```
Indeed on a subsequence the points approach a pole, and the orders
there give the ratio of the logarithms.

Over $`\mathbb C(C)`$, the two lists of roots of $`F(Z)=F(p)`$ and
$`F(Z)=F(q)`$ admit a Galois-invariant bijection. To see existence,
include a labelling of both lists, use the elementary symmetric
relations giving their two polynomials, and the equations for the
moments with that matching. The projection is finite, hence closed,
and contains a dense set of the curve. Uniqueness of the matching
follows by Vandermonde as before. In particular the two permutation
actions have identical ramification on $`C`$.

On the $`p`$-line, the action on the roots of $`F(Z)=F(p)`$ has
exactly $`R=(e-1)(e-2)`$ branch values, with a transposition at
each. For each of the $`e-1`$ critical values of $`F`$, there
are $`e-2`$ simple preimages and one double preimage. Only simple
preimages retain the transposition. At infinity the ramification
is killed by the pole order $`e`$, also evident from the Laurent
expansions. After pullback by $`p:C\to\mathbb P^1`$, over each
of these $`R`$ values we count points of odd local degree $`k`$.
The loss from counting with multiplicity is at most $`2(k-1)`$
per point. The sum of ramification multiplicities away from the
poles is at most $`d_p`$, since the total is $`2d_p-2`$ by
[Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B)
and at most two poles account for at least $`d_p-2`$.
The number of branch points is therefore between $`(R-2)d_p`$
and $`R d_p`$. The same applies to $`q`$.
Since the counts are equal, (2) yields
```math
 \max(b/c,c/b)\le R/(R-2)\le 3/2.                            \tag{3}
```


## 3. The first mixed moments contradict integrality

Exchange $`p,q`$ and invert $`u`$ if needed to assume $`P\ge Q`$
on a subsequence. Thus $`P\le Q^{3/2+o(1)}`$. Write
$`s=P/Q`$. Pass to a further subsequence with $`s`$ tending to
a finite limit $`s_0\ge1`$ or to infinity.

Use
```math
 \begin{split}
 H_1(x)&=x+1/e,\qquad H_2(x)=(x+1/e)^2-2a_1,\\
 H_1(z(W))&=W+\sum_{i\ge1}a_i W^{-i},\\
 H_2(z(W))&=W^2+2a_2 W^{-1}+O(W^{-2}).
 \end{split}
```
Here $`a_1=-(e+1)/(2e^2)`$, $`a_2=-(e+1)(e+2)/(3e^3)`$.
They follow by comparing the first three orders in $`F(z(W))=W^e`$.
Let $`M_{ij}`$ be the **average** over (1) of $`H_i`$ on the first
entry times $`H_j`$ on the second. These are rationals with bounded
denominators by the integer moments. A summand $`P^a Q^b`$ in their
expansions survives precisely when $`a+ub\equiv0\bmod e`$.

* If $`u\ne1,-1`$, the leading $`PQ`$ term of $`M_{11}`$ vanishes,
  as do $`P/Q,Q/P`$. Hence $`M_{11}=O(P/Q^2+Q/P^2+1/(PQ))=o(1)`$,
  so eventually $`M_{11}=0`$. But $`e M_{11}=T_{11}-1/e`$
  since each list sums to $`-1`$. This is impossible.
* Suppose $`u=1`$. The selection rule gives
```math
    M_{11}=a_1(s+s^{-1})+O(E),\qquad
    M_{12}=a_2(2s+s^{-2})+O(E),
    \qquad E=P/Q^{e+1}+Q^2/P^{e+2}+Q^{-e}.
```
  Indeed the next surviving terms with one positive power
  require increasing the other index by $`e`$; terms with both
  powers negative require a total negative order at least $`e`$.
  For $`M_{11}`$ one must also allow $`Q/P^{e+1}`$, which is
  bounded by $`Q^{-e}`$. If $`s\to\infty`$, the rational expression
  $`M_{12}/a_2-2M_{11}/a_1=s^{-2}-2s^{-1}+O(E)`$
  tends to zero and is nonzero, since $`E=o(s^{-1})`$.
  This contradicts bounded denominators.

  Otherwise $`E=O(Q^{-e})`$. Both moments and $`M_{21}`$
  eventually equal their limits. If $`s_0=1`$, use
  $`s+s^{-1}-2=(s-1)^2/s`$ to get $`s-1=O(Q^{-e/2})`$.
  Then $`P-Q=o(1)`$, impossible for distinct integers $`p,q`$
  since $`P=p+1/e+O(1/p)`$ and similarly for $`Q`$.
  If $`s_0>1`$, the first moment gives $`s=s_0+O(Q^{-e})`$.
  Moreover $`s_0+s_0^{-1}`$ is rational and so is
```math
    \lim(M_{12}-M_{21})/a_2
     =(s_0-s_0^{-1})(2-s_0-s_0^{-1}).
```
  Hence $`s_0`$ is rational. Now
```math
    H_1(p)-s_0 H_1(q)=a_1(s_0^{-1}-s_0)/Q+O(Q^{-2})
```
  is nonzero, tends to zero and has bounded denominator, impossible.
* Finally let $`u=-1`$. Now the surviving powers in $`M_{12}`$ give
```math
   M_{12}=a_{e-2}Q^2/P^{e-2}+\frac{2a_1a_2}{P Q}
     +O\left(\frac{P}{Q^{e-1}}+
             \frac{Q^2}{P^{2e-2}}+\frac1{P^2Q^2}
             +\frac1{P Q^{e+1}}+\frac1{P^{e+1}Q}\right).       \tag{4}
```
  Here the powers must be equal modulo $`e`$. For $`e=4`$
  and $`s\to\infty`$ the first term is nonzero and dominates
  the others, using $`P^3/Q^5=o(1)`$ from (3). So $`M_{12}`$
  would be nonzero and tend to zero. For $`e=4`$ and bounded $`s`$
  we have $`M_{12}=a_2 s^{-2}+O(Q^{-2})`$, hence
  $`s=s_0+O(Q^{-2})`$ by bounded denominators. In this case
  $`M_{11}=P Q+O(Q^{-2})`$. Consequently
```math
   H_1(p)H_1(q)-M_{11}
     =a_1(s_0+s_0^{-1})
       + a_2(s_0+s_0^{-2})/Q+O(Q^{-2}).
```
  The left side has bounded denominator, while the right side
  converges without reaching its limit.

  For $`e\ge6`$ one has $`P\le Q^{10/9+o(1)}`$ by (3).
  The remainder in (4) is $`o(1/(P Q))`$.
  If $`e>6`$ or $`s\to\infty`$, the first term is also
  $`o(1/(P Q))`$, again a contradiction. For $`e=6`$ and bounded
  $`s`$, (4) and its exchanged version give
```math
    P Q M_{12}=a_4 s^{-3}+2a_1a_2+O(Q^{-2}),\qquad
    P Q M_{21}=a_4 s^3+2a_1a_2+O(Q^{-2}).
```
  Both moments must vanish eventually because they tend to zero.
  This would require $`a_4\ne0`$ and $`s^3-s^{-3}=O(Q^{-2})`$.
  Thus $`P-Q=o(1)`$, impossible.

All cases have been excluded, proving the proposition.


## 4. Consequence for groups of leading phases

Let $`p_i`$ be distinct integers in $`[X^\delta,X]`$, with bounded
positive even exponents $`e_i`$, including possibly 2. Use the
notation $`z_i,P_i`$ of this note separately for each $`e_i`$.
Suppose $`H\le\prod_i\mu_{e_i}`$ and the following set of tuples
is invariant under the absolute Galois group of $`\mathbb Q`$:
```math
   \{ (z_i(\zeta_i P_i))_i:\zeta\in H\}.                         \tag{5}
```
Suppose also $`\prod_i\zeta_i^{e_i/2}=1`$ for every $`\zeta\in H`$.
Then, for large $`X`$, **only coordinates with $`e_i=2`$ can change**.

Here are the details. Condition on any subset of the coordinates
being the original $`p_j`$. This is again an invariant set, with
the subgroup given by $`\zeta_j=1`$ there. Each remaining coordinate
projection has either one or $`e_i`$ elements. Otherwise for a subgroup
of size $`1<h<e_i`$, summing the distinct roots in the projection
gives a rational integer equal to $`-h/e_i+O(1/P_i)`$, by cancellation
of the leading terms. This is impossible.

Suppose coordinate $`i`$ changes with $`e_i\ge4`$. It cannot vary
freely with all the others fixed, by the product condition and
the preceding projection rule. Choose an inclusion-minimal subset
$`J`$ of other coordinates for which fixing them all makes the
projection on $`i`$ trivial. It is nonempty. Pick $`j\in J`$ and
condition on $`J\setminus\{j\}`$. Then $`i,j`$ both have full
projections and the $`j`$-coordinate determines the $`i`$-coordinate:
in the subgroup, the kernel at $`j`$ is in the kernel at $`i`$.
This gives a surjective homomorphism $`\mu_{e_j}\to\mu_{e_i}`$.
Its kernel must also be trivial by conditioning on $`i`$, since
the projection on $`j`$ then cannot still be full. Thus $`e_i=e_j`$
and the two-coordinate projection is precisely a pairing (1).
The proposition excludes it. This proves the claimed consequence
uniformly, by the fixed exponent bound.
