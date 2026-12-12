# A uniform bound when the primes stay near finitely many powers

The restriction here is on prime **sizes**. No repetition of numerical primes,
exponent profiles, or prime allocations is assumed.

**Theorem.** Fix a finite nonempty set $`D`$ of positive real numbers, a
positive integer $`E`$, and $`\delta>0`$. There are $`L,X_0`$ depending only
on these data with the following property. For $`X\ge X_0`$, there is no
chain of $`L`$ consecutive full divisor-sum transitions on integers greater
than 1 in which **all** the integers, including the last, satisfy
```math
 \Omega(a)\le E,\qquad
 \text{for every }p\mid a\text{ there is }d\in D\text{ with }
 |p X^{-d}-1|\le X^{-\delta}.                                \tag{1}
```
The real number $`X`$ is common to the whole chain. The exponent $`d`$
may vary with the prime and time. No rationality hypothesis on $`D`$
is needed. A fixed constant in front of the error is harmless by decreasing
$`\delta`$.

For example, boundedly many prime factors of comparable size in a
power-saving interval around one common value cannot persist. A more
structural consequence for long repetitions of a factorization pattern
is in [repetitions.md](repetitions.md).

## 1. Reverse equations

Assume arbitrarily long chains exist with $`X`$ arbitrarily large.
All primes tend uniformly to infinity. Every term except possibly the
last is an odd square, since the next term is odd. Drop the last term,
so all exponents used below are positive even integers.

A type is an ordered list $`(e_i,d_i)`$, nonempty, with even
$`e_i\ge2,\ \sum_i e_i\le E,\ d_i\in D`$. The prime in place $`i`$
will be denoted by $`p_i`$. Use indices $`j`$, primes $`q_j`$ and
labels $`(f_j,h_j)`$ for the next type. Multiplicativity gives
nonnegative integer entries $`c_{ij}`$ such that
```math
 1+p_i+\cdots+p_i^{e_i}=\prod_j q_j^{c_{ij}},\qquad
 \sum_i c_{ij}=f_j.                                             \tag{2}
```
Thus there are finitely many types and transitions. On any transition
that can persist for arbitrarily large $`X`$, dividing logs by
$`\log X`$ yields
```math
 e_i d_i=\sum_j c_{ij}h_j.                                     \tag{3}
```
Discard the other transitions. Finiteness makes this valid for all
sufficiently large $`X`$.

Work **backward**, from the $`q`$ type to the $`p`$ type. Write
```math
 w_j=f_j\log(q_j X^{-h_j}),\quad
 w'_i=e_i\log(p_i X^{-d_i}),\quad u_d=X^{-d}\quad(d\in D).
```
With $`A_{ij}=c_{ij}/f_j`$, equations (2) and (3) become
```math
 w'_i+\log\left(1+\sum_{b=1}^{e_i}u_{d_i}^b
                    \exp(-b w'_i/e_i)\right)=(Aw)_i.            \tag{4}
```
The rational matrix $`A`$ is column stochastic. The vector
$`v=(e_i d_i)_i`$ at the earlier type is $`A`$ times
$`(f_j h_j)_j`$ at the later type. Every entry of these vectors is
strictly positive.

Equation (4) defines an analytic reverse map $`(w,u)\mapsto(w',u)`$
near zero, taking zero to zero. The implicit derivative on the left
with respect to $`w'_i`$ at zero is 1. Its Taylor coefficients are
rational, by solving successively in total degree using (4) and the
rational Taylor series of log and exp at 1 and 0 respectively.
At $`u=0`$ the map is **exactly linear**, $`w'=Aw`$.
Its full linear part has $`w'_i=(Aw)_i-u_{d_i}`$ and fixes $`u`$.

## 2. Turning approximations into exact linear equations

Choose $`\eta=\min(\delta,\min D)>0`$ and a positive integer $`r`$
with $`(r+1)\eta>\max D`$. For each type take a finite-dimensional
real vector space with coordinates indexed by
```math
 (b,\alpha,\beta),\quad b\in D,\quad
 |\alpha|+|\beta|\le r.
```
Here $`\alpha`$ is a multi-index for the type's $`w`$ variables and
$`\beta`$ is one for $`u`$. The motivating values are
```math
 Z^{(b)}_{\alpha,\beta}=X^b w^\alpha u^\beta.                  \tag{5}
```
They need not be bounded. In the linear system they will be **free
real coordinates**. Each reverse transition induces a rational linear
map $`Z'=M Z`$ by substituting (4) into $`(w')^\alpha u^\beta`$
and keeping terms of degree at most $`r`$, separately for each $`b`$.
Use the following extra linear equations at every type:
```math
 \begin{array}{ll}
 Z^{(b)}_{\alpha,\beta}=0
    &\text{if }\sum_d d\beta_d>b,\ \text{or if equality holds and }
                          |\alpha|>0,\\
 Z^{(b)}_{0,\beta}=1
    &\text{if }\sum_d d\beta_d=b .
 \end{array}                                                    \tag{6}
```
The coefficients are rational. Real $`d`$'s determine only which
constraints are included. The linear prime readout at place $`i`$ is
```math
 P_i(Z)=\sum_{l=0}^{r}
        \frac{Z^{(d_i)}_{l\mathbf e_i,0}}{e_i^l l!},            \tag{7}
```
where $`\mathbf e_i`$ is a coordinate vector.

Fix a length $`N`$. Choose one path of this length that is realized
for arbitrarily large $`X`$, using finiteness. For those realizations
impose the linear equations $`Z'=MZ`$, (6) and $`P_i(Z)=p_i`$
with the **actual integer primes** at every time. The vectors in (5)
satisfy these equations with absolute errors tending to zero. In fact
$`w,u=O(X^{-\eta})`$, so the substitution errors and the readout
errors are $`O(X^{\max D-(r+1)\eta})`$. The errors in (6) tend to
zero directly. No relative error criterion is used here.

Write the stacked system as $`H z=y`$. The matrix $`H`$ is fixed and
rational, and the changing vector $`y`$ is integral. A basis for the
left nullspace of $`H`$ can be taken integral. For each basis vector
$`l`$, the integer $`l^T y`$ tends to zero, so is exactly zero for
all sufficiently large realizations. Therefore the system has an
**exact real solution**, possibly different from (5). The prime
readouts in that solution are still the prescribed primes. In particular,
the exact polynomial equations (2) in the readouts hold. This argument
only uses one fixed $`N`$ at a time and proves that arbitrarily long
paths exist for the exact system below.

## 3. Why an algebraic cycle is now legitimate

The exact system has finitely many types. Each reverse edge has a
linear map $`M`$ and polynomial equality conditions on the starting
vector. These conditions are (6) and the identities (2), with
$`q_j=P_j(Z),\ p_i=P_i(MZ)`$. Also impose (6) at the terminal
vertex. From now on there is **no** primality or inequality condition
on the readouts. In particular their being positive integers was used
only in the passage to exact equations.

For each type let $`S_N`$ be the set of real vectors admitting an exact
path of length $`N`$ from that type. It is real Zariski closed. Start
with (6), and at each stage take the finite union over edges of the
polynomial conditions intersected with the inverse image of the
previous set at the destination. These sets decrease with $`N`$.
By the Hilbert basis theorem they stabilize simultaneously at all
types. At least one stabilized set is nonempty. Each is a finite union
of irreducible closed subsets for the Zariski topology **on the real
points**. For the topological facts see the
[Stacks Project, Section 5.9](https://stacks.math.columbia.edu/tag/0050).

Each nonempty irreducible component of a stabilized set is covered by
finitely many closed sets, one for each edge and each destination
component. Hence some one of these sets contains the whole component.
The chosen edge satisfies all its polynomial conditions on the component
and maps it into the chosen destination component. Following choices in
this finite directed graph gives a cycle of components. Starting at any
real point in one of them and repeating the indicated reverse word
therefore gives an infinite exact path. **The real vector need not return
to its original value.** This step would fail if one used only a cycle
of necessary conditions on prime profiles.

## 4. Polynomial limits along the repeated word

At any fixed phase, let $`B`$ be the product of the reverse matrices
$`A`$ in a full traversal, ordered as maps on vectors. It is column
stochastic and fixes the strictly positive vector $`v`$ there. By
conjugating by the diagonal matrix of $`v`$ one gets a row stochastic
matrix. Its eigenvalues have modulus at most 1. Each eigenvalue of
modulus 1 is a root of unity: for an eigenvector take a coordinate of
maximal modulus, then follow positive entries in its row. Equality in
the triangle inequality forces every coordinate reached to be maximal
in modulus and multiplied by that eigenvalue at each step. A coordinate
must repeat. There are no nontrivial Jordan blocks at modulus 1 since
the powers are bounded. Replace the cycle by a common positive power
so this holds at every phase with **only 1** on the unit circle.

It follows that $`B^s=\Pi+O(\rho^s)`$ for some $`0<\rho<1`$, where
$`\Pi`$ is a nonnegative projection. Also $`\Pi_{ii}>0`$ for every
$`i`$. Here is a direct justification. For the row stochastic conjugate,
the column stochastic property before conjugation gives a strictly
positive stationary row vector (the entries of $`v`$). If there were an
edge between distinct strongly connected components, a source component
of the resulting finite acyclic graph with an outgoing edge would lose
strictly positive stationary mass and receive none. So all components
are closed. The limit on each is a nonnegative row stochastic matrix
whose columns are fixed vectors. By the maximum principle each column
is constant on that component. The strictly positive stationary row
vector then forces each of these constants to be positive. Conjugating
back preserves the diagonal.

For the linear maps on coordinates (5), a traversal is substitution
by the composed analytic map, truncated in degree $`r`$. This follows
since all maps fix zero, so discarded terms cannot affect lower degrees.
The derivative of the composite has diagonal blocks $`B,I`$ and
is block triangular. Ordering the monomials by degree, the substitution
matrix is block triangular with diagonal blocks given by substitution
by this derivative on homogeneous polynomials of each degree. Their
eigenvalues are products of eigenvalues of the derivative, as seen
by triangularizing it over the complex numbers. Thus every eigenvalue
of the traversal on the $`Z`$'s is 1 or has modulus less than 1.
Jordan normal form shows that at each fixed phase every readout after
$`s`$ traversals is a real polynomial in $`s`$ plus $`O(\rho_1^s)`$
for some $`\rho_1<1`$, increased if necessary to absorb polynomial
factors. The exact identities (2) therefore hold for the polynomial
parts **identically**. Indeed replacing the readouts by their polynomials
gives a polynomial difference tending to zero at positive integers.
For an edge crossing the cycle boundary use $`s+1`$ at the next phase.

## 5. A polynomial that has to cross zero

Take the smallest $`b`$ among all size labels on the cycle and a phase
with a place $`i`$ of label $`b`$. Examine the coordinates
$`Z^{(b)}_{\alpha,0}`$ at all phases. The constant coordinate stays
constant. The vector $`Y`$ of degree-one $`w`$ coordinates satisfies
exactly
```math
 Y'=AY- (\mathbf 1_{d_i=b})_i.                               \tag{8}
```
In fact at $`u=0`$ the substitution is linear. Each occurrence of
$`u_d`$ has label at least $`b`$ since only labels of this cycle
occur in its maps. By (6) the only additional surviving terms for (8)
are $`-u_b`$ at those places. For a pure $`w`$-monomial of degree
$`l\ge2`$, only the homogeneous substitution by $`A`$ survives:
a term involving any $`u`$ either has too much weight, or also contains
a $`w`$ and vanishes by (6). This reasoning uses the linear equations
imposed on the free coordinates and does not assume actual monomial
values for them.

Start the traversal at the chosen phase, so its last reverse step
lands at that phase. Equation (8) over the traversal is
$`Y\mapsto BY-b_0`$ for a nonnegative vector $`b_0`$ with
$`(b_0)_i\ge1`$. Thus $`Y_i`$ has polynomial part affine with slope
$`-(\Pi b_0)_i<0`$. The higher pure $`w`$ coordinates converge to
constants because on them a traversal acts by homogeneous substitution
by $`B`$, whose powers converge. Equation (7) gives a **nonconstant
affine** polynomial part for the readout at $`i`$.

This polynomial has a real zero. In the original forward direction
the corresponding prime is a target of an edge with a positive column
sum. Choose a row with positive entry there and evaluate its polynomial
identity (2) at the zero, shifting the argument by one if needed.
The product on the right vanishes. On the left,
$`1+x+\cdots+x^{e}`$ is strictly positive for every real $`x`$
and even $`e`$ (use $`(x^{e+1}-1)/(x-1)`$ away from 1).
This is impossible. It proves the theorem.

The proof is a written argument. The crucial size hypothesis (1) does
not follow from roughness, small total log growth, or the existence of
a cycle in an exponent-profile graph.
