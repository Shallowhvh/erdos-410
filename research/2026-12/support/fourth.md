# Prescribe two ratios and force two successive ratios of maximal order

Write $`R(m)=\sigma(m)/m,\ g(m)=\log R(m)`$. Here **maximal order**
means bounded below by a positive constant times $`\log\log m`$
and above by a constant times the same. We do not claim an optimal
leading coefficient.

**Theorem.** For every $`a,c\in[0,\infty]`$ there are integers
$`m\to\infty`$ with
```math
     g(m)\to a,\qquad g(\sigma(m))\to c,\qquad
     R(\sigma^2(m)),\ R(\sigma^3(m))\ \asymp\ \log\log m.             \tag{1}
```
If $`a=\infty`$ one can also take $`R(m)\sim e^\gamma\log\log m`$.
The first two limits include the possibility $`a=c=0`$, giving
two ratios tending to 1 immediately followed by two of maximal order.

The argument extends [spikes.md](spikes.md), which gives a better
numerical constant for the third ratio when the fourth is not
specified. It uses a large family of independent choices at the
input. The new parity conditions at the second image are quadratic
over the field of two elements. Uncontrolled contributions need
not be zero or independent of one another. They must have degree
at most one in the chosen input bits.

The inputs here vary. The theorem does not establish the occurrence
of any such configuration late in one fixed orbit.

## 1. Set-up

Use $`d,x,\mathcal P,\Phi_d,L=\lceil\log x\rceil`$ as in Section 1
of [spikes.md](spikes.md), so $`d\to\infty`$ is prime,
$`d\le(\log\log x)^2`$ and $`(\log\log x)/(d-1)\to c`$.
In that proof fix $`\alpha=\beta=1/4`$; write $`Q=x^{1/4}`$.
We first reserve some primes $`p\in(x/2,x]`$, each of which can
be omitted or entered with exponent 2 in the input. Its factor
in the first image is then 1 or
```math
                         F(p)=p^2+p+1.
```
The ordinary input primes will still enter to exponent $`d-1`$.
We use the error $`E(X;l)`$ and [Bombieri–Vinogradov bound (2)
there](spikes.md), including its maximum over all reduced classes.

## 2. Many primes in specified classes with no small factors of $`F(p)`$

**Lemma.** There is a fixed $`0<\lambda<1/100`$ with the
following property. Except for $`O_A(Q/(\log x)^A)`$ primes
$`q\in(Q/2,Q]`$, for every fixed $`A>0`$, for any prescribed
nonzero class $`b_q\bmod q`$ there are
```math
               \gg x/(Q(\log x)^2)
```
primes $`p\in(x/2,x]`$ with $`p\equiv b_q\bmod q`$ and
$`P^-(F(p))>x^\lambda`$. The exceptional set is independent of
the choice of classes.

Here is a lower sieve proof including how we use the average over
$`q`$. Write $`z=x^\lambda`$. For primes $`w\le z`$ let
$`\rho(w)`$ count roots of $`F`$ modulo $`w`$ among the reduced
classes. It is 1 at 3, 2 for $`w\equiv1\bmod3`$, zero otherwise.
Put $`f(w)=\rho(w)/(w-1)`$ and extend both functions
multiplicatively over squarefree indices. We have $`0\le f(w)\le1/2`$.
For each such index $`l`$ supported through $`z`$, the count of
the indicated primes in the fixed class at $`q`$ with $`l\mid F(p)`$
is
```math
        X_q f(l)+O(\rho(l)E(x;ql)),\quad
        X_q=\frac{1}{q-1}\int_{x/2}^x\frac{dt}{\log t}.
```
This follows by CRT since $`q>z`$.

Partition the primes up to $`z`$ into bands
$`z^{2^{-j-1}}<w\le z^{2^{-j}}`$ for $`j=0,1,\ldots`$, stopping
when the upper endpoint is below 2. By Mertens' theorem in
progressions the $`f`$-sum on each band is bounded by an absolute
constant $`B`$, and $`\prod_{w\le z}(1-f(w))\gg1/\log z`$.
In band $`j`$ use the Bonferroni upper sum $`U_j`$ through order
$`2(m_0+j)`$, and $`D_j`$ equal to its last term, in the indicators
of $`w\mid F(p)`$. Here $`m_0`$ is a sufficiently large fixed
positive integer. If $`I_j`$ indicates avoidance of the band,
then $`U_j\ge I_j\ge0`$ and $`0\le U_j-I_j\le D_j`$. Therefore
```math
    \prod_j I_j\ge\prod_j U_j-\sum_j D_j\prod_{k\ne j}U_k.             \tag{2}
```
The main term is obtained by evaluating these multilinear
polynomials on the independent probabilities $`f(w)`$.
Each upper sum there is at least the band product
$`\prod(1-f(w))\ge e^{-2B}`$; each $`D_j`$ is at most
$`B^{2(m_0+j)}/(2(m_0+j))!`$. Choose $`m_0`$ so that the sum
of these latter bounds times $`e^{2B}`$ is below $`1/2`$.
Thus (2) gives main term $`\gg X_q/\log z`$.
The squarefree indices used are at most
$`z^{\sum_{j\ge0}2(m_0+j)2^{-j}}=z^{4m_0+4}`$.
Fix $`\lambda`$ small enough that this is below $`x^{1/10}`$.
The coefficients have magnitude $`O(1+\log\log x)`$ by the
number of bands and uniqueness of the band of each prime.

Summed over $`q`$, the errors are bounded by
```math
       \ll(1+\log\log x)\sum_{l'\le x^{7/20}}
                    \tau(l')^2 E(x;l')\ll_A x/(\log x)^A
```
for every fixed $`A`$. Indeed $`l'=ql`$ has at most $`\tau(l')`$
representations, $`\rho(l)\le\tau(l')`$, and Cauchy–Schwarz uses
(2) of [spikes.md](spikes.md) with arbitrarily large exponent
together with
```math
             \sum_{l'\le x^{7/20}}\tau(l')^4 E(x;l')
                                  \ll x(\log x)^{O(1)} .
```
For this last estimate, $`E(x;l')\ll x\tau(l')/l'`$ by counting
integers and $`l'/\varphi(l')\le\tau(l')`$. The harmonic sum
of $`\tau(l')^5`$ through $`x`$ is polylogarithmic by the Euler
product, whose prime factors are $`1+32/p+O(p^{-2})`$.
The error bound for each $`q`$ was independent of $`b_q`$.
Removing the $`q`$'s for which it consumes half the lower main
term proves the lemma.

## 3. Three levels of primes

Put $`U=x^\mu,\ T=U^{1/4}`$ with a fixed $`0<\mu<\lambda/2`$.
At this point all these scales are powers of $`x`$.
We need the following properties.

* For all but $`O_A(U/(\log x)^A)`$ primes $`r\in(U/2,U]`$
  that are 1 modulo 3, there are $`\gg Q/(U\log Q)`$
  primes $`q\in(Q/2,Q]`$ for which the lemma holds and
```math
      q\equiv1\bmod3,\qquad q\not\equiv1\bmod d,
                   \qquad v_r(F(q))=1 .                          \tag{3}
```
* For all primes $`s\le T`$ other than 3 outside an exceptional set of reciprocal
  sum $`o(1)`$, there are $`\gg U/(s\log U)`$ primes $`r`$
  as in the first assertion, satisfying $`r\equiv-1\bmod s`$.

For the first assertion take one root of $`F`$ modulo each such
$`r`$, and impose it together with $`q\equiv1\bmod3`$.
The main term is $`\gg Q/(r\log Q)`$ by CRT. The subset additionally
1 modulo $`d`$ has main term smaller by a factor $`d-1`$.
Apply the same Bombieri–Vinogradov bound at $`Q`$, for moduli
$`3r,3dr`$ below $`Q^{\,2/5}`$. It bounds the combined errors
over $`r`$ by $`O_A(Q/(\log Q)^A)`$. Excluding the failure
set of the lemma also costs that order, after increasing $`A`$:
each such $`q`$ affects at most $`O_\mu(1)`$ primes $`r`$
in this interval since $`F(q)\le3Q^2`$. For $`r^2\mid F(q)`$
only $`O(Q/r^2+1)`$ integers in the chosen residue class are
possible by unique lifting, negligible compared with the main
term for each $`r`$. This proves the assertion by counting
failures. For the second assertion omit $`s=3`$. Use the
progression $`1\bmod 3,\ -1\bmod s`$ at $`U`$, with the same
error argument as (4)–(5) of [spikes.md](spikes.md). Each
discarded $`r`$ costs only $`O(\log U)`$ pairs $`(r,s)`$.
The exceptional $`s`$'s other than 3 have reciprocal sum $`o(1)`$;
the fixed omission of 3 is handled separately in the last estimate
below.


For each retained $`s`$ make $`L`$ requests, at most $`TL`$
in all. In any order of the requests choose $`r_i,q_i`$
satisfying the preceding conditions with $`r_i\equiv-1\bmod s`$
for the requested $`s`$. When choosing $`r_i`$ avoid the prime
factors of all earlier $`F(q_j)`$. Each earlier value excludes
$`O_\mu(1)`$ such $`r`$'s and $`TL=o(U/(T\log U))`$.
Thus the choice is possible. Each new $`q_i`$ automatically
differs from all previous $`q_j`$, and so does each $`r_i`$
from previous $`r_j`$. We have obtained
```math
        v_{r_i}(F(q_i))=1,\qquad v_{r_i}(F(q_j))=0\quad (j<i).          \tag{4}
```

## 4. Two reserved primes per $`q_i`$

For each $`q_i`$ reserve two large input primes $`p_{i1},p_{i2}`$
from the lemma, with $`b_{q_i}`$ a nonidentity cube root of unity
modulo $`q_i`$. Require that
```math
 \begin{split}
    &q_i\ \parallel\ F(p_{i1}),\qquad q_i\ \parallel\ F(p_{i2}),\\
    &\text{all the integers }F(p_{ij})/q_i\text{ are pairwise
      coprime and coprime to every }q_k .
 \end{split}                                                        \tag{5}
```
The input primes themselves are to be distinct.

Indeed choose one prime at a time. The condition
$`q_i^2\mid F(p)`$ excludes at most $`O(x/q_i^2+1)`$ integers
in the fixed class. Forbid every other $`q_k`$ and every earlier
prime factor outside the distinguished labels. The number of
forbidden primes is $`O_\lambda(TL)`$ since each is larger than
$`x^\lambda`$ and the outputs are at most $`3x^2`$. For one
such $`w\ne q_i`$, CRT excludes at most
$`2(x/(q_i w)+1)`$ integers in the prescribed class. Their sum
and the earlier input exclusions are
```math
        O_\lambda(TL(x^{1-\lambda}/Q+1))
                             =o(x/(Q(\log x)^2)).
```
All the exclusions therefore leave a valid choice by the lemma.
This proves (5).

## 5. Preserve the large third ratio

Remove the reserved input primes from $`\mathcal P`$.
Now carry out the construction in [spikes.md](spikes.md) for
the remaining ordinary primes of exponent $`d-1`$, with
$`Y=Q^{1/4}`$. When choosing witnesses in $`(Q/2,Q]`$ also
exclude the prime divisors of all $`F(p_{ij})`$. Only
$`O_\lambda(TL)`$ witness primes are lost. This is negligible
against the lower bound $`Q/(dY\log Q)`$ for the number
available per required prime. The eligible input prime counts
$`\gg x/(Q\log x)`$ for these ordinary witnesses still allow
the $`O(TL)`$ reserved input exceptions. Complete the choices
in reverse order as there. Keep the resulting ordinary input
fixed, denoting its first image by $`N_0`$.

Now for each pair $`i`$ choose bits $`X_i,Y_i\in\{0,1\}`$
indicating inclusion of $`p_{i1}^2,p_{i2}^2`$ in the input $`m`$.
This $`Y_i`$ is a bit, unrelated to the cutoff $`Y`$. Then
```math
                  N=\sigma(m)=N_0\prod_i F(p_{i1})^{X_i}
                                              F(p_{i2})^{Y_i}.
```
No ordinary witness is changed in valuation by these choices.
Hence $`R(\sigma(N))\gg\log x`$ for **every** choice of bits.
The first two limits in (1) are unchanged too. The ordinary
pool lost at most $`YL+2TL`$ primes above $`x/2`$, so the
same estimates of Sections 1 and 2 of [spikes.md](spikes.md)
apply. The extra factors in $`N`$ have all their prime divisors
above $`x^\lambda`$, and the sum of their log ratio contributions
is $`O_\lambda(TL x^{-\lambda})=o(1)`$, even if they raise existing
valuations. This uses the bound $`-\log(1-1/q)`$ per affected
prime and (5). Also $`\log\log m\sim\log x`$.

## 6. The quadratic parity system

None of the $`q_i`$ divides $`N_0`$, by (3), since the ordinary
prime outputs have factors only equal to $`d`$ or 1 modulo $`d`$.
Hence $`v_{q_i}(N)=X_i+Y_i`$ by (5). Every prime outside this
list has valuation in $`N`$ depending on **at most one bit**
by (5), regardless of its starting valuation in $`N_0`$.
Consequently each
```math
                 B_i=v_{r_i}(\sigma(N))\bmod2
```
is a function on the bits given over $`\mathbb F_2`$ by
```math
               B_i=\sum_j v_{r_i}(F(q_j)) X_jY_j
                           + \text{an affine linear form}.            \tag{6}
```
Indeed a function of a single bit is affine. At a distinguished
$`q_j`$, exponent 0 contributes zero, both occurrences of
exponent 1 give the same value, and exponent 2 contributes
$`v_{r_i}(F(q_j))`$. This gives exactly the displayed quadratic
coefficient as the two exponent-one values cancel modulo 2.

By (4) the matrix of the quadratic coefficients is triangular
with diagonal 1. Invert this matrix to see that the equations
$`B_i=1`$ are equivalent to simultaneous equations
```math
                     X_iY_i+\ell_i(X,Y)=0
```
with arbitrary affine functions $`\ell_i`$.
There is a solution. Indeed the polynomial
$`\prod_i(1+X_iY_i+\ell_i)`$ has a single term of full total
degree $`2n`$, where $`n`$ is the number of pairs, namely
$`\prod_i X_iY_i`$ with coefficient 1. Its sum over all bit
assignments is 1 modulo 2. Every other monomial omits at least
one variable so sums to zero. Thus an odd number of assignments
satisfy the equations. The argument works for any prescribed
bits on the right of (6).

Choose such an assignment. Each requested $`r_i`$ has odd
exponent in $`\sigma(N)`$. Thus $`r_i+1`$ divides the
corresponding prime-power divisor sum, giving
```math
              s^L\mid\sigma^2(N)=\sigma^3(m)
```
for all retained $`s\le T`$. As in [spikes.md](spikes.md),
Mertens' product theorem now gives
```math
             R(\sigma^3(m))\ge (2/3-o(1))e^\gamma\log T
                                \gg\log\log m.
```
The factor $`2/3`$ allows for the omission of 3, and the other
exceptions have reciprocal sum $`o(1)`$. The upper bounds at
these two steps follow as in [spikes.md](spikes.md), using
$`R(z)\le1+\log z`$ to compare the log logs over this fixed
number of steps. This completes the proof.

One limitation for iteration is that the exact contribution of
an uncontrolled prime at the next level need no longer be affine.
Several of the current primes can feed the same prime at that
level, and its entire exponent enters its divisor sum.


## Scope of formal verification

[ParitySystem.lean](../formal/ParitySystem.lean) proves the general parity
principle for disjoint blocks of bits in the presence of sums of
terms each depending on fewer bits than the block size. The
quadratic system above uses blocks of size two. The arithmetic
construction, reduction to that system, and analytic estimates
are written arguments.
