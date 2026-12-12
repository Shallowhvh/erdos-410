# Full prime allocations cannot repeat on the log-length scale

A transition records ordered lists of prime exponents on two consecutive
integers, and the matrix $`c_{ij}`$ of exponents of output prime $`j`$
in the sum of the divisors of input prime power $`i`$. A word of
transitions fits if adjacent types agree, using one ordering at each
integer. A repetition of a word refers to these lists and matrices.
The prime values themselves are not assumed to recur.

**Theorem.** Fix positive integers $`E,h`$ and a real $`\varepsilon>0`$.
Starting at any sufficiently large integer $`a`$, there cannot be
$`\varepsilon\log a`$ or more consecutive full copies of a single
length-$`h`$ word with $`\Omega\le E`$ throughout. No initial
roughness or square assumption is needed.

This directly excludes sufficiently long repetitions of one full
allocation around any of the repository's profile cycles. It does not
exclude paths alternating between allocations for the same profiles.

## Proof

If false, choose a sequence with $`X=\log a\to\infty`$, truncate
to $`\lceil\varepsilon X\rceil`$ copies, and pass to a common word
by finiteness. At time $`t`$ let
```math
 x_{t,i}=e_{t,i}\log p_{t,i},\qquad
 b_{t,i}=\log\frac{\sigma(p_{t,i}^{e_{t,i}})}{p_{t,i}^{e_{t,i}}}.
```
The exponent lists need not yet be even. The exact equations are
```math
 x_t=A_t x_{t+1}-b_t,\qquad
 (A_t)_{ij}=c_{ij}/e_{t+1,j}.
```
The matrices are periodic and nonnegative with column sums 1.
Every row is nonzero, $`0<b_{t,i}\le\log 2`$, and
$`X\le\sum_i x_{t,i}\le X+O(X)`$ across the truncated chain.

Consider the finite directed graph with one vertex per place in one period,
and arrows from time $`t+1`$ to time $`t`$ modulo $`h`$, weighted by
$`(A_t)_{ij}`$. This is a finite Markov chain in the backward direction.
No vertex can be transient. Indeed from each vertex outside the closed
components there is probability at least $`c>0`$ of reaching such a
component within at most $`H`$ steps, by following some path, with
uniform constants by finiteness. The probability of still being outside
after $`l`$ steps is at most $`(1-c)^{\lfloor l/H\rfloor}`$.
Iterating $`x_t\le A_t x_{t+1}`$ componentwise, this would give
$`x_{t,i}=o(1)`$ at any transient vertex in the first copy, contrary
to $`x_{t,i}\ge\log 2`$.

Consequently the graph is a union of disjoint closed irreducible
components. In an irreducible component of period $`d`$, a multiple
of $`h`$, partition into cyclic classes. Every step goes to the
next cyclic class, and the $`d`$-step product on each class is
primitive. Equivalently one can assign to a vertex the length modulo
$`d`$ of a path to it from a fixed vertex. The gcd of the lengths
of the return walks is $`d`$, so sufficiently large multiples of $`d`$
are return lengths, by taking a finite subset with the same gcd and
using the numerical semigroup property. This gives positivity for
all sufficiently high powers within a cyclic class.

Select one class present at time 0 carrying mass
$`Z\ge X/E`$, and follow it in forward time by taking the unique
preceding cyclic class in the backward graph. All edges incident with
the chosen places stay in this subsystem at the adjacent times.
The products of the selected prime powers by themselves therefore
form a true divisor-sum orbit. Write $`x_t,b_t,A_t`$ now for the
restricted quantities, $`z_t=\sum_i x_{t,i}`$, so $`z_0=Z`$.

There are periodic strictly positive unit-sum vectors $`v_t`$ with
$`A_t v_{t+1}=v_t`$. Products of the matrices on the subspace of
vectors of sum zero contract in 1-norm by $`O(\rho^l)`$ over $`l`$
steps for some $`\rho<1`$. Indeed a positive power of each cyclic
product has a common positive mass in all columns. Removing that
mass leaves equal column sums strictly below 1 and does not change
the action on the zero-sum subspace. This gives the contraction and
the unique fixed probability vector for the product by iteration.
Uniqueness gives consistency between phases.

For $`y_t=x_t-v_t z_t`$ the reverse recursion is
```math
 y_t=A_t y_{t+1}-b_t+v_t\sum_i b_{t,i}.
```
On the first half of the chain, iterating from its end gives
$`y_t=O(1)`$. The terminal error is $`O(X\rho^{cX})`$ and the
bounded inhomogeneous terms have a summable geometric bound.
Since $`z_t\ge X/E`$, all the selected primes in this half now
exceed $`\exp(c_1X)`$ for some fixed $`c_1>0`$. Thus
$`b_t=O(\exp(-c_1 X))`$ there by the geometric-series bound.
Repeat the contraction from halfway back to the first quarter to
get $`y_t=O(\exp(-c_2X))`$ throughout that quarter. There also
$`z_t=Z+O(X\exp(-c_1X))`$, by summing the small gains.
All constants can be chosen for the fixed graph and $`\varepsilon`$.

It follows throughout the first quarter that the selected primes satisfy
```math
 p_{t,i}=(\exp Z)^{v_{t,i}/e_{t,i}}
              (1+O(\exp(-c_3X)))
```
with $`c_3>0`$. The exponents on the right belong to a fixed finite set
over the periodic phases and all possible chosen classes. Since
$`X/E\le Z\le X`$, these are precisely the hypotheses of
[aligned.md](aligned.md) with some fixed power saving. The length of
this portion goes to infinity, a contradiction.

In particular an infinite orbit cannot eventually follow a fixed
periodic word of full allocations. Nor could a slow suffix of length
proportional to the logarithm of its first term consist of a bounded
number of such periodic runs of bounded word length. The latter assertion
uses the upper bound $`\log a_t\le\log a_0+Et\log 2`$ on such
segments. The possibility of varying the matrices without these long
repetitions is essential to the remaining gap.
