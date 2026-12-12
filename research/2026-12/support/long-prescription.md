# Arbitrary small-prime exponent residues in blocks of near-maximal growth

Let $`R(m)=\sigma(m)/m`$. This strengthens the obstruction to
deducing a growth rate from residues of prime exponents. Both the
primes observed and the length of observation may increase with
the log of the log of the start. The lower bound here concerns
**all consecutive steps**, including times zero and one.

**Theorem.** For each $`0<\epsilon<1`$ there is $`c_\epsilon>0`$
with the following property. For every sufficiently large real
$`X`$, set $`U=\lfloor c_\epsilon\log\log X\rfloor`$.
For **any** integer $`2\le M\le\exp(U)`$ and **any** residues
$`c_{t,r}\bmod M`$ indexed by $`0\le t\le U`$ and primes
$`r\le U`$, there is a start $`X<n<X^2`$ with
```math
 \begin{split}
      v_r(a_t)&\ge U,\qquad v_r(a_t)\equiv c_{t,r}\pmod M,\\
      R(a_t)&\ge (1-\epsilon)e^\gamma\log\log n
                         \qquad (0\le t\le U).
 \end{split} \tag{1}
```
Consequently for a suitable fixed $`c'_\epsilon>0`$ all the
positive exponents observed at primes $`r\le c'_\epsilon\log\log n`$
can simultaneously have $`v_r(a_t)+1`$ free of prime factors
through $`c'_\epsilon\log\log n`$ on such blocks. Take $`M`$
the product of the primes through $`U/2`$, using the prime number
theorem, and all residues zero. The starts vary with the parameters.
We make no assertion about the lengths of intervals between
such blocks on any orbit.

We use [finite-prescription.md](finite-prescription.md), including
its exact product identity (4) and its order of choosing the groups,
[long-blocks.md](long-blocks.md) for prescribed paths and the
universal list of possible descendants, and the prime chain
estimate (5) of [chain-count.md](chain-count.md). The adjustments
below are necessary as the parameters in the fixed-length
construction are no longer fixed.

## 1. Parameters and a large supply of short lists

Fix $`A\ge2`$, large enough that $`A/(A+1)>1-\epsilon`$.
Write
```math
    L=(\tfrac32\log X)^{1/(A+1)},\quad x=\exp L,\quad y=\log L,
    \quad Z=\exp(y^3),\quad W=\exp(2y^3).
```
Use $`S=\{r\text{ prime}:r\le U\}`$ and $`H=U`$. Take
$`c_\epsilon`$ small enough that $`U\le\delta y`$, where
$`\delta>0`$ is a sufficiently small absolute constant as below.
This is possible since $`\log\log X=(A+1)y+O(1)`$.

Except for a proportion $`O(L^{-1/100})`$ of primes $`p`$
in $`(x/2,x]`$, each of the auxiliary lists from $`p`$
through time $`H`$ has length at most $`L^{1/30}`$, and
there is no repetition at any one level above $`Z`$.
Here length counts factors with multiplicities. To prove
this take $`Z_*=\exp(e^{30(H+2)}y^{30})`$. At each level
$`i\le H`$, the expected number of paths to primes above
$`Z_*`$ is
```math
                   \ll (C y/(i+1))^{i+1}\le L^{1/1000}
```
by (5) of [chain-count.md](chain-count.md) in its prime version,
with $`i+1`$ variables, for small enough $`\delta`$. The
case $`i=0`$ also follows directly. By Markov and summation,
outside proportion $`O(L^{-1/100})`$ all these path counts
are at most $`L^{1/60}`$. By Sections 2–3 of
[large-labels.md](large-labels.md), with cost
$`O(x\exp(-c y^3+O(y^2)))`$ starts, one may also suppose
no label above $`Z`$ is repeated at a level, and no prime
has more than $`y^3`$ children. Thus the counts control
multiplicity above $`Z_*`$. The part of an auxiliary list
at or below $`Z_*`$ has log product at the next step at most
twice its present log product plus
$`L^{1/60}y^3\log Z_*`$ from larger parents. The initial
small part is empty. Since
$`2^{H+1}y^3\log Z_*\le L^{1/100}`$ on reducing $`\delta`$,
the total count bound follows by dividing the log product
by $`\log 2`$ and adding the large labels. The inequalities
used to choose $`\delta`$ are strict for all sufficiently
small $`\delta>0`$, since
$`\delta\log(C/\delta)\to0`$.

For each $`2\le t\le H`$ we now need primes with a path
of $`t-1`$ links to a last label $`q`$ with
```math
          q\equiv1\pmod{4\prod_{r\in S,\ r>2}r}.                 \tag{2}
```
Use $`t-1`$ bands in the coordinate $`\log\log p`$,
starting at $`y/3`$, of sufficiently large constant width
$`B`$, separated by gaps of 5 and ending before $`y/2`$.
Reduce $`\delta`$ for this after fixing $`B`$.
The first band has a reciprocal sum for (2) of at least
$`L^{-1/300}`$, by Siegel–Walfisz and summing on dyadic
intervals there. Indeed the modulus is at most
$`\exp(2U)\le L^{2\delta}`$. At each following band the
reciprocal supply of primes with a child in the preceding
set is at least $`bB\min(1,\mu)`$, where $`\mu`$ is its
preceding value and $`b>0`$ an absolute constant, by (3) of
[typical.md](typical.md). Its threshold $`\mu\ge L^{-1/50}`$
is met since $`bB>2`$. The same estimate at $`x`$ supplies
$`\gg x L^{-1-1/300}`$ root primes with paths.
It is enough that $`q`$ has (2); no special progression
is required of the root. Discard the exceptions above,
retaining at least $`x L^{-1-1/200}`$ roots with one
designated path each. Every designated $`q`$ exceeds
$`Q_0=\exp(L^{1/3})`$, and its predecessor on the path
exceeds $`q^5`$ by the gaps, including when $`t=2`$.

## 2. Groups of interchangeable roots

For each required block size $`k\le U+3`$ we need groups
of $`k`$ ordered roots sharing the same $`q`$ at time $`t-1`$.
Discard $`q`$'s with fewer than $`x/(q L^3)`$ designated
roots, losing $`O(xy/L^3)`$ by Mertens. By (2) of
[large-labels.md](large-labels.md) each remaining $`q`$
has at most $`x\exp(O(y^2))/q`$ ancestors. Thus there are
at least $`\exp(L^{1/3}/2)`$ different remaining $`q`$'s.

For each choose $`k`$ roots whose labels above $`Z`$ are
distinct at each level through $`t-1`$ except for their
one common last label $`q`$. Indeed a conflict with a
previously chosen $`w>Z`$ on the designated path before
its last step costs at most $`x\exp(O(y^2))/q^5`$ choices.
A conflict off the designated path costs at most
$`x\exp(O(y^2))/(qw)`$ by the two-path split argument
in Section 1 of [finite-prescription.md](finite-prescription.md).
There are at most $`kH L^{1/30}`$ such tests during selection
of a new root. Their total is $`o(x/(qL^3))`$.
The two estimates include all times of a split, by the
bound $`H\le y`$. There is one group per remaining $`q`$.

Apply Section 2 of [finite-prescription.md](finite-prescription.md).
For clarity, all products of the labels at most $`Z`$ per
position and level can be fixed at a total loss factor at
most $`\exp(O(kH L^{1/30}y^3))`$. Each set of remaining
pairs (level, large label) has size at most
$`d=\lceil L^{1/20}\rceil`$, so is repeated at most $`d`$
times, by the distinct designated last labels. Pigeonhole
the set size. The sunflower argument there allows
$`s=\lceil\exp(d^2)\rceil`$ groups with a common pairwise
intersection: the log size requirement for the family is
$`O(d^3)=o(L^{1/3})`$. Removing at most $`d`$ groups with
distinguished pair in the intersection and fixing the
positions of common pairs at loss at most $`k^d`$ still
leaves more than any fixed power of $`L`$ groups.

As a result each group has variable sets $`D_{i,j}(g)`$
at position $`i`$, level $`j`$, as in that proof. These
are disjoint across groups at each level, and within one
group the only overlap is the designated $`q_g`$ at the
last level. Every root is variable. Writing $`P_{i,j}(g)`$
for the product of the variable labels, one has exactly
```math
       \prod_{w\in D_{i,j}(g)}(w+1)=B_{i,j+1}P_{i,j+1}(g)
                         \quad(0\le j<t-1)                       \tag{3}
```
with $`B_{i,j+1}`$ independent of the group. This follows
by canceling the successors of the common part from the
full next list. Thus at earlier levels, changing groups
does not change the factors at the primes of $`S`$.

## 3. Correcting a residue vector with few blocks

At a designated time use sizes $`k=r-1`$ for the odd
$`r\in S`$ and $`k=3`$ for 2. In a block of size $`k`$,
using a group $`g`$ or individual alternatives $`g_i`$
at its positions, the contribution for a bit vector
$`z\in\{0,1\}^k`$ at the final step has form (5) of
[finite-prescription.md](finite-prescription.md) in
$`G_0=(\mathbb Z/M\mathbb Z)^S`$. Its nonlinear part is
the vector of valuations of $`F_l(q_g)`$ where
$`l=\sum_i z_i`$, $`F_l(q)=1+\cdots+q^l`$.
Here (2) makes this vector exactly
$`(v_r(l+1))_{r\in S}`$, by lifting the exponent including
at 2 since $`q_g\equiv1\bmod4`$. The remaining terms are
affine in the bits, since all other factors at that time
are used to exponent one independently.

The mixed difference over the $`k`$ bits with coefficients
$`(-1)^{k-l}`$ is a combination of differences of actual
choices and is independent of the affine terms. At sizes
2 and 3 its coordinates at $`2,3`$, respectively, are
```math
                          (-2,1),\qquad (5,-3).
```
They vanish on all later coordinates. The determinant is 1.
At each later size $`r-1`$, the coordinate at $`r`$ is 1,
and at larger primes it is zero. Thus in a batch consisting
of one block of each size, the differences generate $`G_0`$.
We assume $`U\ge3`$, as we may for large $`X`$.

Use $`U`$ additional all-one blocks per size to supply the
actual lower bounds in (1). For the remaining corrections
we give a uniform estimate on the number of batches despite
arbitrary affine terms. Choose each block independently,
uniformly among its bit vectors. For every nontrivial
character of $`G_0`$, in each batch at least one block has
two outcomes with distinct character values. These differ
in complex distance by at least $`4/M`$ since they are
distinct $`M`$-th roots of unity. Thus the modulus of the
mean character of the batch is at most
$`1-c_0 4^{-(U+3)} M^{-2}`$ for an absolute $`c_0>0`$.
Indeed use $`1-|\mathbb E Z|^2=\mathbb E|Z-Z'|^2/2`$ for
independent copies on the unit circle, with each pattern
of probability $`2^{-k}`$. Multiplication of expectations
cannot increase this modulus. With
```math
         \left\lceil C\,4^{U+3} M^2\log(2|G_0|)\right\rceil
```
batches for sufficiently large absolute $`C`$, every nontrivial
character has mean of modulus below $`1/(2|G_0|)`$.
Character orthogonality gives positive probability for
each sum, by expanding the indicator of each desired vector
as the average of the characters at the difference.
This proves exact reachability for every choice of the
affine terms. Since $`\log |G_0|\le U^2`$, the total
number of root positions through **all** times is
$`\exp(O(U))\le L^{1/10}`$ after decreasing $`\delta`$.

For each block thin its family to
$`\lceil L^{A+5}\rceil`$ groups with all the variable
pairs of different blocks disjoint. Greedy choice works
as in Section 4 of [finite-prescription.md](finite-prescription.md),
since each used pair excludes at most one group per family,
and only a fixed power of $`L`$ pairs is used. We now have
a fixed pool of candidate roots for all the corrections.

## 4. Adding the factors for near-maximal ratios

Put $`N=\lfloor L^A\rfloor,\ Y=N/y^4,\ J=\lceil y\rceil`$.
Start with $`b`$ a product over every prime $`s\le Y`$
to exponent $`J`$, increasing the exponents at $`r\in S`$
by less than $`M`$ to prescribe time zero. Thus
$`\log b\ll JY+MU\log(2U)=o(N L)`$.

Prepare additional prime choices to deal with time one.
For each odd $`r\in S`$ and each possible integer
$`J\le l<J+M`$, choose a prime $`w_r(l)>Y`$ with
$`v_r(w_r(l)+1)=l,\ w_r(l)\equiv1\bmod4`$ and
$`w_r(l)\equiv1\bmod s`$ at the other odd $`s\in S`$.
Use the class $`r^l-1\bmod r^{l+1}`$.
For $`r=2`$ impose $`2^l-1\bmod 2^{l+1}`$ and the same
1 classes at every odd $`s\in S`$. To guarantee $`w>Y`$
also impose 1 modulo a prime in $`(2Y,4Y)`$.
By CRT and [Linnik's theorem](https://www.impan.pl/shop/publication/transaction/download/product/83078)
these primes can be chosen with
```math
                      \log w\ll (J+M)\log(2U)+U+\log Y=o(L).
```
They are distinct across intended coordinates by their
valuation patterns, and are below $`x/2`$. We will use
one per coordinate.

Now form a universal list of possible descendants as in
[long-blocks.md](long-blocks.md), with initial set containing
all primes through $`Z`$, **all candidate correction roots**,
and all primes $`w_r(l)`$. This set has size at most
$`Z+L^{O_A(1)}`$. Include all successors through $`H`$
steps for the upper bound on the log size $`4 L^{A+2}`$,
so the final list has at most $`\exp(y^3+O_A(y^2))`$ members.

Choose $`N`$ further primes, called the path roots, by the
construction of [long-blocks.md](long-blocks.md), using this
enlarged universal list. Require $`J`$ paths for each prime
through $`Y`$ for each time $`1,\ldots,H`$, padding to $`N`$
roots. This works by the counts there since $`JYH<N`$,
and the extra exclusions have the very same size bound.
Require that none of the path roots is a candidate correction
root; this already follows from the enlarged list and $`x/2>W`$.
At time zero the full integer $`n`$ will be $`b`$ times
these $`N`$ path roots times the chosen $`w_r(l)`$ and
the chosen correction roots. Whatever the choices, its log
is $`(1+o(1))N L=(3/2+o(1))\log X`$. All actual iterates
through time $`H`$ have log below the indicated upper bound.

For **all** choices of the extra factors each designated path
from a path root survives up to the input of its last step
with exponent one. Indeed compare the true prime list outside
the increasing universal sets with just the auxiliary lists
from the path roots, starting with the other prime factors
inside the initial set. This is precisely the induction of
[long-blocks.md](long-blocks.md); all required inputs exceed
$`W`$ and avoid the final universal set. Distinct requests
give distinct primes at a common input time. Consequently
every $`a_t`$ for $`0\le t\le H`$ is divisible by
$`\prod_{s\le Y}s^J`$ over primes, including even the times
of the corrections. No assumption on the ratios of the
uncontrolled factors is required.

## 5. Choosing the residues in order

All contributions at time one from the correction blocks
are fixed at primes in $`S`$, by (3) and $`Z>U`$.
The factors at time zero are coprime across the different
sources by construction. First choose $`w_r(l)`$ for odd
$`r`$ to make each residue correct, then $`w_2(l)`$.
This is possible since the interval of choices has length
$`M`$ and the other odd coordinates receive no contribution.
The contributions at 2 from the odd-coordinate choices
are fixed.

Use now Section 4 of [finite-prescription.md](finite-prescription.md)
with the initial fixed factor consisting of $`b`$, the path
roots and the chosen $`w_r(l)`$. At time $`j`$ before the
corrections for $`j+1`$, the product of all still variable
parts outside this fixed evolving factor is as in (6) there.
Delete every group whose variable labels at level $`j`$
meet the current fixed factor. Its log is at most
$`4 L^{A+2}`$, since the product identity holds for all
remaining choices even before requiring coprimality at this
level. Thus through $`H`$ levels at most $`O(H L^{A+2})`$
groups per block are lost, by disjointness within a family.
There are enough for the $`k+1`$ distinct groups of each
block's bit choices. The sizes of the fixed parts in (3)
cause no extra losses, since their values are already
incorporated into the evolving fixed factor.

Apply (3) for each continuing block. Its variable output
has no factor in $`S`$. For the blocks due at this step
use Section 3 above to correct the residues, then include
their whole output in the fixed factor. Earlier valuations
stay fixed for all later choices because (3) was independent
of them. This proves the required residues at every time.
The prescribed divisibility gives the lower bounds on the
valuations, and Mertens' theorem gives
```math
     R(a_t)\ge(1-o(1))e^\gamma\log Y
       =\left(\frac{A}{A+1}-o(1)\right)e^\gamma\log\log n .
```
This finishes the proof. It supplies no way to insist that
a valuation be *zero* at a chosen step. The large required
valuations are compatible with cancellations in residue
classes but represent real positive contributions to the
ratios.
