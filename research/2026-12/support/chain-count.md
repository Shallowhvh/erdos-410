# The normal size of the ratios over a growing range of iterates

Let $`y=\log\log x`$, $`R(m)=\sigma(m)/m`$. The start $`n`$
ranges over $`x/2<n\le x`$. Let $`J=J(x)\ge1`$ be integral with
$`J=o(y)`$. Then for **almost all** such integers one has
```math
       R(\sigma^j(n))=(1+o(1)) e^\gamma j\log(y/j)
                        \qquad (1\le j\le J) .                    \tag{1}
```
The error is simultaneous and uniform. For almost all **prime**
starts in the same interval, replace $`j`$ in the iterate by
$`j+1`$, keeping the displayed right side unchanged. Almost all
means a proportion tending to 1 in each respective population.

This is a written result about varying starting values. See
[Erdős, Granville, Pomerance and Spiro](https://math.dartmouth.edu/~carlp/iterate.pdf)
for the classical normal-order questions, and
[Ford, Konyagin and Luca](https://ford126.web.illinois.edu/wwwpapers/chains.pdf)
for related counting problems for prime chains with the opposite
shift. The lower bound is [long-blocks.md](long-blocks.md).
We give the upper bound, including the treatment of repeated
prime factors, below. The key point in the chain count is to
save the factorial in the length, even when successive primes
are close in logarithmic size. All constants are absolute except
where a dependence is specified.

## 1. Counting a block of linear forms

In **ascending** order along a chain use primes with
$`q'=m q-1`$, $`m\ge2`$. There is also a first free prime
when no initial prime is specified. Write a chain as a list
of variables, the multipliers $`m`$ and, if present, the free
first prime. Each variable produces a prime. Harmonic weights
of the top prime are bounded by $`2^k`$ times the product of
the weights $`1/m`$ of all variables, times the weight of
the initial prime if specified, where $`k`$ is the number
of variables. This follows from $`mq-1\ge mq/2`$.

Read the list in order, partitioning into consecutive groups.
For the first variable $`u`$ of a group fix the unique power
of 2 called $`B`$ with
```math
                        B\le\log(2u)<2B .
```
While the next variable, in position $`i\ge2`$ of the group,
satisfies $`\log(2m_i)\le B/i^{10}`$, include it.
Otherwise it begins the next group. Plainly the sum of all
$`\log(2m_i)`$ including $`\log(2u)`$ in a group is at most
$`3B`$.

**Group estimate.** Fix $`B`$ and group length $`k`$. Suppose
$`B`$ is sufficiently large and $`k\le B^{1/15}`$. With any
fixed preceding prime, or with $`u`$ the free first prime,
the sum of products of the $`k`$ reciprocal weights giving
primes at every position of the group is at most $`C^k`$.
If the last prime must lie in $`(x/2,x]`$, the estimate is
$`C^k/B`$. We need only the upper size restrictions on
the inner variables. For fixed bounded $`k`$, bounded $`B`$
also works by enlarging the constant in terms of $`k`$.

To prove the estimate fix $`m_2,\ldots,m_k`$. The primes
to be produced are values of linear forms
```math
          P_1(u)=u\ \text{or}\ q u-1,\qquad
          P_i(u)=m_iP_{i-1}(u)-1\quad(i\ge2).
```
On each dyadic interval $`M<u\le2M`$ meeting the allowed
range of $`u`$, $`\log M\asymp B`$ for large $`B`$.
For a prime $`\ell>2k`$, distinct from the possible initial
$`q`$, there are $`k`$ distinct forbidden roots modulo $`\ell`$
unless $`\ell`$ divides one of
```math
   m_i\ (2\le i\le k),\qquad
   b_{ij}\ (1\le i<j\le k),\quad
   P_j=(m_{i+1}\cdots m_j)P_i-b_{ij}.                              \tag{2}
```
Indeed the leading coefficients are then units and two roots
in common would require $`b_{ij}=0\bmod\ell`$.
We have $`b_{i,i+1}=1`$; the others are positive and of
the form $`1+m_j a`$ with $`a`$ independent of $`m_j`$.
Let $`\Delta`$ be the product of all the integers in (2).
Then $`\log\Delta\ll k^2 B`$.

Sieve in $`u`$ through $`M^{1/(100k)}`$ at good primes
$`\ell>2k`$, skipping the exceptional primes entirely.
All the prime values exceed this limit. The proof in
[inverse-sieve.md](inverse-sieve.md) with weight bound
$`M^{1/10}`$ applies uniformly, since the expected log divisor
in the truncation is at most $`(\log M)/100+O(k)`$.
Using Mertens' theorem, the harmonic weight of the allowed
$`u`$ in this interval is at most
```math
    \left(\frac{C k\log(2k)}{B}\right)^k
             \exp\left(k\sum_{\ell\mid\Delta,\ \ell>2k}1/\ell\right)
                               +O(M^{-2/5}).                     \tag{3}
```
Omitting $`q>2k`$ costs at most a constant. The error can
be absorbed into the first term for the given range of $`k`$.
There are $`O(B)`$ dyadic intervals without the final
restriction. With it there are $`O(1)`$ because
$`P_k(u)=a'u-b'`$ with $`a'>0,b'\ge0`$ restricts $`u`$
to an interval of ratio at most 2.

We verify the average bound on the exponential in (3).
Complete the inner variable ranges to
$`2\le m_i\le\exp(H_i)`$, $`H_i=B/i^{10}`$, with independent
probability weights proportional to $`1/m_i`$. Their total
unnormalized weight is at most
```math
                    (2B)^{k-1}/(k!)^{10}.                        \tag{4}
```
Every $`H_i\ge B^{1/3}`$. If $`k\ge(\log B)^{1/4}`$, the
exponential is pointwise at most
$`(C\log(2k^2 B))^k\le(C' k^4)^k`$: for a nonzero integer
of log size at most $`V`$, the exponential of the reciprocal
sum of its prime divisors is $`O(\log(2+V))`$, by splitting
at $`2+V`$ and using Mertens below.

If $`k<(\log B)^{1/4}`$, the primes up to $`2k^4`$ cost at
most $`(C\log(2k))^k`$. For the remaining primes split the
sum among the at most $`k^2`$ factors $`F`$ of (2), using
that list with possible repetitions. By Hölder, padding by
1's, it suffices to bound the expectation of
```math
                 \exp\left(k^3
                       \sum_{\ell\mid F,\ \ell>2k^4}1/\ell\right).
```
For $`F=1`$ this is immediate. Otherwise fix all variables
except the one $`m_i`$ in which $`F`$ is linear, using the variable
$`m_j`$ for a nonconstant $`b_{ij}`$.
There is at most one root modulo each prime since the form
is the variable itself or has constant 1. The part with
$`m_i<\exp(\sqrt B)`$ has probability $`O(k^{10}/\sqrt B)`$,
and the exponential is at most
$`(C\log(2k^2 B))^{k^3}=B^{o(1)}`$ in this range of $`k`$.
Divisors $`\ell>B^2`$ cost a bounded factor since
$`\log F=O(B)`$. For $`2k^4<\ell\le B^2`$ expand the product
of
```math
           1+(\exp(k^3/\ell)-1)\mathbf1_{\ell\mid F}.
```
For each squarefree modulus $`a`$ in the expansion, the
probability of divisibility together with
$`m_i\ge\exp(\sqrt B)`$ is
$`O(1/a+\exp(-\sqrt B))`$ by summing harmonic weights in
one residue class. The $`1/a`$ terms cost at most
$`\exp(O(\sum_{\ell>2k^4} k^3/\ell^2))=O(1)`$.
The errors cost at most
```math
                 O\big(\exp(-\sqrt B+
                                O(k^3\log\log(3B)))\big)=o(1).
```
This proves the claimed average control in both ranges.
Combining (3), (4) and the number of dyadic intervals
gives the group estimate by $`k!\ge(k/e)^k`$.
The large power 10 in the grouping rule allows the losses
$`k\log(2k)`$ and $`k^4`$ per variable.

## 2. Summing the groups

For $`1\le l\le y+2`$ put
```math
                      Z_l=\exp(e^{30l}y^{30}).
```
Suppose the bottom prime is free and exceeds $`Z_l`$, and
the whole chain has $`l`$ variables. For the chain count
we may assume all prime labels are at most $`x`$. Each
multiplier is at most $`x`$ as well. Write $`B_i`$ for the
successive group parameters and $`k_i`$ for their lengths.
The first satisfies $`B_1>\tfrac12\log Z_l`$. By the stopping
rule
```math
            B_{i+1}>B_i/(2(k_i+1)^{10}).
```
In particular the sum of all downward changes of $`\log B_i`$
is at most $`11l`$. All parameters are large enough for the
group estimate since $`B_i\ge e^{-11l}B_1`$. The sum of the
upward changes is at most $`y+O(l+1)`$, since no $`B_i`$
exceeds $`\log(2x)`$.

There are at most $`2^l`$ lists of group lengths. For each
list the number of possible sequences of parameters is at
most $`(C(y+l)/l)^l`$. Indeed the initial base-2 exponent
and absolute successive changes in it are nonnegative
integers of total $`O(y+l)`$, with at most $`l`$ entries;
use the binomial bound for weak compositions and $`2^l`$
sign choices. Sum from the last group backwards with the
uniform group estimate. Thus the sum of $`1/p`$ for the
**top** primes $`p`$ of these chains, counting chains, is
```math
                            \le (C y/l)^l.                         \tag{5}
```
Only the case of nonempty ranges is relevant.

If the top prime is restricted to $`x/2<p\le x`$, the bound
in (5) gains $`1/\log x`$, allowing a larger absolute $`C`$.
Indeed $`\sum_i3B_i\ge\log p`$, so some $`B_i\gg(\log x)/l`$.
The downward change bound gives
$`B_{\rm last}\gg e^{-11l}(\log x)/l`$.
Use the sharper estimate for this group. The loss $`O(le^{11l})`$
fits in $`C^l`$.

We will also need a fixed-length estimate with a **prescribed**
bottom prime $`q\ge5`$, followed by $`l\ge1`$ multipliers. The
sum of the top prime weights, including paths with repetitions
of prime values but counting each choice of multipliers only
once, is
```math
 \begin{array}{ll}
       \ll_l (1+y)^l/q, & p\le x,\\
       \ll_l (1+y)^{l-1}/(q\log x),&
                   x/2<p\le x,\quad q\le\sqrt x .
 \end{array}                                                       \tag{6}
```
For the first line use $`O(1+y)`$ choices per parameter.
For bounded $`B_i`$ the crude group bound suffices since $`l`$
is fixed. For the second line use
$`3\sum B_i\ge\log(p/q)\gg\log x`$, so the final parameter
is $`\gg_l\log x`$ and has only $`O_l(1)`$ choices.
The word 'repetitions' permits the same prime in different
paths. Along a path with odd labels the values strictly
increase in this orientation.

## 3. Upper bound on the growing range

For the integer case let $`a_0=n`$; for the prime case use
$`a_0=n+1`$ in this section, so $`R(a_j)`$ has the shift of
(1). Use the auxiliary lists of [large-labels.md](large-labels.md)
from this $`a_0`$. For prime starts these are just the lists
from $`n`$ after the first transition. For any $`j\le J`$,
write $`Z=Z_{j+2}`$. In the range $`J=o(y)`$ this is below
$`x^{o(1)}`$ and above $`\exp(y^3)`$ for large $`x`$.
Outside a common exceptional set of proportion $`o(1)`$,
no auxiliary prime above $`\exp(y^3)`$ repeats at a level
through $`J+1`$, and each relevant prime $`p`$ and starting
integer has $`\Omega(p+1)\le y^3`$, respectively
$`\Omega(a_0)\le y^3`$. The exceptional costs in Sections 2
and 3 of that note are $`x\exp(-c y^3+O(y^2))`$ for these
tests, by the same proof even through $`y+2`$. These suffice
also under conditioning on prime starts.

For $`0\le i\le j`$ let $`N_i`$ count **paths** from a prime
divisor of $`a_0`$ down $`i`$ steps to a prime above $`Z`$,
using auxiliary children. Here we count prime choices, ignoring
multiplicities. For integer starts the mean is at most
$`O((Cy/(i+1))^{i+1})`$ by (5) with $`l=i+1`$ and the
multiples bound $`x/p`$. For prime starts the analogous bound
is $`O((Cy/(i+2))^{i+2})`$ by the sharper form of (5) with
$`l=i+2`$, adjoining the top prime $`n`$ and using the
prime number theorem. Use of a larger cutoff $`Z`$ can only
decrease the counts. In particular by Markov's inequality,
outside a further proportion $`o(1)`$, simultaneously
```math
                 N_i\le (\log y)^2 (j+2)^4
                           (Cy/(i+2))^{i+2}\qquad(0\le i\le j\le J),
                                                                    \tag{7}
```
enlarging $`C`$. The sum over the pairs of indices converges
after removal of the factor $`(\log y)^{-2}`$.
Because the labels above $`Z`$ never repeat on our samples,
$`N_i`$ bounds their total number with multiplicity.

Write the true iterate as a product of an exceptional part
$`b_i`$ and some of these $`N_i`$ primes to exponent one,
as in Section 4 of [large-labels.md](large-labels.md) with
this larger $`Z`$. The same proof gives
```math
       \log b_0\le y^3\log Z,\qquad
       \log b_{i+1}\le4\log b_i+N_i y^3\log Z .
```
In fact the children at most $`Z`$ of the retained factors
cost at most $`y^3\log Z`$ per parent. Children above $`Z`$
that coincide with a prime in $`\sigma(b_i)`$ can be
discarded at cost at most $`\log\sigma(b_i)`$ in addition
to that divisor sum itself. This treatment allows new
prime powers and coincidences in the exceptional part.

Since $`\log\log Z=30(j+2)+30\log y`$, (7) yields
```math
              \log(2+\omega(a_j))\le
                      j\log(y/j)+O(j+\log y).                    \tag{8}
```
Indeed $`\omega(a_j)\le N_j+\log b_j/\log 2`$ and the
bound in (7) is largest at $`i=j`$ in the stated range.
For $`r\to\infty`$ the product of $`p/(p-1)`$ over any
$`r`$ primes is at most $`(1+o(1))e^\gamma\log r`$, by
taking the first $`r`$ primes and using Mertens and the
prime number theorem. Bounded $`r`$ give bounded ratios.
The error in (8) is $`o(j\log(y/j))`$ whenever $`j\to\infty`$
with $`j\le J=o(y)`$. For the term $`\log y`$, split at
$`j=\sqrt y`$. This proves the desired upper estimate for
indices tending to infinity.

## 4. The small indices

For each fixed $`j\ge1`$ take instead
$`Z=y^K`$ with sufficiently large fixed $`K=K(j)`$.
We detail the exceptional sets because a factor of $`y`$
in the number of primes would affect the leading constant
at these indices.

For integer starts and for prime starts, respectively,
the probability that a given prime label $`5\le q\le\sqrt x`$
occurs at level $`i\le j`$ is $`O_j((1+y)^i/q)`$.
Use (6) with $`l=i`$ and the multiples bound in the
first case (use divisibility directly if $`i=0`$).
In the prime case use $`l=i+1`$ and the prime number theorem.
For any prime $`q\ge5`$ in the integer case the same bound holds.
For the prime case and $`q>\sqrt x`$ one can always use
the integer bound for $`a_0=n+1`$ with the extra cost
$`O(\log x)`$ from conditioning.

In both populations with probability $`1-o(1)`$ no label
above $`Z`$ is repeated within any level through time $`j`$.
For labels above $`x^\kappa`$, with $`\kappa=1/10`$,
use Section 3 of [large-labels.md](large-labels.md) directly;
its bound at this cutoff is $`x^{1-\kappa}(\log x)^{O_j(1)}`$.
For the remaining coincidences use the following more precise
version of its split argument.

* For a common label $`w>Z`$, the two paths can start from
  divisors $`p,q`$ of $`a_0`$ with $`pq\mid a_0`$, or split at
  a common prime $`v`$ at an earlier level with $`pq\mid v+1`$.
  Include $`p=q`$ in the counting. The sum of $`1/(pq)`$
  over the possible two paths of any fixed remaining length
  to $`w`$ is $`O_j((1+y)^{2j}/w^2)`$ by (6), allowing also
  length zero.
* In the first case $`pq\mid a_0`$ costs probability
  $`O(1/(pq))`$ for integers. For prime starts this is true
  when $`pq\le\sqrt x`$, by the prime progression upper bound.
  For larger $`pq`$ one cannot simply pay $`\log x`$ on the
  entire reciprocal sum. In the split case the same issue
  arises when summing over large $`v`$.

For integer starts, use the preceding estimates and the following
bound for every fixed modulus $`D=pq`$,
```math
       \sum_{\substack{v\le x+1\ \mathrm{prime}\\D\mid v+1}}
                             1/v\ll (1+y)/D
```
by the [Brun–Titchmarsh inequality](https://dms.umontreal.ca/~andrew/PDF/Book.To2.5.pdf#page=45)
and dyadic summation, since $`D/\varphi(D)\le4`$;
for $`v<2D`$ use the at most two possible values directly.
The same estimate holds for prime $`D`$. Thus the full split
argument gives an integer exception proportion
$`O_j((1+y)^{3j+2}/Z)`$.


For prime starts we show the cost is $`O_j(y^{C_j}/Z)`$.
Fix $`Z<w\le x^{1/10}`$. Going upwards take two chains
starting at $`w`$, reaching primes $`p,q`$ respectively,
then join at $`v=pq m-1`$, then follow a chain from $`v`$
up to the prime $`n\in(x/2,x]`$. Either arm may have
length zero. The case of $`pq\mid n+1`$ uses $`v=n`$.
The harmonic weight $`1/n`$ is at most $`C_j/w^2`$ times
the product of all reciprocal multipliers, including $`1/m`$
at the join. Some multiplier $`u`$ is at least $`x^{c_j}`$,
with $`c_j>0`$, since $`n\le w^2\prod m_i`$ with boundedly
many multipliers. Use the union bound over this choice of $`u`$.

Fix all multipliers except $`u`$. The prime formed at $`u`$
and the primes **above it** up to and including $`n`$ are
$`r`$ linear forms in $`u`$, with $`r`$ bounded in terms of
$`j`$. If crossing the join, the corresponding multiplier
on this path includes the other arm's fixed prime. All
coefficients and pair determinants are $`\le x^{O_j(1)}`$
in absolute value and the determinants are nonzero by
the same recurrence as (2). The leading coefficients
are positive. The restriction on $`n`$ gives $`O(1)`$
dyadic intervals for $`u`$, each with log scale $`\gg_j\log x`$.
Thus (3), using the crude reciprocal sum over the primes of
the product of coefficients and determinants, bounds the
harmonic sum over $`u`$ by
```math
                          O_j(y^{C_j}/(\log x)^r).
```
Indeed the exponential of that sum, before raising to
power $`r`$, is $`O_j(\log\log x)`$. Sum over each of
the $`r-1`$ higher multipliers crudely at cost $`O(\log x)`$
apiece. The two arms or portions of arms below this path
cost at most polynomial factors in $`y`$, by the prime
progression estimate just given applied at each transition,
including at the join if already below $`u`$.
To see this directly, for fixed preceding prime $`p'`$
one sums $`1/m'`$ with $`m'p'-1`$ prime at cost $`O(1+y)`$,
and at a join the same holds with $`p'q'`$ in place of $`p'`$.
These lower conditions do not involve $`u`$ or any higher
multiplier. This leaves $`O_j(y^{C'_j}/(w^2\log x))`$
in the sum of $`1/n`$. The prime number theorem and summation
over $`w>Z`$ give the assertion. Choose $`K`$ accordingly.

By Section 2 of [large-labels.md](large-labels.md), now
using $`C_j y`$ instead of $`y^3`$ with $`C_j`$ sufficiently
large, we may also assume $`\Omega(a_0)\le C_j y`$ and
$`\Omega(p+1)\le C_j y`$ at each auxiliary prime through
time $`j`$. The factors $`(C\log x)^{O(j)}`$ and the
conditioning on prime starts are absorbed by
$`(3/2)^{-C_j y}`$. The expected number of **distinct**
labels at each $`i\le j`$ is $`O_j(y^{i+1})`$, by the
single-label bounds above and Mertens through $`\sqrt x`$.
Above $`\sqrt x`$ use the deterministic bound $`O_j(1)`$
from log size at most $`2^i\log(x+1)`$ of the auxiliary
product. Thus with probability $`1-o(1)`$ there are at most
$`y^{i+1}\log y`$ labels above $`Z`$, even with multiplicity
by nonrepetition. Use the same recursion for $`b_i`$ with
$`C_j y`$ in place of $`y^3`$ and the new $`\log Z=K\log y`$.
It gives
```math
                        \log b_{j-1}\ll_j y^j(\log y)^2 .
```
All prime divisors at time $`j`$ come from auxiliary labels
at that time or from $`\sigma(b_{j-1})`$.

Take $`Y=y^j(\log y)^4`$. Above $`Y`$ the reciprocal sum
of primes from $`\sigma(b_{j-1})`$ is $`o(1)`$, by
$`\log\sigma(b_{j-1})\le2\log b_{j-1}`$.
The expected reciprocal sum from distinct auxiliary labels
above $`Y`$ is
```math
                    \ll_j y^j\sum_{q>Y}1/q^2+O_j(1/\sqrt x)
                    =o(1)
```
by the single-label estimate, splitting again at $`\sqrt x`$.
Thus this sum is $`o(1)`$ in probability. Below $`Y`$
use Mertens, obtaining the required upper bound
$`(1+o(1))e^\gamma j\log y`$ for fixed $`j`$.

This and (8) give the uniform assertion in (1).
For any error tolerance first choose a fixed number of
initial indices large enough that the $`O(\log y)`$ term
in (8) incurs at most that relative error afterwards.
The $`O(j)`$ term is uniformly negligible since $`J=o(y)`$.
Use the fixed-index result for the initial indices. This
proves convergence in probability of the supremum relative
error to zero, which is equivalent to the stated uniform
result off a set of proportion tending to zero.

For instance when $`k\to\infty,\ k=o(y)`$, for typical integer
starts the sum of the log ratios at times $`1,\ldots,k`$ divided
by $`k`$ is
```math
                   \log k+\log\log(y/k)+\gamma-1+o(1).
```
Indeed $`\log\log(y/j)-\log\log(y/k)`$ is between zero and
$`\log(k/j)/\log(y/k)`$, with mean $`o(1)`$.
This concerns the indicated block with the initial log size
subtracted. The population changes with $`x`$, so the result
does not establish the divergence for any one fixed start.
