# How many starts can have a small ratio at a specified later time?

Let $`R(m)=\sigma(m)/m,\ a_0=n,\ a_{j+1}=\sigma(a_j)`$.
Write $`y=\log\log x`$ throughout and use natural logarithms.

**Theorem.** There are absolute positive constants $`c_1,C`$
such that for all sufficiently large $`x`$,
$`1\le h\le y/(100\log y)`$ integral, and $`1\le T\le c_1\log y`$,
```math
 \boxed{\displaystyle
    \#\{2\le n\le x:R(a_h)\le T\}
       \le x\exp\left(-hy+C h^2\log y+C T y/\log y\right).}       \tag{1}
```
In particular for each fixed $`T\ge1`$, and any positive
$`h=o(y/\log y)`$, the count is at most
```math
                      x/(\log x)^{(1-o(1))h}.
```
The same upper bound applies when
$`\sigma^{h+1}(n)\le T n`$, since all ratios exceed 1.
In (1) **no restrictions on the first $`h`$ ratios** are necessary.

For comparison, [Maier, pp. 123–124](https://www.impan.pl/en/publishing-house/journals-and-series/colloquium-mathematicum/all/49/1/104461/on-the-third-iterates-of-the-and-functions)
reports earlier upper bounds of Erdős for small second and
third iterates relative to the start, and proves a lower bound
of order at least $`x/\log^2 x`$ for the count with small third
iterate and a sufficiently large constant. This shows the exponent
in the fixed-$`h`$ upper bound cannot be increased by a constant
at $`h=2`$ for such $`T`$. No priority assertion is intended.

Here is a version for the block mean. Fix $`C_0>0`$. If
$`k\to\infty,\ k=o(y/\log y)`$, then
```math
     \#\{2\le n\le x:\log(\sigma^k(n)/n)\le C_0 k\}
                    \le x\exp(-(1-o(1))k y).                    \tag{2}
```
Indeed put $`T=\sqrt{\log y}`$. If every ratio among the last
$`\lfloor C_0 k/\log T\rfloor+1`$ steps exceeded $`T`$ the
bound on the sum would fail. Those steps all have indices
$`h=(1-o(1))k`$, so sum (1). The factor $`k`$ costs
$`o(ky)`$ in the exponent. For fixed $`k\ge2`$ use (1)
with $`h=k-1,\ T=\exp(C_0 k)`$ instead.

The proof uses the linear relations between primes down one
path. A separate calculation bounds the total reciprocal weight
of all possible cofactors off that path. It is essential to use
the exponent of a prime in the actual iterate to justify the links.

## 1. Large labels and a long path

Put
```math
 Z=\exp(y^3),\qquad W=\exp(y^{5(h+1)}),\qquad
              L_i=\exp((\log x)y^{-4(i+1)})\quad(0\le i<h).
```
In particular $`L_{h-1}>W`$ for large $`x`$ in the stated range.
Apply the argument of [large-labels.md](large-labels.md) up to
step $`h`$, using the present smaller $`W`$. Here are the
quantitative details of the change. The estimates in Sections
2 and 3 there discard at most $`x\exp(-c_2 y^3)`$ starts for
an absolute $`c_2>0`$, since $`h\le y`$ and the bounds for
the logarithms of the factors lost by tracing paths are $`O(y^2)`$.
The list lengths through $`h`$ are at most $`y^{3(h+1)}`$.
The recurrence (4) there now gives
```math
      \log b_j\le(1+4+\cdots+4^j)y^{3(h+1)}\log Z
                       <y^{5(h+1)}\qquad(0\le j\le h).
```
The strict inequality holds uniformly even for $`h=1`$.
Thus all auxiliary labels above $`W`$ are actual primes of
exponent one. In particular their successors include all
prime factors of the prime plus one. A child above $`W`$
continues to have exponent one, irrespective of the small
prime dynamics.

Take $`p_0=P^+(n)`$, the largest prime factor, and
$`p_{i+1}=P^+(p_i+1)`$ through $`p_{h-1}`$.
Outside another $`O(x\exp(-c_3y^3))`$ starts we have
$`p_i\ge L_i`$ at every step. To verify this, for $`V`$
large and $`s=1/\log V`$,
```math
 \sum_{\substack{u\ge H\\P^+(u)\le V}}\frac1u
 \le H^{-s}\prod_{r\le V}(1-r^{-1+s})^{-1}
                         \ll H^{-s}\log V .                       \tag{3}
```
All products with prime index $`r`$ run over primes. The
product estimate follows from Mertens and
$`r^s-1\ll\log r/\log V`$ through $`V`$, using
$`\sum_{r\le V}(\log r)/r\ll\log V`$. Ignore $`n\le\sqrt x`$.
Use (3) with $`H=\sqrt x,\ V=L_0`$, multiplying by $`x`$
to count integers. For a first failure after $`p_i\ge L_i`$,
the sum of $`1/p_i`$ over possible $`p_i`$ is at most twice
(3) with $`H=L_i,\ V=L_{i+1}`$, by considering $`p_i+1`$.
Counting possible starts costs at most $`x(C'\log x)^i`$
times this sum by (2) of [large-labels.md](large-labels.md).
The exponential savings are $`\exp(-y^4/2)`$ and
$`\exp(-y^4)`$, respectively, before the factors just discussed.
This proves the assertion.

## 2. Bounding the cofactors

Fix the subset $`\mathcal S`$ of primes through $`y`$ dividing
$`a_h`$. We need only consider sets satisfying
```math
                   \prod_{r\in\mathcal S}(1+1/r)\le T .
```
There are at most $`2^{\pi(y)}=\exp(O(y/\log y))`$ choices.

Define prime sets $`A_i`$ above $`W`$, working backwards.
The set $`A_{h-1}`$ consists of primes $`q>W`$ for which
$`q+1`$ has no prime factor $`r\le y`$ outside $`\mathcal S`$.
For $`i=h-2,\dots,0`$ take
```math
       A_i=\{q>W:q\text{ prime and every prime }r>W
                                \text{ dividing }q+1
                                \text{ belongs to }A_{i+1}\}.
```
By Section 1, every auxiliary label above $`W`$ at step $`i`$
belongs to $`A_i`$, for $`i<h`$.

The following bounds hold uniformly in $`\mathcal S`$:
```math
 \begin{split}
 \sum_{q\le x,\ q\in A_{h-1}}1/q &\ll T y/\log y,\\
 \sum_{q\le x,\ q\in A_i}1/q &\ll h+1\qquad (0\le i<h-1).
 \end{split}                                                     \tag{4}
```
Here and below estimates on a dyadic interval meeting $`q>W`$
can be applied with lower endpoint at least $`W/2`$.
For $`A_{h-1}`$, sieve primes in $`(X,2X]`$ by additionally
forbidding $`-1\bmod r`$ for $`r\le y,\ r\notin\mathcal S`$.
If 2 is missing the set is empty. Otherwise the additional
product in the Selberg bound is at most
```math
      \prod_{\substack{r\le y\\r\notin\mathcal S}}
           (1-1/(r-1))\le
      \prod_{\substack{r\le y\\r\notin\mathcal S}}
           (1+1/r)^{-1}\ll T/\log y .
```
Use [inverse-sieve.md](inverse-sieve.md), with sieve weight
limit $`X^{1/10}`$, primes through $`X^{1/200}`$ and at most
two residues. The ordinary prime condition supplies
$`O(1/\log X)`$ and the error $`O(X^{3/5})`$ is harmless.
This proves the first line by dyadic summation. Choose $`c_1`$
small enough that the proportion of primes in this set is
at most $`1/2`$ in every such dyadic interval, by the prime
number theorem.

For the second line, suppose the next set $`A_{i+1}`$ has
proportion at most $`1/2`$ on all dyadic intervals with
$`\log\log X\ge U`$, where $`U\ge\log\log W`$.
Forbid $`-1`$ at every prime above $`\exp(\exp U)`$ through
$`X^{1/200}`$ missing from $`A_{i+1}`$, in the same sieve.
These primes have reciprocal sum at least
```math
                     c_4(\log\log X-U)-O(1)
```
for an absolute $`c_4>0`$. Sum over whole dyadic intervals,
using at least half the primes on each and the lower weight
$`1/(2X')`$ for the interval $`(X',2X']`$. This bound remains
valid if the interval of sieving primes is empty. We obtain
a proportion
$`\ll\exp(-c_4(\log\log X-U))`$ when $`\log\log X\ge U`$,
reducing $`c_4`$ if needed for the sieve error. It is at most
$`1/2`$ as soon as $`\log\log X\ge U+C_5`$ for an absolute
$`C_5`$. Its reciprocal sum above that new cutoff is $`O(1)`$
by dyadic summation, or by summing the exponential over bands
of unit width in $`\log\log X`$. Start at $`U=\log\log W`$
and increase $`U`$ by $`C_5`$ per step. The reciprocal sum
between $`W`$ and the current cutoff is at most $`O(h+1)`$
by Mertens' theorem. This proves (4).

Write
```math
  n=m p_0,\qquad p_i+1=u_i p_{i+1}\quad(0\le i<h-1).
```
All prime factors above $`W`$ of $`m`$ are in $`A_0`$, and
those of $`u_i`$ are in $`A_{i+1}`$. Thus over all possible
cofactor tuples for this $`\mathcal S`$,
```math
    \sum \frac1{m\prod_i u_i}
       \le\exp\left(O\left(h^2\log y+T y/\log y\right)\right).     \tag{5}
```
In fact use the Euler products for all primes through $`W`$
and the allowed ones up to $`x`$ at each stage. Small primes
cost $`\log\log W+O(1)=O((h+1)\log y)`$ in the logarithm
of each product. Only one stage uses the first line of (4).

## 3. Sieve on the path

Fix a feasible cofactor tuple, put $`U=x/(m\prod_i u_i)`$
and take $`z=p_{h-1}`$ as variable. The forms for the $`h`$
primes are
```math
         P_{h-1}(z)=z,\qquad P_i(z)=u_iP_{i+1}(z)-1
                               =a_i' z-b_i' .
```
Each $`u_i\ge2`$ since $`p_i+1`$ is even and $`p_{i+1}`$
large and odd. The quotients $`b_i'/a_i'`$ increase strictly
when read backwards from zero, by increments $`1/a_i'`$,
and are all below 1. Thus $`z\le U+1`$ and
$`U\ge L_{h-1}-1`$. In particular $`a_i'\le 2x`$.
All pair determinants are nonzero. Define
```math
       \Delta=\prod_i a_i'\prod_{i<j}
                     |a_i'b_j'-a_j'b_i'|.
```
Then $`\log\Delta=O(h^2\log x)`$ and
$`\sum_{r\mid\Delta}1/r=O(\log y)`$ uniformly. For the latter
split at $`2+\log\Delta`$, using Mertens below and the bound
on the number of factors above. When $`\Delta=1`$ the sum is zero.

Discard $`z\le U^{1/10}`$ at a cost at most $`U^{1/10}`$ per
tuple. The other $`z`$'s giving primes at all forms must avoid
$`h`$ distinct residues at every prime $`2h<r\le U^{1/(200h)}`$
not dividing $`\Delta`$, since all forms have value at least $`z`$.
The proof of [inverse-sieve.md](inverse-sieve.md) works on the
integer interval through $`U+1`$ with sieve weight limit $`U^{1/10}`$
and at most $`h`$ residues. The expected log divisor used to
truncate the product is at most $`(\log U)/200+O(h)`$, sufficient
uniformly, and the error is $`O(U^{3/5})`$ independently of $`h`$.
The resulting count, including the discarded small values, is
```math
 \begin{split}
    &\ll U\exp\{-h\log\log U+O(h\log y)\}+O(U^{3/5})\\
    &\ll U\exp\{-hy+O(h^2\log y)\},
 \end{split}
```
since $`\log\log U\ge y-4h\log y-O(1)`$ and $`\log U\gg hy`$
with quotient tending to infinity. This uses only an upper
sieve for simultaneous prime values. It makes no assumption
that a given list ever takes prime values.

Sum over cofactor tuples by (5) and then over $`\mathcal S`$.
Both preliminary exceptional counts fit in (1). This proves
the theorem.
