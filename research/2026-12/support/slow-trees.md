# Counting long intervals with frequent small ratios

Put $`a_0=n,\ a_{i+1}=\sigma(a_i),\ R(m)=\sigma(m)/m`$,
$`y=\log\log x`$.

**Theorem.** There are absolute constants $`C,c>0`$ with the
following property for all sufficiently large $`x`$. Take positive
integers $`h,G`$ with $`H=h+G+1\le(\log x)^{1/100}`$.
For each $`0\le i\le h`$, require
```math
         R(a_j)\le T\ \text{for at least one}\quad
                            i+2\le j\le i+G+1 .                   \tag{1}
```
If $`1\le T\le c\log y`$, the number of such starts $`2\le n\le x`$
is at most
```math
       x\exp\left(-hy+C h\left(G+\log(H+y)+y/\log y\right)\right).
                                                                    \tag{2}
```
For fixed $`T`$ one may replace $`y/\log y`$ by a constant
depending on $`T`$. In particular the following consequences
hold.

* For $`h\to\infty,\ h=o(y)`$, even just $`R(a_h)\le c\log y`$
  holds for at most $`x/(\log x)^{(1-o(1))h}`$ starts.
  In (1) use length parameter $`h-2`$, gap parameter $`h`$
  and choose time $`h`$ throughout. For each fixed $`h\ge1`$
  and fixed $`T`$, see [rare-blocks.md](rare-blocks.md).
* For each fixed $`C_0>0`$, if $`k\to\infty,\ k=o(y\log\log y)`$,
  then
```math
       \#\{2\le n\le x:\log(a_k/n)\le C_0 k\}
                 \le x/(\log x)^{(1-o(1))k}.                    \tag{3}
```
  Put $`T=c\log y`$, $`G=\lfloor C_0 k/\log T\rfloor+1`$,
  $`h=k-G-2`$. For large $`x`$ these are admissible with
  $`G=o(k)`$, $`G=o(y)`$, $`H=k-1`$.
  **Every** run of $`G`$ ratios among the first $`k`$ contains
  a value at most $`T`$, since otherwise its log gain alone
  exceeds $`C_0 k`$. Thus (1) holds and (2) proves (3).
  In fact if $`k=\lfloor a y\log\log y\rfloor`$ for sufficiently
  small fixed $`a=a(C_0)>0`$, the count is at most
  $`x\exp(-ky/2)`$. Indeed now $`G/y\to C_0 a`$, so take
  $`C C_0 a<1/4`$. This is used for fixed orbits in
  [exceptional-runs.md](../orbits/exceptional-runs.md).
* There is an absolute $`\eta>0`$ such that intervals
  $`h=\lfloor(\log x)^\eta\rfloor`$ with a small ratio at
  least every $`\lfloor\eta y\rfloor`$ steps as in (1)
  occur for at most $`x\exp(-hy/2)`$ starts.
  This also bounds the count with mean log ratio at most
  any fixed constant on **every** one of the indicated
  intervals. This last assertion requires the local mean
  bounds. A single bound on the entire mean would not give (1)
  for such $`h`$.

All counts vary the initial integer. In particular none rules
out even the possibility of one orbit consisting entirely of
exceptional starts. Here is a proof giving the savings when
a single path through large primes might end too early.

## 1. Following the large primes

Write $`L=\log x`$. Define
```math
    Z=\exp(100 H y),\qquad W=\exp(200 H y),\qquad
    V=\exp\left(\frac{L}{H^4 y^6}\right).
```
Here $`V>W`$ and $`\log\log V=y-O(\log(H+y))`$.
Use the auxiliary prime lists of [large-labels.md](large-labels.md)
up to time $`H`$. Outside $`O(x\exp(-10 H y))`$ starts,
there are no repeated auxiliary labels above $`Z`$ within
one level, and every auxiliary label above $`W`$ is a true
prime factor with exponent one.

Indeed the split count of Section 3 there costs at most
$`O(x(H+1)^2(C_1 L)^{3H+1}/Z)`$. For the second part use
the universal set from [long-blocks.md](long-blocks.md).
We have $`\log a_i\le4L`$ throughout by $`H\le L^{1/100}`$.
Thus this set has size at most $`Z(C_2 L^2)^H`$, by counting
the possible output primes of every prime power of log size
at most $`4L`$. The cost of any auxiliary label above $`W`$
meeting the set, summed over all levels, is at most
$`x(H+1)(C_1 L)^H Z(C_2 L^2)^H/W`$.
Both costs fit the stated error, and the comparison of the
two prime processes in that proof now applies.

Discard also $`n\le\sqrt x`$ and starts for which either $`n`$
or any auxiliary $`p+1`$ through time $`H`$ has its part supported
through $`V`$ greater than $`D=x^{1/(4H)}`$. These cost
$`O(x\exp(-10Hy))`$ too. Indeed the sum of reciprocals of
integers at least $`D`$ supported through $`V`$ is
```math
                  \ll (\log V)\exp(-H^3 y^6/4)
```
by (3) of [rare-blocks.md](rare-blocks.md). Count multiples
in $`n`$, or for each such divisor $`d`$ sum
$`1/p\ll 1/(p+1)`$ over $`d\mid p+1,\ p\le x`$, at cost
$`O(L/d)`$. The latter bound is multiplied by
$`x(H+1)(C_1 L)^H`$ to cover all the possible ancestors.

## 2. A sieve restriction at each level

For each $`0\le i\le h`$, choose a witnessing $`j=j(i)`$ in (1)
and record the set of primes $`\mathcal S_i`$ through $`y`$
dividing $`a_j`$. There are at most
```math
             (G\, 2^{\pi(y)})^{h+1}
                 =\exp(O(h(\log(2G)+y/\log y)))                   \tag{4}
```
choices of these data. Necessarily
$`\prod_{r\in\mathcal S_i}(1+1/r)\le T`$.
For fixed $`T`$, instead use all primes through a sufficiently
large **fixed** $`Y_T`$ in this step. This costs $`O_T(h)`$
in the exponent in addition to the gap choices.

For these fixed data we give a set $`A_i`$ of possible auxiliary
prime labels $`p>W`$ at time $`i`$ such that
```math
                         \sum_{p\in A_i,\ p\le x}1/p\ll G+1.         \tag{5}
```
To construct the set for a particular $`i`$, work back from
$`j=j(i)`$. At $`j-1`$ allow primes $`q>W`$ for which $`q+1`$
has no factor in the recorded range outside $`\mathcal S_i`$.
At earlier levels allow primes above $`W`$ all of whose
children above $`W`$ belong to the next set. Take $`A_i`$
to be the resulting set at $`i`$. These are necessary
conditions, since each label above $`W`$ contributes its
full shifted value to the true next term.

For precision, on every dyadic interval above $`W`$ the
allowed proportion at $`j-1`$ is at most $`1/2`$.
Sieve ordinary primes, also excluding $`-1\bmod r`$
at the unrecorded primes in the range. If 2 is unrecorded
there are no such primes. Otherwise the extra product is
at most $`O(T/\log y)`$, or $`O(T/\log Y_T)`$, by
$`(1-1/(r-1))(1+1/r)\le1`$ and Mertens. Use a sufficiently
small $`c`$, or a sufficiently large $`Y_T`$. The constants
are absolute by the proof of (4) in
[rare-blocks.md](rare-blocks.md). At each following inverse
step, a proportion at most $`1/2`$ on dyadic intervals with
$`\log\log X\ge U`$ gives proportion
$`O(\exp(-c_3(\log\log X-U)))`$ above this cutoff for some
absolute $`c_3>0`$, as shown there. Namely the missing
primes up to $`X^{1/200}`$ have reciprocal sum at least
$`c_3(\log\log X-U)-O(1)`$ and their negatives of 1 are
forbidden. Increase $`U`$ by a fixed constant per step to
restore the proportion $`1/2`$ bound. The reciprocal weight
above the new cutoff is $`O(1)`$ by dyadic summation.
There is at least one such inverse step because $`j\ge i+2`$.
Starting at $`U=\log\log W+O(1)`$, Mertens below the final
cutoff gives (5). The bound can always be limited to primes
through $`x`$; equivalently construct the sets without this
upper restriction.

In particular **any** remaining cofactor at level $`i`$
using only primes at most $`W`$ and primes from $`A_i`$
through $`x`$ has, over all such cofactor choices, total
reciprocal sum at most
```math
                     \exp(O(G+\log(H+y))).                       \tag{6}
```
Use the Euler product and $`\log\log W=O(\log(H+y))`$.
A separate property is available for any level $`i<h`$:
if the auxiliary prime $`p>V`$ occurs there, then
**every** prime divisor above $`W`$ of $`p+1`$ belongs to
$`A_{i+1}`$, by the independent test at the next level.

## 3. Selecting $`h`$ large vertices

Make a forest with roots the prime factors above $`V`$ of
$`n`$ and children of $`p`$ the factors above $`V`$ of $`p+1`$,
through level $`h-1`$, numbering roots at level zero. All
are auxiliary labels. There are at least $`h`$ vertices.
Indeed if any vertex reaches level $`h-1`$ this is immediate.
Otherwise, with fewer than $`h`$ vertices, factor $`n`$ into
the small part and the roots, and recursively bound each $`p`$
by $`p+1`$, the product of its small part and children.
The $`V`$-smooth part at each of these at most $`h`$
factorizations is at most $`D`$ by Section 1. We obtain
$`n\le D^h\le x^{1/4}`$, impossible.

Retain $`h`$ vertices, always including their ancestors,
for example the first $`h`$ in breadth-first order.
There are at most $`4^{h+1}`$ ordered rooted forest shapes,
by adding a common root and encoding a depth-first traversal
by opening and closing parentheses. With the additional root
denoting $`n`$, write
```math
 n=m_*\prod_{\rm retained\ roots}p,\qquad
                p+1=m_p\prod_{\rm retained\ children}q              \tag{7}
```
at every retained **nonleaf** prime. All $`m`$'s satisfy the
restriction of (6) at their respective child levels. Every
$`m_p`$ here is even. There is no cofactor in (7) at a leaf.
For fixed shape and cofactor tuple we have
```math
                 \frac1n\le
       \frac{2^h}{m_*\prod m_p}\prod_{\rm leaves} \frac1q ,          \tag{8}
```
by (7) and $`1/p\le2/(p+1)`$. It remains to save a factor
of roughly $`1/\log x`$ for each **vertex**, including the
free leaf variables.

## 4. Summing over the leaves

At each nonleaf prime select one child, thus partitioning the
$`h`$ vertices into paths each ending in a leaf. Sum first
over the leaf variable of a path starting at a root of the
forest. Fix all other leaves for this sum. If this path has
$`k`$ vertices, its prime values read upwards are given by
the $`k`$ linear forms in $`z`$ consisting of its leaf $`z`$
and successive applications of $`P\mapsto uP-1`$, where
$`u\ge2`$ includes a fixed cofactor and all other children.
A path starting lower in the forest is summed only after
the paths above it have been summed out. Thus the other
children in the linear forms are always determined by the
remaining variables. Conditions from already summed paths
may be discarded.

On feasible tuples every form $`P_i=a_i z-b_i`$ has
$`0\le b_i<a_i`$ by induction, since $`u\ge2`$.
The ratios $`b_i/a_i`$ strictly increase at every application,
so the pair determinants are nonzero. Also $`a_i\le 2x`$
since $`z>V`$ and the prime values are at most $`x`$.
For fixed remaining variables with no feasible $`z`$ the
inner sum is zero. Otherwise put
```math
        \Delta=\prod_i a_i(a_i+b_i)
                       \prod_{i<j}|a_i b_j-a_j b_i|.
```
Then $`\log\Delta=O(k^2\log x)`$, so
$`\sum_{\ell\mid\Delta}1/\ell=O(\log y)`$, by Mertens
through $`2+\log\Delta`$ and counting the larger factors.

On $`X<z\le2X`$ with $`X\ge V/2`$, sieve with primes
$`2(k+1)<\ell\le X^{1/(200(k+1))}`$ outside $`\Delta`$.
Forbid the $`k`$ distinct roots of the forms. The leaf is at
some level $`i<h`$. For $`\ell>W`$ outside $`A_{i+1}`$
additionally forbid $`z\equiv-1\bmod\ell`$ by Section 2.
The latter residue is different from all the roots by the
factors $`a_i+b_i`$ of $`\Delta`$. The sum of the reciprocals
of primes available for the $`k`$ tests is at least
```math
           \log\log X-O(\log(H+y)).
```
For the additional test it is at least
$`\log\log X-O(\log(H+y)+G)`$, using (5). These lower
bounds hold even when negative. The truncation argument in
[inverse-sieve.md](inverse-sieve.md) applies with weight
limit $`X^{1/10}`$: the expected log divisor is at most
$`(\log X)/200+O(k+1)`$ and the counting error is
$`O(X^{3/5})`$. Here
$`\log X\gg L/(H^4 y^6)\gg H y`$, with the latter quotient
tending to infinity. Dividing by $`X`$ and summing the
dyadic intervals, the sum of $`1/z`$ is at most
```math
     \exp(O(k\log(H+y)+G))
              \sum_{b\ge0}(\log(V/2)+b\log2)^{-k-1}
        \ \le\ \exp(-ky+O(k\log(H+y)+G)).                         \tag{9}
```
For the final inequality use the integral bound on the
decreasing series and $`\log\log V=y-O(\log(H+y))`$.
The sieve error is absorbed uniformly. This includes $`k=1`$:
without the additional forbidden residue one would lose
the saving at a free leaf.

The bound does not depend on the values of any remaining leaves.
Apply it in the indicated order to all paths. Their lengths
sum to $`h`$, so the loss in the exponent is
$`O(h(\log(H+y)+G))`$. Now use (8), sum over at most $`h+1`$
cofactors by (6) and over the forest shapes, then use (4).
Each retained configuration gives at most one $`n`$ by (7),
and the count is at most $`x`$ times the sum of $`1/n`$.
This proves (2) after including the preliminary exceptions.

The proof relies on approaching the iteration from its starting
integer in a population of size $`x`$. Even when the exceptional
proportion is extremely small, the absolute bound (2) is much
larger than $`\log x`$ throughout this range. A sequence of
slow prefixes of one given orbit could be wholly exceptional.
