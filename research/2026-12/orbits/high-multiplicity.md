# Separating two sources of high mean growth

The sieve can charge only output primes with very large multiplicity. This
gives a necessary and sufficient reformulation of #410 with fewer summands.

Let $`g(m)=\log(\sigma(m)/m)`$, fix real $`A\ge1,\ L>0`$ and integer
$`D\ge2`$. Define
```math
 T(r)=\exp(L(\log r)^A),\quad
 U(N)=\sum_{r\ \mathrm{prime},\ v_r(N)>T(r)}1/r,
 \qquad
 V(m)=\sum_{p\mid m,\ P^-(v_p(m)+1)>D}1/p,
```
where $`P^-`$ denotes the least prime factor. For each prime $`d\le D`$
let $`U_d`$ be the sum in $`U`$ restricted to $`r\equiv1\pmod d`$.
The following inequalities hold with a constant independent of $`m`$:
```math
 g(m)\le C_{A,L,D}+V(m)+A\max_{d\le D,\ d\ \mathrm{prime}}
                 (d-1)U_d(\sigma(m)).
                                                               \tag{1}
```
In particular the maximum can be replaced by $`(D-1)U(\sigma(m))`$.
For any fixed starting value the assertion of #410 is equivalent to
```math
 \lim_{k\to\infty} \frac1k\sum_{j<k}(U(a_j)+V(a_j))=\infty       \tag{2}
```
for **any one** choice of the three parameters, hence also for **every**
choice. For instance one can use $`D=1000`$, $`A=10`$, $`L=1`$.
The statement concerns the reciprocal mass, not the count of such primes.

## Proof

Let $`N=\sigma(m)`$. Fix a prime $`d\le D`$ and consider input primes
$`p\in(x,2x]`$ with $`d\mid v_p(m)+1`$. Sieve as in
[inverse-sieve.md](../support/inverse-sieve.md), using
```math
 R=x^{1/10},\qquad z=\exp(c(\log x)^{1/A}),
```
where $`0<c\le1/(80D)`$ and $`Lc^A\le1/4`$.
For primes $`d+1<r\le z`$ always forbid zero. For $`r\equiv1\pmod d`$
with $`v_r(N)\le T(r)`$, also forbid the $`d-1`$ nontrivial $`d`$-th roots
of unity. Now some of the input primes of interest may fail this sieve.
For each such $`r`$ the number that fail there is at most $`v_r(N)`$, since
each contributes at least one copy of $`r`$ via its own divisor sum.
The combined cost is at most $`zx^{1/4}`$ for $`x\ge e`$.

The Selberg bound from the linked proof still applies. The truncation
estimate holds since $`d\log z\le(\log R)/8`$ for $`x\ge e`$. This
time the ordinary prime condition would only save a factor $`\log z`$
if we stopped sieving at $`z`$. To retain the full $`\log x`$ saving,
**continue forbidding just zero** at primes
$`z<r\le x^{1/(80D)}`$. This leaves the truncation estimate valid,
as every residue count is at most $`D`$. Mertens' theorem in progressions
shows the extra forbidden classes up to $`z`$ contribute at least
```math
 \log\log z-(d-1)U_d(N)-O_d(1)
```
to the sum of residue counts divided by sieve primes. Including the ordinary
prime condition, the count in $`(x,2x]`$ is therefore
```math
 \ll_{A,L,D} x\frac{\exp((d-1)U_d(N))}{(\log x)^{1+1/A}}.
```
The errors $`O(x^{3/5}+zx^{1/4})`$ are absorbed. As usual one enlarges
the constant for small $`x`$. Summing dyadically gives
```math
 \sum_{p>Y,\ p\mid m,\ d\mid v_p(m)+1}\frac1p
 \ll_{A,L,D}\frac{\exp((d-1)U_d(N))}{(\log Y)^{1/A}}.             \tag{3}
```
Put $`M=\max_{d\le D,\ d\ \mathrm{prime}}(d-1)U_d(N)`$ and
$`Y=\exp(\exp(AM))`$. The total on the right of (3), summed over the
fixed list of primes $`d`$, is bounded. The reciprocal sum of *all* primes
through $`Y`$ is $`AM+O(1)`$. Since
$`g(m)=\sum_{p\mid m}1/p+O(1)`$ uniformly, this proves (1).

For (2), $`U(m)+V(m)\le2g(m)+O(1)`$. Conversely summing (1) loses at
most one extra terminal term $`A(D-1)U(a_k)`$ beyond the stated sums.
This is $`O_{n,A,D}(\log(k+2))`$. Indeed $`x_j=\log a_j`$ satisfies
$`x_{j+1}\le x_j+\log(1+x_j)`$ by summing reciprocal divisors.
So $`x_{j+1}\le2x_j`$, which inserted back into the log increment bound
gives $`x_k=O_n((k+1)^2)`$. Hence $`U(a_k)\le g(a_k)+O(1)=O_n(\log(k+2))`$.
This proves the equivalence for full prefixes and preserves a bound on
the lower mean along any subsequence.

## Consequences and limits

* If all odd prime valuations on a segment, including the terminal value,
  are bounded by $`E`$, all ratios on it have a uniform upper bound
  depending only on $`E`$. Take $`D\ge E+1`$ and $`A=L=1`$.
  Only the prime 2 can contribute to $`V`$, and only 2 and primes below
  $`E`$ can contribute to $`U`$. Even an unbounded 2-adic exponent
  does not affect this assertion. More generally the same conclusion
  holds if outside a fixed finite set every nonzero exponent is at most
  $`T(p)`$ and its successor has a prime factor at most $`D`$.
* If an orbit has a positive answer, for every fixed $`E`$ the time
  mean of $`\sum_{p:v_p(a_j)>E}1/p`$ must diverge. Use $`D\ge E+1`$
  and discard the fixed finite set where $`T(p)<E`$.
* If for some parameters both sums in (2) have bounded means along the
  same sequence of prefixes, that orbit gives a negative answer. There
  is no argument here that supplies such an orbit or excludes it.
  The term $`V`$ cannot simply be dropped from (1). Take a finite list
  of arbitrarily large primes with a large reciprocal sum and raise them
  all to $`h-1`$ for a sufficiently large prime $`h`$. All output primes
  exceed $`h`$, by the order argument, and their reciprocal sum is at
  most the sum of the logarithms of the bases divided by $`\log h`$.
  It tends to zero with $`h`$ for the fixed list.
