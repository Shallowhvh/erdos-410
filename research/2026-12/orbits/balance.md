# Exact local balance without a finite orbit

This is an unconditional obstruction to a family of approaches to Erdős #410.
It concerns one transition and two observed ratios. It does not settle #410.
Write $`R(m)=\sigma(m)/m`$.

## Theorem

Fix a real $`A>1`$ and an integer $`B\ge 2`$.
There are infinitely many distinct primes in a set $`S`$, all bigger than $`B`$,
and finite exponents $`e_p`$ for $`p\in S`$, each one less than a prime bigger
than $`B`$, with the following properties. Put $`e_p=0`$ outside $`S`$.

1. The support is thin, $`\sum_{p\in S}1/p<\infty`$.
2. For **every** prime $`q`$, the exact balance law holds
```math
   e_q=\sum_{p\in S}v_q(1+p+\cdots+p^{e_p}).
```
   Each sum has only finitely many nonzero terms.
3. For increasing finite subsets $`S_i`$ exhausting $`S`$, put
   $`m_i=\prod_{p\in S_i}p^{e_p}`$. Then
```math
   R(m_i)\to A,\qquad R(\sigma(m_i))\to A.
```
   For each fixed positive integer $`D`$, eventually
   $`m_i\equiv\sigma(m_i)\pmod D`$. In fact
   $`R(m_i)\to1`$ in every fixed $`q`$-adic field.
   Each fixed prime has the same, eventually constant, exponent
   in the two integers.
4. We can simultaneously require $`i!\mid\sigma^2(m_i)`$ and thus
   $`R(\sigma^2(m_i))\to\infty`$.

Consequently, any graph built from a fixed finite list of valuations, residue tests,
and ratio intervals containing $`A`$ in their interiors admits a self-loop if it
allows every genuine one-step transition. This remains true if the graph also
tracks a fixed truncation of the number of distinct prime factors and the presence
of primes up to any fixed bound. A walk made from these self-loops need not lift to
an orbit. In particular, the infinite list is **not an integer** and the ratio
limit in (3) is taken over different starting values.

## Two ways to introduce new factors

For each prime let
```math
 w(p)=\log\frac{p}{p-1},\qquad
 c(p,e)=\log R(p^e).
```
For $`e\ge1`$, $`w(p)/2\le c(p,e)<w(p)\le 1/(p-1)`$.
The first inequality follows from $`(1+1/p)^2\ge p/(p-1)`$ for $`p\ge2`$.
We charge for new primes using $`w`$, even before an exponent is chosen.

Call a prime eligible if it exceeds $`B`$ and its predecessor has a prime
divisor larger than $`B`$. There is a divergent sum of weights over eligible
primes, by the prime progression $`1\bmod d_0`$ for any fixed prime $`d_0>B`$.
Here and below the usual [Mertens theorem for arithmetic progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)
suffices. All primes entered on our list will be eligible.

**Assigning an exponent.** For a fixed eligible prime $`u`$, one can choose
$`e_u=L-1`$, with $`L`$ an arbitrarily large prime, so that the prime divisors
of $`\Phi_L(u)=1+u+\cdots+u^{L-1}`$ are all new, eligible, and have arbitrarily
small total weight. Indeed take $`L`$ larger than $`u`$ and every prime already
listed. A divisor prime $`r`$ cannot equal $`L`$ since $`u\not\equiv1\pmod L`$;
the order of $`u\bmod r`$ is therefore $`L`$, so $`r\equiv1\pmod L`$.
There are fewer than $`L\log u/\log L`$ such primes, of weight at most $`1/L`$
each. The same conclusion holds with $`L`$ restricted to any prescribed reduced
residue class, by Dirichlet's theorem. A vertex assigned this way keeps its
exponent forever.

**Supplying one missing valuation.** Given a finite list of eligible primes, a
target $`q`$ on the list, a bound $`K`$, and $`\eta>0`$, we can add an eligible
prime $`p`$ with prescribed exponent $`d-1`$, where $`d>B`$ is a prime dividing
$`q-1`$, such that

* $`v_q(\Phi_d(p))=1`$,
* $`p`$ and all prime factors of $`\Phi_d(p)`$ other than $`q`$ are new,
  eligible and larger than $`K`$,
* their total weight, including $`w(p)`$, is less than $`\eta`$.

To see this, fix $`d`$ and take $`Y`$ arbitrarily large compared with
$`K`$, the list, and $`d,q,B`$. Choose an element of order $`d`$ modulo $`q`$.
It is a simple root of $`\Phi_d`$ since $`q\nmid d`$ and it is not 1.
Of its $`q`$ lifts modulo $`q^2`$, exactly one is a root there, so choose any
other lift. Impose that lift on $`p`$, impose $`p\equiv-1\pmod d`$, and impose
$`p\equiv1\pmod r`$ for all other primes $`r\le Y`$ apart from $`q,d`$.
These conditions make a reduced class modulo $`q\prod_{r\le Y}r`$.
No prime in the class can be at most $`Y`$, and it is eligible since we
can take some $`B<r\le Y`$ different from $`q,d`$. At $`d`$ the sum is 1
modulo $`d`$, and at every other avoided prime it is $`d`$ modulo that prime.
Every new factor thus has order $`d`$ for the base $`p`$ and is eligible.

By [Linnik's theorem on the least prime in a progression](https://www.impan.pl/shop/publication/transaction/download/product/83078)
and the Chebyshev bound $`\sum_{r\le Y,\ r\text{ prime}}\log r=O(Y)`$,
we may take $`\log p=O(Y)`$ as $`Y\to\infty`$ with this target fixed.
Since $`\Phi_d(p)<p^d`$, at most $`O_d(Y/\log Y)`$ new primes occur in
it, each of weight at most $`1/(Y-1)`$. This proves the requested small cost.
There is no need for a uniform estimate as the target changes.

## Finite stages

A list records all primes introduced, including all factors of outputs already
formed. A listed prime can be waiting for an exponent. For each listed $`q`$,
record the incoming total $`b_q`$ from the already assigned sources. For an
assigned prime always maintain $`b_q\le e_q`$. For a waiting prime there is
no upper constraint yet. The list starts empty. Each stage is finite.

At the start of stage $`i\ge1`$, let $`D`$ be $`\log A`$ minus the sum of
$`c(p,e_p)`$ on assigned primes and $`w(p)`$ on waiting primes. Initially
$`D=\log A`$, and we will keep it positive.

1. Choose finitely many new eligible primes above $`i`$ and the whole list
   with combined weight between $`D/3`$ and $`D/2`$. This is possible by
   divergence and the fact that individual weights tend to zero. List them
   as waiting. In all remaining operations of this stage require new primes
   to exceed $`i`$, and keep their **combined** new weight below $`D/4`$.
   For instance, give operation $`j\ge1`$ a strict allowance $`D/2^{j+2}`$.
2. Assign all currently waiting primes, including those just selected,
   using the first construction with $`L-1\ge b_q`$. Newly produced primes
   go on the list to wait until the next stage. Only the finite initial
   batch is processed.
3. For each prime assigned by the end of step 2, including all previously
   assigned ones, fill the deficit $`e_q-b_q`$ with that many applications
   of the supply construction. Each application adds one new assigned source
   and possibly new waiting primes. It changes no old incoming total apart
   from the designated one. The new sources need not be filled in this stage.
   In particular, all listed primes at most $`i`$ are now exactly balanced.
4. Introduce one new waiting prime $`q`$ above the list and $`i`$, with
   $`q\equiv-1\pmod{i!}`$ and $`q\equiv1\pmod d`$ for a prime
   $`d>\max(i,B)`$. Use Dirichlet and CRT to make its weight arbitrarily
   small. Supply just one incoming unit at $`q`$ by the second construction.
   Split the operation allowance between these two choices. The next operation
   avoids this prime, so $`q`$ has exponent exactly one in $`\sigma(m_i)`$.
   Hence $`q+1\mid\sigma^2(m_i)`$. Here superscripts on the function
   denote composition.
5. To arrange congruences, let $`M=i!`$, and $`m`$ be the product of the
   assigned prime powers so far. Reduce $`\sigma(m)/m`$ to lowest terms.
   Numerator and denominator are units modulo $`M`$ by step 3, since no
   waiting prime is at most $`i`$. For $`M>1`$, choose a new eligible prime
   $`u\equiv1\pmod M`$ large enough for its weight to use less than half
   the operation's allowance. One can impose $`u\equiv1\pmod {M d_0}`$.
   Assign it as in the first construction, using the rest of the allowance,
   with $`L`$ congruent to the inverse of the reduced ratio modulo $`M`$.
   Since $`u^{L-1}\equiv1`$ and $`\Phi_L(u)\equiv L\pmod M`$, the new
   reduced ratio is 1 modulo $`M`$. No prime at most $`i`$ is added.

Take $`S_i`$ to be the assigned set after step 5. The charge increases by
less than $`3D/4`$, since assigning a waiting prime can only reduce its
previous charge. Thus positive slack remains. The actual sum of $`c`$ on
assigned primes increases by at least $`D/6`$ from the new primes of step 1.
This sum is bounded by $`\log A`$, so the successive slacks tend to zero.
The combined weights of all waiting primes at the end of a stage are at most
$`D/4`$ from that stage. Hence the actual sum tends to $`\log A`$.
All assigned weights are at most twice their actual contributions. This also
proves summability of $`w`$ over the entire list.

Every listed prime is assigned and balanced within finitely many stages,
and once balanced it receives no further contributions. No unlisted prime
receives any contribution. This proves the valuation identity. At stage $`i`$
the reduced ratio is 1 modulo $`i!`$, proving the congruence and local
convergence assertions. Finally, $`\sigma(m_i)`$ is supported on the list,
and its valuation at each fixed prime stabilizes to $`e_p`$. The uniform
summable majorant $`w(p)`$ for the logarithmic ratio contributions gives
$`\log R(\sigma(m_i))\to\sum_p c(p,e_p)=\log A`$ by truncating the sum.

## Why this does not iterate

Part 4 follows since every integer from 1 to $`i`$ divides $`\sigma^2(m_i)`$,
so its ratio is at least the harmonic sum through $`i`$.
At every stage the input is a square. The output can have unfinished exponents
on new, very large primes. A prime to the first power, however large, contributes
a factor of 2 at the next step. Step 4 exploits exactly this effect. Convergence at every fixed prime
gives no control of this tail. Also, summing the valuation identity
against $`\log q`$ would involve infinite total log size on both sides.
Cancelling those divergent sums would give an invalid contradiction.
