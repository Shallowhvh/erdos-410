# A block forced by a single prime, allowing changes of exponent

Write $`a_{t+1}=\sigma(a_t)`$, $`g(m)=\log(\sigma(m)/m)`$,
$`s(q)=\log\log q`$ and $`\ell_t(q)=P^-(v_q(a_t)+1)`$ for
$`q\mid a_t`$, where $`P^-`$ denotes the least prime divisor.
The exponent itself can be arbitrarily large.

**Theorem.** Fix $`D\ge2,\ B>0,\ 0<\eta<1`$ and $`K\ge2`$.
There are positive constants $`\beta,c,\rho`$, and a set of
exceptional primes $`\mathcal E`$ with
```math
             \#\{p\le x:p\in\mathcal E\}
                    \ll x/(\log x)^{2-\eta},                       \tag{1}
```
with the following property for **every** orbit. Suppose
$`p\notin\mathcal E,\ p\mid a_t,\ \ell_t(p)\le D`$, and put
$`y=s(p)`$. For every integer $`3\le j\le cy`$, either
$`g(a_{t+j})>B`$, or
```math
 \boxed{\displaystyle
    \sum_{i=1}^{j-1}
       \left(\frac{j}{\rho y}\right)^{i-1}
       \#\{q\mid a_{t+i}:s(q)\ge\beta y,\ \ell_{t+i}(q)>D\}
                   \ \ge\ \rho y .}                              \tag{2}
```
All $`q`$'s are primes. We take $`c\le\rho/K`$. In fact in (2)
one can restrict to $`q<p`$. The constants and the exceptional
set are independent of $`a_t/p`$.

For fixed $`j`$ at least one of the indicated layers $`i`$
must therefore contain $`\gg_j y^i`$ distinct such primes if
the log ratio at the end is small. Even for the longest blocks
the weights decrease at least geometrically. When $`\ell\le D`$
throughout on large primes, a single qualifying prime forces
an entire interval of log ratios above $`B`$. The exceptional
set has finite reciprocal sum. A statement for almost all
primes does not ensure that a single fixed orbit supplies any
such primes.

## 1. A class of primes that forces a large next ratio

Use $`d`$ for any prime through $`D`$. Let
$`\Phi_d(X)=1+X+\cdots+X^{d-1}`$. Choose disjoint finite lists
$`L_d`$ of primes $`r>D`$, $`r\equiv1\bmod d`$, satisfying
$`\sum_{r\in L_d}\log(1+1/r)>B`$. This uses divergence of the
reciprocal sum in a reduced progression. By CRT choose a fixed
reduced progression $`\mathcal A\bmod M`$ which is $`1\bmod d`$
for all these $`d`$, and is a nonidentity $`d`$-th root of unity
modulo every $`r\in L_d`$. For $`q\in\mathcal A`$ prime, if
$`q\mid a_v`$ and $`\ell_v(q)=d\le D`$, then
```math
      \prod_{r\in L_d} r\mid\Phi_d(q)\mid
                       \sigma(q^{v_q(a_v)})\mid a_{v+1}.
```
Consequently $`g(a_{v+1})>B`$. Only positive valuation at each
$`r`$ is used here. Larger valuations from any other source
do no harm.

## 2. A uniform count of parents with few children

Say a prime $`u`$ has child $`q`$ of type $`d`$ if
$`\operatorname{ord}_q(u)=d`$, using $`q>D+1`$.
Let $`\mathcal Q`$ be any finite collection of primes $`q>D+1`$,
$`q\equiv1\bmod d`$, below $`X^{1/(100D)}`$, and let
$`\mu=(d-1)\sum_{q\in\mathcal Q}1/q`$. For $`0<\theta<1`$
and $`m\ge0`$, the proportion of primes $`u\in(X,2X]`$
having fewer than $`m`$ such children in $`\mathcal Q`$ is
```math
     \ll_D (1-\theta)^{-m}
             \left(\exp(-\theta\mu)+X^{-1/4}\right).               \tag{3}
```
Indeed retain each $`q`$ independently with probability $`\theta`$
and use the Selberg estimate of [inverse-sieve.md](../support/inverse-sieve.md).
Forbid zero through $`X^{1/(100D)}`$ and the $`d-1`$ nonidentity
roots at retained primes. There are at most $`D`$ residues at
each prime. After the ordinary prime product, the remaining
sieve product is $`\prod_{\rm retained}(1-(d-1)/(q-1))`$.
Taking expectations bounds it by $`\exp(-\theta\mu)`$.
The sieve error $`O(X^{3/5})`$ suffices after division by the
number of primes. A parent with fewer than $`m`$ children survives
the random test with probability at least $`(1-\theta)^m`$.

## 3. Successive choices on decreasing scales

Work with $`x<p\le2x`$ dyadic and temporarily write $`Y=\log\log x`$.
Take $`0<\delta<\eta/100`$. We use a top band of primes
```math
                 \delta Y<s(q)\le (1-\delta)Y
```
and, for each $`3\le j\le c_0 Y`$, another $`j-2`$ bands,
numbered $`2,\ldots,j-1`$ in descending order, of equal width
$`w=\delta Y/(8j)`$ in the coordinate $`s`$. Put them in
$`[\delta Y/4,\delta Y/2]`$, separated by gaps
$`G=\log(1000D)`$. This is possible for small enough $`c_0`$.
The gaps ensure that every prime of the next band is below
$`X^{1/(100D)}`$ for every dyadic interval $`(X,2X]`$ meeting
the preceding band, once $`x`$ is sufficiently large. This also
holds from $`p`$ to the top band.

Mark all primes in the last band that belong to $`\mathcal A`$.
In each preceding band down to band 2, mark primes in
$`\mathcal A`$ having, for **each** $`d`$, at least $`a w`$
marked children of type $`d`$ in the next band. Here $`a>0`$
is sufficiently small depending on $`M,D`$. In the top band
impose just these child tests and no restriction on the residue
of the parent.

We verify by induction that each band from 2 onward supplies
marked reciprocal sum at least $`w/(2\varphi(M))`$, and that
in each dyadic interval in the top band the proportion failing
its child tests is at most $`\delta/D`$.
For the last band use the prime number theorem in the fixed
progression, summing reciprocal weights. More explicitly one
can use dyadic intervals wholly contained in the band. The
two end intervals lose $`o(1)`$ in reciprocal weight and the
sum over all primes is $`w+o(1)`$ by Mertens' theorem,
uniformly since the lower endpoints tend to infinity.
Given the asserted supply from the next band, (3) with
$`\theta=1/2,\ m=aw`$ bounds the proportion failing any
test by
```math
             O_D\big(e^{-w/(8\varphi(M))}+2^{aw}X^{-1/4}\big)
```
for small enough $`a`$, because all marked children are
$`1\bmod d`$. Choose $`c_0`$ so that $`w`$ is sufficiently
large to make this less than
$`\min(\delta/D,1/(4\varphi(M)))`$ for large $`x`$.
The same estimate holds on each interval and at every stage.
The prime number theorem in the progression and dyadic
summation prove the induction.

For any $`d`$, the marked primes of the top band that are
$`1\bmod d`$ therefore have
```math
               (d-1)\sum_{q\ {\rm in\ this\ set}}1/q
                         \ge(1-4\delta)Y.
```
Use (3) on $`(x,2x]`$ with $`\theta=1-\delta`$ and
$`m=bY`$ for $`b>0`$ so small that $`b\log(1/\delta)<\delta`$.
The proportion of primes lacking $`bY`$ marked children of
any given type is $`O_D(e^{-(1-6\delta)Y})`$. Taking a union
over all $`d,j`$ costs $`O_D(Y)`$. The exceptional count in
this dyadic interval is thus $`O(x/(\log x)^{2-\eta})`$.

## 4. Distinct prime labels

We also exclude primes $`p`$ for which two different paths in
one of the above systems reach the same prime in a given band.
This includes paths using different choices of types. Each link
goes to a prime $`q`$ smaller than its parent $`u`$ raised to
$`1/(100D)`$. All labels after the root exceed
$`Z=\exp(\exp(\delta Y/4))`$.

For a fixed $`q`$, summing $`1/u`$ over possible parents through
$`2x`$ with these size restrictions costs at most $`C_D\log x/q`$.
Indeed $`u>q`$ and for each type there are at most $`D`$ residues
modulo $`q`$. For two distinct children $`q_1,q_2`$ at the same
parent the cost is $`C_D\log x/(q_1q_2)`$, by CRT and
$`u>q_1q_2`$. In the latter estimate the sum is over possible
parents satisfying both links. Both bounds follow by summing over
intervals of one modulus each.

If two paths meet, extract two branches from their first split
to their next meeting at $`r>Z`$. Distinct links with the same
ordered pair of primes cannot be of different types. Sum upward
from $`r`$ along each branch, then at their common parent use the
two-child bound. Continue up to the root on the common path.
Equivalently, before applying the two-child bound the reciprocal
weights of the two distinct children are supplied by that bound.
The total reciprocal weight of possible roots is at most
```math
               O((Y+1)^4)(C_D\log x)^{2c_0Y+3}
                                 \sum_{r>Z}r^{-2}.
```
The polynomial covers the choices of lengths and bands. Enlarging
it has no effect since the bound is $`\exp(O_D(Y^2))/Z`$.
This is negligible even after multiplication by $`2x`$ to count
roots. Distinct bands have no common labels.

## 5. Actual exponents and interruption of paths

Discard the exceptions above and bounded initial primes. For
a given $`j`$, start from $`p`$ and use its actual type
$`d=\ell_t(p)`$. Select $`\lceil bY\rceil`$ marked children.
At every selected prime $`q`$ in layer $`i`$ we have
$`q\mid a_{t+i}`$ by cyclotomic divisibility at the parent.
Stop that branch if $`\ell_{t+i}(q)>D`$. Otherwise, before
the last band, use its actual type to select $`\lceil aw\rceil`$
children. At the last band an unstopped branch would force
$`g(a_{t+j})>B`$ by Section 1.

If that inequality fails, pass unit mass down the tree, splitting
equally at each branching. All mass stops at the indicated primes.
Each stopping prime of layer $`i`$ receives at most
$`(bY)^{-1}(aw)^{1-i}`$. The distinctness proof allows us to
sum over actual primes at each time. Taking
$`\beta=\delta/8`$, $`\rho<\min(b/2,a\delta/16)`$ and
$`c<\min(c_0/2,\rho/K)`$ proves (2), since $`Y/y\to1`$.
Summing the exceptional counts over dyadic intervals proves (1).

The seeding prime $`p`$ may have any positive exponent compatible
with $`\ell_t(p)\le D`$. We have never propagated just a part
of that exponent by an equality for $`\sigma`$.


## 6. A common exceptional set and bounded-average prefixes

There is **one** set $`\mathcal F`$ with
```math
               \sum_{p\in\mathcal F}(\log p)^\alpha/p<\infty
                           \quad\text{for every }\alpha<1          \tag{4}
```
that works in (2) for all fixed $`B,D,K`$, allowing the lower
cutoff on $`p`$ and constants to depend on them. Apply the
theorem with integer $`B=D=K=l\ge3,\ \eta=1/l`$.
The corresponding set in (1) has convergent sum with exponent
$`1-2/l`$ by dyadic summation. Take the union of its tails after
cutoffs making those sums at most $`2^{-l}`$. This proves (4).
For given $`B,D,K`$, take $`l`$ at least all three. A restriction
on the initial type persists and the set counted in (2) only
increases upon lowering $`D`$.

Here are applications to the quantifiers of #410. Use $`Y>1`$
large enough that $`s(p)\ge Y`$ clears the fixed cutoff, and set
```math
 \begin{split}
 F_t(D,Y)&=\mathbf 1_{\{\exists p\notin\mathcal F:\ p\mid a_t,\
                       s(p)\ge Y,\ \ell_t(p)\le D\}},\\
 A_t(D,Y)&=\sum_{\substack{q\mid a_t,\ s(q)\ge Y\\
                         \ell_t(q)>D}}\frac1{s(q)}.
 \end{split}
```
For any interval of $`N`$ consecutive times, taking its left
endpoint as 0 for the notation, we have
```math
 \sum_{t<N} F_t(D,Y)
   \le 3+\frac1B\sum_{t<N}g(a_t)
        +\frac{K}{(K-1)\rho}\sum_{t<N} A_t(D,\beta Y).              \tag{5}
```
Indeed apply (2) with $`j=3`$ and $`cY\ge3`$, ignoring the last
three times. In (2) we have $`s(q)<y`$. Thus after dividing by
$`y`$, each counted prime costs at most $`1/s(q)`$.
Use the geometric series to sum the shifted weights. More
generally any qualifying $`p`$ at $`t`$ with
```math
      \sum_{1\le i<\lfloor cy\rfloor}
             K^{1-i} A_{t+i}(D,\beta y)<\rho
```
forces the **whole** interval
$`[t+3,t+\lfloor cy\rfloor]`$ above $`B`$. Take the union of
these intervals, intersect it with the prefix, and multiply its
cardinality by $`B`$ to bound the sum of log ratios below.
Overlapping intervals count only once and every final partial
interval is included. The test can be shortened if only the
part inside the prefix is wanted.

In particular, assume $`\log a_N\le CN`$ along some sequence.
For any **fixed** $`D`$, if the tails of $`A_t`$ have uniformly
vanishing means there, in the precise sense
```math
          \lim_{Y\to\infty}\limsup_N
             \frac1N\sum_{t<N}A_t(D,Y)=0,
```
then
```math
          \lim_{Y\to\infty}\limsup_N
             \frac1N\sum_{t<N}F_t(D,Y)=0.                         \tag{6}
```
First fix $`B`$, then let $`Y`$ tend to infinity in (5), then
let $`B`$ tend to infinity. This uses only bounded mean log
growth, with no bound imposed on individual ratios. For example,
the tail assumption holds if the **number** of primes with
$`\ell>D`$ has bounded means. Conversely a positive left side
of (6) for one $`D`$ on slow prefixes forces nonvanishing tails
for **every** larger $`D`$ there. It thus forces unbounded mean
counts even after any fixed cutoff on the least prime of the
exponent plus one.

## 7. The case of bounded odd prime exponents

For each $`E`$ let $`\mathcal P_E`$ contain all primes appearing
anywhere on any infinite orbit satisfying $`v_q(a_t)\le E`$
for all odd primes $`q`$ and all times. The same set covers
the tails of orbits with that eventual property, by restarting.
Then
```math
                 \#(\mathcal P_E\cap[1,x])\ll_E x/\log^2 x.         \tag{7}
```
Indeed [high-multiplicity.md](high-multiplicity.md) gives a
uniform bound $`B_E`$ for $`g`$ throughout. With $`D=E+1`$
there are no interruptions at large $`q`$. By (2) for $`j=3`$
and $`B>B_E`$, the set $`\mathcal P_E`$ is contained in
$`\mathcal F`$ up to finitely many primes. In particular it
has finite reciprocal sum.

Now for any odd $`p\in\mathcal P_E`$ there is a prime $`d\le D`$
such that every prime of $`\Phi_d(p)`$ belongs to $`\mathcal P_E`$.
For each fixed $`d`$, sieve in $`(x,2x]`$ as in Section 2,
forbidding the nonidentity roots at **all** $`q\equiv1\bmod d`$
through $`x^{1/(100D)}`$ outside $`\mathcal P_E`$ and above $`D+1`$.
Their lost reciprocal sum from the exception is bounded.
The extra product is $`O_D(1/\log x)`$ with constant also
depending on $`\sum_{q\in\mathcal P_E}1/q`$, by Mertens in
progressions. This gives (7) after summing. The same proof
works for any family of tails with a common bound for $`g`$
and a common bound for $`\ell`$ outside finitely many primes.

The argument leaves open the existence of such infinite orbits
and does not exclude a trajectory confined to a set as thin as
(7). It also leaves open large numbers of interruptions even
when the reciprocal sum of the interrupting primes is negligible.
