# A barrier to upper bounds from prime weights

An approach to a negative answer would be to find a real-valued
function $`W`$ controlling size from below with bounded increase
when passing from $`m`$ to $`\sigma(m)`$. This would give at most
exponential growth, even on *all* prefixes, on its domain. We examine
the version required to work at every sufficiently large integer.

**Proposition.** Suppose $`r>0,\ c,C`$ are fixed, and
```math
 W(m)\ge r\log m-c,\qquad W(\sigma(m))\le W(m)+C                 \tag{1}
```
for all sufficiently large integers $`m`$. Then for every fixed
prime $`p`$,
```math
                   \sup_{e\ge1}\big(W(p^e)-r e\log p\big)=\infty.
                                                                    \tag{2}
```
There is no such $`W`$ that is a bounded perturbation of a
completely additive function. In particular no choice of real
weights $`w_p`$, with or without an upper bound on $`w_p/\log p`$,
works in $`W(m)=\sum_p v_p(m)w_p`$.

**Proof of (2).** For an arbitrarily large integer $`Y`$, take
$`e+1`$ a sufficiently large multiple of all $`q-1`$ for primes
$`q\le Y,\ q\ne p`$, and also of $`p-1`$ itself. To handle primes
$`q\mid p-1`$ require in addition that $`e+1`$ be divisible by
all those $`q`$. Then $`b=\sigma(p^e)`$ is divisible by every
prime through $`Y`$ except $`p`$. This holds by Fermat's theorem
when $`q\nmid p-1`$, and by summing $`e+1`$ ones otherwise.
Consequently
```math
 \begin{split}
 W(p^e)-r e\log p
 &\ge r\log(\sigma(b)/p^e)-2C-c\\
 &\ge r\sum_{q\le Y,\ q\ne p}\log(1+1/q)-2C-c .
 \end{split}
```
The sum diverges by Euler's theorem on prime reciprocals.

**Proof for prime weights.** Removing a bounded perturbation only
changes $`c,C`$ by constants. Suppose $`W`$ is completely additive,
so $`W(1)=0,\ W(p)=w_p`$ at primes, and $`W(uv)=W(u)+W(v)`$
without a coprimality condition. Let
```math
                      s=\inf_p w_p/\log p .
```
By applying the lower bound to arbitrarily high powers, $`s\ge r`$.
Thus $`W(m)\ge s\log m`$ for every $`m`$. By (2), now applied
with $`s`$ as the lower constant, **no prime attains this infimum**.

There are infinitely many primes $`p>2`$ setting a strict new
minimum of $`s_p=w_p/\log p`$ in increasing prime order. They
have $`s_p\to s<s_2`$. Each prime factor of $`p+1`$ is smaller
than $`p`$, and 2 occurs at least once. Therefore
```math
             W(p+1)-W(p)
      \ \ge\ s_p\log(1+1/p)+(s_2-s_p)\log 2 .
```
The right side is bounded below by a fixed positive constant on
all sufficiently late records. Take $`m`$ to be the product of
arbitrarily many of these records. Then $`\sigma(m)=\prod(p+1)`$,
and complete additivity makes the increments add even though
the outputs overlap. This contradicts (1). $`\square`$

There is a further obstruction even for functions that depend on
the full exponents. Suppose
```math
 W(m)=s\log m-\sum_{p\mid m} h_p(v_p(m)),\quad s>0,\quad
              0\le h_p(e)\le h_p(1)\quad(e\ge1).
```
For the primorial $`m=\prod_{p\le Y}p,\ Y\ge3`$, every factor of
$`\sigma(m)`$ is supported on the inputs. Thus the total subtracted
quantity cannot increase. It follows that
$`W(\sigma(m))-W(m)\ge s\sum_{p\le Y}\log(1+1/p)\to\infty`$.
This also applies to bounded perturbations of these functions.

For clarity, unrestricted potentials for an upper exponential
bound have an exact interpretation. Fix $`C>0`$ and a domain
closed under $`\sigma`$. There is some $`W`$ with $`W(m)\ge\log m`$
and $`W(\sigma(m))\le W(m)+C`$ everywhere on this domain if and
only if
```math
                 \sup_{k\ge0}(\log\sigma^k(m)-Ck)<\infty
```
for each $`m`$ there. Necessity follows by iteration. For sufficiency
take this supremum itself as $`W(m)`$. The obstructions above say
nothing decisive for such a general potential or for one required
to work only on one orbit. Even a negative answer to #410 would
require only a subsequence of bounded means.


## Complete classification of weights with a one-sided bound

The preceding argument actually gives more. No initial size
assumption is needed. Let $`W`$ be any real completely additive
function. The following condition is equivalent to
$`W(m)=s\log m`$ for some **nonpositive** $`s`$:
```math
                 W(\sigma(m))-W(m)\le C                       \tag{3}
```
for all sufficiently large $`m`$. For the bound in the other
direction the answer is exactly the nonnegative multiples of
$`\log m`$, by negation. Consequently any choice of prime weights
not proportional to log has unbounded increments of **both signs**.
The claim still holds if one tests (3) only on prime powers and
squarefree integers.

For the proof retain $`s_p=w_p/\log p`$. If there is a smallest
slope $`s=s_p`$ and some $`s_q>s`$, take $`e+1`$ a multiple of
$`q^{2a}(q-1)`$, where $`a`$ tends to infinity. Then
$`q^a\mid \sigma(p^e)`$: use a block of
length $`\varphi(q^a)`$, repeated a multiple of $`q^a`$ times.
All blocks are equal modulo $`q^a`$. It follows that
```math
 W(\sigma(p^e))-W(p^e)
 \ \ge\ s\log R(p^e)+a(s_q-s)\log q\to\infty ,
 \quad R(m)=\sigma(m)/m,
```
since $`1\le R(p^e)\le2`$. Thus a smallest slope would force
all slopes equal.

If there is no smallest slope, records continue indefinitely even
if the slopes are unbounded below. In the record calculation above
the lower bound can be written as
```math
 s_2\log(1+1/p)+(s_2-s_p)(\log 2-\log(1+1/p)).
```
After just one strict record following 2 the gap $`s_2-s_p`$
on all further records is bounded away from zero. Hence again
products of records violate (3). Finally the primorial test
excludes positive multiples in (3), and the converse is immediate.

This has consequences in both directions for the original question.

* There is no completely additive $`W`$ with
  $`W(\sigma(m))\ge W(m)+b`$ for any fixed $`b>0`$ on all large
  integers. Indeed the only candidates are $`s\log m,\ s\ge0`$,
  and the increments at primes tend to zero.
* The same obstruction works for finitely many periodic phases.
  If $`W_{i+1}(\sigma(m))\ge W_i(m)+b_i`$ with $`W_{i+h}=W_i`$
  and $`\sum_{0\le i<h} b_i>0`$, sum over the phases at the **same**
  argument $`m`$. This gives the excluded inequality for the
  completely additive sum. A similar sum works on the upper-bound
  side when the sum controls log size from below.
* Complete additivity up to a bounded error brings no new possibilities
  for the upper bound (1). If
  $`|W(uv)-W(u)-W(v)|\le D`$ for all $`u,v`$, the limits
  $`A(m)=\lim_{j\to\infty}2^{-j}W(m^{2^j})`$ exist by telescoping,
  and $`|A-W|\le D`$. Applying the error inequality to
  $`u^{2^j},v^{2^j}`$ gives complete additivity of $`A`$.

For the classification proof, the quantitative violation needs only
a positive constant per distinct input prime on the record examples,
or an unbounded excess on one-prime inputs in the attained-minimum
case. Even an upper bound $`C_\eta+\eta\omega(m)`$ for every
$`\eta>0`$ forces proportionality to log, though it then allows
positive multiples by the elementary size bound on the sum of
reciprocals of distinct primes.


[Potentials.lean](../formal/Potentials.lean) verifies the rigidity theorem
for an eventual bound over all inputs. It includes the sign in (3),
using factorials in place of primorials, the log-multiple conclusion
for a lower bound, and the impossibility of a fixed positive lower
increment. The separate refinements to the test set, to perturbations
and to more general functions are written arguments.
