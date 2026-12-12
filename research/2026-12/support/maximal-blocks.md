# Consecutive ratios simultaneously near the universal maximum

Use $`R(m)=\sigma(m)/m`$, $`a_0=n,\ a_{j+1}=\sigma(a_j)`$
and Euler's constant $`\gamma`$.

**Theorem.** For each $`0<\epsilon<1`$ there is $`c_\epsilon>0`$
and there are arbitrarily large integers $`n`$ for which
```math
   R(a_j)\ \ge\ (1-\epsilon)e^\gamma\log\log n
   \quad\left(0\le j\le
       c_\epsilon\frac{\log\log n}{\log\log\log n}\right).            \tag{1}
```
Consequently, given any nonnegative integer function
$`f(n)=o(\log\log n/\log\log\log n)`$, there are $`n\to\infty`$
along which
```math
          R(a_j)=(1+o(1))e^\gamma\log\log n
                          \qquad (0\le j\le f(n))
```
uniformly. In particular for every fixed integer $`k\ge1`$,
```math
        \limsup_{n\to\infty}
         \frac{\sigma^k(n)}{n(e^\gamma\log\log n)^k}=1.                \tag{2}
```

This gives long blocks where the log growth is large even at the
least favorable step. Their starts vary. The lower estimate for
$`\log(a_k/n)/k`$ along these blocks does **not** supply such
blocks inside any specified infinite orbit.

## 1. Many choices of a starting prime for each path

Fix $`A\ge2`$, independent of the sample size. Use $`x,y,h,Z,W`$
of [large-labels.md](large-labels.md). In particular
```math
 y=\log\log x,\quad h=\lfloor y/(100\log y)\rfloor,\quad
 Z=\exp(y^3),\quad W=\exp((\log x)^{1/4}).
```
Put $`N=\lfloor(\log x)^A\rfloor,\ Y=N/y^4,\ L=\lceil y\rceil`$.

For any prime $`s\le Y`$ and $`1\le j\le h`$, there are at least
$`x/(\log x)^{C_A}`$ primes $`p\in(x/2,x]`$ with a path
```math
        p=p_0,\ p_1,\ldots,p_{j-1},\ s,\qquad
        p_{i+1}\mid p_i+1,\qquad s\mid p_{j-1}+1,                    \tag{3}
```
all the $`p_i`$ being primes **above** $`W`$.
For $`j=1`$ this follows from the Siegel–Walfisz theorem for
$`p\equiv-1\bmod s`$. For $`j\ge2`$ use $`j-1`$ bands of primes
as in Section 2 of [typical.md](typical.md), with the same
sets $`G_i`$ constructed starting at $`s`$.
We justify the slight change in the required uniformity.

At any scale $`X>W`$, the Bombieri–Vinogradov estimate used there
allows any fixed log saving; take $`4A+20`$ in place of 4.
The error relative to $`X/\log X`$ is
$`O_A(e^{-(A+4)y})`$ or smaller, so the proof of (3) there
works with the lower threshold $`\mu\ge e^{-(A+1)y}`$.
The same estimate for the single modulus $`s`$ gives the initial
bound $`\mu_1\gg B/s`$ in the first band, since
$`s\le e^{Ay}`$ and the first-band scales have log exceeding
$`e^{y/3}`$. Here $`B=y/(12(j-1))`$ tends uniformly to infinity.
Iteration over the bands therefore never loses the lower
threshold. Apply (3) of [typical.md](typical.md) once more at
$`X=x`$, to get the asserted number of choices of $`p`$.
In this argument we need just one path per chosen prime, so no
restriction like (4) of that note on the target prime is needed.

## 2. Separate the paths

For every such $`j,s`$, request
```math
                        n_{js}=\lfloor N/(s y^2)\rfloor
```
starting primes, each with a path (3) to this $`s`$ at this time.
There are at most $`N`$ requests for large $`x`$, since
$`\sum_{s\le Y}1/s=O_A(\log y)`$ and $`h\le y`$.
Also $`n_{js}\ge y^2-1`$. For convenience fill out to $`N`$
requests with arbitrary additional starts in $`(x/2,x]`$.

Choose the primes one by one. For each keep the auxiliary lists
of [large-labels.md](large-labels.md) through time $`h`$.
Use only primes whose lists have the bounds of Sections 2 and 3
of that note; the exceptional count there is
$`O_B(x/(\log x)^B)`$ for any fixed $`B`$, so take $`B>C_A+1`$.
Require also that no label above $`Z`$ at any one time coincides
with a label of another chosen start at the same time. Indeed
at most $`N(h+1)(\log x)^{0.04}`$ previously chosen labels need
to be considered by (3) of that note. Its bound (2) rules out
at most $`x(C\log x)^h/Z`$ starts per label. The total cost
is smaller than $`x/(\log x)^B`$ for every fixed $`B`$, since
$`\log Z=y^3`$ and $`h\log(C\log x)=O(y^2)`$.
Thus the choices are possible, and time zero ensures distinct
starting primes. Fix one witnessing path for each specified request.

## 3. Combine into one integer and bound the lost requests

Let $`b_0=\prod_{s\le Y,\ s\ {\rm prime}}s^L`$, and let
$`n=b_0\prod p`$ over the $`N`$ chosen starts. We have
```math
 \log b_0\ll YL\ll N,\qquad
       \log n\sim N\log x,\qquad \log\log n=(A+1)y+o(1).
```
The initial part $`b_0`$ ensures the required ratio at time zero.
Consider the union of the auxiliary lists of the chosen starts,
keeping their origin tags. Apply the comparison of Section 4
of [large-labels.md](large-labels.md) with this $`b_0`$. Even
when the discarded part is large, the same argument gives
```math
        \log b_{i+1}\le4\log b_i+
                              N(\log x)^{0.04}\log Z,\qquad
        \log b_i\le N(\log x)^{0.05}\quad(0\le i\le h).               \tag{4}
```
In particular we do **not** need to assume that no desired
prime can be absorbed into $`b_i`$.

A request fails only if a prime on its path before $`s`$ is
discarded. At the first loss its prime is above $`W`$, so it
is discarded because it divides $`\sigma(b_{i-1})`$ at the
corresponding transition. The lost labels are distinct at that
time by construction. They cost at least $`\log W`$ each in
$`\log b_i`$. Each selected start served at most one request.
Consequently the number of failed requests over **all** times is
at most
```math
                hN(\log x)^{0.05}/\log W
                           = hN(\log x)^{-0.20}.                    \tag{5}
```
At a fixed time $`j`$, every surviving path gives a different
input prime at time $`j-1`$, of exponent one, contributing a
copy of its target $`s`$ in $`a_j`$. To have fewer than $`L`$
such copies at $`s`$ costs at least $`n_{js}-L+1\ge N/(2sy^2)`$
failures. Hence the total reciprocal weight of deficient targets
at this time is at most $`2y^2 h(\log x)^{-0.20}=o(1)`$,
uniformly, by (5). The weighting of requests by $`1/s`$
is important here; a small fraction of unweighted failures
could otherwise remove many of the smallest primes.

## 4. Size of the ratios

By Mertens' product theorem, the uniform bound on exceptional
reciprocals and the correction product
$`\prod_{s\le Y}(1-s^{-L-1})=1-o(1)`$, we obtain
```math
     \min_{0\le j\le h} R(a_j)\ge(1-o(1))e^\gamma\log Y
       =\left(\frac{A}{A+1}-o(1)\right)e^\gamma\log\log n.
```
Take $`A`$ sufficiently large for the given $`\epsilon`$.
Since $`h\sim (\log\log n)/(100(A+1)\log\log\log n)`$, one
can use $`c_\epsilon=1/(200(A+1))`$. This proves (1).

For the upper comparison at every large integer $`m`$, primes
through $`\log m`$ give at most
$`(1+o(1))e^\gamma\log\log m`$ by Mertens, and primes above it
have log ratio contribution $`O(1/\log\log m)`$ by their count.
For all $`j=O(\log\log n)`$, uniformly
$`\log\log a_j\sim\log\log n`$ by the elementary bound
$`R(u)\le1+\log u`$, iterating
$`\log a_j\le(\sqrt{\log n}+j)^2`$.
Thus the corresponding upper bound on every ratio holds.
For $`f(n)`$ as in the statement, take a sequence
$`\epsilon\downarrow0`$; for each fixed $`\epsilon`$ take a
sufficiently large start in (1) so $`f(n)`$ fits inside the
block. This gives the uniform asymptotic. Multiplying at fixed
length and using the upper bound proves (2).
