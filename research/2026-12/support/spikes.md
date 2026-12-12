# Arbitrary first two ratios followed by a large third one

Put $`R(a)=\sigma(a)/a,\ g(a)=\log R(a)`$, with iteration denoted
by superscripts, and let $`\gamma`$ be Euler's constant.

**Theorem.** For every $`a,c\in[0,\infty]`$ there is a sequence
of integers $`m\to\infty`$ with
```math
 \begin{split}
            g(m)&\longrightarrow a,\qquad
            g(\sigma(m))\longrightarrow c,\\
   \liminf\ \frac{R(\sigma^2(m))}{e^\gamma\log\log m}
                      &\ \ge\ \frac14.
 \end{split} \tag{1}
```
The normalization on the last line is an asymptotic upper bound
up to a factor $`1+o(1)`$. If $`a=\infty`$, one can simultaneously
require $`R(m)\sim e^\gamma\log\log m`$. Thus even a drop from
an asymptotically maximal ratio to one tending to 1 can be followed
immediately by another ratio of maximal order. And both the first
two ratios can tend to 1 before such a jump.

The starting value **varies** with the sample. No conclusion about
the mean on a fixed infinite orbit follows from these limits.
The proof is independent of the algebraic arguments for lower
growth rates. It uses primes in progressions on average and a
triangular system of parity choices, without a prime tuple conjecture.

## 1. Prime progression input

Fix $`0<\alpha,\beta<1/2`$. We prove a lower bound of
$`\alpha\beta`$ in (1) with these fixed, then take a diagonal
sequence with both tending to $`1/2`$. For a real $`X`$ and
modulus $`l`$ use the maximum absolute error $`E(X;l)`$ over
reduced residues in counting primes in $`(X/2,X]`$, compared
with
$`\int_{X/2}^X dt/\log t`$ divided by $`\varphi(l)`$.
By the [Bombieri–Vinogradov theorem, Theorem 7.1 in Harper's notes](https://warwick.ac.uk/fac/sci/maths/people/staff/harper/elementarymethodsnotes2.pdf#page=11),
for any fixed $`A>0,\ \delta<1/2`$,
```math
               \sum_{l\le X^\delta} E(X;l)
                       \ll_{A,\delta}X/(\log X)^A.                  \tag{2}
```
Apply it at $`X,X/2`$ and subtract. We also use (3) of
[threshold.md](threshold.md) for one small modulus $`d`$.

Take primes $`d\to\infty`$. Choose $`x`$ by prescribing
```math
 \log\log x=
 \begin{cases}
    cd&0<c<\infty,\\
    \sqrt d&c=0,\\
    d^2&c=\infty .
 \end{cases}
```
In particular $`d\le(\log\log x)^2`$ eventually. Write
$`Q=x^\alpha,\ Y=Q^\beta,\ L=\lceil\log x\rceil`$.
Use the following initial pool $`\mathcal P`$ of primes $`p\le x`$.

* For $`a=0`$, take $`x/2<p\le x`$.
* For $`0<a<\infty`$, take $`x^{\exp(-a)}<p\le x`$.
* For $`a=\infty`$, take all primes through $`x`$.

Each pool contains all primes in $`(x/2,x]`$ for large $`x`$.
We will use
```math
                 m=\prod_{p\in\mathcal P'} p^{d-1},
              \qquad N=\sigma(m)=\prod_{p\in\mathcal P'}\Phi_d(p),
```
where $`\mathcal P'`$ removes at most $`YL`$ primes, all in
$`(x/2,x]`$, and $`\Phi_d(T)=1+T+\cdots+T^{d-1}`$.

The first limit is automatic. Indeed the removal costs $`O(YL/x)=o(1)`$
in log ratio, and $`R(p^{d-1})=(1-p^{-d})/(1-1/p)`$.
The correction product tends uniformly to 1 by summing $`j^{-d}`$
over integers $`j\ge2`$, so use Mertens' product theorem on the
pool. We have $`\log m\asymp dx`$ by the prime number theorem,
whence $`\log\log m\sim\log x`$; for $`a=\infty`$ this proves
the stated asymptotic on $`R(m)`$.

## 2. The second limit is insensitive to the choices

Call a prime $`q\le Q`$ good if
```math
                     E(x;q)\le x/(10q\log x).
```
By (2) the sum of $`1/q`$ over the other primes is
$`O_A((\log x)^{-A})`$ for every fixed $`A`$, increasing the
exponent in (2) as needed.

Every prime factor of $`N`$ is either $`d`$ or 1 modulo $`d`$,
and at most $`x^d`$, by order and size. Conversely, if $`q\le Q`$
is good and 1 modulo $`d`$, choose any nontrivial $`d`$-th root
of unity modulo $`q`$. In that class we have
$`\gg x/(q\log x)`$ primes $`p`$ in $`(x/2,x]`$.
These outnumber the $`YL`$ possible deletions since
$`1-\alpha>\alpha\beta`$. Hence $`q\mid N`$ regardless of the
choices.

By (3) of [threshold.md](threshold.md) with lower cutoff
$`\exp(\sqrt d)`$, for $`T=Q`$ or $`x^d`$,
```math
       \sum_{q\le T,\ q\equiv1\bmod d}1/q
               =\frac{\log\log T}{d-1}+o(1)
               =\frac{\log\log x}{d-1}+o(1).                         \tag{3}
```
The primes below the cutoff contribute $`O(1/\sqrt d)`$ by
summing $`1/(1+jd)`$; the change from $`\log\log x`$ in the
numerator is $`O_\alpha(1+\log d)`$.
On primes $`\ge d`$, replacing reciprocal sums with the
corresponding log ratio costs $`O(1/d)`$, even including the
possible prime $`d`$. Thus the two bounds squeeze
$`g(N)`$ to $`(\log\log x)/(d-1)+o(1)`$, proving the second limit
for all three choices.

## 3. Many witnesses for each required prime

For every prime $`r\le Y`$ except $`d`$, seek good primes
```math
           Q/2<q\le Q,\qquad q\equiv1\bmod d,\quad q\equiv-1\bmod r.
                                                                     \tag{4}
```
These residues specify one reduced class modulo $`dr`$.
Take a fixed $`\beta<\delta<1/2`$. For large $`x`$ we have
$`dY\le Q^\delta`$. With $`c_1>0`$ a sufficiently small absolute
constant, all but a set of primes $`r`$ of reciprocal sum $`o(1)`$
have at least
```math
                          c_1 Q/(dr\log Q)                           \tag{5}
```
witnesses (4). To verify this, the estimate before requiring
goodness has main term at least $`Q/(2dr\log Q)`$.
The sum of the absolute errors over $`r`$ is
$`O_A(Q/(\log Q)^A)`$ by (2). In the interval in (4) the number
of primes not good is $`O_A(Q/(\log x)^A)`$, and each can cost
at most $`O(\log Q)`$ witnesses summed over $`r`$, by counting
divisors **which are primes** of $`q+1`$.
For each failing $`r`$ the combined error and loss is
$`\gg Q/(dr\log Q)`$, so summation proves the claim.
The omitted $`r=d`$ also costs $`o(1)`$.

For each $`r`$ satisfying (5), request $`L`$ distinct witnesses.
In a single list of these requests, choose successively a pair
$`q_i,p_i`$ per request, with $`q_i`$ a witness as in (4) and
$`p_i`$ an input prime in $`(x/2,x]`$, so that
```math
           v_{q_i}(\Phi_d(p_i))=1,\qquad
               q_i\nmid\Phi_d(p_j)\quad(j<i).                        \tag{6}
```
Indeed each previous $`\Phi_d(p_j)<x^d`$ excludes only
$`O_\alpha(d)`$ primes in the witness interval.
There are at most $`YL`$ requests, and
$`d Y L=o(Q/(dY\log Q))`$ since $`2\beta<1`$.
Thus we can choose $`q_i`$, necessarily different from earlier
witnesses. At one of its nontrivial root classes there are
$`\gg x/(q_i\log x)`$ primes $`p`$ as before.
Only $`O(x/q_i^2+1)`$ integers of the interval in that class
can give $`q_i^2\mid\Phi_d(p)`$ by unique lifting of the simple
root. This leaves a valid $`p_i`$. It is automatically new by
the second condition of (6).

## 4. Set the parities and measure the third ratio

Keep all the pool except the reserved primes $`p_i`$ fixed.
Decide whether to include each $`p_i`$, working **in reverse**
order. At step $`i`$ choose its inclusion so $`v_{q_i}(N)`$ is
odd. This is possible by the first condition in (6), and all
subsequent choices in the reverse procedure leave that parity
unchanged by the second condition. Unique factorization and
multiplicativity apply because all input primes are distinct.
This gives the required $`\mathcal P'`$.

For each selected $`q_i`$, oddness of its exponent implies
$`q_i+1\mid\sigma(q_i^{v_{q_i}(N)})`$. Distinct witnesses
therefore give $`r^L\mid\sigma(N)`$ for every prime $`r`$ for
which the requests were made. Mertens' product theorem through
$`Y`$ now gives
```math
                    R(\sigma(N))\ge (1-o(1))e^\gamma\log Y.
```
Indeed the exceptions have reciprocal sum $`o(1)`$ and the
correction factors at the retained primes are at least
$`1-r^{-L-1}`$, with product tending to 1.
Since $`\log Y=\alpha\beta\log x`$, this proves the lower bound.
For the upper normalization, for any large $`z`$ the primes
dividing $`z`$ above $`\log z`$ contribute at most
$`O(1/\log\log z)`$ to $`g(z)`$, by their count and sizes.
Apply Mertens' product below that cutoff. Here
$`\log\log(\sigma^2(m))\sim\log\log m`$ by
$`R(u)\le1+\log u`$. Finally choose $`\alpha,\beta`$ tending
to $`1/2`$ from below, and at each pair take a sample large
enough for errors to tend to zero. This proves (1).

This argument only needs parity at the first image. Later
exponents receive contributions from many unrelated factors,
so one cannot assume any of their parities have been prescribed.
