# Long intervals of large ratios from many starting values

Use $`R(m)=\sigma(m)/m,\ y=\log\log x`$. Here is an extension
of [typical.md](typical.md) and [maximal-blocks.md](maximal-blocks.md).
In particular one can take lengths proportional to $`\log\log n`$
in the latter lower bound. A sharper upper bound in a shorter
range is proved in [chain-count.md](chain-count.md).

## Avoiding all possible descendants of small primes

Consider integers starting at most $`\exp((\log x)^A)`$, with
fixed $`A\ge1`$, and up to $`h\le y+2`$ steps. Put
$`Z=\exp(y^3),\ W=\exp(2y^3)`$. The auxiliary lists are as in
[large-labels.md](large-labels.md), replacing each copy of a prime
$`p`$ separately by the prime factors of $`p+1`$. Use the bound
```math
              \log a_t\le(\sqrt{\log a_0}+t)^2
                                  \le4(\log x)^A.
```
There is a **single finite list** of primes $`\mathcal D`$, for
these size and time parameters, such that
```math
                \#\mathcal D\le\exp(y^3+O_A(y^2)),                 \tag{1}
```
with the following property. If there is no repeated auxiliary
label above $`Z`$ within any one level through $`h`$, then
every auxiliary prime outside $`\mathcal D`$ occurs at its
specified time to exponent exactly one in the true iteration.
Every actual prime outside $`\mathcal D`$ comes from the
auxiliary list at that time.

To see this, start with $`\mathcal D_0`$ consisting of all
primes through $`Z`$. Enlarge $`\mathcal D_i`$ to
$`\mathcal D_{i+1}`$ by adjoining **all** primes dividing
$`\sigma(p^e)`$ with $`p\in\mathcal D_i,\ e\ge1,\ e\log p\le 4(\log x)^A`$, and also all prime factors of $`p+1`$ for
members of $`\mathcal D_i`$ of log size at most $`4(\log x)^A`$.
There are $`O((\log x)^A)`$ possible exponents per base and as
many possible factors per exponent, since
$`\log\sigma(p^e)\le2 e\log p`$. This proves (1) for
$`\mathcal D=\mathcal D_h`$. All auxiliary primes have size
at most $`\max(3,a_0)`$. Induct on $`i`$, comparing the
factorizations **outside $`\mathcal D_i`$** at each step.
At such primes the lists agree and exponents are one, so the
same contributions are made. Contributions from within
$`\mathcal D_i`$ in either process go entirely into
$`\mathcal D_{i+1}`$. This proves the assertion.

For individual starts $`2\le n\le x`$, outside
$`O_A(x\exp(-y^3/2))`$ starts we can use the following two facts.

* No label above $`Z`$ is repeated in one level. The proof in
  Section 3 of [large-labels.md](large-labels.md) costs
  $`x\exp(-y^3+O(y^2))`$ even for the present $`h`$.
* No auxiliary label above $`W`$ meets $`\mathcal D`$, even
  when this set is defined using the larger fixed exponent $`A`$.
  Indeed each label $`q>W`$ costs at most $`x(C\log x)^i/q`$
  at level $`i`$, by (2) of that note. Sum using (1).

Consequently every auxiliary prime above $`W`$ survives with
exponent one. We need no bound here for the total product of
all small factors. We also do not claim that an actual prime
above $`W`$ belonging to $`\mathcal D`$ must be auxiliary.

## Typical ratios

There are absolute constants $`c>0,C`$ such that, except for
$`o(x)`$ integers $`x/2<n\le x`$, simultaneously for
$`1\le j\le cy`$,
```math
        R(a_j)\ge e^\gamma
          \big(j\log(y/j)-Cj-C\log(j\log y)\big).                \tag{2}
```
For prime starts outside $`o(x/\log x)`$ exceptions the same
is true of $`R(a_{j+1})`$. In particular the last half of
these steps have ratios $`\gg\log\log x`$, of maximal order.
There is a lower bound
```math
        \log(a_k/n)/k\ge\log y-O(1),
                           \qquad k=\lfloor cy\rfloor,            \tag{3}
```
in both versions. Indeed for large $`x`$, by taking $`c`$
smaller, the right side in (2) is at least a fixed positive
multiple of $`j\log(y/j)`$ throughout. Sum $`\log j`$
and use the factorial estimate. Only a bounded number of
initial or final indices are lost.

Here are the changes needed to the proof in
[typical.md](typical.md). Use its same bands, of width
$`B=y/(12j)`$, keeping the enlarged final band and all gaps.
Take $`c`$ so small that $`B`$ exceeds a sufficiently large
fixed constant, $`U_j+B\le y/2`$ before enlargement, and
$`b B>2`$ for the fixed $`b`$ in that proof. All the
prime estimates used there still hold on the bands, which
are above $`\exp((\log x)^{1/4})>W`$. The count of primes
with a child in the previous band has a fixed lower constant
by the same two moments. The lower bounds for reciprocal
sums over these bands use only a positive constant lower bound
on their width. Take the target
$`S_j=(bB)^j/(j\log y)^4`$. Uniformly in this range
$`\log S_j\le cy\log(1/c)`$, reducing $`b`$ if necessary.
Choose $`c`$ so $`c\log(1/c)<\min(1/100,b/48)`$.
This ensures the lower threshold in (3) there and makes the
union bound in (6) work also when (5) uses $`by/6`$
instead of $`(j\log y)^4`$. The simultaneous divisibilities
(7) there follow by the comparison above, including the
one-step shift for prime starts.

The reciprocal correction product at $`L=\lceil\log y\rceil`$
is $`1-O(2^{-L})`$. Mertens' product estimate with additive
error $`O(1)`$ after multiplication by $`\log S_j`$ in the
main term gives
$`R\ge e^\gamma\log S_j-O(1+2^{-L}\log S_j)`$.
Here $`2^{-L}\log S_j\ll j`$ since $`\log S_j\le j\log y`$.
This proves (2). The Mertens error follows, for example, by
partial summation using the prime number theorem with error
$`O(u/\log^3 u)`$, which follows from Siegel–Walfisz at
modulus 1.

## Ratios uniformly close to the maximum

For each fixed $`\epsilon>0`$ there is $`c_\epsilon>0`$ and
there are arbitrarily large starts $`n`$ for which
```math
        \min_{0\le j\le c_\epsilon\log\log n}R(a_j)
                       \ge(1-\epsilon)e^\gamma\log\log n .         \tag{4}
```
In fact one can prescribe a common divisor
$`\prod_{s\le Y,\ s\ \mathrm{prime}}s^{\lceil y\rceil}`$
of **all** the indicated terms, where
$`\log Y\ge(1-\epsilon)\log\log n`$.

Fix $`A\ge2`$ large. Use $`N=\lfloor(\log x)^A\rfloor`$,
$`Y=N/y^4`$, $`L=\lceil y\rceil`$ as in
[maximal-blocks.md](maximal-blocks.md), but now request $`L`$
paths for **each** $`s\le Y`$ and **each** $`1\le j\le h=\lfloor cy\rfloor`$.
This costs at most $`LYh<N`$ requests. The supply of starting
primes for each request is at least $`x/(\log x)^{C_A}`$:
use Section 1 there with the above wider time range.
The band widths are still sufficiently large constants for
the reciprocal lower threshold to persist at each step.
The Bombieri–Vinogradov and Siegel–Walfisz exponents used
there are fixed in terms of $`A`$.

Choose the starting primes successively, padding the list
to $`N`$ as before. Exclude the two exceptional sets above
with the universal list now defined using $`A+2`$ in (1).
Also exclude any auxiliary label above $`Z`$ matching at a
common time any of the already chosen starts' labels.
A single auxiliary list from a prime at most $`x`$ has length
at most $`2^i\log x/\log 2`$ at level $`i`$, since
$`p+1\le p^2`$. Thus all comparisons cost at most
$`x\exp(-y^3+O_A(y^2))`$ by the one-label count.
The needed choices are still available.

Take $`n`$ equal to the product of the chosen primes times
the prescribed small divisor. Then $`\log n\sim N\log x`$,
so the larger universal list applies. All labels from the
small divisor remain below $`Z`$ in the auxiliary process,
since $`Y<Z`$ and only $`2\to3`$ can increase a prime.
The full auxiliary lists meet the nonrepetition condition.
Every requested path has all its labels before the target
above $`W`$ and outside $`\mathcal D`$. Thus every final
input has exponent one and all requests are honored by
multiplicativity. This proves the divisibility assertion.
Now $`\log\log n=(A+1)y+o(1)`$ and $`\log Y=Ay-O(\log y)`$;
take $`A/(A+1)>1-\epsilon`$, and $`c_\epsilon=c/(2(A+1))`$.
Mertens' theorem gives (4).

Consequently for every $`f(n)=o(\log\log n)`$ with nonnegative
integer values there are $`n\to\infty`$ with
$`R(a_j)\sim e^\gamma\log\log n`$ uniformly over $`0\le j\le f(n)`$,
by a diagonal choice and the upper comparison in
[maximal-blocks.md](maximal-blocks.md).
All statements concern varying starting values. Neither (3)
nor (4) gives the required coverage along a fixed orbit.
