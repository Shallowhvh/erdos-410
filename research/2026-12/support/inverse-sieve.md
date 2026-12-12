# What low growth forces on the preceding factorization

Let $`g(m)=\log(\sigma(m)/m)`$, $`m\ge2`$. All constants in this note may
depend on a fixed integer $`D\ge2`$, never on $`m`$, the interval, or its
position in an orbit. Put $`b=\tau(D)-1`$, where $`\tau`$ counts divisors.
Define
```math
 H_D(m;Y)=\sum_{\substack{p>Y,\ p\mid m\\D\mid v_p(m)+1}}1/p,
 \qquad Y\ge2 .
```
For example $`D=2`$ tests **all** odd exponents, regardless of their size.
We prove
```math
 H_D(m;Y)\ \le\ K_D\frac{\exp((D-1)g(\sigma(m)))}{(\log Y)^b}.       \tag{1}
```
In particular if the next ratio is bounded, even a fixed positive reciprocal
sum on sufficiently large primes in one of these classes is impossible.
The dependence on the next ratio is important. One cannot average the
exponential on the right using a bound on the mean of its logarithm.

## Proof

Write $`N=\sigma(m)`$. For every prime counted in $`H_D`$,
```math
 1+p+\cdots+p^{D-1}\mid \sigma(p^{v_p(m)})\mid N.
```
For a prime $`\ell>D+1`$ not dividing $`N`$, this forbids the nonidentity
$`D`$-th roots of unity modulo $`\ell`$. Their number is
$`u(\ell)=\gcd(D,\ell-1)-1`$. When counting primes in $`(x,2x]`$, we can
also forbid 0 modulo every sieving prime $`\ell<x`$. Hence for
$`D+1<\ell\le z<x`$ forbid
```math
 \rho(\ell)=1+\mathbf 1_{\ell\nmid N}\,u(\ell)
```
residues. The positions of these residues never enter the bound.

We give the sieve details to keep uniformity in the arbitrary integer $`N`$
explicit. Take $`R=x^{1/10}`$, $`z=R^{1/(8D)}`$, for sufficiently large
$`x`$. Write $`P`$ for the product of the sieving primes, extend
$`\rho`$ multiplicatively to divisors of $`P`$, and put
$`f(d)=\rho(d)/d`$, $`h(d)=\prod_{\ell\mid d} f(\ell)/(1-f(\ell))`$.
Set $`G=\sum_{d\mid P,\ d\le R}h(d)`$. For each integer $`a`$ let $`B(a)`$
be the product of the sieving primes at which $`a`$ is forbidden. For any
real weights supported on $`d\mid P,d\le R`$ with $`\lambda_1=1`$, the count
of survivors is at most
```math
 \sum_{x<a\le2x}\Big(\sum_{d\mid B(a)}\lambda_d\Big)^2
 \le x\sum_{d,e}\lambda_d\lambda_e f([d,e])
     + O\Big(\sum_{d,e}|\lambda_d\lambda_e|\rho([d,e])\Big).
```
Here $`[d,e]`$ is the lcm and the residue-class count is CRT. To evaluate
the main quadratic form put $`y_r=\sum_{r\mid d}\lambda_d f(d)`$. Since
$`1/f((d,e))=\sum_{r\mid(d,e)}1/h(r)`$, the form is
$`\sum_{r\mid P}y_r^2/h(r)`$.
Choose $`y_r=\mu(r)h(r)/G`$ for $`r\le R`$ and 0 otherwise. Inverting over
multiples gives
$`\lambda_d f(d)=\sum_{d\mid r}\mu(r/d)y_r`$, so
$`\lambda_1=1`$, the main form is $`1/G`$, and
$`|\lambda_d|\le 1/f(d)\le d`$. The error is $`O(R^6)`$ since
$`\rho([d,e])\le de`$.

Under the probability weights $`h(d)/\prod_{\ell\mid P}(1+h(\ell))`$
on all divisors of $`P`$, the expected $`\log d`$ is
$`\sum_{\ell\mid P}f(\ell)\log\ell\le D(\log z+O(1))`$, by Mertens'
first theorem. This is at most $`(\log R)/2`$ for large $`x`$.
Thus at least half the weight lies on $`d\le R`$. It follows that
```math
 1/G\le 2\prod_{\ell\mid P}(1-f(\ell))
 \le 2\exp\left(-\sum_{\ell\mid P}\rho(\ell)/\ell\right).
```
By $`\gcd(D,\ell-1)=\sum_{d\mid D,\ d\mid\ell-1}\varphi(d)`$ and
[Mertens' theorem for arithmetic progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf),
```math
 \sum_{D+1<\ell\le z}\gcd(D,\ell-1)/\ell
 =\tau(D)\log\log z+O_D(1).
```
Throughout, sums with index $`\ell`$ are over primes. Restoring the
exceptional residues at primes dividing $`N`$ costs at most
```math
 (D-1)\sum_{\ell\mid N}1/\ell\le (D-1)g(N)+O_D(1),
```
since $`g(N)\ge\sum_{\ell\mid N}\log(1+1/\ell)`$ and the differences
are summable. So the count in $`(x,2x]`$ is at most
```math
 O_D\left(\frac{x\exp((D-1)g(N))}{(\log x)^{\tau(D)}}\right).
```
The error $`x^{3/5}`$ is absorbed. Enlarging the constant handles all
$`x\ge2`$. Divide by $`x`$ and sum over $`x=2^iY`$, $`i\ge0`$.
The convergent sum of $`(\log Y+i\log 2)^{-\tau(D)}`$ is
$`O_D((\log Y)^{-b})`$, proving (1).

## Counterexample consequences at all suffix lengths

If #410 fails, some orbit and some $`C_0>0`$ have $`\log a_k\le C_0 k`$
infinitely often. For any $`C>C_0`$, take times $`k`$ of new strict minima
of $`\log a_k-Ck`$. They tend to infinity, since the values are unbounded
below. At each such time
```math
 \sum_{j=k-h}^{k-1} g(a_j)<Ch\quad(1\le h\le k).                  \tag{2}
```
This simultaneously bounds *all* backwards averages at the same endpoint.
In particular, terms with $`R(a_j)\ge T>1`$, where $`R=\sigma/\mathrm{id}`$,
number at most $`Ch/\log T`$ in each suffix. The final input has
$`g(a_{k-1})<C`$; earlier individual terms are not bounded by $`C`$.

Define the nonnegative statistic
```math
 V_D(m)=\sup_{Y\ge2}(\log Y)^b H_D(m;Y).
```
With $`K_D\ge1`$ as in (1), every suffix satisfies
```math
 \sum_{j=k-h}^{k-2}\log(1+V_D(a_j))
 \le (h-1)\log(1+K_D)+(D-1)Ch .                                 \tag{3}
```
The last input is omitted since its successor's ratio is outside (2).
For example, except for at most
$`2(D-1)Ch/(b\log\log Y)`$ indices in this shortened suffix,
```math
 H_D(a_j;Y)\le K_D(\log Y)^{-b/2}\quad(Y>e).
```
Indeed an exception forces $`g(a_{j+1})>b\log\log Y/(2(D-1))`$.
These estimates also hold on the original slow prefixes using $`C_0`$
when only the whole prefix is tested.

One way to rule out bounded mean growth would be to force divergence of
the mean of $`\log(1+V_D)`$ for even a single fixed $`D`$ on every orbit.
One must apply (3) with $`h=k`$ to pass from the full mean to the shortened
mean, which has length $`k-1`$ tending to infinity. No such forcing has
been established. Even very many prime factors can have negligible
reciprocal weight. Moreover, exponents with $`v_p(m)+1`$ prime and increasing
evade every fixed finite family of these tests. See [balance.md](../orbits/balance.md)
for an exact construction with arbitrarily large least index prime.
