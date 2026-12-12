# A sharp one-step threshold for losing a large log ratio

Here $`g(m)=\log(\sigma(m)/m)`$. All starts are allowed. The theorem
applies separately to every step of a true orbit, irrespective of how
the exponents at different steps are related.

**Theorem.** Fix $`\epsilon>0,\ K\ge1`$. Put $`N=\sigma(m)`$.
For primes $`d,r`$ with $`r\equiv1\bmod d`$, count the distinct primes
$`p\mid m`$ with $`d\mid v_p(m)+1`$ and $`v_r(\Phi_d(p))=1`$.
Call $`r`$ eligible for $`d`$ when this count is at least $`r^K`$, and
put
```math
 J_d=(d-1)\sum_{r\ {\rm eligible\ for}\ d}\frac1r,\qquad
             \Phi_d(X)=1+X+\cdots+X^{d-1}.
```
Every such $`r`$ has $`v_r(N)\ge r^K`$. For $`p\mid m,\ p\ge3`$
write $`s_p=\log\log p>0`$, and set
```math
 Z(p)=s_p-(1+\epsilon)\log(1+s_p)
       -\min_{d\mid v_p(m)+1,\ d\ {\rm prime}}
                  \left(J_d+(1+\epsilon)\log d\right).
```
Then, uniformly for $`m\ge2`$ and $`u\ge0`$,
```math
       \boxed{\displaystyle
        \sum_{p\ge3,\ p\mid m,\ Z(p)>u}\frac1p
                  \ll_{\epsilon,K} e^{-u}.}                       \tag{1}
```
In fact it suffices to count input primes from any chosen subset
in both the sum and the definition of eligibility. One may also
specify one admissible prime $`d`$ at each of these inputs and
restrict both tests to that choice.

**Sharp consequence.** Let $`c>0`$. On a sequence of inputs $`m`$
with $`g(\sigma(m))\le c+o(1)`$, all but bounded reciprocal weight
of input primes have
```math
            P^-(v_p(m)+1)\ \ge\ (1/c-\eta)\log\log p             \tag{2}
```
for every fixed $`\eta>0`$, where $`P^-`$ denotes least prime
factor. Conversely, for **every** $`c>0`$ there are inputs $`m`$
with $`g(m)\to\infty,\ g(\sigma(m))\to c`$, on which the quotient
of the left side of (2) by $`\log\log p`$ tends to $`1/c`$
uniformly over the prime divisors $`p`$. These inputs vary. There
is no inference of a low mean on any single infinite orbit.

## 1. Uniform prime progression estimates

We use the [Siegel–Walfisz theorem as stated in Harper's notes, p. 11](https://warwick.ac.uk/fac/sci/maths/people/staff/harper/elementarymethodsnotes2.pdf#page=11).
For any fixed $`\beta>0`$, prime $`d`$ and $`z\ge y=\exp(d^\beta)`$,
partial summation gives
```math
 \begin{split}
 (d-1)\sum_{\substack{y<r\le z\\r\equiv1\bmod d}}\frac1r
                &=\log\log z-\beta\log d+O_\beta(1),\\
 (d-1)\sum_{\substack{y<r\le z\\r\equiv1\bmod d}}\frac{\log r}{r}
                &=\log z-\log y+O_\beta(1).
 \end{split}                                                    \tag{3}
```
All $`r`$'s here are primes. Indeed $`d\le(\log v)^{1/\beta}`$ for
$`v\ge y`$. After multiplication by $`d-1`$, use the theorem with
error $`O_\beta(v/(\log v)^4)`$ in the counting function, which
integrates to bounded errors in both formulas. For small $`v`$
enlarge constants. No uniformity in $`\beta`$ is needed.

## 2. Proof of (1)

Work on $`(x,2x]`$, $`x`$ a sufficiently large power of 2.
For a contributing $`p`$ some prime $`d\mid v_p(m)+1`$ satisfies
```math
  J_d<
  \log\log(2x)-(1+\epsilon)\log(1+\log\log x)
             -(1+\epsilon)\log d-u .                            \tag{4}
```
In particular $`d\le(\log(2x))^{1/(1+\epsilon)}`$ and
$`u\le\log\log(2x)`$. It is enough to count for each such $`d`$
all the $`p`$ with that divisor of the exponent plus one.

Choose $`\beta=\min(1/2,\epsilon/2)`$ and
$`\alpha=1/(100(K+1))`$. Put $`y=\exp(d^\beta)`$, $`z=x^\alpha`$.
Then $`z\ge y`$ for all large $`x`$, uniformly in the stated $`d`$'s.
Sieve at primes $`r\le z`$ using **residues modulo $`r^2`$**.
Always forbid the multiples of $`r`$. At primes $`r`$ with
```math
                 y<r\le z,\quad r\equiv1\bmod d,\quad
                          r\text{ not eligible for }d ,
```
also forbid those residues for which $`v_r(\Phi_d)=1`$.
The $`d-1`$ nonidentity $`d`$-th roots modulo $`r`$ are simple
and each has exactly one lift to a root modulo $`r^2`$. Thus
the proportion of forbidden residues is
```math
 f(r)=1/r+(d-1)(1/r-1/r^2)
```
at these additional tests, and $`1/r`$ elsewhere. In particular
$`f(r)<1`$, using $`d\le r-1`$. The number of the $`p`$'s of
interest occupying forbidden classes is at most $`z^{K+1}`$ by
ineligibility. There is no extra error from square divisibilities.

Here are the modifications to the Selberg calculation of
[inverse-sieve.md](inverse-sieve.md). Use $`R=x^{1/10}`$, squarefree
indices $`l`$ supported on primes through $`z`$, and the multiplicative
extensions of $`f(r)`$ and $`\rho(r)=r^2 f(r)`$. The forbidden
conditions at every prime dividing $`l`$ hold on
$`\rho(l)`$ residues modulo $`l^2`$ by CRT. So the main calculation
uses the identical $`f`$ formalism, and the error, since
$`|\lambda_l|\le1/f(l)\le l,\ \rho(l)\le l^2`$, is
```math
              O\left(\sum_{i,j\le R}ij[ i,j]^2\right)
                            =O(R^8).
```
Here brackets denote lcm. The expected log of the squarefree
index in the truncation argument is at most
$`2\log z+O_\beta(1)`$ by (3) and the ordinary Mertens estimate.
It is below $`(\log R)/2`$ for large $`x`$. This is why the
sieve limit need not shrink with $`d`$.

By (3) the total forbidden mass $`\sum_{r\le z}f(r)`$ is at least
```math
        2\log\log x-\beta\log d-J_d-O_{\epsilon,K}(1).
```
Indeed the removed lifts cost at most
$`(d-1)\sum_{r>d}1/r^2\le1`$, and the omitted eligible tests
cost at most $`J_d`$. It follows that the number of input primes
in the interval for this $`d`$ is
```math
          \ll_{\epsilon,K} x\,d^\beta \exp(J_d)/(\log x)^2 .
```
Both $`R^8`$ and $`z^{K+1}`$ are absorbed here before using (4).
Divide by $`x`$ and insert (4). We obtain the reciprocal bound
```math
          \ll_{\epsilon,K}
          \frac{e^{-u}}{d^{1+\epsilon-\beta}
                         \log x\,(1+\log\log x)^{1+\epsilon}} .
```
This is summable in $`d`$ and over dyadic $`x`$. The missing
small intervals are harmless since $`u\le\log\log(2x)`$ on
any nonempty one. This proves (1).

For clarity the squared-modulus sieve is only needed to count
contributions with **exactly one** copy in $`\Phi_d(p)`$.
Throwing out every $`p`$ with $`r^2\mid\Phi_d(p)`$ by a union
bound at fixed $`d`$ would not yield the summable error used here.

## 3. The threshold and equality example

The inequality
```math
                    J_d\le(d-1)g(N)+O(1)                         \tag{5}
```
is uniform even as $`d\to\infty`$. In fact all the primes here
are greater than $`d`$ and divide $`N`$, so replacing $`1/r`$
by $`\log(1+1/r)`$ costs $`O(1)`$ after multiplication by $`d-1`$.
Use (1) with $`u=0`$, say $`\epsilon=1,\ K=1`$.
Outside bounded reciprocal weight, for every divisor prime $`d`$
of $`v_p(m)+1`$,
```math
       \log\log p\le (d-1)g(N)
            +2\log d+2\log(1+\log\log p)+O(1).                    \tag{6}
```
If $`g(N)\le c+o(1)`$, first bound it by $`c+\delta`$ with
$`\delta>0`$ sufficiently small in terms of $`c,\eta`$.
For $`d<(1/c-\eta)\log\log p`$, (6) is then impossible for
large $`p`$. The small $`p`$'s have bounded reciprocal sum.
This proves (2).

To see sharpness, take primes $`d\to\infty`$ and set
```math
  x=\exp\exp(cd),\qquad y=\exp\exp(cd-\sqrt d),\qquad
                m=\prod_{y<p\le x}p^{d-1}.
```
By Mertens' theorem, $`g(m)=\sqrt d+O(1)`$, and for all these
primes $`d/\log\log p=1/c+o(1)`$ uniformly.
In particular there are primes left after the bounded exception
in (6), which gives $`g(N)\ge c-o(1)`$.

On the other hand $`N=\prod_{y<p\le x}\Phi_d(p)`$ has prime
factors only equal to $`d`$ or 1 modulo $`d`$, by the order
of $`p`$ modulo each prime factor. Each is at most $`x^d`$.
The reciprocal contribution from primes 1 modulo $`d`$
through $`\exp(\sqrt d)`$ is $`O(1/\sqrt d)`$, by summing
$`1/(1+jd)`$ directly. Above that cutoff apply (3) with
$`\beta=1/2`$. Replacing reciprocal primes by
$`-\log(1-1/r)`$ and adding $`d`$ costs $`O(1/d)`$. Thus
```math
     g(N)\le\frac{\log\log(x^d)-\frac12\log d+O(1)}{d-1}
                             +O(1/\sqrt d)=c+o(1).
```
In fact (1) and (5) together give $`J_d/(d-1)\to c`$
for every fixed $`K`$, so even the distinct-parent version
reaches this limit. Taking instead $`\log\log x=\sqrt d`$,
$`\log\log y=\tfrac12\sqrt d`$ gives $`g(m)\to\infty`$
and $`g(N)\to0`$ by the same upper bound.

## 4. Consequences for a slow suffix

Let $`s_p=\log\log p`$ and $`d_p=P^-(v_p(m)+1)`$.
For $`p\ge3`$ put
```math
 H(p,m)=\frac{s_p-2\log d_p-2\log(1+s_p)}{d_p-1}.
```
For every $`m`$, (1) and (5) imply
```math
 \sup_{u\ge0} e^u
     \sum_{\substack{p\mid m,\ p\ge3\\ H(p,m)>g(\sigma(m))+C+u}}
                    \frac1p\ll1                                    \tag{7}
```
for a sufficiently large absolute $`C`$, by using $`K=1,\epsilon=1`$
and $`d_p-1\ge1`$. Thus this restriction holds jointly with
the per-suffix budget of [blocks.md](../orbits/blocks.md).
For example, on a suffix $`a_j,\ldots,a_{j+h-1}`$ with sum of
log ratios $`\le C_0 h`$, at most $`C_0 h/T`$ of the first
$`h-1`$ terms have **successor** log ratio greater than $`T>0`$.
On all the others (7) holds with $`T`$ in place of that ratio.
These statements concern reciprocal weights. They give no reason
for every orbit to have unbounded mean log ratio.
