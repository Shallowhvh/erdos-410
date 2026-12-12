# Why fixed exponents on the primes cannot support an orbit

The following statements apply to arbitrary starts $`a_0\ge2`$. The
estimates and arguments in this file are independent of the growth proofs
in [rough.md](../growth/rough.md) and [superpolynomial.md](../growth/superpolynomial.md).

**Theorem.** Fix a finite set of primes $`S`$, a period $`d\ge1`$, and
a time $`t_0`$. The following conditions cannot both hold for every
$`j\ge t_0`$.

1. Each prime in $`S`$ has bounded valuation along the orbit.
2. For each $`p\notin S`$, the positive value of $`v_p(a_j)`$, when
   present, is determined by $`p`$ and $`j\bmod d`$.

The bounds in condition 1 can depend on $`p`$. Condition 2 does not
require any common bound over the primes, or any periodicity of
their presence or absence. For example, if each individual valuation
is bounded along an orbit, then for every period $`d`$ and however
late one starts, infinitely many different primes must each occur
with two different positive exponents at times in the same residue
class modulo $`d`$.

We give a quantitative version by looking at each prime's first
appearance in a time class. There is also a path estimate for arbitrary
exponents.

## 1. Weights and paths, including when exponents vary

Write $`x_j=\log a_j`$. At prime $`p\mid a_j`$ put
```math
 w_{j,p}=e\log p,\qquad
 g_{j,p}=\log(\sigma(p^e)/p^e),\qquad
 f_{j,p}=1+g_{j,p}/w_{j,p},\qquad e=v_p(a_j).
```
Distribute $`f_{j,p} w_{j,p}`$ to the primes $`q\mid\sigma(p^e)`$
in the proportions
```math
        P_j(p,q)=\frac{v_q(\sigma(p^e))\log q}{\log\sigma(p^e)} .
```
The proportions sum to one. The total received at $`q`$ is **exactly**
$`w_{j+1,q}`$ by multiplicativity, including all coincident
contributions.

It follows by expanding the successive sums that
```math
 \frac{x_T}{x_0}=
   \mathbb E\prod_{j<T} f_{j,p_j},\qquad
       0\le\log f_{j,p}\le\frac{1}{e(p-1)\log p}.                \tag{1}
```
Choose the first prime with probabilities $`w_{0,p}/x_0`$ and use
the indicated transition proportions. This is an identity over a
finite collection of paths, with no statistical assumptions.
The inequalities follow from $`g_{j,p}\le\log(p/(p-1))`$.
The constant
```math
                  H=\sum_{p}\frac{1}{(p-1)\log p}
```
is finite, by dyadic summation using $`\pi(u)\ll u/\log u`$.
Thus if visits to each prime per path are bounded by $`d`$, the
ratio $`x_T/x_0`$ is at most $`\exp(dH)`$, independently of $`T`$.
The bound remains valid for the contribution of an initial weight
transported only along paths staying in a specified subset, if
that visit bound holds on the restricted paths. Discarded transitions
are assigned zero contribution, with no renormalization.

In particular for every $`T`$ some path and some prime $`p`$ on it
satisfy
```math
             \sum_{j<T:\ p_j=p}\frac1{v_p(a_j)}
                 \ \ge\ \frac{\log(x_T/x_0)}H .                      \tag{2}
```
Indeed otherwise all products in (1) are strictly below their mean.
This proves an unbounded recurrence requirement on individual paths
of ancestry. The maximizing prime and path can change with $`T`$.
One cannot replace this with a statement about a fixed prime without
further work.

## 2. What it costs to reach a new largest prime

Restart the clock at $`t_0`$, translating the time classes accordingly.
On a finite segment $`0,\ldots,T`$ call an occurrence $`p\mid a_j`$
**new** if no earlier term in its time class was divisible by $`p`$.
All occurrences at time 0 are new. Write $`N_j`$ for the new primes
at time $`j`$, $`W_j=\sum_{p\in N_j} w_{j,p}`$, and
$`P_T`$ for the largest prime seen up to and including time $`T`$.

At each $`0\le j<T`$ define
```math
 J_j=\sum_{\substack{p\mid a_j\\p\notin N_j}}\quad
       \sum_{q\in N_{j+1}}
             v_q(\sigma(p^{v_p(a_j)}))\log q,\qquad
 J=\sum_{j<T}J_j .
```
These terms count only contributions **from old primes to new primes**,
with the full multiplicities of those contributions. We claim, uniformly,
```math
  \boxed{\quad\log P_T\le\max_{j\le T}W_j
       \le x_0+J+d\log\log P_T+O(d).\quad}                       \tag{3}
```
Indeed $`P_T`$ had a first occurrence. And
```math
  W_{j+1}\le W_j+\sum_{p\in N_j}g_{j,p}+J_j .
```
This follows by multiplicativity, allowing all output from new inputs
in the bound. Each prime contributes to the middle sum at most
$`d`$ times on the segment. Sum and apply Mertens' product bound
$`\sum_{p\le P_T}\log(p/(p-1))\le\log\log P_T+O(1)`$.

A summand at an old $`p`$ is zero if $`v_p(a_j)+1`$ divides the
successor of **any** earlier positive exponent of $`p`$ in the same
time class. This is just geometric sum divisibility. More precisely,
for an old $`p`$, put $`m=v_p(a_j)+1`$. The cost in $`J_j`$ from $`p`$
is at most
```math
 \sum_{\substack{l\mid m,\ l>1\\ l\nmid v_p(a_i)+1\
        \text{ for all earlier }i\equiv j\bmod d,\ p\mid a_i}}
                     \log\Phi_l(p) .                           \tag{4}
```
Any omitted cyclotomic factor already divided an output at a previous
occurrence, so could not contribute to a new prime. In particular
each pair $`p,l`$ pays at most once per class. This upper bound is
valid even when several cyclotomic factors share a prime divisor.

## 3. Why the largest prime tends to infinity

Here is an elementary proof. If only the primes through $`P`$
occurred, fix one of them, $`p`$, and take all actual $`e=v_p(a_j)>0`$.
Each $`\sigma(p^e)`$ is supported on those primes. At each other
prime $`r\le P`$ its valuation is at most $`C(p,r)+v_r(e+1)`$
by order and lifting the exponent, using $`v_2(p+1)`$ for the
constant when $`r=2`$. At $`p`$ the valuation is zero. Therefore
$`p^e\le\sigma(p^e)\le C'(p,P)(e+1)`$, bounding $`e`$.
All iterates would be bounded. This contradicts strict increase.

Now (3) forces $`J\to\infty`$ in every orbit. Under conditions 1
and 2 of the theorem, (4) is zero outside $`S`$, while the primes
in $`S`$ supply only finitely many pairs $`p,l`$ over the entire
orbit. This proves the theorem. In fact if each fixed prime has
bounded valuation then infinitely many different primes must make
a positive contribution in (3), even if the starting time for
the test is taken arbitrarily late.

There is also a direct proof of the last limit that does not require
Mertens' sharp bound. In the recurrence for $`W_j`$, use
$`W_{j+1}\le (1+\sum_{p\in N_j}1/((p-1)\log p))W_j+J_j`$.
This gives $`W_j\le e^{dH}(x_0+J)`$ as in the path argument.

## 4. An application to small exponents

It is impossible for all sufficiently late terms to be coprime to
30 and have all prime exponents at most 4. More generally, for any
two distinct odd primes $`r,s`$, it is impossible for all late
terms to be coprime to $`rs`$ and have every positive exponent
in $`\{r-1,s-1\}`$.

Indeed, in the first case, oddness of the next term forces even
exponents, so use $`r=3,s=5`$. In the general case, every prime
$`q`$ occurring after one further step divides some $`\Phi_l(p)`$,
$`l\in\{r,s\}`$. Since $`q\ne l`$, this forces $`q\equiv1\bmod l`$
by the order of $`p`$ modulo $`q`$. The exponent of $`q`$
cannot be $`l-1`$ because $`l\mid\Phi_l(q)`$ would occur at the
next step. Thus there is exactly one possible exponent for $`q`$,
and the theorem applies with $`S`$ empty and $`d=1`$.
No bound on the number of prime divisors was needed.

### Failure of a size shortcut

For $`r=3,s=5`$, apart from end effects, the inputs to $`\Phi_3`$
are primes $`p\equiv11\bmod15`$, and the inputs to $`\Phi_5`$ are
$`q\equiv1\bmod3,\ q\not\equiv1\bmod5`$.
At most one $`p<q`$ in the first class can feed $`q`$ via
$`\Phi_3`$. Two such inputs would be the two roots with sum
$`q-1`$, impossible modulo 3. Also $`q^2>\Phi_3(p)`$ there.
The reverse analogue for $`\Phi_5`$ is false even when all the
output prime factors are required to be $`11\bmod15`$. For example
```math
 \begin{split}
 \Phi_5(228427)&=41\cdot418601\cdot158638110097241,\\
 \Phi_5(279679)&=11\cdot41\cdot40031\cdot418601\cdot809594861 .
 \end{split}
```
Both inputs are smaller than their common prime factor 418601.
This is a local obstruction to that size argument, not an example
of a closed orbit or of a full allocation into squares.
