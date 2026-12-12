# Growing blocks of large ratios, with a varying starting value

The following result has a different order of quantifiers from
Erdős #410. The depth grows with the size of the initial integer.
All iterates are the **full** divisor sums, $`a_0=n`$,
$`a_{j+1}=\sigma(a_j)`$. Put $`R(m)=\sigma(m)/m`$,
$`y=\log\log x`$ and
```math
                  h=\left\lfloor\frac{y}{100\log y}\right\rfloor .
```
All logarithms are natural. Write $`\gamma`$ for Euler's constant.

**Theorem.** For all but $`o(x)`$ integers $`x/2<n\le x`$,
simultaneously for $`1\le j\le h`$,
```math
                 R(a_j)\ \ge\ (1-o(1))e^\gamma j\log(y/j).             \tag{1}
```
For all but $`o(x/\log x)`$ **prime** starts in the same interval,
the same lower bound holds for $`R(a_{j+1})`$ with $`1\le j<h`$.
The errors are uniform in these ranges.

In particular, already for $`k=h`$, on the stated set of integers
```math
    \frac{\log(a_k/n)}{k}
        \ge \log k+\log\log(y/k)+\gamma-1-o(1)
                   \longrightarrow\infty.                          \tag{2}
```
The initial log size has been **subtracted** in (2). For every
$`k=k(x)\to\infty`$ up to $`h`$, the same lower estimate holds
with $`(1-1/k)\log\log(y/k)`$ in place of $`\log\log(y/k)`$.
It follows by summing (1) through $`j=k-1`$, using
$`\sum_{1\le j<k}\log j=k\log k-k+O(\log k)`$.
At $`k=h`$ the factor can be dropped at a cost of $`o(1)`$.

For context, the fixed-iterate normal-order discussion in
[Erdős and Subbarao, p. 119](https://www.math.ualberta.ca/~subbarao/documents/Subbarao1.pdf#page=1)
and [Erdős, Granville, Pomerance and Spiro](https://math.dartmouth.edu/~carlp/iterate.pdf)
motivates looking at chains of primes. The argument here is
one-sided, uses a growing range of indices, and gives separate
estimates for prime initial values. We make no claim of priority.
The comparison of the shifted-prime chains with the actual divisor
sums is in [large-labels.md](large-labels.md). Nothing in a
density-one theorem allows its application at a specified later
iterate of a fixed starting value.

## 1. A supply of primes with a child in a given set

Use $`W=\exp((\log x)^{1/4})`$. In this proof a child $`q`$ of
an odd prime $`p`$ means an odd prime divisor of $`p+1`$.
The following bound is uniform over all sets $`\mathcal Q`$
of primes in $`(W,X^{1/10}]`$, where $`W<X\le x`$.
Put $`\mu=\sum_{q\in\mathcal Q}1/q`$.
If $`\mu\ge e^{-y/50}`$, then among $`X/2<p\le X`$ there are
```math
                  \gg \frac{X}{\log X}\min(1,\mu)                   \tag{3}
```
primes with a child in $`\mathcal Q`$.

Indeed, over these primes let $`Z_p`$ count the children in
$`\mathcal Q`$. Apply the [Bombieri–Vinogradov estimate (2)
of spikes.md](spikes.md) at $`X`$, first to moduli $`q`$, then
to $`q_1q_2`$ for distinct primes in the set. The relevant residue
is $`-1`$. The pair modulus is below $`X^{1/5}`$ or equal to it
and has at most two ordered representations. Therefore
```math
  \sum_p Z_p\gg \frac{X}{\log X}\mu,\qquad
  \sum_p Z_p^2\ll\frac{X}{\log X}(\mu+\mu^2).
```
The errors are $`O(X/(\log X)^4)`$, negligible since
$`\log X>e^{y/4}`$. The bounds on main terms use
$`1/q\le1/(q-1)\le2/q`$. Cauchy–Schwarz proves (3).

## 2. Consecutive bands and the targets

Fix $`1\le j\le h`$. We will use $`j`$ bands of possible **large**
prime labels, followed by a final target prime $`s`$.
Let
```math
   B=\frac{y}{12j},\qquad
   U_i=y/3+(i-1)(B+5)\quad(1\le i\le j).
```
Band $`i`$ means $`U_i<\log\log p\le U_i+B`$.
The bands lie above $`W`$ and below $`x^{1/1000}`$ for large
$`x`$, since $`U_j+B<y/2`$. Each band ends far enough before
the next one for (3) to apply to every contained dyadic interval
in the next band, by the gap 5. In the case $`j\ge2`$ **enlarge
the final band only** to end at log log size $`2y/3`$;
its width is then at least $`y/6`$, and it is still below
$`x^{1/1000}`$.

For prime $`s`$ let $`G_1`$ consist of primes in band 1 that
are $`-1\bmod s`$, and $`G_i`$ for $`i\ge2`$ consist of primes
in band $`i`$ with a child in $`G_{i-1}`$. Write
$`\mu_i=\sum_{p\in G_i}1/p`$. Uniformly for
$`s\le\exp(y/50)`$, the [Siegel–Walfisz estimate](threshold.md)
gives $`\mu_1\gg B/s`$. Indeed the primes counted lie above
$`\exp(e^{y/3})`$, and one may sum the progression counts in
dyadic subintervals there. The same theorem used in (3) of
[threshold.md](threshold.md) applies to the reduced residue
$`-1`$. Alternatively (2) in [spikes.md](spikes.md) bounds the
single modulus error adequately on these intervals.
To pass from dyadic counts to reciprocal sums, summing
$`1/\log(2^l)`$ over contained dyadic intervals gives a quantity
comparable with the width of the band by the harmonic sum
estimate. The lost partial dyadic intervals do not matter since
the minimum band width tends to infinity.

Choose a sufficiently small absolute $`b>0`$. For $`s`$ up to
```math
                    S_j=\frac{(bB)^j}{(j\log y)^4},                   \tag{4}
```
we have $`s\le\exp(o(y))`$ uniformly, since
$`h\log(y/h)=o(y)`$. In particular $`\mu_1\ge e^{-y/50}`$
eventually. By (3) on dyadic intervals in each next band,
```math
              \mu_1\ge bB/s,\qquad
              \mu_i\ge b B_i\min(1,\mu_{i-1})\quad(2\le i\le j),
```
where $`B_i`$ is the width of band $`i`$. The lower bound needed
to continue (3) persists since $`bB\ge1`$ for large $`x`$.
If no earlier $`\mu_i`$ reaches 1, this gives
$`\mu_j\ge (bB)^j/s`$. Once it reaches 1 it remains at least 1,
and if this happens before the last band then
$`\mu_j\ge b y/6`$. Thus
```math
                 \mu_j\ge\min((j\log y)^4, b y/6).                  \tag{5}
```

## 3. Many independent final paths from a single start

For an integer start count divisors from $`G_j`$ of $`n`$.
For a prime start count divisors from $`G_j`$ of $`n+1`$.
In either case, except on a proportion
```math
               \ll 2^{\lceil\log y\rceil}\exp(-\mu_j/2)
                              +O(x^{-1/5})                          \tag{6}
```
of starts of the given kind, the count is at least
$`L=\lceil\log y\rceil`$.

Here is a sieve argument. Choose a random subset of $`G_j`$,
independently retaining each element with probability $`1/2`$.
For any particular subset the proportion avoiding it is at most
```math
               \ll \exp\left(-\sum_{q\ {\rm retained}}1/q\right)
                           +O(x^{-1/4})
```
if one uses the usual product estimate. For averaging, use the
more precise bound $`\ll\prod_{q\ {\rm retained}}(1-1/q)+O(x^{-1/4})`$.
For integer starts, forbid residue 0 at the chosen $`q`$'s.
For prime starts, sieve integers by additionally forbidding zero
at all primes through $`x^{1/1000}`$, and forbid $`-1`$ at the
chosen $`q`$'s. In the latter case the additional product relative
to ordinary primality is
$`\prod (1-1/(q-1))\le\prod(1-1/q)`$.
These are the Selberg bounds of [inverse-sieve.md](inverse-sieve.md)
with $`R=x^{1/10}`$, at most two residues, and the stated prime
limit. The ordinary product saves a factor $`\asymp1/\log x`$
in the prime case, allowing division by the number of prime starts
by the prime number theorem. The $`O(x^{3/5})`$ sieve error
suffices in both cases. Taking expectations replaces the product
by $`\prod_{q\in G_j}(1-1/(2q))\le e^{-\mu_j/2}`$.
If the count was below $`L`$, avoidance has probability at least
$`2^{-L}`$. This proves (6).

By (4) and (5), summing (6) over all the $`s\le S_j`$ and
$`j\le h`$ costs $`o(1)`$. Indeed
$`\log S_j\le j\log y`$ and also $`\log S_j=o(y)`$ uniformly.
When the minimum is the first term in (5), its fourth power
growth in $`j\log y`$ absorbs $`\log S_j`$, $`L\log2`$ and
$`\log h`$. When the second is smaller, use the uniform $`o(y)`$
bound.

Use now [large-labels.md](large-labels.md) outside its exceptional
set, simultaneously for all these $`j,s`$. For an integer start,
the $`L`$ or more labels are primes of $`a_0`$ and give paths
through the $`j`$ bands in decreasing order, ending at primes
of $`a_{j-1}`$ that are $`-1\bmod s`$. All these primes exceed
$`W`$ and remain distinct at their respective times, since
there are no repeated auxiliary labels there. Each endpoint
contributes at least one factor $`s`$ in $`a_j`$. Thus
```math
              \prod_{s\le S_j,\ s\ {\rm prime}}s^L\mid a_j .          \tag{7}
```
For a prime start the same argument begins one step later, at
$`a_1=n+1`$, proving (7) with $`a_{j+1}`$ as long as $`j<h`$.
The lemma controls all labels needed in both cases.

Finally Mertens' theorem and $`\prod_{s\le S_j}(1-s^{-L-1})=1-o(1)`$
give $`R(a_j)\ge(1-o(1))e^\gamma\log S_j`$ in (7).
Uniformly in the range under consideration
```math
      \log S_j=j\log(y/j)+O(j+\log(j\log y))
                            =(1+o(1))j\log(y/j),
```
since $`\log(y/h)\to\infty`$; for $`j\le\sqrt y`$ the last
relative error follows directly from $`\log(y/j)\ge\tfrac12\log y`$.
This proves (1) in both versions.
