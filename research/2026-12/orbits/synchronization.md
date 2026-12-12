# Forcing simultaneous arrivals on a prime graph

Here is an exponential-scale bound **under a hypothesis on the
occurrences of powers**, and hence a necessary condition on any
slow prefix. The hypothesis is local to a set of primes, and is
not established for general orbits. All logs are natural.

## Statement

Fix $`0<\delta\le1`$. Let $`a_0,\ldots,a_{N-1}`$ be any finite
segment of the full divisor-sum iteration from an integer greater
than 1. Suppose some prime occurs in at least $`\delta N`$ terms.
Make a graph as follows.

* Its vertices are the primes that occur in at least
  $`\delta N/2`$ of the terms.
* On those vertices take any directed edges with positive integer
  labels $`c_{uv}`$ satisfying the following implication for
  $`0\le t<N-1`$:
```math
       u\mid a_t\quad\Longrightarrow\quad
       v^{c_{uv}}\mid \sigma\!\left(u^{v_u(a_t)}\right).       \tag{1}
```
  Only one edge is allowed per ordered pair. In particular one may
  take the valuations of the gcd of the actual indicated outputs
  over all occurrences before the last term.

**Theorem.** For sufficiently large $`N`$, either
```math
                  \log a_{N-1}\gg_\delta N\log\log N,           \tag{2}
```
or every nonempty strongly connected subgraph $`S`$ satisfies
```math
      \sum_{\substack{u\in S\\u\to v}} c_{uv}\le
           \max_{0\le t<N} v_v(a_t)
                  \qquad\text{for every }v\in S.               \tag{3}
```
The same conclusion holds if the initial assumption on occurrence
in $`\delta N`$ terms is dropped. It is useful for the next corollary.

**Corollary.** Suppose a prime occurs in at least $`\delta N`$
terms. If **each prime occurring at least** $`\delta N/2`$ **times**
has the same positive exponent whenever present in this segment,
then (2) holds. All less frequent primes are unrestricted.
More locally, it suffices to start at the indicated prime and
have this fixed-exponent property for each frequent prime
reached by following prime divisors of the assigned divisor sums.

Thus along prefixes with $`\log a_k\le Ck`$, for each fixed
$`\delta>0`$, any prime present at least $`\delta k`$ times among
the first $`k`$ terms must, for large $`k`$, lead to a prime
present at least $`\delta k/2`$ times which **changes its positive
exponent**. One may stop at the starting prime itself. This is
an assertion at each such large prefix. The primes and exponents
can depend on the prefix.

## 1. A finite additive lemma

Let $`A\subseteq\{0,\ldots,N-1\}`$ have size $`m\ge1`$, and
let $`\varnothing\ne H\subseteq\{1,\ldots,d\}`$. Suppose
```math
 \begin{split}
 &a\in A,\ h\in H,\ a+h<N \quad\Longrightarrow\quad a+h\in A,\\
 &\text{for every }y\in A\text{ some }h\in H
                                  \text{ has }y-h\notin A .
 \end{split}                                                   \tag{4}
```
Negative integers are outside $`A`$. Then, for every positive
integer $`r`$ with $`4rd\le m`$,
```math
                     \left(\frac{rm}{2N}\right)^r\le N.       \tag{5}
```
In particular if $`m\ge\eta N`$ for fixed $`\eta>0`$, then
```math
                           d\gg_\eta N\frac{\log\log N}{\log N}.
                                                                   \tag{6}
```

**Proof.** Let $`iH`$ be the set of sums of exactly $`i`$ elements
of $`H`$, allowing repetitions, with $`0H=\{0\}`$.
Fix $`0\le i<r`$. For a point $`y\in A`$ with $`y+rd<N`$, let
```math
                 D_y=\{s\in iH:y-s\in A\}.
```
From $`y_0=y`$ choose successively $`h_j\in H`$ with
$`y_j-h_j\notin A`$, and put $`y_{j+1}=y_j+h_j`$,
for $`j=0,\ldots,r-1`$. These choices are possible by (4)
and the room at the end of the interval.

The $`r`$ translates $`D_y+h_j`$ are pairwise disjoint.
Indeed, if $`l<j`$ and $`s+h_l=s'+h_j`$ with $`s,s'\in D_y`$,
then
```math
          y_j-h_j=(y-s)+s'
                    +\sum_{\substack{0\le b<j\\ b\ne l}}h_b.
```
This starts at a member of $`A`$ and adds terms of $`H`$, since
$`s'\in iH`$. Every intermediate point is at most $`y_j-h_j<N`$,
so it is in $`A`$, a contradiction. All the translates are
contained in $`(i+1)H`$.

For every $`s\in iH`$ and $`a\in A`$ with $`a+2rd<N`$, we have
$`y=a+s\in A`$, $`y+rd<N`$, and $`s\in D_y`$. These pairs
$`(y,s)`$ are distinct. Hence for some $`y`$,
```math
              |D_y|\ge (m-2rd)|iH|/N\ge m|iH|/(2N).
```
The disjointness gives $`|(i+1)H|\ge(rm/(2N))|iH|`$.
Iterating and using $`|rH|\le rd+1\le N`$ proves (5).
For (6), take $`r=\lfloor m/(4d)\rfloor`$ when positive.
If $`r\ge\sqrt{\log N}`$, then
$`\log(rm/(2N))\ge\frac13\log\log N`$ for large $`N`$
depending only on $`\eta`$. Thus always
$`r+1\ll_\eta\log N/\log\log N`$, proving (6).

The point of using the translates is that the same bound must hold
at **each** sumset step, even though the maximizing $`y`$ can change.
There is no assumption of a periodic set of visits.

## 2. Applying the additive lemma

Suppose (3) fails for $`v\in S`$, and set $`d=|S|`$. For each
incoming edge $`u\to v`$ in $`S`$, choose a simple path from
$`v`$ to $`u`$, of length 0 if $`u=v`$, and append that edge.
Let $`H`$ be the set of lengths of these walks. Each length is
at most $`d`$. Put $`A=\{t<N:v\mid a_t\}`$.

The first part of (4) holds by following the edges with (1).
For the second, suppose $`y\in A`$ and $`y-h\in A`$ for every
$`h\in H`$. For each incoming edge the chosen path now forces
$`u\mid a_{y-1}`$. Distinct input primes supply **additive**
valuations to the next term by multiplicativity. Thus
$`v_v(a_y)\ge\sum_{u\in S,\ u\to v}c_{uv}`$, impossible.
Repeated path lengths cause no problem since one starting
occurrence can force several paths.

Apply (6) with $`\eta=\delta/2`$. Every vertex in $`S`$
appears at least $`\delta N/2`$ times, so
```math
 N\log a_{N-1}\ge\sum_{t<N}\log a_t
  \ge \frac{\delta N}{2}\sum_{p\in S}\log p
  \ge \frac{\delta N}{2}\log((d+1)!).
```
Since $`\log((d+1)!)\gg d\log d`$, (6) gives (2).

## 3. Proof of the corollary

Take the full output from each vertex $`u`$ with assigned exponent
$`e_u`$, so $`c_{uv}=v_v(\sigma(u^{e_u}))`$ whenever positive.
Temporarily allow targets not in the vertex set when looking at
the reachable primes. Put $`D=\lfloor\delta N/2\rfloor`$.
Every target at distance $`i\le D`$ from the starting prime
occurs at least $`\delta N-i\ge\delta N/2`$ times by following
the path from all starting occurrences except possibly the last
$`i`$ positions. This argument is inductive and only uses the
assignment at already reached vertices.

If there are at least $`D`$ distinct primes reached within this
distance, the factorial bound already gives
$`\log a_{N-1}\gg_\delta N\log N`$. Otherwise the reachable set
is closed, since reaching a new vertex later would require a
simple path this long. Choose a strongly connected component
$`S`$ in the reachable graph with no outgoing edges to its
complement. If (3) held there at all vertices, then
```math
 \sum_{u\in S}\log\sigma(u^{e_u})
     =\sum_{v\in S}\left(\sum_{u\in S} c_{uv}\right)\log v
     \le\sum_{v\in S}e_v\log v .
```
This contradicts strict increase on each prime power separately.
The theorem proves (2).

## 4. What is missing

There are two independent issues in applying this to #410.
Bounded mean log growth does not force a prime of any specified
positive frequency. Even if such a prime exists, its positive
exponents and those of its successors may vary. For a base $`u`$
with two exponents $`a,b`$, the gcd of the two geometric sums
is the geometric sum of length $`\gcd(a+1,b+1)`$, by applying
the Euclidean algorithm to $`u^{a+1}-1,u^{b+1}-1`$.
Thus just the exponents 1 and 2 can remove **all** common
outgoing edges. For example $`\sigma(2)=3,\ \sigma(4)=7`$.
One cannot sum the contribution of both choices at a given time.
The proof does not replace the gcd by a union of possible edges.


## Verification

[Synchronization.lean](../formal/Synchronization.lean) proves (5)
with denominators cleared. It uses the injection
$`(a,s,j)\mapsto(a+s,s+h_j(a+s))`$ from the early starts,
the previous sumset and the $`r`$ choices into the time indices
times the next sumset. [SigmaReturn.lean](../formal/SigmaReturn.lean) proves
the finite arithmetic implication from specified delays at one
prime with a sum of forced contributions exceeding its maximum
valuation. The hypothesis on each path there is its contribution
at the computed lag, exactly what following (1) supplies.
Run `../verify.sh` from this directory to check both files. Both axiom lists
contain just `propext`, `Classical.choice` and `Quot.sound`.
The graph construction from (1), asymptotic estimates and
the corollary are written proofs.
