# Which large prime factors follow the chain of shifted primes?

This lemma separates the evolution of large prime factors from the
effects of coincident factors. It works for a growing number of steps.
The constants used below leave room in the inequalities and are not
optimized.

Let $`x`$ tend to infinity and use natural logs. Write
```math
 y=\log\log x,\qquad h=\left\lfloor\frac{y}{100\log y}\right\rfloor,
 \qquad Z=\exp(y^3),\qquad W=\exp((\log x)^{1/4}).
```
Consider an integer $`2\le n\le x`$. Its auxiliary list at time zero
consists of its prime factors, with multiplicity. To form the next
list, replace each occurrence of $`p`$ by the prime factors of $`p+1`$,
again with multiplicity, **even when labels agree**. This process
generally does not compute $`\sigma`$. Keep the links between
successive lists.

**Lemma.** For every fixed $`A>0`$, outside $`O_A(x/(\log x)^A)`$
exceptional integers $`n\le x`$, the following hold through time
$`h`$.

* Each list at time $`j\le h`$ has at most
  $`y^{3(j+1)}`$ entries. No label above $`Z`$ occurs twice
  in any one list.
* Every auxiliary label above $`W`$ occurs to exponent one in
  $`a_j=\sigma^j(n)`$ at its indicated time, and these are all
  the primes above $`W`$ of $`a_j`$.
* For $`j<h`$, the product of $`p+1`$ over auxiliary labels
  $`p>W`$ at time $`j`$ divides $`a_{j+1}`$.

The exceptional count includes composite and prime starting values
together. Taking $`A>1`$ gives density one among the primes also.
Here and below density one in dyadic intervals suffices for density
one overall, by summing the intervals.

## 1. Counting backward from a prescribed label

For an odd prime $`q`$, every possible parent prime $`p\le x`$
with $`q\mid p+1`$ has the form $`jq-1`$. Thus
```math
              \sum_{p\le x,\ q\mid p+1}\frac1p
                              \le C\frac{\log x}{q}.                \tag{1}
```
The estimate holds at 2 also. More generally the same argument
with any modulus $`u\ge2`$ gives $`C(\log x)/u`$. All labels in
our auxiliary lists are at most $`x`$ for $`x\ge3`$, since the
only increasing prime step is from 2 to 3.
Consequently the number of starts with a fixed label $`q`$
at time $`j`$ is at most
```math
                     x(C\log x)^j/q.                              \tag{2}
```
Indeed sum over paths using (1) repeatedly, then count multiples
of the initial prime. This counts existence, with no assumption
of uniqueness.

## 2. Few children for every relevant label

For $`1<z_0<2`$ fixed, for example $`z_0=3/2`$,
```math
         \sum_{m\le x+1}\frac{z_0^{\Omega(m)}}m
         \le \prod_{p\le x+1}(1-z_0/p)^{-1}\ll(\log x)^{z_0}
```
by Mertens' theorem. The crude use of (2) on every generation
would lose $`(\log x)^h`$, so we use a slightly larger allowed
number of children. For $`B=y^3`$, the sum of $`1/q`$ over primes
$`q\le x`$ with $`\Omega(q+1)>B`$ is
$`\ll z_0^{-B}(\log x)^{z_0}`$, by comparing $`1/q`$ with
$`2/(q+1)`$. The number of $`n\le x`$ with $`\Omega(n)>B`$
is at most $`O(x z_0^{-B}(\log x)^{z_0})`$ by the same estimate.
Multiplication by $`(h+1)(C\log x)^h=\exp(O(y^2/\log y))`$
is harmless even for an exceptional count
$`O_A(x/(\log x)^A)`$, by (2). Thus every level $`j\le h`$
has at most
```math
                          B^{j+1}\le(\log x)^{0.04}                  \tag{3}
```
entries for large $`x`$. This proves the claimed counts.

## 3. Coincidences of large labels

The counts discarded in this section are
$`O(x\exp(-y^3+O(y^2)))`$. For one prime $`w>Z`$ let $`U_l(w)`$
be the set of possible ancestors $`l`$ steps above it, with
$`U_0(w)=\{w\}`$. From (1),
```math
        \sum_{p\in U_l(w)}1/p\le(C\log x)^l/w.
```
Suppose two copies of a label $`w>Z`$ occur at the same level
at most $`h`$. Trace the two paths to the point of separation.

* If they came from different initial entries, either these are
  distinct primes $`p,q`$ and $`pq\mid n`$, or a common label
  $`p`$ appears twice and $`p^2\mid n`$. Summing over the two
  ancestors, including equal labels, costs at most
  $`x(C\log x)^{2h}/w^2`$ per level.
* If they split at a common occurrence of a prime $`v`$, the two
  next entries $`p,q`$ satisfy $`pq\mid v+1`$, also when $`p=q`$.
  For any fixed split level and remaining length sum over ancestors
  $`p,q`$ of $`w`$, then over $`v`$ with that divisibility, and
  use (2) to count starts giving $`v`$. By (1) for the modulus
  $`pq`$, the result is at most $`x(C\log x)^{3h+1}/w^2`$.

Summing over at most $`(h+1)^2`$ choices of times and over $`w>Z`$
proves the claim. Multiplicity of paths did not require the
estimate (1) to count prime factors with multiplicity.

## 4. Comparison with the actual dynamics

Here is a deterministic argument. At time $`j`$ express the actual
iterate as
```math
                    a_j=b_j\prod_{p\in C_j}p,\qquad
                      (b_j,\prod_{p\in C_j}p)=1,
```
where $`C_j`$ is a subset of the auxiliary labels above $`Z`$.
Initially retain all these labels, absorbing the small ones into
$`b_0`$. By (3), $`\log b_0\le(\log x)^{0.04}\log Z`$.

At the next time start with the children of the retained labels.
Those at most $`Z`$ have product with log at most
$`(\log x)^{0.04}\log Z`$. The larger ones are distinct by
Section 3. Discard into $`b_{j+1}`$ any such larger prime also
dividing $`\sigma(b_j)`$, retaining the others. The product of
those discarded larger primes divides $`\sigma(b_j)`$. By
multiplicativity the indicated representation holds and
```math
             \log b_{j+1}
              \le 2\log\sigma(b_j)+(\log x)^{0.04}\log Z
              \le 4\log b_j+(\log x)^{0.04}\log Z .                   \tag{4}
```
This also holds for $`b_j=1`$.
Since $`4^h=(\log x)^{o(1)}`$, we have
$`\log b_j\le(\log x)^{0.05}`$ for large $`x`$. In particular,
a discarded prime is always below $`W`$. No descendant of an
auxiliary label below $`W`$ can rise above $`W`$, since $`W>3`$.
All labels above $`W`$ therefore survive and no other such label
can come from $`b_j`$. This proves the last two assertions.
