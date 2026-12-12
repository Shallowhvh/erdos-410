# A prime sixth power occurs infinitely often in every orbit

**Theorem.** For every $`n\ge2`$ and $`a_0=n,\ a_{j+1}=\sigma(a_j)`$,
there are infinitely many $`j`$ such that $`p^6\mid a_j`$ for
some prime $`p`$. The prime may depend on $`j`$.

There is a stronger local statement whenever one of a specified finite
set of primes occurs. Use the 317 primes $`P`$ in the weights table of
[smallcap.json](../checks/smallcap.json), including $`2,3,5`$. For every $`j`$,
```math
 (\exists\,p\in P:\ p\mid a_j)\quad\Longrightarrow\quad
 \exists\,0\le i\le160808,\ q\in P:\ q^6\mid a_{j+i}.             \tag{1}
```
No bounds are imposed on the other prime powers along the segment.
In particular, the number of times some member of $`P`$ is present
in a prefix of length $`k`$ is at most 160809 times the number of
times some member has exponent at least 6 in that prefix, plus 160808.
Use (1) on all but the final 160808 times and count the possible
preimages of each selected time.

The proof combines an exact finite computation with the unbounded-prime
argument of [fixed-exponents.md](fixed-exponents.md). The computation
alone does not prove the theorem, since arbitrarily large integers
can avoid all 317 primes.

## Certificate

The rows in the weights table have the form
```math
              [p,A_p,[[q,B_{p,q}],\ldots]] .
```
All weights are nonnegative integers. Unlisted edge weights are zero.
Write $`B_q=\sum_{p\in P} B_{p,q}`$. Define
```math
 V(a)=\sum_{q\in P,\ q\mid a}\big(A_q v_q(a)+B_q\big).
```
The coefficient on presence is important. In particular $`V`$
is generally not completely additive, so the rigidity result in
[potentials.md](potentials.md) does not apply.

For $`p\in P,\ 1\le e\le5`$, set $`c_q=v_q(1+p+\cdots+p^e)`$.
The certificate verifies the following disjunction on **every**
such pair:
```math
 \begin{split}
 &c_q>5\text{ for some }q\in P,\qquad\text{or}\\
 &\sum_{q\in P:\,c_q>0}(A_q c_q+B_{p,q})\ \ge\ A_p e+B_p+2 .
 \end{split}                                                       \tag{2}
```
Also $`\sum_{p\in P}(5A_p+B_p)=321615`$.

For example, the extra weights let us charge 113 for a factor of 3
coming from a power of 2, and 428 for a factor of 7 from that
source. At $`2^5`$ the sum is $`63=3^2\cdot7`$.
The left side in the second line is
$`2\cdot490+113+759+428=2280`$, while $`A_2\cdot5+B_2=2275`$.

Run from this folder

```sh
python3 ../checks/check_smallcap.py
```

The [checker](../checks/check_smallcap.py) uses only the Python standard library.
It proves primality in increasing order using the factorizations of
$`p-1`$ and witnesses of order $`p-1`$ in the second table, starting at
2. It verifies the coefficients, recomputes the geometric sums as
integers, and takes full valuations at tracked primes by division.
The 1585 cases give 1547 inequalities with minimum difference 2
and 38 overflows. There are 332 positive edge weights.
The table was found using linear programming and expanding the set of
prime divisors tracked. No correctness of a solver or of a floating-point
approximation is needed.

## From the certificate to the orbit

Suppose two consecutive terms have no exponents above 5 on $`P`$.
The overflow case of (2) cannot hold at any $`p^e\Vert a_j`$
with $`p\in P`$, since its full divisor sum divides $`a_{j+1}`$.
Sum the other inequalities over these inputs. For each output $`q`$
the linear terms cost at most $`A_q v_q(a_{j+1})`$ by
multiplicativity. The sum of the extra weights from different
sources is at most $`B_q`$, charged only if $`q\mid a_{j+1}`$.
Thus
```math
                V(a_{j+1})\ge V(a_j)+2\#\{p\in P:p\mid a_j\}.
```
Starting from any hit, if no overflow occurs, the next value is
strictly positive and hence there is another hit. After 160808
steps this would give a value at least 321616, exceeding the verified
maximum. This proves (1).

If the theorem were false, eventually **all** prime exponents would
be at most 5. By (1) every term from then on would be coprime to 30.
An odd number with odd divisor sum is a square, so each positive
exponent would be 2 or 4. A prime $`q`$ dividing the next term
must divide $`1+p+\cdots+p^{l-1}`$ for some $`l=3`$ or $`5`$.
Here $`q\ne l`$, so $`p`$ has multiplicative order $`l`$ modulo $`q`$.
Thus $`q\equiv1\bmod l`$. At **any** occurrence of $`q`$ in the
tail, exponent $`l-1`$ would force $`l`$ in the next term. Each prime
occurring from one further step onward therefore has a fixed exponent
whenever present.

### The first appearance argument

Here is a short elementary proof that a tail of this last kind is
impossible. Reindex it starting at 0. Let $`S_t`$ be the primes
that occur strictly before time $`t`$, and $`F_t`$ those that first
occur at $`t`$. Write $`u_t=\prod_{p\in F_t}p^{v_p(a_t)}`$.
The full output of each old prime has appeared before or at time
$`t`$, since its exponent was the same at an earlier occurrence.
Hence
```math
 u_{t+1}\mid\prod_{p\in F_t}\sigma(p^{v_p(a_t)}),\qquad
 u_t\le a_0\prod_{p\in S_t}\frac p{p-1}.
```
The second relation follows from the first by induction. Induct now
that all primes in $`S_t`$ are at most $`a_0`$. If true up to $`t`$,
the product is at most $`\prod_{m=2}^{a_0}m/(m-1)=a_0`$.
Each new prime $`q`$ satisfies $`q^2\le u_t\le a_0^2`$.
Thus the finite set of possible primes with their fixed exponents
bounds the entire tail, contradicting strict increase. A generalization
to varying exponents is in [fixed-exponents.md](fixed-exponents.md).

### Formal verification

Run `../verify.sh sixth` from this directory.
The script checks the JSON independently, compares its generated Lean
table and builds the five files for this theorem in a temporary directory. [Sixth.lean](../formal/Sixth.lean)
proves the entire theorem with the statement
```math
 \forall N,\ \exists t\ge N,\ \exists p\text{ prime},\quad p^6\mid a_t .
```
[Smallcap.lean](../formal/Smallcap.lean) proves the general deadline argument,
[SmallcapVerify.lean](../formal/SmallcapVerify.lean) verifies primality and the
use of partial sums, and [SmallcapData.lean](../formal/SmallcapData.lean) proves
the finite table inequalities by kernel computation. Its named
corollary uses only inputs from $`2,3,5`$ and leaves the output prime
unspecified. [Deterministic.lean](../formal/Deterministic.lean) proves the
order argument and the first appearance bound. The axiom report
for the final theorem lists only `propext`, `Classical.choice` and `Quot.sound`.

This is an exponent result. The contribution of a high exponent at
one prime $`p`$ to $`\log(\sigma(a)/a)`$ is still at most
$`\log(p/(p-1))`$. The theorem does not force the reciprocal sum of
the participating primes to grow.
