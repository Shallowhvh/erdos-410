# Prescribing exponent residues at all times of a finite block

Use $`a_0=n,\ a_{t+1}=\sigma(a_t)`$ and $`R(n)=\sigma(n)/n`$.
All primes below a prescribed cutoff can be included in the set $`S`$
below. The starting value is allowed to vary.

**Theorem.** Fix $`b\ge1,\ H\ge2,\ M\ge2,\ L\ge1,\ W\ge1`$
integers and $`S`$ a finite nonempty set of primes. Prescribe arbitrary
residues $`c_{t,r}\bmod M`$ for $`2\le t\le H,\ r\in S`$.
There is $`N_0=N_0(H,M,L,S)`$ such that for **each fixed** $`N\ge N_0`$
and all sufficiently large $`x`$ there are distinct primes
$`p_i\in(x/2,x]`$, $`1\le i\le N`$, for which
```math
 \begin{gathered}
   n=b\prod_{i=1}^N p_i,\qquad
   v_r(a_t)\ge L,\quad v_r(a_t)\equiv c_{t,r}\pmod M
                       \quad(2\le t\le H,\ r\in S),\\
   p_i\equiv1\bmod W,\quad v_2(p_i+1)=1,\quad
        r\nmid p_i+1\quad\text{for odd primes }r\le\log\log x .
 \end{gathered} \tag{1}
```
Moreover $`R(n)=R(b)+o(1)`$ and, with $`u=v_2(\sigma(b))`$,
```math
       R(a_1)=R(\sigma(b))
                  \frac{1-2^{-u-N-1}}{1-2^{-u-1}}+o(1).          \tag{2}
```
Thus all finite valuations of $`b`$ and the odd-prime valuations
of $`\sigma(b)`$ on any fixed set are preserved at times 0 and 1
for large $`x`$. The valuation at 2 at time 1 increases by $`N`$.

In particular one may prescribe *positive lower bounds and residues*
at **every** time $`0,\ldots,H`$ on $`S`$, without (2) being
prescribed in advance. Choose the powers of the primes in $`S`$
in $`b`$ for the first time. For each odd $`r\in S`$, multiply
$`b`$ by a fresh prime $`w_r`$ whose $`w_r+1`$ gives any needed
increase at $`r`$ at time 1, and none at other odd primes of
$`S`$. Take $`w_r\equiv1\bmod 4`$, impose the exact positive
valuation $`j`$ by $`w_r\equiv r^j-1\bmod r^{j+1}`$, and use
1 modulo the other odd primes of $`S`$. We can take $`j\ge1`$
in any required residue class, as large as needed.
Apply CRT and Dirichlet's theorem. Finally choose $`N`$ in
the desired residue class for 2 at time 1, if needed.
Another consequence with $`b=1`$, by diagonal selection, is
```math
      R(n)\to1,\quad R(a_1)\to2,\quad
                     \min_{2\le t\le H}R(a_t)\to\infty
```
for arbitrarily growing prescribed finite lengths $`H`$,
even requiring $`v_r(a_t)+1`$ to avoid all small prime divisors
at a growing list of primes from time 2 through $`H`$. For
example require $`v_r(a_t)\equiv0`$ modulo a growing primorial
and use the product of $`1+1/r`$ on the prescribed set.

The proof builds many choices of initial primes with a common
part of their later factorizations. We use selectivity at one
time before the prescribed time. The number of choices remaining
for *later* times permits discarding ones inconsistent with the
actual factors from earlier decisions. The proof does not use
a prime tuple conjecture.

## 1. A collection of primes with a common last child

Hereafter $`y=\log\log x,\ Z=\exp(y^3)`$, and constants in
intermediate estimates may depend on any fixed data including
$`N`$. Fix $`2\le t\le H`$ and an integer $`k\ge2`$. Form the
auxiliary list of [large-labels.md](large-labels.md) starting
from a single prime $`p\in(x/2,x]`$, through level $`t-1`$.
It replaces each prime label $`w`$ by the factors of $`w+1`$
with multiplicity. The root has level 0. For now this is
only a list of integers, not an assertion about actual iterates.

We claim there are at least $`x^{c_t}`$ distinct primes $`q`$
for some $`c_t>0`$ such that each has a group of $`k`$ ordered
root primes with these properties.

* Each root $`p`$ satisfies the last line of (1), and
  $`\Omega(p+1)\ll y`$. All its lists have length $`\le y^{3H}`$.
* At each level the labels above $`Z`$ in the $`k`$ lists
  together are distinct, with one exception. The prime $`q>Z`$
  appears exactly once per list at level $`t-1`$.
* We have
```math
       q\equiv1\bmod r\quad(2<r\in S),\qquad v_2(q+1)=M.          \tag{3}
```

To see this use bands $`(X_j/2,X_j]`$ with $`X_j=x^{5^{-j}}`$
for $`0\le j\le t-1`$, and put $`Q=X_{t-1}`$.
Start with all primes $`q`$ in the last band satisfying (3),
at least a constant times $`Q/\log x`$ by the prime number
theorem in a fixed reduced progression. A link from band $`j`$
to band $`j+1`$ means that the lower prime $`w`$ divides
the upper prime plus one. Require the top prime also to be
$`1\bmod D`$, $`D=4W\prod_{r\le y} r`$. This modulus is at most
$`(\log x)^{C_1}`$ by the prime number theorem. Here and
throughout such products run over primes.

For all but $`O_A(X_{j+1}/(\log x)^A)`$ primes $`w`$
in band $`j+1`$, there are
```math
            \gg X_j/(X_{j+1}\varphi(D_j)\log x)
```
choices in band $`j`$ linked to $`w`$, where $`D_0=D`$
and $`D_j=1`$ for $`j>0`$. Indeed use
[Bombieri–Vinogradov](spikes.md) at $`X_j`$ for the moduli
$`D_j w\le X_j^{1/4}`$, with the compatible reduced classes
indicated. The exponent in the error estimate may be increased
to absorb $`C_1`$ and any desired $`A`$.
Every prime in band $`j`$ has $`O_H(1)`$ children in band
$`j+1`$ by size. Inducting up through the fixed number of
bands gives at least $`x/(\log x)^{C_2}`$ distinct usable
root primes for some fixed $`C_2`$. Record one path per root.

Discard roots with excessive list lengths or repeated labels
above $`Z`$ at a single level, using Sections 2–3 of
[large-labels.md](large-labels.md) with error
$`O_A(x/(\log x)^A)`$. Also discard $`\Omega(p+1)>C_3 y`$
for a sufficiently large constant $`C_3`$, using the same
moment with base $`3/2`$, with error
$`o(x/(\log x)^{C_2})`$. We retain at least
$`x/(2(\log x)^{C_2})`$ roots.
For any given last label $`q`$, the number of recorded roots
ending there is $`\ll_H x(C\log x)^H/Q`$ by the upward sum
in Section 1 of that note. Remove the $`q`$'s having fewer
than $`x/(Q(\log x)^{C_2+2})`$ roots each. In total these
remove at most $`x/(\log x)^{C_2+2}`$ roots. Thus at least
$`Q/(\log x)^{C_4}`$ distinct last labels remain.

For each such $`q`$ choose the $`k`$ roots successively.
Suppose we must avoid a previously used large label $`w>Z`$
at some level $`j<t`$, other than the required pair
$`(t-1,q)`$. If this occurrence would be on the recorded
path, then $`j\le t-2`$ and $`w\ge Q^5/2`$. At most
$`O_H(x(C\log x)^H/Q^5)`$ roots contain that label there.
Otherwise the paths to $`q`$ and $`w`$ split, and the number
of such roots is at most
```math
                          O_H(x(C\log x)^{3H}/(Qw)).
```
Indeed sum reciprocals of ancestors upward from both endpoints
to the children of the split vertex. At that vertex the product
of the two child primes divides its label plus one, so the
cost there is at most $`C\log x`$ divided by that product,
as in Section 3 of [large-labels.md](large-labels.md). Continue
up to the root and multiply by $`x`$. The possible split
levels are bounded. Even repeating both bounds over the
$`O_{H,k}(y^{3H})`$ previously used labels excludes
$`o(x/(Q(\log x)^{C_2+2}))`$ roots. This proves the claim.

## 2. Separating a fixed part of the factorizations

Each group now consists of $`k`$ lists at each of $`t`$ levels.
Keep track of positions $`i=1,\ldots,k`$ within a group.
First make the products of labels at most $`Z`$ fixed at
every position and level by pigeonholing. Their logs are at
most $`y^{3H+3}`$, so this costs a factor $`\exp(y^{O_{H,k}(1)})`$.
This is $`x^{o(1)}`$. Use as the set attached to a group all
pairs $`(j,w)`$ where $`w>Z`$ is a label at level $`j`$,
ignoring multiplicities. Each set has size at most
$`d=kt\lceil y^{3H}\rceil`$. There are still at least
$`x^{c_t/2}`$ **distinct sets** for large $`x`$, after reducing
$`c_t`$ if necessary. A given set can occur for at most $`d`$
last labels $`q`$, and we took just one group per $`q`$.

We recall the elementary sunflower argument. More than
$`d!(s-1)^d`$ distinct sets of size $`d`$ contain $`s`$ whose
pairwise intersections are a common set. Either there are
$`s`$ disjoint sets or the union of a maximal disjoint collection
has size at most $`d(s-1)`$ and meets every set. Some element
is in more than $`(d-1)!(s-1)^{d-1}`$ sets. Remove that element
and induct, with the empty-set case vacuous. Pigeonhole the
size first for sets of size at most $`d`$.
We may take $`s=\lceil e^{d^2}(\log x)^{10}\rceil`$, since
the log of the required bound is $`y^{O_{H,k}(1)}=o(\log x)`$.
Delete the at most $`d`$ groups whose distinguished pair
$`(t-1,q)`$ lies in the common intersection. Each remaining
common pair occurs in just one position in a group. Pigeonhole
these positions, losing a factor at most $`k^d`$.
There are still at least $`(\log x)^6`$ groups.

For a group $`g`$ let $`D_{i,j}(g)`$ contain the labels above
$`Z`$ at position $`i`$, level $`j`$, outside the common
intersection, and use $`P_{i,j}(g)`$ for their product.
The following properties are important.

* At a fixed level these sets are disjoint for distinct groups.
  Within a group the only overlap is $`q_g`$ at the last level,
  across the $`k`$ positions.
* For each $`i`$ the root belongs to $`D_{i,0}(g)`$. Otherwise
  it would be common and so its entire list at every subsequent
  level would be common, including its distinguished last label.
* For each $`i`$ and $`0\le j<t-1`$ there is a **fixed** integer
  $`B_{i,j+1}\ge1`$, independent of $`g`$, with
```math
      \prod_{w\in D_{i,j}(g)}(w+1)=B_{i,j+1}P_{i,j+1}(g).         \tag{4}
```
  In fact the full auxiliary product at $`(i,j)`$ is
  $`C_{i,j}P_{i,j}(g)`$ with fixed complementary list of
  product $`C_{i,j}`$. Every child of that fixed list appears
  in the same position in all groups. It is small or common,
  so its entire multiplicity is in the fixed complementary
  list at $`j+1`$. Divide the latter product by the product
  of the successors of the fixed list at $`j`$. This gives the
  integer $`B_{i,j+1}`$ and (4), including if a small label
  is repeated.

The identity (4) is per position. Thus one may choose different
groups independently at different positions and still use
the same $`B_{i,j+1}`$.

## 3. One time and its residue choices

For a given time $`t`$ we use several blocks. A block of size
$`k`$ uses its own family from Section 2 and $`k`$ root primes.
The numbers of blocks needed are specified below. At level
$`t-1`$, choose a group $`g`$ and $`k`$ other pairwise different
groups $`g_i`$ of that family. For a bit vector $`z`$ use
position $`i`$ of $`g`$ if $`z_i=1`$ and position $`i`$ of
$`g_i`$ otherwise. In the large labels of this block at level
$`t-1`$, $`q_g`$ has exponent $`l=\sum z_i`$, possibly zero.
Every other selected label has exponent one. When these factors
are coprime to the rest of the actual input at level $`t-1`$,
the contribution to the valuation vector of $`a_t`$, modulo
$`M`$, in $`G=(\mathbb Z/M\mathbb Z)^S`$ has the form
```math
   A(z)=\left(v_r(1+q_g+\cdots+q_g^{\,l})\right)_{r\in S}
                          +a+\sum_i z_i b_i                      \tag{5}
```
for arbitrary $`a,b_i\in G`$. This follows directly by adding
the contributions of the other labels, including $`q_{g_i}`$
on the zero choice. For $`l=0`$ the geometric sum is 1.

Use sizes $`k=r-1`$ for odd $`r\in S`$, and $`k=3`$ for
$`2\in S`$. By (3) and lifting the exponent, for odd $`r`$
the first term has coordinate $`v_r(l+1)`$, and for 2 it is
zero when $`l`$ is even and $`M+v_2(l+1)-1`$ when $`l`$
is odd. The mixed difference
```math
           u_k=\sum_{z\in\{0,1\}^k}(-1)^{k-\sum z_i}A(z)
```
kills the affine terms since $`k\ge2`$. In order of increasing
block size, the vectors $`u_k`$ are triangular with diagonal 1.
Indeed in its own size a coordinate is zero modulo $`M`$
except at $`l=k`$, where it is 1. A coordinate of later
size is zero throughout. In particular $`v_2(q_g+1)=M`$
gives zero modulo $`M`$ at $`l=1`$. This proves generation of
$`G`$, also for composite $`M`$.

For each size use $`L`$ blocks with all bits one, providing
actual valuations at least $`L`$ for its associated coordinate.
Also use $`2^k M|G|^k`$ blocks of that size. Subtract the value
at zero in each block, accounting for all zero-choice contributions
in the fixed vector to be corrected. At least $`2^k M`$ of
these blocks have the same list of $`b_i`$, hence the same
function $`A(z)-A(0)`$. Any multiple of $`u_k`$ can be made
with them by using each bit pattern as many times as its mixed
difference coefficient times the multiplier reduced modulo $`M`$
to $`\{0,\ldots,M-1\}`$. Set all other bits to zero.
This yields any desired correction while keeping all lower bounds,
as the integer contributions from all blocks are nonnegative.
It is the argument of [programming.md](programming.md) allowing
nonzero constant terms.

## 4. Compatibility through all times

Take the specified blocks for every $`2\le t\le H`$.
The sum of their sizes is $`N_0`$. First use the families of
Section 2 for each of these finitely many blocks. Thin them
to $`\lceil(\log x)^2\rceil`$ groups per block such that the
sets of noncommon pairs $`(j,w)`$ are disjoint **across all
groups of different blocks**. Indeed, when choosing for
another block, a used pair excludes at most one candidate
group, and there are $`O((\log x)^2 y^{3H})`$ used pairs
with constants depending on the fixed data. The original
supply is sufficient even if the same family was used more
than once.

If $`N>N_0`$, take $`N-N_0`$ additional distinct primes in
$`(x/2,x]`$ satisfying the top progression and the same
$`\Omega(p+1)`$ bound. The supply in Section 1 suffices.
Include them with $`b`$ in a fixed initial integer $`b_0`$.
We describe choices in increasing order of $`t`$, without
assuming any congruences on the later factorizations of the
already fixed parts.

At level $`j`$, unresolved blocks have designated times $`t>j`$.
We have an identity for all their still available choices,
```math
              a_j=b_j\prod_{\rm unresolved\ blocks}
                                    \prod_i P_{i,j}(g_i'),       \tag{6}
```
where $`g_i'`$ denotes the group used at that position. The
factor $`b_j`$ is a fixed positive integer determined by
previous decisions and (4). At level 0 this is the definition
of $`n`$. Before using (6), in each unresolved block delete
every group with a noncommon label at level $`j`$ dividing
$`b_j`$. The number of such groups is $`O(\log x)`$.
Indeed each prime removes at most one group per family, and
$`\log b_j\ll_{N,H,b}\log x`$. This size bound follows from
(6) for any still available choices and
$`\sigma(u)\le u^2`$, starting at $`n\le b x^N`$.
The identity is a product identity before deletion, so this
size argument does not require prior coprimality at level $`j`$.
Across the fixed number of levels this leaves enough groups
for every choice in Section 3.

After deletion, multiplicativity applies across $`b_j`$ and
all blocks. The blocks with $`t=j+1`$ are ready for (5).
In all other unresolved blocks there is no shared label yet,
so the contribution to the next integer is given by (4).
All the variable factors $`P_{i,j+1}(g_i')`$ are supported
above $`Z>\max S`$. Their valuations at the targets are zero,
even when they share a factor with some other output.
Thus the contributions at the targets from $`\sigma(b_j)`$
and the $`B_{i,j+1}`$'s of the continuing blocks are fixed.
Use (5) to make the full required correction at time $`j+1`$
if $`j+1\ge2`$, then resolve these blocks permanently.
Put their actual output together with $`\sigma(b_j)`$ and
the fixed $`B_{i,j+1}`$'s into $`b_{j+1}`$.
This proves (6) at the next time. Future deletions do not
change earlier valuations, because every earlier identity
held for every combination then available. By induction (1)
holds for the actual iterates.

Finally $`R(n)=R(b)+o(1)`$ by primality and the fixed number
of new factors. Their first-image odd factors all exceed
$`y`$; there are $`O_N(y)`$ with multiplicity. The sum of
reciprocals of any such primes, without multiplicity, is
$`o(1)`$: use Mertens on $`(y,y(\log y)^2]`$ and the trivial
estimate $`O_N(1/(\log y)^2)`$ above it. The prime 2 gains
exactly $`N`$ copies, proving (2).

This construction allows high valuations in arbitrary residue
classes. It cannot prescribe that a valuation be zero or a
specific small positive integer at the later times. In particular
divisibility of the outputs from already selected primes cannot
be undone. The starting integer depends on every level of the
construction. No infinite orbit is obtained by passing to the
limit.
