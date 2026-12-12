# Uniformly bounded windows of power-rough iterates

**Research draft.** This strengthens the main sparsity assertion
of [superpolynomial.md](superpolynomial.md) to a statement about
**individual** windows. It is still on a power scale in the size
of the integers, well below the goal of Erdős #410.

**Theorem.** For every positive integer $`E`$ and $`0<\delta<1`$
there exist $`L,X_0`$ such that for $`X\ge X_0`$ the following
is impossible. There are $`L`$ consecutive iterates greater than
1 and at most $`X`$, with at most $`E`$ prime factors counted
with multiplicity at each time, and **just the last term** has
all its prime factors greater than $`X^\delta`$.

In particular for each $`\delta>0`$ there is a fixed upper bound
on the length of **any** window below $`X`$ with every prime factor
of every term greater than $`X^\delta`$. Use $`E=\lceil1/\delta\rceil`$.
The assertion is vacuous for $`\delta\ge1`$.

The consequence $`a_k>k^B`$ uniformly in the start for all sufficiently
large $`k`$, for each fixed $`B`$, is given at the end.
The argument here uses [local-degree.md](local-degree.md),
[pairing.md](pairing.md), [series.md](series.md) and
[linear-paths.md](linear-paths.md). The use of integral points
on curves and of resolution of singularities is confined to the
first two of these files.

## 1. A tower of inverse branches

Suppose the theorem is false. Take windows of length tending to
infinity with $`X\to\infty`$ for the fixed $`E,\delta`$.
For each fixed number of steps from the last term, all primes
there are at least some positive power of $`X`$. Indeed, if all
output primes exceed $`X^\gamma`$, then each input prime power
$`p^e`$ has $`X^\gamma<F_e(p)\le(E+1)p^E`$, whence
$`p\ge X^{\gamma/(2E)}`$ for large $`X`$. By diagonal selection
we may truncate the windows at the beginning to keep lengths
tending to infinity with all primes larger than 3. An odd number
with odd divisor sum is a square by the geometric sum at each
prime. Drop the last term to retain only odd squares. The new
last primes are at least $`X^{\delta/(2E)}`$.

Index the lists **backward** from the new last term, using ordered
distinct primes $`p_{t,i}`$ and their positive even exponents $`e_{t,i}`$.
Write $`F_e(x)=1+x+\cdots+x^e`$. Multiplicativity gives the equations
```math
 F_{e_{t,i}}(p_{t,i})=\prod_j p_{t-1,j}^{c_{t,ij}},
 \qquad \sum_i c_{t,ij}=e_{t-1,j},\qquad c_{t,ij}\ge0.          \tag{1}
```
Here $`c_{t,ij}`$ is the valuation of the indicated prime in the
individual sum on the left. In particular every row is nonzero.
Each finite initial word of lengths, exponents and matrices ranges
over a fixed finite set. By taking a diagonal subsequence we can
make each word eventually constant. Then pass to a diagonal
subsequence on which every polynomial over $`\mathbb Q`$ in finitely
many slots is either eventually zero or eventually nonzero. This
uses just the countability of the list of polynomial tests, taking
an infinite subsequence for each successive decision. Each finite
collection of identities thus obtained holds on all sufficiently
late actual samples.

Form the fields $`K_t`$ of [local-degree.md](local-degree.md).
For all sufficiently large fixed $`t`$, the complete list of
conjugate tuples over $`K_{t-1}`$ has the description of that lemma.
On actual samples it is given by a group $`H_t`$ of leading phases
and is Galois-invariant over $`\mathbb Q`$. We also have
$`\prod_i\zeta_i^{e_{t,i}/2}=1`$ on $`H_t`$, since (1) has even
exponents on both sides. At each fixed $`t`$, all primes of that list lie in
$`[X^{\delta_t},X]`$ eventually for some fixed $`\delta_t>0`$.
By Section 4 of [pairing.md](pairing.md)
the only coordinates that can change are those with $`e_{t,i}=2`$.
For such a coordinate, the two roots of
$`F_2(Z)=F_2(p_{t,i})`$ are $`p_{t,i}`$ and $`-1-p_{t,i}`$.
Thus **every** image of every entry through $`t`$ in these
embeddings evaluates to an integer at sufficiently late samples.

Suppose some such coordinate $`j`$ changes. Since $`p_{t,j}`$
is a prime other than 3 and the word includes the transition to
time $`t-1`$, necessarily $`p_{t,j}\equiv2\bmod3`$. Otherwise
$`3\mid F_2(p_{t,j})`$, impossible. Choose a row $`i`$ of the
next reverse edge with $`c_{t+1,ij}>0`$, possible by the column
sum in (1). Then $`e_{t+1,i}\ne 2`$, as every prime other than 3
dividing $`F_2(p)`$ is $`1\bmod 3`$ by the order of $`p`$ there.
So $`e_{t+1,i}\ge4`$.

Apply the conclusion on unchanged coordinates also at $`t+1`$.
It gives $`p_{t+1,i}\in K_t`$, since its image under every
embedding over $`K_t`$ is the same and the characteristic is zero.
Take an embedding of $`K_t`$ over $`K_{t-1}`$ that changes coordinate
$`j`$. In (1) at $`t+1`$, evaluate the image of this equality on
late samples. The left argument is rational: write $`p_{t+1,i}`$
as a rational function over $`\mathbb Q`$ of entries through $`t`$
and use the integer images just proved. Denominators stay nonzero
eventually, for example by taking the nonzero field norm of each
denominator down to $`K_{t-1}`$. The right side is an even integer,
since the image of $`p_{t,j}`$ is $`-1-p_{t,j}`$.
The left argument must itself be an integer by its monic polynomial
with integer coefficients. But $`F_e(x)`$ is odd at **every**
integer $`x`$ for even $`e`$, a contradiction.

It follows that for all sufficiently large $`t`$, $`H_t`$ is
trivial and $`K_t=K_{t-1}`$. By the dimension estimate in the
local-degree lemma, all entries of this infinite word now lie
in a single finite-dimensional space $`V`$ over $`\mathbb Q`$.
Take $`V`$ to be their span.

## 2. A common algebraic arc

We explain carefully how to turn this conclusion into the Laurent
series data needed below. A relation in $`V`$ is an identity on
all sufficiently late samples, with the threshold allowed to
depend on the relation. In the terminal chart of the local-degree
proof it is also an identity of the positive analytic branches,
which are defined for each finite word as the fast coordinates
approach 0. We retain all the notation of that chart, in particular
the fast coordinates $`x`$, the other coordinates $`v`$, and
$`y_j=x^{-a_j} U_j(x,v)`$ with $`a_j\ne0`$.

Choose a basis of $`V`$ consisting of some of the entries. They are
linearly independent over $`\mathbb R`$ as analytic functions on
the small connected positive coordinate sector. Indeed their
evaluation vectors on sufficiently late samples, which are rational,
span the whole real coordinate space. Otherwise rational linear
algebra would give a nonzero rational relation on that entire tail,
contradicting the choice of basis. Real analytic continuation gives
the same independence on each smaller open box in the sector.

We can restrict all entries to **one** analytic arc with an algebraic
parametrization of the chart coordinates, along which their basis
remains linearly independent over $`\mathbb R`$. In detail, center
the $`v`$-coordinates at rational values $`v^*`$ near the original
center with all slow boundary coordinates positive. Begin with the
arc $`x_i=z,\ v=v^*`$, on $`0<z<z_0`$ for small $`z_0`$.
Take as many distinct parameter values in this interval as the
basis dimension. The images at them can be perturbed arbitrarily
little inside the positive chart to make the matrix of basis
values nonsingular. For each successive row this follows since the
evaluation vectors from its open box span the full space. By openness
we can take the parameter values and the perturbed chart coordinates
rational. Use polynomial interpolation of the changes in $`x_i/z`$
and in $`v`$, fixing zero change at $`z=0`$. The changes can be made
uniformly small on $`[0,z_0]`$ since the interpolation nodes are fixed.
Thus the perturbed arc has positive $`x_i`$ on $`0<z\le z_0`$,
positive slow boundary coordinates, and remains in the chart of
definition for the basis. The nonsingular matrix and real analytic
continuation on this interval give the claimed independence of germs.

The chart coordinates are algebraic local parameters in the sense
that the map to affine space they define is étale near the center.
At the point with coordinates $`(0,v^*)`$ the remaining coordinates
are algebraic numbers, since the fiber is zero-dimensional there.
Consequently the Laurent expansions of $`y_j`$ on this arc have
algebraic coefficients in a finite number field and positive leading
terms of strictly positive pole order. For instance, take Taylor
coefficients of the units in the coordinate chart by differentiating
on the smooth variety, at this algebraic point. The leading terms
and all coefficients after any fixed finite number of inverse
steps are again in a number field, with only finitely many fractional
power denominators, by the expansions (6) of the local-degree proof.
Every entry is defined for all sufficiently small $`z>0`$ for that
entry, grows to positive infinity, and has a convergent series with
positive leading coefficient. All the rational linear relations
expressing entries in the basis hold as germs on this arc. They are
identities on the regions of definition near the boundary as proved
in the local-degree lemma.

Since we need only finitely many basis series, we may clear their
fractional powers by a single substitution $`z\mapsto z^N`$ and
take **one number field** containing all their coefficients.
All entries now have ordinary Laurent series with coefficients in
that field. They have positive integer pole orders bounded above
by a fixed $`D`$, the largest pole order of a basis series.
No cancellation can create a higher pole. There is a fixed $`R\ge0`$
such that retaining coefficients of degrees $`-D,\ldots,R`$
is injective on the **real** span of the basis series. Indeed
the kernels of these truncations are descending subspaces of a
finite-dimensional space with zero intersection.

For each finite part of the word, take any sufficiently late sample.
Evaluating the basis at this sample gives a single real-linear
functional on the real span of its truncated vectors, by independence.
It gives all the actual prime values of that finite part because
the finitely many rational linear relations hold at the sample.
Extend it linearly to the full coefficient space. Thus the Laurent
series and the common positive readouts satisfy the very same
equations (1). This does not require the sample to lie on the arc.


## 3. Finitely many leading coefficients

Write $`d_{t,i}`$ for the pole orders and $`b_{t,i}>0`$
for the leading coefficients after the common substitution. From
(1) we get
```math
 e_{t,i}d_{t,i}=\sum_j c_{t,ij}d_{t-1,j},\qquad
 b_{t,i}^{e_{t,i}}=\prod_j b_{t-1,j}^{c_{t,ij}}.
```
In fact $`b_{t,i}=\prod_j b_{0,j}^{\lambda_{t,i,j}}`$
with the positive rational powers of (5) in the local-degree proof.
All $`\lambda`$'s are nonnegative of sum at most $`E`$.
The absolute logarithmic heights are therefore at most
$`E\max_j h(b_{0,j})`$, by subadditivity and homogeneity of height.
Since the number field is fixed, [Northcott's theorem](https://esaga.uni-due.de/f/lukas.pottmeyer/DioApp.pdf#page=56)
gives only finitely many possible leading coefficients.

We now have precisely the hypotheses of [series.md](series.md) on
arbitrarily long parts of the word, with all bounds fixed. That
lemma, using [linear-paths.md](linear-paths.md), makes this impossible.
This completes the proof.

## 4. Uniform block growth

Fix any $`\alpha>0`$, use $`\delta<\min(1,\alpha)`$ in the theorem,
and start at any sufficiently large $`A`$. If
$`\sigma^L(A)< A(1+A^{-\alpha})`$, all the first $`L`$ inputs are
at most $`2A`$. A prime $`p\le(2A)^\delta`$ in any of them would
force a ratio at least $`1+1/p>1+A^{-\alpha}`$, impossible.
This contradicts the theorem with $`X=2A`$. Thus
```math
              \sigma^L(A)\ge A(1+A^{-\alpha}).
```
For instance, for $`0<\alpha\le1`$, concavity on $`[1,2]`$
gives $`(1+u)^\alpha\ge 1+(2^\alpha-1)u`$ for $`0\le u\le1`$.
Hence $`a_{j+L}^{\alpha}-a_j^\alpha\ge 2^\alpha-1`$ whenever
$`a_j`$ is sufficiently large. The cutoff is reached after a
uniform number of steps since $`a_j\ge j+2`$. Summing over
completed blocks and using monotonicity for the unfinished block
gives $`a_k\gg_\alpha k^{1/\alpha}`$. Taking $`1/\alpha>B`$
proves $`a_k>k^B`$ for all sufficiently large $`k`$, uniformly in
the initial $`n\ge2`$.

No bound here is uniform as $`\delta\downarrow0`$. The theorem
still permits a bounded exponential rate. It supplies no bound
of the required size on the total log gain over lengths comparable
to the logarithm of the starting integer.
