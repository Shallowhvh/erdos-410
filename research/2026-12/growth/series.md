# A bound on chains of Laurent-series factorizations

This is the second algebraic lemma for [superpolynomial.md](superpolynomial.md).
It uses [linear-paths.md](linear-paths.md).

Fix bounds for the number of places at a time, their positive **even**
exponents and their positive integer pole orders. Fix a finite set of
nonzero complex numbers for the leading coefficients, and integers
$`D\ge1, R\ge0`$ with $`D`$ at least the bound on pole orders.

Suppose we have consecutive lists of formal Laurent series in $`z`$
with those data. At an edge let the earlier series be $`p_i`$ of
exponents $`e_i`$, pole orders $`d_i`$ and leading coefficients
$`\zeta_i`$, with the later series $`q_j`$ carrying $`f_j,h_j,\xi_j`$.
Suppose
```math
 F_{e_i}(p_i)=\prod_j q_j^{c_{ij}},\qquad
 \sum_i c_{ij}=f_j,\qquad c_{ij}\in\mathbb Z_{\ge0}.          \tag{1}
```
Every list is nonempty. As before $`F_e(x)=1+x+\cdots+x^e`$.
There must also exist one real-linear functional on the complex
coefficients of degrees $`-D,\ldots,R`$ of a series, common to
all places and times, which gives **positive real** numbers satisfying
the same equations (1). This functional is allowed to vary from chain
to chain.

**Lemma.** The length of every such chain is bounded in terms of the
fixed data only.

## From power series to linear maps

Comparing leading terms gives
```math
 e_i d_i=\sum_j c_{ij}h_j,\qquad
 \zeta_i^{e_i}=\prod_j\xi_j^{c_{ij}}.
```
Work backward as in the linear lemma. Define series with no constant
term by
```math
 q_j=\xi_j z^{-h_j}\exp(w_j/f_j),\qquad
 p_i=\zeta_i z^{-d_i}\exp(w'_i/e_i).
```
These definitions use just the formal log of a unit with constant 1.
With $`A_{ij}=c_{ij}/f_j`$, (1) gives
```math
 w'_i+\log\left(1+\sum_{b=1}^{e_i}\zeta_i^{-b}z^{bd_i}
                                  \exp(-b w'_i/e_i)\right)=(Aw)_i.
                                                                    \tag{2}
```
Keep coefficients through $`N=R+D`$. Give the real and imaginary parts
of a coefficient of $`z^n`$ weight $`n`$. At each $`n`$, (2) says
```math
 w'_n=A w_n+\text{polynomials of weight strictly below }n .
```
Indeed every term from the log contains an explicit positive power of
$`z`$, leaving weight at most $`n-1`$ for coefficients of $`w'`$.
Substituting the solutions from lower orders preserves this weight
bound by induction.

Use as state coordinates **all monomials of weight at most** $`N`$
in the real and imaginary parts, including the constant monomial.
On these coordinates each reverse edge acts linearly by substitution.
The formal description gives an actual trajectory of those maps by
using the monomial values. Computing any coefficient of a place from
$`-D`$ through $`R`$ is linear in the state coordinates by the
exponential expansions. Carry the coefficients of the common
real-linear functional as additional state coordinates on which
every transition is the identity. Each real readout is now a fixed
polynomial in the state, and on the given path these readouts are
positive and obey (1). We do not need to require that other vectors in
the ambient space are true monomial values.

## Labelling the pole orders

The total $`W=\sum_i e_i d_i`$ is constant along the chain. Introduce
$`W`$ distinguishable labels, partitioned at each time into sets of
sizes $`e_i d_i`$. Across an edge, arrange that the intersection
of block $`i`$ at the earlier time and block $`j`$ at the later time
has size $`c_{ij}h_j`$. This can be done successively, since these
numbers have exactly the required row and column sums. Include the
partition in the vertex data. The resulting graph, allowing every
choice consistent with (1) at the level of the leading terms and
labels, is finite. The number of choices for $`W`$ is bounded.

For a closed word, the product $`B`$ of the matrices $`A`$ has no
eigenvalue of modulus 1 other than 1, and none outside the unit disk.
In fact encode a vector $`x`$ at a vertex as the vector on the
$`W`$ labels that takes value $`x_i/(e_i d_i)`$ on block $`i`$.
This is an injective linear map. In that representation the transition
$`x'=Ax`$ averages the old label values inside each new block,
since
```math
 \frac{1}{e_i d_i}\sum_j c_{ij}h_j\frac{x_j}{f_j h_j}
    =\frac{(Ax)_i}{e_i d_i}.
```
Averaging on blocks is an orthogonal projection. A vector retaining its
Euclidean norm through a closed word must be fixed at every projection.
The encoding at the end is the original encoding, which proves the
eigenvalue claim, also for complex eigenvectors.

On ordering monomials by weight, the linear substitution for the whole
word is block triangular. On each weight its diagonal block substitutes
$`B`$ in the coefficient vectors of every order, separately on the real
and imaginary parts. No lower-weight term can contribute here. Each
eigenvalue of such a block is a product of eigenvalues of $`B`$,
as one sees by triangularizing $`B`$ over $`\mathbb C`$ in each
order. The constant block and the carried functional contribute only
1. This proves the required spectrum condition for every closed word.

All hypotheses of [the linear lemma](linear-paths.md) now hold, proving
the bound. The use of labels is important: without them the coordinate
ordering might have permuted the blocks around a closed word.
