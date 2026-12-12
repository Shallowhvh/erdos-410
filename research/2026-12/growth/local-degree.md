# Bounding global degrees by monomial expansions at a common end of a chain

This lemma is for [rough.md](rough.md). We include the proof to address
what happens if the terminal prime values themselves satisfy algebraic
relations. Treating all terminal coordinates as independent in the
presence of such relations would not suffice.

## Setup

The time variable $`t=0,1,\ldots`$ in this lemma runs **backward**.
Start with an infinite word of nonempty lists of bounded length,
with positive integer exponents $`e_{t,i}`$ of bounded sum $`E`$
at each time. Between lists use
```math
 F_{e_{t,i}}(p_{t,i})=\prod_j p_{t-1,j}^{c_{t,ij}},
 \qquad \sum_i c_{t,ij}=e_{t-1,j}\quad(t\ge1),                 \tag{1}
```
where $`F_e(x)=1+x+\cdots+x^e`$, with nonnegative integer entries
and no zero row. Exponents in this lemma need not be even.
The word is realized on a sequence of inputs with real parameters
$`X\to\infty`$: each **fixed** initial part holds eventually, and
its entries $`p_{t,i}`$ are positive integers. The entries at time
**zero only** lie in $`[X^\delta,X]`$, for fixed $`\delta>0`$.
For each fixed finite initial word, every entry grows at least
as some positive power of $`X`$, which may depend on the word.
Indeed from each later reverse row (1) one can use a single
positive incidence and $`F_e(p)\le(E+1)p^e`$, then induct.
Suppose also that every polynomial with rational coefficients in
any finite list of entries is either eventually zero or eventually
nonzero. These hypotheses allow
a diagonal subsequence, as explained in the application.

Consequently we can take the field $`K_t`$ generated over
$`\mathbb Q`$ by the entries through time $`t`$, identifying
sequences equal eventually. Indeed the polynomial ring of such
sequences has no zero divisors, and nonzero denominators are
eventually nonzero. Write $`D_t=[K_t:K_0]`$, finite by (1).
For each $`t\ge1`$, the tuple of new entries satisfies monic
polynomial equations over $`K_{t-1}`$.

**Lemma.** For every sufficiently large fixed $`t`$, there is a
subgroup $`H_t\le\prod_i\mu_{e_{t,i}}`$ such that the full list of
conjugate tuples of the entries of time $`t`$ over $`K_{t-1}`$
is given by the following branches at sufficiently late samples:
```math
 \left(z_{e_{t,i}}(\zeta_i F_{e_{t,i}}(p_{t,i})^{1/e_{t,i}})\right)_i
       \quad(\zeta\in H_t).                                   \tag{2}
```
Here $`z_e(W)=W-1/e+O(1/W)`$ solves $`F_e(z_e(W))=W^e`$
at infinity, and the indicated root before multiplying by
$`\zeta_i`$ is positive. Specifically the branches are analytic
representatives of **all** embeddings over $`K_{t-1}`$, have
distinct tuples, and (2) is Galois-invariant over $`\mathbb Q`$
on the samples. If the exponents on both sides of (1) are even,
```math
                 \prod_i\zeta_i^{e_{t,i}/2}=1
                       \qquad(\zeta\in H_t).                 \tag{3}
```
Also, if the tower $`K_t`$ stabilizes, **all** the entries lie in
a single finite-dimensional rational vector space.

## 1. Coordinates at the terminal variety

Put $`y_j=p_{0,j}`$, let $`r`$ be the number of such entries,
and write $`d=\operatorname{trdeg}_{\mathbb Q}K_0\ge1`$.
Take the irreducible variety with coordinates the $`1/y_j`$
defined by the ideal of all eventual identities over $`\mathbb Q`$.
The samples eventually lie on it, by finite generation of the ideal.
They eventually avoid each fixed proper closed subset defined over
$`\mathbb Q`$. Work on a projective closure, for instance in
$`(\mathbb P^1)^r`$.

Resolve the variety and the boundary over $`\mathbb Q`$ so that
the inverse image of the coordinate zeros and poles has support a
simple normal crossings divisor. We use
[Hironaka's log resolution theorem, Theorem 1.8.3](https://people.math.harvard.edu/~mpopa/271/Kodaira-posted.pdf#page=36).
One may first resolve the variety and then the divisor of the
product of the coordinates on the affine chart around the origin,
including the rest of the boundary in the projective construction.
Our samples lift uniquely on a fixed open where the map is an
isomorphism, hence eventually. By compactness pass to a subsequence
converging upstairs to a real point $`P`$ above the origin.

At $`P`$, choose local parameters defined over $`\mathbb Q`$,
using local equations of the smooth boundary components through
the point and completing their differentials to a basis by regular
functions. These give real analytic coordinates on a sufficiently
small neighborhood by the inverse function theorem. In this use of
simple normal crossings the components are smooth divisors over the
ground field. One can take the chart on a rational open containing
$`P`$: for a smooth divisor use a local generator of its ideal at
the underlying scheme point, then shrink. For the remaining
coordinates one can select from affine coordinates by the
differential rank condition. Only the boundary coordinates need
have value 0 at $`P`$.

Choose signs and a subsequence so all boundary coordinates are
positive on the samples near $`P`$. Each $`1/y_j`$ is a monomial
in them times a nonvanishing regular unit, by the boundary property
and regularity of $`1/y_j`$ here. The monomial has nonnegative
integer exponents. Each boundary coordinate being used can be
taken to occur in one of these monomials, by ignoring other
coordinates. Therefore its negative log divided by $`\log X`$
is bounded, by $`y_j\le X`$. Pass to a further subsequence on
which all these quotients converge. Write $`x=(x_1,\ldots,x_s)`$
for those boundary coordinates with positive limiting quotient,
called the fast coordinates below, and $`v`$ for all the other
local coordinates. Then
```math
 y_j=x^{-a_j} U_j(x,v),\qquad a_j\in\mathbb Z_{\ge0}^s,\quad
 u_j(v)=U_j(0,v).                                             \tag{4}
```
The factors $`U_j`$ are units times nonpositive powers of the
remaining slow boundary coordinates. In particular $`u_j>0`$ on
the local positive sector. Every $`a_j\ne0`$, since
$`y_j\ge X^\delta`$, so $`s\ge1`$.
For some $`\eta>0`$, every fast coordinate is at most $`X^{-\eta}`$.
The slow boundary coordinates and their reciprocals have magnitude
$`X^{o(1)}`$ on the samples. Each $`U_j/u_j`$ extends as a
nonvanishing analytic function to a neighborhood of $`P`$, since
the slow monomials cancel, and is 1 at $`x=0`$.

Let $`k`$ be the function field over $`\mathbb Q`$ of the component
of $`x=0`$ through $`P`$ in this chart. The intersection is smooth
there, so there is only one such component over $`\mathbb Q`$.
It has dimension $`d-s`$. Rational functions in $`k`$ are viewed
as germs in the $`v`$ variables, using the chosen real branch.
These germs give an embedding, since a real open chart of a smooth
point is Zariski dense in the irreducible component. In particular
$`u_j\in k^\times`$.

Taylor expansions of the unit factors in (4) in the fast variables
have coefficients in $`k`$. For details, the coordinate vector
fields are rational derivations over $`\mathbb Q`$, regular after
shrinking the chart where the differentials are a basis. Repeated
differentiation followed by restriction to $`x=0`$ gives the
coefficients. The powers of the slow coordinates are just carried
as elements of $`k`$.

## 2. The group of leading monomials

Use rational vectors $`\lambda_{t,i}`$ in $`r`$ coordinates,
starting at the unit coordinate vectors and determined by
```math
 e_{t,i}\lambda_{t,i}=\sum_j c_{t,ij}\lambda_{t-1,j}.           \tag{5}
```
They are nonnegative and nonzero. Since the weighted sum with
weights $`e_{t,i}`$ is constant, their 1-norms are bounded by $`E`$.
Write $`\Lambda_t`$ for the additive group they generate through
time $`t`$, containing $`\mathbb Z^r`$. Define
```math
 M_\lambda=x^{-\sum_j\lambda_j a_j}\prod_j u_j^{\lambda_j}
```
with the positive fractional powers on the positive sector.
Take their classes modulo $`x^{\mathbb Z^s} k^\times`$.
Let $`G_t`$ be the finite abelian group of classes from
$`\Lambda_t`$, and put $`B_t=|G_t|`$. In particular $`B_0=1`$.

For each fixed initial word through $`t`$, the entries are algebraic
analytic functions of the last list $`y`$ (at time 0), by taking
the unique positive inverse of each $`F_e`$ at large positive arguments.
All arguments grow on the sector approaching $`x=0`$, since the
rows are nonzero. As in [two-primes.md](../support/two-primes.md), each entry
is
```math
 y^{\lambda_{l,i}}\times
 \text{a convergent power series, with constant 1, in }
 y^{-\lambda_{b,j}}\quad (0\le b\le l\le t),                 \tag{6}
```
with rational coefficients. Indeed, substitute monomials times
unknown units in (1), divide by the leading monomial, and solve for
the new unit by the implicit function theorem at 1 with derivative
$`e_{l,i}`$. For (6) all inverse monomials are small if the fast
coordinates are sufficiently small in the local positive sector.
The resulting series in fractional powers of $`x`$ have initial
monomial $`M_{\lambda_{l,i}}`$, with all corrections involving
nonnegative powers after division by it, and no other constant term.
Their coefficients involve only elements of $`k`$ and the indicated
powers of $`u_j`$. This follows by expanding $`U_j/u_j`$ at 1.
The slow coordinates create no singularity in the units so divided
or in the inverse monomials except for possible fractional powers
at the boundary, which are taken on its positive side.

The function field generated by these chosen analytic branches is
the sample field $`K_t`$. For any polynomial in the entries a
vanishing analytic germ gives vanishing on the samples eventually.
Conversely a nonzero germ is algebraic over $`K_0`$, and an equation
for it over $`K_0`$ with nonzero constant term excludes zero values
on all sufficiently late samples. Indeed the denominators and the
constant term are eventually nonzero there. These analytic identities
hold on a common positive region for each fixed finite word by
the convergent expansions or by analytic continuation. Thus we
can use the series to construct embeddings of the fields.


For any character $`G_t\to\mathbb C^\times`$, multiplying every
monomial $`M_\lambda`$ by the character on its class while fixing
$`k`$ and integral powers of $`x`$ preserves all rational identities
in these expansions. Here is a justification over $`\mathbb Q`$,
including the case of roots of constants.

Group terms first by their fractional $`x`$-exponents modulo
$`\mathbb Z^s`$. Different such groups do not cancel. In any one
group, after fixing one factor, the remaining fractional unit
monomials are independent over $`k`$ for distinct classes modulo
$`k^\times`$. Indeed if a positive radical $`w`$, a product of such
powers, has some positive power in $`k`$, let $`m`$ be the minimum
such exponent. If the degree of $`w`$ over $`k`$ is $`h`$, its
norm is a root of unity times $`w^h`$, since all conjugates are
among roots of $`Z^m-w^m`$. That root of unity is real, as these
are real germs, hence $`w^h\in k`$. This gives $`h=m`$ and the
trace is zero if $`m>1`$. Apply this argument to ratios, dividing
a putative dependence by one term and taking the trace from a
common finite extension. Only that term survives. This proves
independence. Applying it coefficient by coefficient proves the
character assertion. The action gives field embeddings into a
complex series field, with inverses for nonzero denominators handled
by passing to fraction fields.

The characters trivial on $`G_{t-1}`$ therefore give
$`B_t/B_{t-1}`$ different embeddings fixing $`K_{t-1}`$.
Their new leading phases distinguish them by generation of $`G_t`$.
In particular
```math
 [K_t:K_{t-1}]\ \ge\ B_t/B_{t-1}.                             \tag{7}
```
The tuples of their phases form a subgroup, by their construction.
Equation (5) gives $`\zeta_i^{e_{t,i}}=1`$. If all exponents are
even, summing (5) and dividing by 2 expresses
$`\sum_i(e_{t,i}/2)\lambda_{t,i}`$ as an integral combination
of vectors at the preceding time, giving (3). The individual
branches are exactly (2): the leading phase selects the unique
solution of that equation in convergent expansions, by the same
implicit function argument. In particular these branches can be
evaluated on the actual samples.

## 3. A dimension bound for truncation

We prove that, uniformly in the word length $`t`$, the space over
$`\mathbb Q`$ spanned by the monomials of degree at most $`T`$
in the entries through time $`t`$ has dimension at most
```math
                         C B_t T^d,\qquad T\ge1.                \tag{8}
```
The constant may depend on the chosen terminal chart, the sequence
and $`E,\delta`$. Only the **dimension** estimate must be uniform
in $`t,T`$. Convergence estimates can be made for each fixed $`t,T`$
before taking the sample index large.

First, in (6) give the inverse monomial $`y^{-\lambda_{b,j}}`$
weight $`\|\lambda_{b,j}\|_1`$. Its absolute value on the
samples is at most $`X^{-\delta\|\lambda_{b,j}\|_1}`$
by the terminal lower bounds and nonnegativity. For a product
of at most $`T`$ entries the leading monomial has magnitude at
most $`X^{ET}`$. Truncate the product of the unit series in (6)
at total **weight** $`C_1T`$ in the inverse monomials, for fixed
$`C_1>2(E+1)/\delta`$. This causes $`o(1)`$ absolute error.
Indeed take out the factor $`X^{-\delta C_1T/2}`$ from the tail.
The remaining series in absolute values is bounded by absolute
convergence with each variable set to the square root of its
individual upper bound. Every weight for this fixed word is
positive. We need no uniform lower bound on these weights.
The retained terms are rational multiples of $`y^\lambda`$, with
```math
 \lambda\in\Lambda_t,\qquad \|\lambda\|_1\le (E+C_1)T=C_2T,
```
by the triangle inequality and (5). Their number does not enter
the rank bound.

Next write each $`y^\lambda`$ as $`M_\lambda`$ times the unit
$`\prod_j(U_j/u_j)^{\lambda_j}`$ and expand that unit in $`x`$
to total degree $`\lceil C_3 T\rceil`$, for sufficiently large
fixed $`C_3`$. The error is again $`o(1)`$ absolutely. In fact the
units extend analytically near $`P`$ with constant 1 in the fast
variables, each $`|x_i|\le X^{-\eta}`$, and
$`|M_\lambda|\le X^{C_2T+o(1)}`$ by (4). We may take
$`C_3>(C_2+1)/\eta`$.

We record a bound on the rational coefficient functions in $`k`$.
On a fixed smooth projective model for $`k`$, there is an effective
divisor $`D`$ so that the coefficients of all these unit expansions
through degree $`\lceil C_3 T\rceil`$ have poles bounded by $`TD`$.
To see this directly, take a fixed affine chart for (4) where the
coordinate derivations act on the coordinate ring, shrinking if
necessary. Take a finite generating list including the regular
unit factors and their inverses. On these generators each derivation
is given by a fixed polynomial in the list. Thus differentiation
increases expression degree by at most a constant. After restriction
to $`x=0`$, the Taylor coefficients of the unit ratios at order
$`l\ge1`$ are polynomials of degree $`O(l)`$ in a fixed finite
set of functions on the stratum. This assertion ignores the slow
monomials, which have already canceled. Raising a unit with constant
1 to any rational power preserves the bound since only products
of positive orders of total $`l`$ occur, with rational scalar
coefficients. Products over $`j`$ also preserve it. Take a fixed
multiple of the sum of pole divisors of the finite list on the
projective model. This proves the bound.

Now group all truncated terms by class in $`G_t`$. As representative
in each used class, take $`M_{\lambda_0}`$ from some retained term,
so $`\|\lambda_0\|_1\le C_2T`$. Divide out this common factor.
The remaining powers of $`x`$ are integral and bounded by $`O(T)`$
in every coordinate. The coefficients acquire only factors
```math
                         \prod_j u_j^{\lambda_j-\lambda_{0,j}}\in k.
```
Their orders at each divisor equal the indicated rational combinations
of the orders of the fixed $`u_j`$, by taking a common positive
power. Hence after enlarging $`D`$ once, all coefficients still
have poles bounded by $`TD`$.

The space of functions with poles so bounded has dimension
$`O(T^{d-s})`$ over $`\mathbb Q`$. For example, choose a fixed
hypersurface section on the projective model dominating $`D`$
by multiplying equations vanishing at its components to sufficiently
high powers. Multiplying by the corresponding section to power
$`T`$ embeds the space in the sections of a twist of degree
$`O(T)`$. Use the [Hilbert polynomial bound](https://stacks.math.columbia.edu/tag/089X)
on the fixed projective variety of dimension $`d-s`$. Equivalently
one can bound sections of such twists by induction on dimension
using a general hyperplane section and the exact sequence for its
ideal. In dimension zero use just the finite field degree over
$`\mathbb Q`$.

There are $`O(T^s)`$ possible integral $`x`$-exponents after division
in each class. This proves the dimension bound $`C B_t T^d`$ for
the truncations. Importantly this is a **rational** dimension bound.
Any rational linear relation of the truncations is an actual relation
of the original entries. Indeed the discrepancy is $`o(1)`$ on
the samples for fixed $`t,T`$, and after clearing fixed denominators
it is an integer. Relations in $`k`$ and between the positive
radicals hold on the positive sector by analytic continuation,
even when a choice of basis for their span has poles. One can
always use the original analytic expressions before division by
the representative. This proves (8).

## 4. Stabilization of the degree ratio

Choose $`D_t`$ monomials in the entries through $`t`$ independent
over $`K_0`$. Such a basis exists since the field is generated by
finitely many algebraic elements and their polynomial algebra over
the ground field is already a field. Multiply by all monomials of
degree at most $`T`$ in $`d`$ algebraically independent terminal entries.
These products are independent over $`\mathbb Q`$, and their total
degrees are at most $`2T`$ for $`T`$ sufficiently large depending
on $`t`$. Thus (8) gives
```math
              D_t\binom{T+d}{d}\le C B_t(2T)^d .
```
It follows that $`D_t/B_t`$ is bounded independently of $`t`$.
By (7) this ratio is nondecreasing. Every strict increase multiplies
it by at least $`1+1/C'`$ for fixed $`C'`$, since both integer
degrees of a single step in (7) are at most the product of the
bounded exponents in that step. Therefore equality holds in (7)
for all sufficiently large $`t`$.

At each such fixed $`t`$ the embeddings constructed in Section 2
are the full list. To justify the arithmetic statement in the lemma,
form the product over these embeddings of
$`Z-\sum_i V_i p_{t,i}^{\rm image}`$ with indeterminates $`Z,V_i`$.
The coefficients belong to $`K_{t-1}`$ by the norm. At the samples,
outside finitely many exceptions for denominators, all coefficients
are rational. The identities of analytic branches have the same
values there, so the entire list of tuples in (2) is invariant
under Galois by uniqueness of factorization. Finally if $`D_t`$
is bounded, then $`B_t`$ is bounded by (7); applying (8) with
$`T=1`$ gives the finite-dimensional assertion for the union.
