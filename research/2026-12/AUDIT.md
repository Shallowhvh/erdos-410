# Review of the proposed uniform growth bound

**December 12, 2026.** Claude Opus and Claude Sonnet separately reviewed
the [counting argument](growth/superpolynomial.md) and its two shared lemmas on
[series](growth/series.md) and [linear maps](growth/linear-paths.md). Neither identified
a fatal error in the short proof. Both expressed moderate confidence.
Opus also examined the [longer proof](growth/rough.md), [degree bound](growth/local-degree.md)
and [branch pairing](growth/pairing.md) and expressed more uncertainty about that route.

Both reviews used numbered manuscript text without tools. They covered
written arguments only. The [two-prime argument](support/two-primes.md)
and the [concentration lemma](support/concentration.md) were outside
the six files supplied to Opus. The notes below summarize the concerns and give
the project's responses, including a separate calculation for degree six.
Line numbers refer to the six linked manuscripts in this revision.
Independent expert review is still needed. The proposed bound would
leave [Erdős #410](https://www.erdosproblems.com/410) open.

## Sonnet’s main concern about uniformity

The short proof needs bounds chosen **before** taking any real
linear combination of its coordinate germs. Here is the order of
choices in [superpolynomial.md](growth/superpolynomial.md), lines 129–228.

Fix $`\delta,\epsilon`$. The rank cap $`2m`$ is already fixed.
For each $`b<2m`$, pad the defining list of equations with zeros to
$`\binom{b+E}{E}`$. Define the graph of a linear form on the
lexicographically least point by a single formula with free variables
for all equation coefficients, the ball center and radius, the
distinguished form and sign, and the extra linear form. Include the
condition that there is a selected point and no lexicographically
smaller feasible point. The graph can be defined on its whole domain
of feasibility. There is no need to specify how short an interval
of $`t>0`$ is used for the germ.

Apply [quantifier elimination, Theorem 3.1](https://tboege.de/teaching/real-aalto/real-3.pdf#page=1)
to that formula **with the parameters still free**. The theorem
allows this use in the ordered-ring language.
For the finitely many possible formats, let $`L\ge1`$ bound the sum
of the degrees of all resulting test polynomials for each format.
Specializing the parameters can only lower degrees. The graph has
empty interior. The product argument gives a nonzero equation of
degree at most $`L`$, uniformly for each linear form, including a
form with arbitrary real coefficients. For bounded-height rational
parameters the coefficients can be cleared with size $`X^{O(1)}`$
since the number and degrees of the polynomials are fixed.

Take $`N=L!`$ and $`D=NL`$ **now**. The minimal Puiseux denominator
of each coordinate is at most $`L`$ by rotation of its series.
They all divide $`N`$. The same substitution works for their entire
real span. If the image of a nonzero element has order $`s`$, two
terms in its equation satisfy $`-Ni+sj=-Ni'+sj'`$ with $`j\ne j'`$.
Hence $`|s|\le NL=D`$. Truncation is injective on that span. For
a rescaling $`z\mapsto Cz`$, $`C\ne0`$, the slice is transformed
by an invertible diagonal real-linear map with entries $`C^j`$
on its complex coefficient lines. Composing the evaluation
functional with its inverse works simultaneously for all entries.

Sonnet's example of an unrestricted root chain concerns a weakening
of the hypotheses. The series lemma as stated assumes the common
functional directly. The rank bound is used to produce it in the
application. The example uses one slot with exponent 2, so the
multiplicity bound $`E`$ in the main proof would have to be at least
2. Also, the written selection argument stands independently of the
Lean proof. The reports did not have the Lean files as inputs.

## Responses to Opus

### Short proof

The following clarifications keep the bound and its dependencies unchanged.

1. In [superpolynomial.md](growth/superpolynomial.md), lines 169–183,
   remove zero test polynomials after specializing the parameters.
   Any remaining factor depending only on $`t`$ is nonzero throughout
   some punctured interval $`0<t<\tau`$. Omit all such factors. The
   product left over must have positive $`u`$-degree, because otherwise
   no test vanishes on the graph in that interval. No factorization or
   bound on $`\tau`$ is required.
2. At lines 194–228, the single substitution $`t=z^{-N}`$ clears the
   denominators of the basis series. Every prime form is a rational
   linear combination of them and inherits this same substitution.
   In particular the chosen initial form is $`L(Y^*)\pm z^{-N}`$.
   Its pole order is exactly $`N`$, hence $`1\le N\le D`$ by the
   order bound on the span. Its contribution to the initial pole
   mass is $`eN`$.
3. At lines 273–325 let $`\Delta`$ bound the degrees of all leading
   coefficients. Each normalized representative has degree at most
   $`D\Delta`$. The quotient of two is in a compositum of degree at
   most $`(D\Delta)^2`$. Northcott finiteness at height at most 1
   leaves a positive minimum among nonzero heights there, using 1
   if that list is empty. This is a uniform separation constant.
   The diameter contraction applies to **every** group of $`W-1`$
   successive complete intervals. A subsystem in the induction has
   the inherited separation and diameter at most $`H`$ because its
   values remain convex combinations of original values.
4. At [linear-paths.md](growth/linear-paths.md), lines 64–67 take $`n>4A`$.
   The number of blocks is at most $`n/(4A)+1<n/(2A)`$, so two
   retained visits are in one block. At lines 96–98 every phase of
   the repeated word is the source of its following edge. Each source
   slot occurs in at least one row since its column sum is positive.
   Its vanishing would contradict strict positivity of the even
   geometric sum on the real line, including across a word boundary.

### Longer proof

**A separate check in degree six.** In [pairing.md](growth/pairing.md),
lines 204–237, assume $`u=-1,\ e=6,\ 1\le s=P/Q\le C`$.
One can get a contradiction from the exchanged moment $`M_{21}`$
alone. With $`t=W^{-1}`$ and $`z(W)=Wv(t)`$, substitute
```math
 v(t)=1-\frac t6-\frac7{72}t^2-\frac7{81}t^3
          -\frac{35}{384}t^4-\frac{77}{729}t^5+O(t^6).
```
The polynomial $`\sum_{j=0}^6 t^j v^{6-j}-1`$ has zero coefficients
through degree 5. Its derivative in $`v`$ at $`(0,1)`$ is 6, so
these coefficients are unique. In $`H_2`$ the exponents are 2
and negative integers, with coefficients at 2 and $`-1`$ equal to
1 and $`2a_2`$. In $`H_1`$ the exponents are 1 and negative integers.
The pair $`(a,b)`$ must have $`a-b\equiv0\bmod6`$.
For $`a+b\ge-3`$ we need $`a\ge-4,b\ge-5`$, and the only
surviving pairs are $`(2,-4),(-1,-1)`$.
All remaining terms sum to $`O_C(Q^{-4})`$ before multiplication by
$`PQ`$, by absolute convergence at a fixed sufficiently large radius
and comparability of $`P,Q`$. Thus
```math
 PQ M_{21}=-\frac{77}{729}s^3+\frac{49}{2916}+O_C(Q^{-2})
           \le -\frac{259}{2916}+O_C(Q^{-2}).
```
The moment tends to zero and is strictly negative eventually,
contrary to bounded rational denominators. The script
[check_audit.py](checks/check_audit.py) verifies the polynomial residual,
the exhaustive finite list of pairs after the displayed reduction,
and the rational coefficient bound using integer arithmetic.
Convergence and the denominator argument are written.

**The other bounded-ratio case.** For $`e=4,u=-1`$ and bounded
$`s`$, the only pair of total degree greater than $`-2`$ in
$`M_{12}`$ is $`(-2,2)`$. In $`M_{11}`$ it is $`(1,1)`$.
Hence $`M_{12}=a_2 s^{-2}+O(Q^{-2})`$ and
$`M_{11}=PQ+O(Q^{-2})`$. Along the convergent subsequence, discreteness
of $`M_{12}`$ gives $`s=s_0+O(Q^{-2})`$. The remaining expression at
lines 219–222 has a nonzero term of order $`Q^{-1}`$ since
$`a_2(s_0+s_0^{-2})\ne0`$. This checks the bounded case separately.

**Coordinates and truncations.** At [local-degree.md](growth/local-degree.md),
lines 84–121, use the simple normal crossings model over the ground
field stipulated in the note. A real point may lie over a nonclosed
scheme point. The local defining equations of the boundary divisors
give independent differentials at the real point. Extend them by
selecting a nonzero minor using generators of a rational affine chart.
The determinant of that minor is a rational regular function nonzero
at the point, so the chart can be shrunk over the ground field.
There is no subtraction of a transcendental coordinate value in
choosing the functions. Slow monomials in $`U_j(x,v)`$ and $`U_j(0,v)`$
are identical. Their quotient cancels them identically and is analytic
on a full smaller box about the point. Uniform Taylor bounds on a
closed subbox apply to this quotient. The fact that an unbounded
slow reciprocal has size $`X^{o(1)}`$ is used for each fixed truncation,
with no estimate uniform in its order needed.

**Implicit branches.** Lines 162–179 can be read independently of
[two-primes.md](support/two-primes.md). Write $`p=y^\lambda V`$,
$`u=y^{-\lambda}`$, and use
```math
 V^e+uV^{e-1}+\cdots+u^e=\prod_j V_j^{c_{ij}} .
```
At all inverse monomials zero, all old units are 1, and the derivative
in $`V`$ is $`e`$. The analytic implicit solution at 1 has rational
Taylor coefficients by successive comparison. Substitute the actual
inverse monomials only after doing this, so no independence of the
terminal entries is necessary. The distinct-critical-values computation
cited in [concentration.md](support/concentration.md) was also rederived by
Opus in its report.

**The arc.** In [rough.md](growth/rough.md), lines 128–165, first fix distinct
rational positive interpolation nodes. Each small open box of possible
images there supplies evaluation rows spanning the whole space by
analytic independence. Choose independent rows successively, then
use openness of the nonzero determinant to take rational chart
coordinates. On the compact parameter interval the sum of absolute
values of the Lagrange basis polynomials for those fixed nodes and
zero is bounded. Thus arbitrarily small changes in the node values
of $`x_i/z`$ and $`v`$ yield uniformly small changes on the interval.
At the rational coordinate value $`(0,v^*)`$ the selected point is
isolated in the algebraic fiber since the coordinate map is étale.
It is defined over a finite extension of $`\mathbb Q`$. Differentiating
the rational functions in these coordinates repeatedly at that point
uses the same number field because the Jacobian minor is invertible
there. A finite basis needs only finitely many further leading radicals
and a common power substitution.

**Specializing the embeddings.** At [local-degree.md](growth/local-degree.md),
lines 357–365, fix a depth after degree stabilization. The determinant
of multiplication by $`Z-\sum_i V_i p_{t,i}`$ over $`K_{t-1}`$ equals
the product of its linear factors indexed by the embeddings because
the extension is separable. This is a finite polynomial identity.
Clear its finitely many denominators in the earlier entries. These
are eventually nonzero on the samples. Evaluate the convergent
branches on the common positive sector at those samples. The resulting
product has rational coefficients and the factors are monic in $`Z`$.
Unique factorization makes Galois permute them. The coefficients of
all $`V_i`$ within each factor encode a **tuple**, which is stronger
than separate invariance in each coordinate. No abstract field
embedding of the entire function field into the numbers at a sample
is being asserted.

These checks address specific risks. They do not reprove the external
theorems used by the longer argument or give end-to-end certification.

## Checks against the manuscript

The [shorter proof](growth/superpolynomial.md) has a useful dependency
boundary. Its arguments never require that every single starting
integer obey a constant bound on the length of a rough segment.
One starts by supposing there are at least $`X^\epsilon`$ different
starts. The [second route](growth/rough.md) makes a stronger local claim.
Any gap particular to the second route would leave the first route
to be assessed on its own.

* At lines 69–113 of the shorter proof the product of the inverse
  Lipschitz constants is at most
  $`(1-C_E X^{-\delta})^{-\lceil\sqrt{\log X}\rceil}=1+o(1)`$.
  A final polydisc of coordinate radius $`1/(4E)`$ suffices. In a
  determinant of order $`2m`$, more than $`m`$ approximate columns
  are dependent even in the presence of other columns. Thus at
  least $`m`$ error factors occur in every surviving term. The
  integer determinant tends uniformly to zero.
* At lines 129–228 the number of original relations may grow.
  The independent sublist has size at most $`\binom{b+E}{E}`$.
  The ball enforcing positivity uses coefficient bounds on each
  individual linear form, so its definition needs no growing list
  of inequalities. The extra coefficients for one arbitrary real
  linear combination can be treated as parameters. Hence bounded
  order holds for **all** nonzero elements of the span. Individual
  bounds on a list of generators would not suffice for injectivity
  on the span. The evaluation functional is a linear extension from
  this injective truncation, with no multiplicativity claim.
* At lines 293–325 the averaging count requires only a fixed
  separation for distinct values. A ratio of two normalized leading
  coefficients has bounded degree even if the field of all the
  coefficients together has large degree. On deleting the last
  edge from a minimally connected time interval, its remaining union
  graph is disconnected. The induction splits by these components,
  not by the blocks in just the last partition.
* At lines 69–75 and 195–208 of [linear-paths.md](growth/linear-paths.md),
  density is in the real Zariski topology. No positivity assertion is
  extended by density. One extends a polynomial equality, and only
  then evaluates it on an actual positive traversal. The delay used
  to kill zero eigenvalues is uniform in the initial point.

## Machine checks during this audit

The new [Projection.lean](formal/Projection.lean) proves the implication
from the normalized sum identities and prescribed finite overlaps
to orthogonal projection, then the restriction on eigenvalues of
a product of orthogonal projections in one space. For its theorem
`allocation`, the value on old block $`j`$ is $`v_j=x_j/(f_jh_j)`$
and the value on new block $`i`$ is $`w_i=(Ax)_i/(e_id_i)`$.
The normalized hypothesis is precisely
```math
 e_id_i w_i=\sum_j c_{ij}h_j v_j.
```
Constructing labels from the integer margins and passing from this
matrix action to the full weighted monomial action remain written
arguments. The earlier Lean selection, polynomial translation and
conditional growth checks were rerun, along with the finite pairing
tests. All passed. These checks do not certify either whole proof.


## A deliberately weakened version that fails

Here is a check on the use of the spectrum in
[linear-paths.md](growth/linear-paths.md), lines 83–212. It is possible
for a repeated word to satisfy all of its equations, to be positive
on its first traversal, and still have a nonconstant periodic
readout if one drops the restriction on eigenvalues of modulus 1.
This example concerns a real algebraic model only.

For $`s\ge1`$ put $`f_\pm(s)=\sqrt{s^2\pm s+1}`$.
There is an $`r>1`$ such that
```math
                  f_-^3(f_+^2(r))=r .
```
The left side is greater than 1 at 1 because $`f_+`$ increases
the input and $`f_-`$ sends $`(1,\infty)`$ into itself.
At infinity $`f_\pm(s)=s\pm1/2+O(1/s)`$, so the left side is
$`r-1/2+O(1/r)`$. Use continuity.

Take $`x_0=r`$ and successively
```math
 x_{t+1}=\varepsilon_t\sqrt{1+x_t+x_t^2},
 \qquad (\varepsilon_0,\ldots,\varepsilon_4)=(+,-,-,-,+).
```
Thus $`x_5=x_0`$. Take a single vertex with space $`\mathbb R^5`$,
readout the first coordinate, and one edge rotating coordinates
one place to the right. From $`(x_1,x_2,x_3,x_4,x_0)`$ the first
edge reads $`x_1`$ then $`x_0`$, both positive. Every rotation
satisfies $`F_2(p)=q^2`$, with $`q`$ the earlier readout in the
rotation and $`p`$ the next. The one-slot exponents and column sum
are 2 and the label can be 1. The finite orbit maps onto itself.
The readouts are periodic and do not stabilize.

This refutes the eventual-constancy step *with the spectral hypothesis
removed*. It does not give arbitrarily long positive paths. The
rotation has nontrivial fifth roots of unity as eigenvalues.
In the actual argument, [series.md](growth/series.md), lines 73–108,
the partitions of the individual pole-order labels are part of
each vertex. A closed word therefore ends with exactly its initial
encoding. In that fixed coordinate space, each step on the first
order vectors is orthogonal projection. Equality of the initial
and final norm forces equality in every projection, so an eigenvector
with eigenvalue of modulus 1 must be fixed. On a fixed weight of
the monomial lift, triangularizing the first order matrix gives only
products of those eigenvalues, and the carried functional contributes
only 1. This closes the loophole. A mere bound on the spectral radius
would miss it.

## Two other tests on the shared step

**Dropping density.** In the same one-slot equation with exponent
2 use $`M(a,b,c)=(b,c,0)`$ and readout $`P(a,b,c)=a-1`$.
From $`(1+\sqrt3,2,0)`$ the readouts are
$`\sqrt3,1,-1,-1,\ldots`$. Indeed $`F_2(1)=3`$ and $`F_2(-1)=1`$.
Every equation is true, the first traversal is positive, all
eigenvalues are zero, and the tail is constant. Nevertheless the
initial readout changes. The three observed states form a closed
forward-invariant set and its image omits the first one. This is
exactly the loss avoided by requiring dense image in Section 1 of
[linear-paths.md](growth/linear-paths.md). Mere invariance would not justify
the pullback in Section 3.

**Allowing different evaluation functionals at different times.**
In forward order start with $`P_0=z^{-1}`$ and use the formal
square root $`P_{j+1}=\sqrt{F_2(P_j)}`$ with leading coefficient
1 at every step. The formal root exists since factoring out
$`z^{-2}`$ leaves a unit with constant term 1. The pole order and
leading coefficient stay 1 forever. The positive real numbers
$`r_0=2,\ r_{j+1}=\sqrt{F_2(r_j)}`$ satisfy the same equations.
At time $`j`$ one can recover $`r_j`$ by taking $`r_j`$ times
the real part of the coefficient of $`z^{-1}`$. Thus a version of
[series.md](growth/series.md) allowing time-dependent functionals would
be false for arbitrarily long chains with all bounds fixed.
The actual proof uses a single functional over the entire path,
obtained from injectivity on the whole linear span.
