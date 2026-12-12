# A single sparse set that detects every counterexample

This is a consequence of [slow-trees.md](../support/slow-trees.md) and
the record criterion in [blocks.md](blocks.md). It gives an
arithmetic restriction on *where* one would have to rule out
slow growth. All iterates below are of the full divisor sum.
The estimates are written arguments. [Maximal.lean](../formal/Maximal.lean)
checks the one-sided maximal inequality used in the proof of (3).

For a sufficiently large number $`u`$, use the functions
```math
 y(u)=\log\log u,\quad z(u)=\log\log y(u),\quad
 D(u)=z(u)^{1/3},\quad K(u)=\lfloor y(u)D(u)\rfloor,\quad
 H(u)=\lfloor\log u/D(u)\rfloor,\quad
 W(u)=\lfloor y(u)\sqrt{z(u)}\rfloor .
```
For definiteness restrict to $`y(u)\ge100`$. Define one set
$`\mathcal E`$ of integers $`m`$ in this range by requiring
```math
        \log(\sigma^l(m)/m)\le D(m)l
                           \qquad(K(m)\le l\le H(m)).            \tag{1}
```
Here $`l`$ is always an integer. No orbit, starting value,
putative growth constant or exception tolerance enters the definition.

**Theorem.** Write $`y=y(x), z=z(x)`$. Then
```math
 \#\{m\le x:m\in\mathcal E\}
         \le x\exp\big(-(1-o(1))y^2 z^{1/3}\big).               \tag{2}
```
For any fixed starting value $`n\ge2`$ failing #410 there is
a fixed $`C>0`$ and there are arbitrarily large indices $`k`$
with the following property. Put $`X=a_k`$ and
$`L=\lfloor\log X/(2C)\rfloor`$. We have $`L\le k`$,
$`X\le n e^{Ck}`$, and **all but $`o(L)`$** indices
$`j\in[k-L,k)`$ satisfy
```math
       a_{j+i}\in\mathcal E \qquad(0\le i\le W(X)),\qquad
       j+W(X)\le k .                                           \tag{3}
```
All terms in the interval lie in $`[\sqrt X,X]`$.
In particular the distinct orbit values starting the indicated
runs number $`\gg_C\log X`$. These are simultaneous consecutive
membership tests, not just a density statement for individual hits.

**Proof of (2).** Discard $`m<\sqrt x`$ and put
$`b=\lfloor y z^{1/3}\rfloor`$.
On $`[\sqrt x,x]`$ the functions $`y(m),z(m),D(m)`$ are
uniformly asymptotic to the corresponding values at $`x`$,
since $`y(m)=y+O(1)`$. In particular $`K(m)\le b\le H(m)`$.
Thus $`\log(\sigma^b(m)/m)\le bD(x)`$.
With $`c`$ the constant of (1) in [slow-trees.md](../support/slow-trees.md),
take
```math
     T=c\log y,\quad G=\lfloor bD(x)/\log T\rfloor+1,\quad h=b-G-2.
```
Eventually $`\log T=z+O(1)>0`$, $`G=O(y/z^{1/3})=o(y)`$,
$`h\sim b`$. Every $`G`$ consecutive ratios of the first $`b`$
include one at most $`T`$, since the contrary costs more than
the entire budget. Apply (2) there, with its horizon $`b-1`$.
The error in that exponent is $`o(hy)`$ and the square-root
discard is negligible. This proves (2), including for the slowly
growing budget $`D(x)`$. In particular
$`\sum_{m\in\mathcal E}(\log m)^A/m<\infty`$ for every fixed
$`A>0`$, by summing on dyadic intervals.

**Proof of (3).** Let $`x_j=\log a_j`$. Failure implies strict
record minima of $`x_k-Ck`$ at arbitrarily large $`k`$, for a
suitable $`C`$ strictly above a finite subsequential upper bound
on $`x_k/k`$. Then
```math
       x_k-x_{k-h}<Ch\qquad(1\le h\le k).
```
In particular $`L\le k`$ for large $`k`$, $`x_{k-L}\ge x_k/2`$
and the total log gain on the last $`L`$ steps is at most $`CL`$.

On this last interval, at most $`CL/F`$ starting positions $`j`$
have **some** forward interval ending by $`k`$ with log gain
greater than $`F`$ times its length. To see this take the leftmost
such position, select a witnessing half-open interval, remove the
positions it covers and repeat. The intervals are disjoint, cover
all these bad positions, and the gains are nonnegative. This count
needs no bound on an individual gain.

Use $`F=z(X)^{1/12}`$. Discard those positions and the last
$`W(X)+\lceil 2\log X/D(X)\rceil+1`$ positions. This loses
$`o(L)`$ since $`C`$ is fixed. For a remaining $`j`$ put
$`m=a_{j+i}`$, $`0\le i\le W(X)`$. Then $`\sqrt X\le m\le X`$
and $`H(m)\le 2\log X/D(X)`$. For $`K(m)\le l\le H(m)`$,
```math
 \frac{x_{j+i+l}-x_{j+i}}{l}
      \le \frac{x_{j+i+l}-x_j}{l}
      \le F(1+W(X)/K(m))
      =O(z(X)^{1/4})<D(m)
```
eventually. The first inequality is monotonicity, the second
uses the retained position and $`j+i+l\le k`$. This proves (3).

**Equivalent restricted test.** It suffices to show, for each
fixed orbit, that $`\log a_j/j\to\infty`$ along indices $`j>0`$
beginning a run of membership in $`\mathcal E`$ through at least
$`W(a_j)`$ further steps. The statement means only finitely many
such indices lie below each fixed rate, and is vacuous if the runs
stop. In fact under failure the $`j`$ in (3) satisfy
$`j\ge k-L\ge k/2-O_n(1)`$ and $`\log a_j\le\log n+Ck`$.
Also $`W(a_j)\le W(X)`$, so there would be arbitrarily late
violations of the restricted test. The other implication follows
by restriction.

The loss that defeats the approach is now explicit. Even on the
sparse set (2), the available upper bound counts far more than
$`\log X`$ integers, and gives no upper bound of that order for
the number *linked to a given start by iteration*. For example
the model list $`2^j`$ alone has all the weighted convergence
properties just deduced for $`\mathcal E`$. That list is not a
divisor-sum orbit. The obstruction is to inferring a growth rate
from sparsity alone.
