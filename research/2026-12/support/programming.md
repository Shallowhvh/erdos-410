# Changing second-image valuations while preserving the first two profiles

For any integer $`b\ge2`$, write $`R(b)=\sigma(b)/b,\ g(b)=\log R(b)`$.
The mixed terms in [fourth.md](fourth.md) have a further use that
requires only finitely many primes at a time. This time the original
input can be arbitrary and the prescribed residues need not be parities.

**Theorem.** Fix any integer $`b\ge2`$, a finite nonempty set $`S`$
of primes, a cutoff $`P`$, a modulus $`W\ge1`$, an integer $`M\ge2`$,
a threshold $`H\ge0`$ and residues $`c_r\bmod M`$ for $`r\in S`$.
For every $`\epsilon>0`$ there are arbitrarily large multiples $`m`$
of $`b`$ satisfying the following conditions simultaneously.

* $`m/b`$ and $`\sigma(m)/\sigma(b)`$ are integers 1 modulo $`W`$
  supported on primes above $`P`$, coprime to $`b\sigma(b)`$.
* $`0\le g(m)-g(b)<\epsilon`$ and
  $`0\le g(\sigma(m))-g(\sigma(b))<\epsilon`$.
* At the **second** image, every $`r\in S`$ satisfies
```math
       v_r(\sigma^2(m))\ge H,\qquad
       v_r(\sigma^2(m))\equiv c_r\bmod M.                           \tag{1}
```

Thus finite data at the first two times, even with ratio tolerances,
do not predict these residues two steps later. This does not give
exact small valuations at the second image. The inputs depend on
the entire list of requirements.

## 1. A block of choices

Take a prime $`d`$ larger than every prime in $`S`$ and all
prime divisors of $`W`$, with $`d\equiv1\bmod W\varphi(W)`$.
Use Dirichlet's theorem. Each block will have a new prime $`q`$
larger than the cutoff, $`b\sigma(b)`$ and every prime already
used, such that
```math
          q\equiv1\bmod d,\qquad
          q\equiv1\bmod r\quad(2<r\in S),\qquad
          v_2(q+1)=M.                                              \tag{2}
```
Here $`d>2`$ may be required. These are compatible reduced
progressions by CRT and the prescribed 2-part can be imposed
modulo $`2^{M+1}`$. Make $`q`$ as large as desired.

For each of $`k`$ bits $`x_i\in\{0,1\}`$ in this block prepare
one more prime $`p_i`$. The input includes $`p_i^{d-1}`$ precisely
when the bit is one. We arrange
```math
        \Phi_d(p_i)=qU_i,\qquad
               q\nmid U_i,\quad \Phi_d(X)=1+X+\cdots+X^{d-1},
```
where all primes of $`U_i`$ and $`p_i`$ are new and sufficiently
large, disjoint from all earlier choices and $`b\sigma(b)`$.
In particular the $`U_i`$ are pairwise coprime across **all**
blocks and coprime to all distinguished $`q`$'s. To do this take
a nonidentity $`d`$-th root modulo $`q`$ and lift it modulo $`q^2`$
to any residue that is not a root of $`\Phi_d`$ modulo $`q^2`$.
The root is simple, so this is possible. Take $`Y`$ arbitrarily
large compared with all previous choices, $`P,d,W,q,b\sigma(b)`$.
Prescribe $`p_i\equiv1`$ at every prime through $`Y`$ except
$`q,d`$, prescribe $`p_i\equiv-1\bmod d`$, and also impose
$`p_i\equiv1\bmod W`$. These are compatible. Apply
[Linnik's bound](https://arxiv.org/abs/0906.2749) on the least
prime in a reduced progression. The log modulus is $`O(Y)`$
by the prime number theorem, so we can take $`\log p_i=O(Y)`$
as $`Y\to\infty`$ with the previous choices fixed. The residue is
a unit at all primes through $`Y`$, so $`p_i>Y`$.
The sums at these residues show that $`U_i`$ has no factors
through $`Y`$, and $`p_i\nmid\Phi_d(p_i)`$.

We have $`p_i^{d-1}\equiv\Phi_d(p_i)\equiv1\bmod W`$.
All $`U_i`$ have at most $`O_d(Y/\log Y)`$ distinct prime factors.
Thus the sum of $`\log(l/(l-1))`$ on their support is
$`O_d(1/\log Y)`$. The same weights at $`p_i,q`$ are arbitrarily
small. The total number of blocks and bits needed below is fixed
before any primes are chosen, so arrange that the sum of all
these weights is less than $`\epsilon`$, also making every new
prime exceed any imposed size. Coprimality, multiplicativity and
the Euler product then give the first two conclusions for **all**
bit assignments.

## 2. Eliminate the effects of unknown factors

Work in the finite abelian group
$`G=(\mathbb Z/M\mathbb Z)^S`$. For a single block put
$`t=\sum_i x_i`$. Its contribution to the second-image valuation
vector modulo $`M`$ is exactly
```math
        B(x)=\left(v_r(F_t(q))\right)_{r\in S}+\sum_i x_i b_i,
  \qquad F_t(q)=1+\cdots+q^t,\quad
        b_i=\left(v_r(\sigma(U_i))\right)_{r\in S}.                  \tag{3}
```
Here $`F_0=1`$ and the dots in $`F_t`$ include every power of
$`q`$. These contributions **add** over blocks with the fixed
contribution from $`\sigma^2(b)`$, because their first-image
inputs are pairwise coprime. The vectors $`b_i`$ are arbitrary.

For each odd $`r\in S`$ use the block size $`k=r-1`$, and for 2
if present use $`k=3`$. These sizes are distinct and at least 2.
By (2) and lifting the exponent,
```math
       v_r(F_t(q))=v_r(t+1)\quad (r>2),\qquad
       v_2(F_t(q))=
         \begin{cases}
            0 &t\text{ even},\\
            M+v_2(t+1)-1 &t\text{ odd}.
         \end{cases}
```
These formulas are independent of the choice of $`q`$.
Take the alternating difference of $`B(x)`$ over all $`2^k`$
bit assignments with coefficient $`(-1)^{k-\sum x_i}`$.
It kills every $`b_i`$ by summing over another bit. Denote
the result by $`u_k`$. In the order of increasing block size,
these vectors give a triangular matrix with diagonal 1. Indeed
a row of later size gives zero on the whole block modulo $`M`$,
and in its own size the corresponding valuation is zero modulo
$`M`$ except at $`t=k`$, where it is 1. For 2 the value $`M`$
at $`t=1`$ vanishes in the group. Thus the $`u_k`$ generate $`G`$
by elementary back substitution, including for composite $`M`$.

For each size prepare $`2^k M|G|^k`$ separate blocks. At least
$`2^k M`$ have identical lists of the $`k`$ nuisance vectors $`b_i`$
by the pigeonhole principle. Their attainable lists $`B(x)`$
are identical. With $`2^k(M-1)`$ identical blocks we can realize
any multiple of $`u_k`$ by assigning to each $`x`$ its coefficient
in the alternating expression times the desired multiplier,
reduced into $`\{0,\ldots,M-1\}`$, and setting all remaining
blocks to zero. This corrects the vector to any desired residue,
after accounting for all fixed contributions.

Finally, before doing the correction, set aside $`H+1`$
additional blocks of each size with all their bits one.
At each associated prime their **actual** valuation contribution
is at least 1, irrespective of the nuisance terms. Contributions
to integer valuations cannot be negative. Hence (1) holds, and
some new primes certainly occur in $`m`$, making it arbitrarily
large. This proves the theorem.

The choices of $`Y`$ are made successively, each after all previous
supports are known. No uniform version of Linnik's theorem with an
extra condition on the factorization is being assumed.
