# The scale of a block proof

Use natural logarithms throughout. Put $`x_i=\log a_i`$ and
$`g_i=\log(\sigma(a_i)/a_i)>0`$. Exactly
```math
 x_k/k=(\log n)/k + k^{-1}\sum_{j<k}g_j .
```
All threshold statements below are for a single fixed starting integer unless
uniformity is explicitly requested.

## Complete blocks, intervening gaps and a final unfinished block

Fix $`b=\log B>0`$. A sufficient condition is an unbounded sequence of integer
endpoints $`t_0<t_1<\cdots`$, constants $`c>b`$, $`1\le L<c/b`$,
and for all sufficiently large $`i`$,
```math
 t_{i+1}\le Lt_i,\qquad
 \sum_{j=t_i}^{t_{i+1}-1}g_j\ge c(t_{i+1}-t_i).                \tag{1}
```
If using only favorable subintervals inside each block, their **disjoint**
sum must pay for the whole right side, including the gaps. More generally,
cumulative shortfall $`o(t_i)`$ through the completed blocks suffices.
Then $`x_{t_i}\ge c t_i-o(t_i)-O(1)`$, and for $`t_i\le k<t_{i+1}`$
monotonicity gives $`x_k\ge x_{t_i}>bLt_i\ge bk`$ eventually.
Alternatively, if $`x_{t_i}> b t_{i+1}`$ eventually, there is no need to
bound the gap ratio separately. All constants and endpoints can depend on
$`n,B`$. There is no immediate implication from
$`x_k/k\to\infty`$ to (1) with a bounded gap ratio. An arbitrarily long
relative plateau can follow a very large gain. The exact necessary and
sufficient version uses only $`x_{t_i}> b t_{i+1}`$ for every $`b`$, since
unit gaps work under the desired conclusion. We use (1) only for sufficiency.

There is a useful equivalent condition that puts the quantifiers on slow
blocks. Failure implies that for some $`C>0`$, infinitely many times $`k`$
have
```math
 x_k-x_{k-h}<Ch\quad(1\le h\le k).
```
Use strict record lows of $`x_k-Ck`$ with slack in $`C`$, as in
[inverse-sieve.md](../support/inverse-sieve.md). The converse follows by taking $`h=k`$.
In particular failure gives arbitrarily large endpoints $`N=a_k`$
with a chain of $`\lfloor\log N/(2C)\rfloor`$ predecessors all at least
$`\sqrt N`$ and with *every suffix* slow as displayed. The length fits since
$`x_k<x_0+Ck`$ and $`k\to\infty`$. This gives a useful sufficient uniform
goal, to rule out these chains for all large $`N`$, even without specifying
the start. Finding such chains with varying starts need not disprove #410.

An analogous forward sufficient condition is that for every $`b>0`$,
at each sufficiently large $`A`$ there exists a length
$`1\le h\le\log A/(3b)`$ with
$`\log(\sigma^h(A)/A)\ge 2bh`$. Indeed, start at the first admissible
iterate and concatenate such blocks. Then $`x_{t_i}\ge2bt_i-O(1)`$,
while $`b t_{i+1}\le b t_i+x_{t_i}/3<x_{t_i}`$ eventually.
Neither criterion demands a bound uniform in all lengths for all starts.

## Where the repository mechanism stops

The eleven-step argument begins when the **total** log gain is smaller than
$`\log(1+1/Y)`$. This makes each input coprime to all primes through $`Y`$,
and gives ten odd squares. To bound the number of prime factors of their
roots it takes $`Y\ge 2 A^{1/14}`$. This certifies a log gain of order
$`A^{-1/14}`$ per eleven steps. Even an extension to every fixed polynomial
exponent would leave gains tending to zero. An average bound $`C`$ alone
does not supply those rough windows. A term divisible by 2 is compatible
with a per-step budget larger than $`\log(3/2)`$.
If the lower mean is zero, arbitrarily long windows avoiding each fixed
finite set of primes *do* follow by counting, but the bound on the number of
root prime factors does not. The local graph at weight seven permits
cycles without establishing actual orbits. [balance.md](balance.md)
gives an unconditional obstruction even when one retains arbitrarily many
fixed valuations and exact congruences in a one-step graph.

## A conditional obstruction for entire finite blocks

Here assume **Dickson's conjecture** for admissible finite families of
nonproportional integral linear forms with positive leading coefficients.
For every fixed $`T\ge1`$ and $`\varepsilon>0`$, arbitrarily large starting
integers have all of their first $`T`$ ratios in $`(2-\varepsilon,2+\varepsilon)`$.
This is a conditional result about varying starts. It is not used as a theorem
about real orbits without that hypothesis. Finiteness of the liminf for each
fixed iterate under a tuple conjecture is older work, discussed by
[Maier, pp. 123–124](https://www.impan.pl/en/publishing-house/journals-and-series/colloquium-mathematicum/all/49/1/104461/on-the-third-iterates-of-the-and-functions).
The construction here controls every individual ratio by the same constant.

Let $`M`$ be the product of the odd primes through $`T+1`$.
Choose $`\eta>0`$ so that $`2\exp(2\eta)<2+\varepsilon`$.
We construct fixed integers $`b_0,\ldots,b_T`$, independent of the
later prime-tuple parameter, such that

* each $`b_i`$ is an even square, $`b_i\equiv1\pmod M`$ and
  $`2\sigma(b_i)\equiv1\pmod M`$;
* the sum of $`w(p)=\log(p/(p-1))`$ on its odd prime support is less than
  $`\eta`$, and the factor at 2 alone gives a ratio greater than
  $`2-\varepsilon`$;
* $`\sigma(b_i)\mid b_{i+1}`$ for $`i<T`$.

At step $`i`$, take the set of primes consisting of 2 and the factors of
$`\sigma(b_{i-1})`$, the latter omitted at step 0. They are coprime to
$`M`$; their odd weight will be less than $`\eta/2`$.
Raise each $`p`$ to $`L-1`$ with $`L`$ a sufficiently large prime
$`1\bmod M\varphi(M)`$, taking the exponent high enough for divisibility
and for the factor at 2. Each power and its sum are 1 modulo $`M`$
(by testing the primes dividing $`M`$, including the case $`p\equiv1`$).
Adjoin a new odd prime $`u\equiv1\pmod M`$ of weight below $`\eta/2`$,
with exponent $`L'-1`$ for a large prime $`2L'\equiv1\pmod M`$.
Its power is 1 and its sum is $`L'\pmod M`$. With $`M=1`$ all these
congruences are vacuous. By the order estimate in [balance.md](balance.md),
the prime factors of the new divisor sum have total weight below $`\eta/2`$
by choosing these exponent primes large after the bases are fixed.
All the sums are odd. This proves the induction using only Dirichlet's
theorem and elementary order bounds.

Put $`d_i=b_{i+1}/\sigma(b_i)`$. It is even and $`d_i\equiv2\pmod M`$.
Define $`P_T(x)=x`$, $`P_i(x)=d_iP_{i+1}(x)-1`$.
The leading coefficients are positive. The zeros are distinct because setting
one later form to zero makes all earlier ones strictly negative. For any
prime $`r\le T+1`$, choosing $`x\equiv1\pmod r`$ makes all forms 1
modulo $`r`$, including at 2. For $`r>T+1`$, a form whose leading coefficient
vanishes modulo $`r`$ might in principle vanish identically. To exclude this
possibility we must also ensure that each form is primitive.

For clarity, the following extra choices are made **during** the induction,
not after the exponents have been fixed. For $`0\le j\le i`$ define
```math
 S_{j,i}=1+d_j+d_jd_{j+1}+\cdots+d_j\cdots d_{i-1},
 \qquad S_{i,i}=1.
```
Require that $`d_i`$ be coprime to every $`S_{j,i}`$. Indeed if a prime
$`r`$ divides a leading coefficient of $`P_j`$, take the first
$`i\ge j`$ with $`r\mid d_i`$. Then $`P_j\equiv-S_{j,i}\pmod r`$,
which will be nonzero.

To achieve this, maintain that $`\sigma(b_i)`$ is coprime to every
$`S_{j,i}`$. At stage $`i\ge1`$, the support of $`d_{i-1}`$ is contained
in that of $`b_i`$, consisting only of 2, the primes of $`\sigma(b_{i-1})`$,
and the new auxiliary $`u`$. The previous $`S_{j,i-1}`$ are odd, the old
primes are safe by induction, and choose $`u`$ larger than all these
integers. To maintain the assertion at stage $`i`$, write for $`j<i`$
```math
 \sigma(b_{i-1}) S_{j,i} =
 \underbrace{\sigma(b_{i-1}) S_{j,i-1}}_{A_j}
 +\underbrace{(d_j\cdots d_{i-2})}_{B_j} b_i.
```
Both coefficients are positive and known before choosing exponents in
$`b_i`$; an empty product is 1. There are no such conditions at stage 0.

Choose the exponent of $`u`$ **first**, then the exponents on the other
bases one at a time. If the current base is $`p`$, let $`U`$ be the product
of powers already fixed at this stage. Choose its exponent prime $`L`$
(or $`L'`$ at the first base) larger than every base and every
$`A_jp+B_j U`$. For every base after the first impose additionally
$`L\equiv1\pmod {r-1}`$ for every prime $`r`$ in the outputs of already
fixed powers at this stage. These conditions are compatible since only
the first prime has a possibly non-1 prescription. For each prime $`r`$
in the output of the current power, $`r>L`$ (using $`L'`$ if first),
$`p^{L-1}\equiv p^{-1}\pmod r`$, and every later power is 1 modulo $`r`$
by construction. Thus $`p(A_j+B_j b_i)\equiv A_jp+B_jU\not\equiv0\pmod r`$.
This proves coprimality even though the new constants depend on $`b_i`$.

The forms are now primitive. For $`r>T+1`$ they forbid at most $`T+1`$
residues together, and we have proved admissibility at every prime.
Apply Dickson's conjecture and take the simultaneous prime values $`P_i(x)`$
larger than every $`b_j`$ and large enough that $`1+1/P_i(x)<\exp(\eta)`$.
Then for $`0\le i<T`$
```math
 \sigma(b_i P_i(x))=\sigma(b_i)(P_i(x)+1)=b_{i+1}P_{i+1}(x).
```
These are actual consecutive iterates under the stated hypothesis. Their
ratios are $`R(b_i)(1+1/P_i(x))`$ in the claimed range.
In particular, a uniform theorem requiring a gain greater than $`c^T`$
over some fixed length $`T`$ for all sufficiently large starts, with even
one fixed $`c>2`$, would refute Dickson's conjecture. The obstruction
does not apply to lengths proportional to the logarithm of the input.

## Small unconditional comparison

For any integer modulus $`M\ge1`$ and fixed prime cutoff, one can even
make **both** ratios arbitrarily close to 1 with the first two integers
equal to 1 modulo $`M`$. Choose a large prime $`p\equiv1\pmod M`$,
then a much larger prime $`L\equiv1\pmod M`$. Take $`m=p^{L-1}`$.
The first ratio is at most $`p/(p-1)`$; the next input $`\Phi_L(p)`$
is 1 modulo $`M`$, with all factors larger than $`L`$ and logarithmic ratio
at most $`\log p/\log L`$. This also illustrates the change of quantifiers
between a small number of steps from varying starts and a single long orbit.

## A concrete limit of a short small-prime test

The function `rough_window` in [verify.py](../checks/verify.py) supplies 102
distinct primes. Set $`a`$ equal to the square of their product.
Then $`a`$ has 1190 digits and $`b=\sigma(a)`$ is the square
of a number with 58 distinct prime factors. None of
$`a,b,\sigma(b)`$ has a prime factor at most 11. The first two
ratios are less than 1.060 and 1.567 respectively. The script
checks primality by division, factors every $`p^2+p+1`$ exactly
and uses the full exponents in the next divisor sum. It also
checks that the third integer is **not** a square. This falsifies
the claim that every three consecutive iterates have a factor at
most 11 somewhere. It gives no family of unbounded lengths or cutoffs.
