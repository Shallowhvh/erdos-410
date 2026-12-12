# Iterated divisor sums · December 12, 2026

[Project home](../../README.md) · [Proof review guide](REVIEW.md) · [Audit and responses](AUDIT.md) · [Reproduce the checks](#verification)

For $`n\ge 2`$, let $`a_0=n`$ and $`a_{j+1}=\sigma(a_j)`$, where $`\sigma`$ sums all positive divisors.
[Erdős #410](https://www.erdosproblems.com/410) asks whether $`a_k^{1/k}`$ tends to infinity for every fixed $`n`$. **Our verdict is OPEN.**

## A theorem about every orbit

**For every $`n\ge 2`$ and every $`N`$, there exist $`t\ge N`$ and a prime $`p`$ with $`p^6\mid a_t`$.** The prime can depend on the time. See the [elementary proof and certificate](orbits/smallcap.md) or the [Lean theorem](formal/Sixth.lean).

The proof uses 317 tracked primes. A finite table forces a sixth-power divisor within 160,808 steps of a hit on that list. To cover orbits that might avoid the whole list, the proof shows that an indefinitely avoiding tail with all exponents at most five would have fixed exponents for the primes that occur. An argument using first appearances then bounds the entire tail, contradicting strict increase.

## A growth claim for review

The proposed bound is uniform in the starting integer. Explicitly,

```math
\forall b>0\quad\exists K(b)\quad\forall n\ge2\quad\forall k\ge K(b),\qquad a_k>k^b.
```

We have two written arguments with a shared algebraic step. The proofs are drafts awaiting independent expert review. Neither uses the earlier [degree-14 bound](../../proof/REPORT.md). Neither gives a numerical cutoff.

1. **Start with the [counting argument](growth/superpolynomial.md).** In a range $`[X/2,X]`$ the gains between orbit terms sum to at most $`\log 2`$ on the log scale. Many visits would force many long stretches avoiding small primes. The argument bounds the number of possible starts of those stretches.
2. **Check the shared lemmas.** The [Laurent series argument](growth/series.md) converts a sufficiently controlled factorization into a finite system of linear maps. The [linear maps argument](growth/linear-paths.md) rules out arbitrarily long positive paths. The [audit](AUDIT.md) discusses the need for one evaluation functional, the spectral restriction and dense image.
3. **The [second route](growth/rough.md)** aims to bound the length of each individual stretch. It also needs the [degree estimate](growth/local-degree.md) and the [pairing of inverse branches](growth/pairing.md). These additional steps received less review.

For a fixed start, the limit in #410 is equivalent to having $`o(\log X)`$ terms **in total** up to $`X`$. Indeed, at $`X=a_k`$ there are exactly $`k+1`$ terms, and the count stays constant until $`a_{k+1}`$. The proposed $`X^{o(1)}`$ upper bound on the number of terms in $`[X/2,X]`$ would still allow one term in each successive dyadic interval.

## What would a counterexample require?

Write $`g_j=\log(\sigma(a_j)/a_j)`$. The [block and record argument](orbits/blocks.md) treats gaps and incomplete final blocks. Failure is equivalent to the existence of a fixed start and a fixed $`C>0`$ with arbitrarily large $`k`$ satisfying

```math
\sum_{j=k-h}^{k-1}g_j<Ch \qquad (1\le h\le k).
```

This follows by taking record lows of $`\log a_k-Ck`$ with slack in $`C`$. A small average on a single prefix gives no such pointwise control. The [sparse-set argument](orbits/exceptional-runs.md) locates long runs of these orbit values inside one thin set. The count still leaves room for a whole exceptional orbit.

A separate [one-step construction](orbits/balance.md) shows how even exact agreement on any fixed finite prime profile can coexist with a large change at the next step. Its starting integers vary. Repeating a loop in a profile graph need not correspond to any actual orbit.

There is also an [explicit example](orbits/blocks.md#a-concrete-limit-of-a-short-small-prime-test) of three consecutive iterates with **no prime divisor at most 11**. The [Python test](checks/verify.py) reconstructs the 1,190-digit start from 102 primes. This rules out that particular three-term strategy.

## Verification

Use Python 3.9 or later and the repository’s [Lean toolchain](../../lean/lean-toolchain). From the repository root, run the desired check.

```sh
./research/2026-12/verify.sh python   # certificate and finite tests, no Lean required
(cd lean && lake exe cache get)       # first Lean run, fetch the mathlib cache
./research/2026-12/verify.sh sixth    # certificate and five Lean files
./research/2026-12/verify.sh          # all Python checks and all 17 Lean files
```

The [runner](verify.sh) builds the existing Lean project and compiles the new files in a temporary directory. All 17 compiled with Lean 4.36.0. The reported axiom lists contained only `propext`, `Classical.choice` and `Quot.sound`. The hypotheses in conditional results still need to be supplied.

| Scope | What was checked |
|---|---|
| [Sixth powers](formal/Sixth.lean) | The full recurrence theorem. [Potential](formal/Smallcap.lean), [table verification](formal/SmallcapVerify.lean), [generated data](formal/SmallcapData.lean) and [first appearances](formal/Deterministic.lean). The named local corollary starts from 2, 3 or 5. The written version gives the stronger statement for the full list. |
| [Certificate](checks/smallcap.json) | The [Python checker](checks/check_smallcap.py) checks primality and all 1,585 prime and exponent pairs. There are 1,547 inequalities of minimum gain 2 and 38 forced overflows. The [exporter](checks/export_smallcap.py) must reproduce the Lean table byte for byte. |
| Growth argument | [Selection and pullback](formal/Selection.lean), [projections given overlap data](formal/Projection.lean), [polynomial translation](formal/PolynomialShift.lean), [phase lemma](formal/Phases.lean) and [parity obstruction](formal/Parity.lean). [Block growth](formal/BlockGrowth.lean) assumes `SigmaBlocks.WindowInput`. See the [remaining written steps](REVIEW.md#verification-boundary). |
| Slow prefixes | [Average identity, record equivalence and block criterion](formal/SlowPrefixes.lean) and a [one-sided maximal inequality](formal/Maximal.lean). The arithmetic counting estimates remain written arguments. |
| Other lemmas | [Synchronization](formal/Synchronization.lean), [return bound](formal/SigmaReturn.lean), [prime weights](formal/Potentials.lean) and [parity systems](formal/ParitySystem.lean) check specific statements under their displayed hypotheses. |
| Finite tests | [Orbit examples](checks/verify.py), [inverse series](checks/check_pairing.py), [degree-six audit calculation](checks/check_audit.py) and [chain tests](checks/check_chains.py). These test finite calculations only. |

## Further research notes

These supporting arguments are exploratory. In particular, estimates for most starts and constructions with varying starts leave the fixed-start problem open.

- **Prime exponents and returns.** [Fixed exponents](orbits/fixed-exponents.md), [variation](orbits/variation.md), [simultaneous arrivals](orbits/synchronization.md), [forced blocks](orbits/forced-blocks.md), [high multiplicity](orbits/high-multiplicity.md) and [prime weights](orbits/potentials.md).
- **Factorizations.** [Two prime places](support/two-primes.md), [concentration](support/concentration.md), [alignment](support/aligned.md) and [repeated allocations](support/repetitions.md).
- **Counting slow intervals.** [Slow trees](support/slow-trees.md), [rare blocks](support/rare-blocks.md), [inverse sieve](support/inverse-sieve.md) and [large prime factors](support/large-labels.md).
- **Varying starts.** [Typical blocks](support/typical.md), [long blocks](support/long-blocks.md), [chain counts](support/chain-count.md), [maximal blocks](support/maximal-blocks.md), [threshold](support/threshold.md), [third ratio](support/spikes.md) and [fourth ratio](support/fourth.md).
- **Prescribing residues.** [Finite blocks](support/finite-prescription.md), [growing blocks](support/long-prescription.md) and [second-image valuations](support/programming.md).

See the [project bibliography and credits](../../README.md#related-work-checked-december-4-2026). The question appears in [Erdős, Granville, Pomerance and Spiro, p. 169, problem (iii)](https://math.dartmouth.edu/~carlp/iterate.pdf#page=6). [Cohen and te Riele](https://ir.cwi.nl/pub/4920/04920D.pdf) give computational results. [Maier](https://www.impan.pl/en/publishing-house/journals-and-series/colloquium-mathematicum/all/49/1/104461/on-the-third-iterates-of-the-and-functions) studies third iterates with varying starts.
