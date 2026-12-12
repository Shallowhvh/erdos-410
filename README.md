# Iterating the sum of divisors · Erdős Problem #410

**Open.** Start with any integer $`a_0=n\ge 2`$ and set $`a_{j+1}=\sigma(a_j)`$, where $`\sigma`$ sums all positive divisors.
[Erdős Problem #410](https://www.erdosproblems.com/410) asks whether $`a_k^{1/k}\to\infty`$ for every fixed start. This work gives partial results. We have no proof or counterexample to the limit.

## December 12, 2026 · New results and proof drafts

| Finding | Verification |
|---|---|
| [Prime sixth powers recur](research/2026-12/orbits/smallcap.md). In every orbit, infinitely many terms are divisible by $`p^6`$ for some prime $`p`$. The prime may change with the term. | **Fully proved in Lean** in [Sixth.lean](research/2026-12/formal/Sixth.lean), including a [finite certificate](research/2026-12/checks/smallcap.json) checked by the Lean kernel. |
| [Proposed uniform growth bound](research/2026-12/growth/superpolynomial.md). For every real $`b>0`$ there is a cutoff $`K(b)`$ such that $`a_k>k^b`$ for every $`n\ge2`$ and $`k\ge K(b)`$. | **Written proof awaiting expert review.** [Two arguments](research/2026-12/REVIEW.md) share algebraic lemmas. Lean checks selected steps. The cutoff is ineffective as presented. |
| [What failure would require](research/2026-12/orbits/blocks.md). Some fixed $`C>0`$ would bound the average log gain on **every suffix** of arbitrarily long prefixes of one orbit. | [Lean equivalence](research/2026-12/formal/SlowPrefixes.lean). The further [restriction to a sparse set](research/2026-12/orbits/exceptional-runs.md) uses written counting estimates. |

[Research index](research/2026-12/README.md) · [Review guide](research/2026-12/REVIEW.md) · [Claude audit and responses](research/2026-12/AUDIT.md) · [Report a problem](https://github.com/Shallowhvh/erdos-410/issues)

### Why the question remains open

For each fixed start, the quantity to control is

```math
\frac{\log a_k}{k}
=\frac{\log n}{k}+\frac{1}{k}\sum_{j=0}^{k-1}\log\frac{\sigma(a_j)}{a_j}.
```

The average must tend to infinity. Even $`2^k`$ outgrows every fixed power of $`k`$, while its $`k`$-th root stays at 2. A prime power contributes at most $`\log(p/(p-1))`$ to a single log gain, regardless of its exponent. The missing step is to force enough cumulative growth across the gaps between favorable terms.

### Reproduce the December 12 checks

Run from the repository root with Python 3.9+ and the Lean toolchain specified in [lean/lean-toolchain](lean/lean-toolchain).

```sh
(cd lean && lake exe cache get)       # fetch the mathlib cache on first use
./research/2026-12/verify.sh sixth    # certificate and complete sixth-power proof
./research/2026-12/verify.sh          # all checks, including the above
```

See the [verification guide](research/2026-12/README.md#verification) for the precise scope of the machine checks.

## December 4, 2026 · Explicit degree-14 bound

**Theorem.** For every integer $`n\ge2`$ and every $`k\ge1`$,

```math
a_k>\left(\frac{k}{1848}\right)^{14}.
```

The elementary bound is $`a_k\ge n+k`$. The degree-14 estimate is uniform in $`n`$. Our December 4 literature search found no prior uniform polynomial lower bound of this kind. We make no priority claim.

### Verification of the degree-14 bound

| Component | Status |
|---|---|
| Written proof ([`proof/REPORT.md`](proof/REPORT.md)) | Complete. Audited by AI reviewers (see disclosure). **Not yet checked by a human expert.** |
| Finite graph check ([`proof/check_graph.py`](proof/check_graph.py)) | Reproducible, ~1 s. Two independent local tables both give zero eight-edge walks. |
| Lean 4 / Mathlib ([`lean/`](lean)) | **Partial.** Lean verifies the slow-window structure, the deduction from block growth and the graph exhaustion. The theorem is assembled conditional on one hypothesis, `NoSlowWindow`, which is not yet formalized. |
| Paper draft ([`paper/erdos410_k14.tex`](paper/erdos410_k14.tex)) | Draft awaiting compilation and review. |

Corrections and counterexamples to any step are very welcome. Please open an issue.

### Idea of the proof

1. **Slow windows are rigid.** If eleven consecutive steps from $`A=a_i`$ grow by less than a factor $`1+1/Y`$, $`Y=\max(11,2A^{1/14})`$, then the first eleven terms $`a_i,\ldots,a_{i+10}`$ have all prime factors greater than $`Y`$. The first ten of those terms are odd squares. The size bound gives at most six prime factors per root, counted with multiplicity. Excluding prime-power roots at the first nine positions leaves 23 possible exponent profiles for the eight-edge graph check.
2. **Local obstructions.** Factoring $`\sigma(s^2)`$ into cyclotomic values $`\Phi_d(p)`$, combined with prime-order congruences, quadratic residues mod 3, 5, 7, size bounds, and proved cases of the Nagell–Ljunggren equation ([Bugeaud–Mihăilescu](https://irma.math.unistra.fr/~bugeaud/travaux/PredaYann1.pdf), Theorem NL and Theorem 1), restricts which profile can follow which.
3. **No long walk.** The resulting graph, with a few three- and four-step exclusions mod 5 and 7, has no walk of eight edges, so slow windows cannot exist. Then $`a_{i+11}^{1/14}\ge a_i^{1/14}+1/168`$, and $`11\cdot168=1848`$.

### Reproduce the earlier checks

```bash
python3 proof/check_graph.py           # checks layer counts and excludes 8-edge walks
(cd lean && lake exe cache get && lake build)   # prints the axioms used (standard only)
python3 k15/sieve15.py                 # exponent-15 exploration (see below)
```

The Lean declarations in [Axioms.lean](lean/Erdos410/Axioms.lean) named `walks_eight_empty`, `bound_of_blocks`, `slow_window`, `main_of_noSlowWindow` depend only on `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.

### Why the same approach stalls at exponent 15

At exponent 15 a root may have seven prime factors. The same local method then leaves **2-cycles** in the profile graph, for example $`(1,1)\leftrightarrow(5,2)`$ and $`(1,1,1,1)\leftrightarrow(3,2,2)`$, so these local rules alone allow walks of arbitrary length. Using Bugeaud–Mihăilescu Theorem 1 reduces the 2-cycles from 24 to 14 ([`k15/sieve15.py`](k15/sieve15.py)). Whether actual iterates realize these cycles remains open in this analysis.

## Related work (checked December 4, 2026)

- P. Erdős, A. Granville, C. Pomerance and C. Spiro pose the question in [*On the normal behavior of the iterates of some arithmetic functions*](https://math.dartmouth.edu/~carlp/iterate.pdf#page=6) (1990), p. 169, problem (iii).
- [erdosproblems.com/410](https://www.erdosproblems.com/410) lists the problem as open. The statement is formalized in [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (`ErdosProblems/410.lean`).
- Y. Yu’s [Zenodo preprint](https://zenodo.org/records/24763140) (December 2, 2026) reports that every 28-term block above $`131071^{17}`$ contains a term with $`\ge23`$ prime factors or an odd prime square divisor. It is a structural result with no growth bound.
- G. L. Cohen and H. J. J. te Riele give computational results in [*Iterating the sum-of-divisors function*](https://ir.cwi.nl/pub/4920/04920D.pdf).

## Use of AI

[@Shallowhvh](https://github.com/Shallowhvh) led the project, set the research targets, and coordinated the proof-development and review sessions. The work received substantial AI assistance.
- **Gemini ("Neon")** wrote the drafts for exponents below 14, including the mod-7 return argument and the exponent-15 exploration.
- **Codex with GPT-6.2 reviewers** produced the exponent-14 endpoint argument, the transition table, the constant, and `check_graph.py`.
- **Claude (Anthropic)** independently audited the exponent-14 proof, verified the Nagell–Ljunggren citations against the source, did the literature search, wrote the Lean development, the exponent-15 rerun, and the December 4 write-up.

For the December 12 update, **Codex** developed the research drafts, verification files and responses to review. **Claude Opus and Sonnet** reviewed the shorter growth argument. Opus also examined the longer route. The [audit notes](research/2026-12/AUDIT.md) document their concerns and the follow-up checks.

Independent human expert review is still pending.

## License

[CC BY 4.0](LICENSE)
