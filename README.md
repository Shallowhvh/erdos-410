# A polynomial lower bound for iterated divisor sums (Erdős Problem #410)

Research note, December 4, 2026

Let $\sigma$ be the sum-of-divisors function and $a_0=n\ge 2$, $a_{j+1}=\sigma(a_j)$.
[Erdős Problem #410](https://www.erdosproblems.com/410) asks whether $a_k^{1/k}\to\infty$ for every $n$, i.e. whether the orbit eventually outgrows every exponential. That problem is **open**, and this repository does not resolve it.

**Theorem.** For every integer $n\ge2$ and every $k\ge1$,

$$
a_k>\left(\frac{k}{1848}\right)^{14}.
$$

The trivial bound is $a_k\ge n+k$. This is a polynomial bound, uniform in $n$. We did not find a uniform polynomial lower bound of this kind in the literature we checked (see below); that is a bounded search, not a priority claim.

## Status (please read)

| Component | Status |
|---|---|
| Written proof ([`proof/REPORT.md`](proof/REPORT.md)) | Complete. Audited by AI reviewers (see disclosure). **Not yet checked by a human expert.** |
| Finite graph check ([`proof/check_graph.py`](proof/check_graph.py)) | Reproducible, ~1 s. Two independent local tables both give zero eight-edge walks. |
| Lean 4 / Mathlib ([`lean/`](lean)) | **Partial.** Machine-checked: slow-window structure, block growth ⇒ bound, and the graph exhaustion. The theorem is assembled conditional on one hypothesis, `NoSlowWindow`, which is not yet formalized. |
| Paper draft ([`paper/erdos410_k14.tex`](paper/erdos410_k14.tex)) | Draft; not yet compiled or refereed. |

Corrections and counterexamples to any step are very welcome. Please open an issue.

## Idea of the proof

1. **Slow windows are rigid.** If eleven consecutive steps from $A=a_i$ grow by less than a factor $1+1/Y$, $Y=\max(11,2A^{1/14})$, then the first eleven terms $a_i,\ldots,a_{i+10}$ have all prime factors greater than $Y$. The first ten of those terms are odd squares. The size bound gives at most six prime factors per root, counted with multiplicity. Excluding prime-power roots at the first nine positions leaves 23 possible exponent profiles for the eight-edge graph check.
2. **Local obstructions.** Factoring $\sigma(s^2)$ into cyclotomic values $\Phi_d(p)$, combined with prime-order congruences, quadratic residues mod 3, 5, 7, size bounds, and proved cases of the Nagell–Ljunggren equation ([Bugeaud–Mihăilescu](https://irma.math.unistra.fr/~bugeaud/travaux/PredaYann1.pdf), Theorem NL and Theorem 1), restricts which profile can follow which.
3. **No long walk.** The resulting graph, with a few three- and four-step exclusions mod 5 and 7, has no walk of eight edges, so slow windows cannot exist. Then $a_{i+11}^{1/14}\ge a_i^{1/14}+1/168$, and $11\cdot168=1848$.

## Reproduce

```bash
python3 proof/check_graph.py           # layer counts; asserts no 8-edge walk
(cd lean && lake exe cache get && lake build)   # prints the axioms used (standard only)
python3 k15/sieve15.py                 # exponent-15 exploration (see below)
```

Lean output (`lean/Erdos410/Axioms.lean`): `walks_eight_empty`, `bound_of_blocks`, `slow_window`, `main_of_noSlowWindow` depend only on `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.

## Exponent 15: a negative result

At exponent 15 a root may have seven prime factors. The same local method then leaves **2-cycles** in the profile graph, for example $(1,1)\leftrightarrow(5,2)$ and $(1,1,1,1)\leftrightarrow(3,2,2)$, so these local rules alone allow walks of arbitrary length. Using Bugeaud–Mihăilescu Theorem 1 reduces the 2-cycles from 24 to 14 ([`k15/sieve15.py`](k15/sieve15.py)). Whether actual iterates realize these cycles remains open in this analysis.

## Related work (checked December 4, 2026)

- P. Erdős, A. Granville, C. Pomerance, C. Spiro, *On the normal behavior of the iterates of some arithmetic functions* (1990): poses the question, problem (iii); no growth bound.
- [erdosproblems.com/410](https://www.erdosproblems.com/410) lists the problem as open. The statement is formalized in [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (`ErdosProblems/410.lean`).
- Y. Yu, [Zenodo preprint](https://zenodo.org/records/24763140) (December 2, 2026): every 28-term block above $131071^{17}$ contains a term with $\ge23$ prime factors or an odd prime square divisor. It is a structural result with no growth bound.
- G. L. Cohen and H. J. J. te Riele, *Iterating the sum-of-divisors function* (computational).

## Use of AI

[@Shallowhvh](https://github.com/Shallowhvh) led the project, set the research targets, and coordinated the proof-development and review sessions. The work received substantial AI assistance.
- **Gemini ("Neon")** wrote the drafts for exponents below 14, including the mod-7 return argument and the exponent-15 exploration.
- **Codex with GPT-6.2 reviewers** produced the exponent-14 endpoint argument, the transition table, the constant, and `check_graph.py`.
- **Claude (Anthropic)** independently audited the exponent-14 proof, verified the Nagell–Ljunggren citations against the source, did the literature search, wrote the Lean development, the exponent-15 rerun, and this write-up.

Human expert review is still pending. Treat the result accordingly.

## License

[CC BY 4.0](LICENSE)
