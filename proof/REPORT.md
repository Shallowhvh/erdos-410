# Proof review for Erdős Problem 410

## 1. Result

**Theorem.** Let \(a_0=n\ge2\) be an integer and \(a_{j+1}=\sigma(a_j)\), where \(\sigma\) is the sum of positive divisors. Then
\[
a_k>\left(\frac{k}{1848}\right)^{14}\qquad(k\ge1),
\]
uniformly in \(n\).

The \(40/3\) endpoint is valid. The exact divisor-sum ratio eliminates the last \((2,2,2)\to(3,1)\) allocation at that endpoint. At \(14\), a common prime cutoff resolves the other tight comparisons. The main proof provisionally retains that one edge and instead excludes the return path \((3,1)\to(2,2,2)\to(3,1)\) modulo \(7\). An independent perfect-power argument at the end of Section 6 also excludes the individual edge.

This theorem gives a polynomial lower bound. The limit \(a_k^{1/k}\to\infty\) in Problem 410 remains open. [Erdős Problem 410](https://www.erdosproblems.com/410)

## 2. Eleven steps and the perfect-power input

For each \(i\ge0\), put
\[
A=a_i,\qquad x=A^{1/14},\qquad Y=\max(11,2x),\qquad
R=\sqrt{A(1+1/Y)}.
\]
Suppose \(a_{i+11}<A(1+1/Y)\). A prime \(p\le Y\) in any term \(a_{i+j}\), \(0\le j\le10\), would give
\(\sigma(a_{i+j})\ge a_{i+j}(1+1/p)\ge A(1+1/Y)\), contrary to monotonicity. Thus all eleven terms \(a_i,\ldots,a_{i+10}\) are odd and have all their prime divisors greater than \(Y\). By multiplicativity, an odd integer has odd divisor sum exactly when it is a square. Write \(a_{i+j}=s_j^2\) for \(0\le j\le9\). Then \(s_j<R\), and
\[
R\le (Y/2)^7\sqrt{12/11}<Y^7/100<Y^7/64 .
\]
Consequently \(\Omega(s_j)\le6\), where \(\Omega\) counts prime factors with multiplicity. In particular the strict cutoff works at \(14\) itself.

We use the proved cases of the Nagell–Ljunggren equation \((z^m-1)/(z-1)=w^q\), \(z,w>1,\ m>2,\ q\ge2\). In Theorem NL(i), (ii), and (iv), a square, a length divisible by \(3\), or a cube with \(m\not\equiv5\pmod6\), respectively, forces one of the three listed exceptional solutions. It follows that \(\sigma(p^{2e})\) is never a square for our primes \(p>Y\) and \(e\ge1\), that \(\Phi_3(p)\) is never a proper perfect power for prime \(p\), and that \(\Phi_7(p)\) is neither a square nor a cube. The first assertion excludes pure prime powers at \(s_0,\ldots,s_8\), since each has a following square. In particular there are eight edges between mixed roots \(s_0,\ldots,s_8\), with the extra rough square \(s_9^2\) available after the last target. [Bugeaud and Mihăilescu, Theorem NL](https://irma.math.unistra.fr/~bugeaud/travaux/PredaYann1.pdf#page=1)

A profile records the exponents of the distinct primes of a root. In the table and the checker, \(31\) means \((3,1)\), and similarly for other digit strings. Write \(P=22,\ H=33,\ T=222,\ C=31,\ D=221,\ E=2211,\ Q=32\), and \(S_m=1^m\). For each edge \(s\to t\) in the proof there is a following rough square \(u^2=\sigma(t^2)\), where \(t^2=\sigma(s^2)\).

## 3. Local rules and the endpoint estimates

For a root exponent \(1,2,3,4,5\), the corresponding factor of \(\sigma(s^2)\) is respectively
\[
\Phi_3(p),\quad \Phi_5(p),\quad \Phi_7(p),\quad
\Phi_3(p)\Phi_9(p),\quad \Phi_{11}(p).
\]
For \(d=3,5,7,11\), \(\Phi_d(p)=1+p+\cdots+p^{d-1}\); also \(\Phi_9(p)=1+p^3+p^6=\Phi_3(p^3)\). If a prime \(r>Y\) divides \(\Phi_d(p)\), then \(p\) has order \(d\) modulo \(r\). For prime \(d\), this follows from the geometric sum, since \(p\equiv1\pmod r\) would give \(r\mid d\). For \(d=9\), any proper divisor of \(9\) as order would give \(p^3\equiv1\pmod r\) and \(r\mid3\). Thus \(r\equiv1\pmod d\). If its exponent in \(t\) is \(e\), its contribution to \(\sigma(t^2)\) is \(2e+1\) modulo \(d\).

**Targets of a \(\Phi_3\) factor.** A prime dividing \(\Phi_3(p)\) must have exponent \(2,3,\) or \(5\) in \(t\), since exponents \(1,4\) force \(3\mid u\). The number of primes of \(t\) congruent to \(1\pmod3\) with exponent \(2\) or \(5\) is even. In the following square those factors contribute \(-1\) modulo \(3\), and the other factors contribute \(1\). If \(\Phi_3(p)\) has one prime in its support, it equals that prime \(\ell>Y^2\) by Theorem NL(ii). In a target of weight \(h=\Omega(t)\), this gives \(t>Y^{h+e}\). It excludes one-prime support for weight \(5\) or \(6\) and for exponent \(3\) in weight \(4\), including the equality \(h+e=7\). For weights at most \(4\), the only remaining mixed possibility is two exponent-\(2\) primes, by parity. In weights \(5\) and \(6\), requiring two eligible primes leaves \(D,H,T,E\), after parity excludes \(32\) and \(321\). Hence the only targets are
\[
\mathcal T_3=\{P,D,H,T,E\}.
\]
When all target primes are \(1\pmod3\), this reduces to \(P,H\): exponents \(1,4\) are forbidden and \(T\) has three exponent-\(2\) primes. This applies to squarefree sources and to \(41,411\) because primes dividing \(\Phi_9\) are \(1\pmod3\) as well.

**Three checks for target \(H\).** Write \(t=u^3v^3\). Both output primes are less than \(R^{1/3}/Y<Y^{4/3}\). Thus every \(\Phi_5(p)>Y^4\) contributing to \(t^2\) uses at least four prime constituents, even at \(B=14\), and a \(\Phi_3(p)\) must use both primes by the preceding support rule.

- If the source has exponent \(3\), some prime \(r\) of \(t\) divides \(\Phi_7(p)\), so \(r\equiv1\pmod7\). It has exponent \(3\) in \(t\), so \(7\mid\sigma(t^2)\). This rules out the edge with one term after \(t^2\), independently of the exponent parameter.
- If the source has exponent \(4\), the two prime factors of \(t\) must both divide \(\Phi_3(p)\). Since \(p^3\equiv1\pmod{\Phi_3(p)}\), \(\Phi_9(p)\equiv3\pmod{\Phi_3(p)}\). Their gcd divides \(3\), and \(t\) is coprime to \(3\), so their gcd is \(1\) here. There is no possible prime left for \(\Phi_9(p)>1\). This includes \(411\to H\) and uses only the target square and its roughness.
- If the source is \(T\), each of the three nonsquare \(\Phi_5\) values must use exactly four of the twelve constituents of \(t^2\). The only nonsquare possibilities are \(u^3v\) and \(uv^3\). The three distinct source primes give distinct values, which is impossible.

## 4. Derivation and table for all 23 profiles

The following rows give necessary possibilities. They deliberately retain some edges that could be removed by stronger local tests. The edge \(T\to C\) is provisional.

| Source | Permitted targets | Rule below |
|---|---|---|
| \(S_2,S_3\) | \(P,H\) | A |
| \(S_4,S_5,S_6\) | None | A |
| \(21,211,D,2111\) | \(H\) | B |
| \(E,21111\) | None | B |
| \(C,311\) | \(P,D,T,E\) | C |
| \(3111\) | None | C |
| \(41\) | \(P\) | D |
| \(411\) | None | D |
| \(42,321\) | \(E\) | D |
| \(51\) | \(P,D,H,T,E\) | D |
| \(P\) | \(S_2,C,H,S_4,411,3111,S_6\) | E |
| \(T\) | \(C,S_4,411,3111,S_6\) | E |
| \(H\) | \(P,2111,S_4,411,E,S_6\) | F |
| \(Q\) | Any profile in the table except \(P,H,T,Q\) | G |

**A. Squarefree sources.** Only \(P,H\) can occur by Section 3. For \(t=(\ell r)^2\), at most one of the distinct \(\Phi_3\) factors can be a single prime: two prime values would force both \(\ell,r>Y^2\) and \(t>Y^8\). Among factors using both primes, at most one has two constituents, namely \(\ell r\). Thus four distinct values need at least \(1+2+3+3=9\) constituents, more than the eight in \(t^2\). For \(H\), all \(\Phi_3\) factors use both primes. There is one possibility of length \(2\), namely \(uv\), and there are two of length \(3\), namely \(u^2v,uv^2\). Four distinct factors therefore use at least \(2+3+3+4=12\) constituents. Equality would leave the fourth factor \(u^2v^2\), a square. This excludes four or more source primes for either target.

**B. Sources with exponents \(1,2\) only, both present.** The \(\Phi_5\) factor cannot contribute to a target exponent \(2\) because it would force \(5\) in \(u^2\). This excludes \(P,T\), and into \(D=\ell^2r^2z\) forces a nonsquare \(\Phi_5(p)\mid z^2\), hence \(\Phi_5(p)=z>Y^4\). This gives \(t>Y^8\). Into \(E=\ell^2r^2zw\), the \(\Phi_3\) factors cannot contribute to \(z,w\), and the \(\Phi_5\) factors cannot contribute to \(\ell,r\). Thus their product is \(z^2w^2\). One \(\Phi_5\) cannot be a square, and two give \(zw>Y^4\) and \(t>Y^8\). Three such factors together with an exponent \(1\) would already exceed weight \(6\). Into \(H\), the weight-six sources \(E,21111\) have at least two exponent-\(1\) primes. The \(\Phi_3\) and \(\Phi_5\) lower counts of two and four constituents sum to the full twelve, forcing both distinct \(\Phi_3\) values to equal \(uv\). Thus \(H\) is excluded for those two sources as well.

**C. Sources with one exponent \(3\) and otherwise exponents \(1\).** Section 3 rules out \(H\). For \(3111\to P\), the \(\Phi_7\) factor exceeds \(Y^6\) and must have at least three constituents, since each target prime is less than \(\sqrt R/Y<Y^{5/2}\). The three distinct \(\Phi_3\) factors need at least \(1+2+3=6\) by A, exceeding the budget of eight together with \(\Phi_7\). Into \(D,T,E\), exponent-\(2\) primes are less than \(\sqrt{R/Y^3}<Y^2\), so no \(\Phi_3(p)>Y^2\) can be prime. Only two exponent-\(2\) primes can support \(\Phi_3\) (in \(T\) the count of primes \(1\pmod3\) must be even). The three distinct mixed factors need at least \(2+3+3=8\) constituents and therefore exhaust the two fourth powers. The residual \(\Phi_7\) would be the square \(z^2,z^4,\) or \(z^2w^2\), respectively. This includes \(3111\to E\).

**D. The other sources with a \(\Phi_3\) factor.** For \(41,411\), only \(P,H\) can occur. Section 3 excludes \(H\). For \(411\to P\), the \(\Phi_9\) exceeds \(Y^6\) and takes at least three constituents by the same target-prime bound as in C. The three distinct \(\Phi_3\) factors, including the one from the exponent-\(4\) prime, need at least six by A. For \(42,321\), the \(\Phi_5\) factor excludes \(P,T,D\) as in B, and Section 3 excludes \(H\), leaving \(E\). The general rule \(\mathcal T_3\) suffices for \(51\).

**E. Sources \(P,T\).** All target primes are \(1\pmod5\). Exponent \(2\) would force \(5\) in the following term. Exponents \(1,3\) give nonsquares modulo \(5\) in \(\sigma(t^2)\), and exponents \(4,5\) give squares. Checking the partitions of weight at most six, the even count of exponents \(1,3\) leaves exactly the displayed \(P\) row before extra exclusions. For \(T\), Section 3 excludes \(H\). Into \(S_2\), three distinct nonsquare \(\Phi_5\) factors consume four total constituents, so two of them must be distinct single primes \(r,z\). Each exceeds \(Y^4\), giving \(t=rz>Y^8\). Section 6 treats \(T\to C\).

**F. Source \(H\).** All target primes are \(1\pmod7\). Exponent \(3\) would force \(7\) in the following term, and the count of exponents \(1,2\) must be even because they give nonsquares modulo \(7\), while \(4,5\) give squares. Checking the partitions leaves the displayed row plus \(S_2,21\). To exclude those two, write \(s=p^3q^3\) with \(p<q\). The function \(\Phi_7(z)/z^6\) decreases on \(z>0\), so
\[
1<\frac{\Phi_7(q)}{\Phi_7(p)}<(q/p)^6
<\frac{s^2}{Y^{12}}<Y^2.
\]
For \(S_2\) the pair of distinct nonsquare factors with product \(r^2z^2\) has ratio \(r^2\) or \(z^2\). For \(21\), write the product as \(r^4z^2\). Up to swapping the factors, the exponent-vector pairs of nonsquares are
\((0,1)/(4,1)\), \((1,0)/(3,2)\), \((1,1)/(3,1)\), \((1,2)/(3,0)\), and \((2,1)/(2,1)\). The first three give ratios greater than \(Y^2\), the fourth gives a cube, and the fifth repeats the value. This excludes both targets at the endpoint as well.

**G. Source \(Q\).** Its \(\Phi_5\) factor excludes \(P,T\); its \(\Phi_7\) factor excludes \(H\). For \(Q\to Q\), write the target as \(u^3v^2\). The \(\Phi_7\) factor cannot enter \(u\), and the \(\Phi_5\) factor cannot enter \(v\), so \(\Phi_7=v^4\), a square. Also \(Q\) has no incoming edge by the other rows.

## 5. Path restrictions inherited from earlier roots

**Modulo \(5\).** In \(P\to S_2\to P\) or \(P\to H\to P\), both middle primes are \(1\pmod5\) because they come from \(\Phi_5\). The last term is \(3^2\) or \(7^2\), respectively, modulo \(5\), hence \(4\). A term of profile \(P\) is a fourth power and is \(1\pmod5\). Both three-root paths are impossible.

**Modulo \(7\).** The path \(H\to2111\to H\) gives \(5\cdot3^3\equiv2\pmod7\) for the last term because all middle primes are \(1\pmod7\). A rough term of profile \(H\) is a sixth power and is \(1\pmod7\).

After \(C\to P\) or \(H\to P\), both primes in \(P\) are \(1\pmod7\). For an \(H\) source all factors come from \(\Phi_7\). For a \(C\) source, if \(\Phi_7(p)\) used only one target prime, its valuation would be at most \(4\), and the square and cube exclusions would force it to equal that prime. This is larger than \(Y^6\), whereas each prime in \(P\) is less than \(\sqrt R/Y\). Thus both primes divide \(\Phi_7(p)\).

Following such a \(P\), a transition to \(H\) is impossible, since the next term is \(5^2\equiv4\pmod7\). A transition to \(C\) would give \(u^6v^2\equiv4\pmod7\), so \(v\equiv\pm2\pmod7\). But in any \(C\) with a further rough square, \(u\not\equiv1\pmod7\), since otherwise \(7\mid\Phi_7(u)\). Then \(\Phi_7(u)\equiv1\pmod7\), and the residues of \(\Phi_3(v)\) for \(v=1,\ldots,6\) modulo \(7\) are \(3,0,6,0,3,1\). Only \(1\) on that list is a nonzero square modulo \(7\). Thus \(v\equiv-1\pmod7\), contrary to \(v\equiv\pm2\pmod7\).

Finally suppose this \(P\) is followed by \(S_2\) and then \(H\). The two distinct nonsquare \(\Phi_5\) values giving \(z^2w^2\) must be \(z,zw^2\) up to renaming. They are both \(5\pmod7\). Hence \(z\equiv5\), \(w\equiv\pm1\pmod7\), and \(\Phi_3(z)\Phi_3(w)\equiv2\) or \(3\pmod7\), whereas \(H\) requires \(1\).

The \(P\)-to-\(C\) test just given uses the square after the last named root. The other tests in this section use only the named squares. All local QR and prime-order exclusions in the table can use the single square following the edge target.

## 6. The individually tight edge and its return

Suppose \(s=(p_1p_2p_3)^2\) has profile \(T\), and \(t=u^3v\) has profile \(C\). Write the \(\Phi_5\) factors as \(u^{a_j}v^{b_j}\), with sums \(6,2\) for the two exponents. Since \(F(z)=\Phi_5(z)/z^4\) strictly decreases, the ratio of the largest to smallest of the three factors is
\[
<\left(\frac{\max p_j}{\min p_j}\right)^4
<\frac{s^2}{Y^{12}}<Y^2 .
\]
If the \(v^2\) is assigned to one factor, the other two are distinct odd powers of \(u\) (a square \(\Phi_5\) is impossible), whose ratio is at least \(u^2>Y^2\). In the remaining split, the two factors with \(v\) have consecutive \(u\)-exponents \(h,h+1\), by the same ratio bound and distinctness. The pure power is \(u^{5-2h}\), so \(h=0,1,2\). For \(h=0\) one factor is \(v>Y^4\), giving \(t>Y^7\). For \(h=2\) the pure factor is \(u>Y^4\), also impossible. Up to relabeling, the only remaining allocation is
\[
\Phi_5(p_1)=u^3,\qquad \Phi_5(p_2)=u^2v,\qquad
\Phi_5(p_3)=uv. \tag{1}
\]

**Directly at \(40/3\).** Use the same window definition with \(Y=\max(11,2A^{3/40})\), so \(R<Y^{20/3}\) and all previous local estimates still hold. In (1) the exact ratio gives \(p_2>p_3\) and
\[
u=\frac{\Phi_5(p_2)}{\Phi_5(p_3)}
  =\left(\frac{p_2}{p_3}\right)^4\frac{F(p_2)}{F(p_3)}
  =p_1^{4/3}F(p_1)^{1/3}.
\]
Consequently
\[
s=p_1^{8/3}p_3^4 F(p_1)^{1/6}
         \sqrt{F(p_3)/F(p_2)}
  >p_1^{8/3}p_3^4>Y^{20/3},
\]
which contradicts \(s<R\). The strict factor has the required sign because \(F(p_1)>1\) and \(F(p_3)>F(p_2)\).

**Neighboring steps at \(14\).** Retain (1) provisionally. In the next rough square after \(C\) we have \(u\not\equiv1\) and \(v\equiv-1\pmod7\) by Section 5. For \(z=1,\ldots,6\) modulo \(7\), the values of \(\Phi_5(z)\) are \(5,3,2,5,4,1\). Since \(u^3\equiv\pm1\), (1) forces \(p_1\equiv-1\) and \(u^3\equiv1\pmod7\), so \(u\equiv2\) or \(4\). Then \(\{uv,u^2v\}\equiv\{3,5\}\pmod7\), and one of \(p_2,p_3\) is \(2\pmod7\). Thus at most one of the three \(p_j\) is \(1\pmod7\).

If the preceding root was \(b^3c\) of profile \(C\), every prime dividing \(\Phi_7(b)\) must be \(1\pmod7\). It can therefore use at most one \(p_j\), with valuation at most four in \(s^2\). The square and cube exclusions force \(\Phi_7(b)=p_j>Y^6\), and then \(s>Y^{16}\). This contradicts the common root bound and excludes \(C\to T\to C\). It uses the square after the final \(C\).

**Independent single-edge exclusion.** Bugeaud and Mihăilescu’s Theorem 1 implies that any Nagell–Ljunggren solution outside the three known exceptions has length with no prime divisor less than \(29\). In particular \(\Phi_5(p)\) for our prime bases \(p>Y\) cannot be a proper perfect power. This directly contradicts the first equation in (1) even at \(14\). The neighboring-step proof above uses only Theorem NL. [Bugeaud and Mihăilescu, Theorem 1](https://irma.math.unistra.fr/~bugeaud/travaux/PredaYann1.pdf#page=2)

## 7. Eight-edge exhaustion and the uniform bound

A \(P\) reached from \(C\) or \(H\) can take at most one more edge: the other live exits \(H,C\) are forbidden by Section 5, and through \(S_2\) a further edge to \(P\) or \(H\) is forbidden. All other exits are terminal. Thus from \(H\) there are at most two edges, using also the ban on \(H\to2111\to H\). From \(C\) there are at most four edges: the longest upper bound is \(C\to D\to H\) followed by two more edges. The exit via \(P\) inherits the preceding-prime restriction, and the exit via \(T\) cannot return to \(C\). From \(T\) there are at most five edges, by the possible exit to \(C\). From an unrestricted \(P\) there are also at most five: leaving through \(S_2\) cannot return directly to \(P\) and leaving through \(C\) uses at most four further edges. Every remaining row except \(Q\) now gives at most six edges. Since \(Q\) is initial only, all paths have at most seven edges.

The [companion checker](check_graph.py) expands words one edge at a time from the 23 rows in Section 4, discarding a word when it ends in one of the forbidden subpaths. With (1) provisionally allowed and with the earlier path restrictions imposed, it finds **228** length-eight words in the hand table. Every one contains \(C\to T\to C\). For example,
\[
S_2\to P\to C\to T\to C\to D\to H\to P\to S_2.
\]
Without the return restriction the table even admits arbitrary repetitions of \(C,T\). Those words are excluded arithmetically by Section 6. With either the direct \(40/3\) exclusion or the \(14\) return restriction, the eighth layer is empty. The word
\[
Q\to S_2\to P\to C\to D\to H\to P\to S_2
\]
still passes the necessary conditions and illustrates why this enumeration needs eight edges. **The realizability of this seven-edge word, or of the other remaining nontrivial words, is unverified by this audit.** The checker also reruns the enumeration with an independently generated local table from valuation vectors. See the appendix for its necessary tests.

The assumed eleven-step window would supply eight edges, with \(s_9^2\) a rough square available even after \(s_8^2\). Thus \(a_{i+11}\ge A(1+1/Y)\) for every \(i\) and every starting value. For \(x=A^{1/14}\), the derivative on \(0\le z\le1/11\) gives
\[
a_{i+11}^{1/14}-x
 \ge\frac{x}{14Y}(12/11)^{-13/14}
 >\frac{11x}{168Y}\ge\frac1{168}.
\]
Here \(Y\le11x\) because \(x\ge1\). Monotonicity and iteration over complete blocks give \(a_k^{1/14}\ge 1+\lfloor k/11\rfloor/168>k/1848\), as claimed. This derivation requires no initial size threshold.

## 8. Source audit and attribution

Neon’s retrieved \(k^{13}\) draft used ten steps and a six-edge maximum. Its displayed six-edge example contains an edge excluded by its own table, \(21\to31\). The repaired table allows seven-edge words of the kind displayed in Section 7, so the original path-length justification is insufficient. Its squarefree-to-\(P\) count also skipped the candidate pair of two single-prime factors. Rule A supplies the missing size check. Rule C supplies the missing \(3111\to2211\) case, and Rule E explicitly handles \(222\to S_2\). The later Neon draft gives the corrected eleven-step approach and the modulo-\(7\) return argument for \(B<14\). Its residue sentence should say that only \(1\) **among the listed values of \(\Phi_3\)** is a nonzero quadratic residue modulo \(7\); the nonzero quadratic residues themselves are \(1,2,4\). The common cutoff closes the five endpoint comparisons it left tight at \(14\).

The separate ChatGPT manuscript and the exact repaired \(k^{13}\) draft were not available to compare verbatim. This report verifies the named \(40/3\) arguments from the user’s brief and the two retrieved Gemini drafts, and gives an independent full proof. Gemini Neon supplied those drafts, including the original neighboring-step congruence. Three GPT‑6.2 Astra reviewers independently rebuilt the endpoint, rebuilt and coded the valuation check, and attacked the \(14\) endpoint. The supervising Codex session reconciled the proofs, derived the hand table and uniform constant, and ran both graph checks. Priority is unclaimed. The exponent \(14\) leaves the next problem of weight-seven profiles for any extension immediately above it. [Erdős, Granville, Pomerance and Spiro, original problem reference](https://math.dartmouth.edu/~carlp/iterate.pdf) · [Cohen and te Riele, *Iterating the Sum-of-Divisors Function*](https://ir.cwi.nl/pub/10355)

## Appendix. What the independent valuation sieve checks

For a source profile \(\mathbf a\) and a target profile \(\mathbf b\), enumerate vectors \(\mathbf v\) of prime valuations for every cyclotomic factor from each source exponent \(a\). Their column sums must be \(2\mathbf b\). Write \(m=\deg\Phi_d\), \(W=\sum v_j\), \(b_*=\sum b_j\), \(a_*=\sum a_j\), \(M=\Phi_d(p)\), \(C_*=\max v_j/b_j\), and \(c_*=\min v_j/b_j\). From \(r_j>Y\) and \(t=\prod r_j^{b_j}<Y^7/64\) we obtain
\[
Y^m<M\le t^{C_*}Y^{W-C_*b_*}
   <Y^{C_*(7-b_*)+W}.
\]
Also \(M\ge t^{c_*}Y^{W-c_*b_*}\) and \(M<2p^m\le2s^{m/a}Y^{-(m/a)(a_*-a)}\). When \(\Delta=m/a-c_*\ge1/6\), \(s\le t\) and \(2s^\Delta<Y^{7\Delta}\) imply
\[
W-c_*b_*+(m/a)(a_*-a)<7\Delta.
\]
A factor supported on just \(r_j\) also gives \(r_j>Y^{m/v_j}\). The sieve combines those individual lower bounds in the product for \(t\).

The other tests reject perfect powers of \(\Phi_3\), squares of the other factors, and cubes of \(\Phi_7\) by Theorem NL. Equal factors with the same cyclotomic index at distinct bases are rejected by strict increase. A nonzero valuation in a \(\Phi_d\) column requires the corresponding target prime to be \(1\bmod d\) and excludes \(d\mid 2b_j+1\). Finally the sieve asks whether \(\sigma(t^2)\) can be a nonzero square modulo \(3,5,7,11\), using the forced congruences and allowing all other unit residues independently. These are only necessary conditions. The sieve can retain or discard different local rows from the hand table; both checks end at zero eight-edge words.

Run from this directory with `python3 check_graph.py`.

