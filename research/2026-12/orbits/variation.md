# How often a predicted exponent must fail

This strengthens the fixed-exponent consequence of
[synchronization.md](synchronization.md). It concerns one finite segment
$`a_0,\ldots,a_{N-1}`$. It also applies after any restart.

Fix $`C>0,\ 0<\delta\le1`$ and an integer period $`D\ge1`$. Suppose
$`\log a_{N-1}\le CN`$, and some prime occurs at least $`\delta N`$
times. Make one vertex for each pair $`v=(p,r)`$, where $`p`$ is
prime and $`r\bmod D`$ is a time class, which occurs at least
$`\eta N`$ times, with $`\eta=\delta/(2D)`$. Occurrence means
$`p\mid a_t,\ t\equiv r\bmod D,\ 0\le t<N`$.
Assign an arbitrary positive integer $`e_v`$ to each vertex, and put
```math
 b_v=\#\{t:\ v\text{ occurs and }v_p(a_t)\ne e_v\},
 \quad B=\sum_v b_v,\quad E=\max_v e_v .
```
These predictions may depend on the entire segment, e.g. modal positive
exponents. Several errors at the same time count separately in $`B`$.

**Proposition.** For sufficiently large $`N`$ depending only on
$`C,\delta,D`$,
```math
              B\gg_{C,\delta,D}\log\log N.                   \tag{1}
```
If $`s`$ is the number of vertices, then $`s\ll_{C,\eta}N/\log N`$
and
```math
              B+s\ge \frac{\eta N}{E+2}.                    \tag{2}
```
In particular if $`E=o(\log N)`$, then $`B\gg_{\delta,D} N/(E+2)`$
eventually. There are always $`\gg_{C,\delta,D}\log\log N`$
**distinct times** with an error. For $`E=o(\log N)`$, the bound on
$`s`$ also gives $`\gg_{C,\delta,D}(\log N)/(E+2)`$ such times,
since a single time accounts for at most $`s`$ errors.

## Reachability on the prefix

There is a vertex $`u_0`$ occurring at least $`2\eta N`$ times.
The bound on $`s`$ follows by summing log sizes over time. At most
$`D`$ vertices have the same base, so
```math
 CN^2\ge \eta N\sum_v\log p_v
       \ge \eta N\log((\lfloor s/D\rfloor+1)!).
```
Here and below $`p_v`$ denotes the base of $`v`$.

Attach an edge $`u=(p,r)\to v=(q,r+1)`$ of weight
$`c_{uv}=v_q(\sigma(p^{e_u}))`$ whenever this is positive.
For this construction initially allow the target to be outside the
vertex set. On any simple path of length $`h`$ all of whose sources
are vertices, the endpoint occurs at least as often as the start
minus $`h+B`$. Discard the last $`h`$ positions, then discard starts
at which the first incorrect exponent along the path occurs. Each
error at a given source can cost at most one starting time since
that source occurs only once on this path. Multiplicativity supplies
the next prime at every other step.

Suppose $`B+s<\eta N`$, since otherwise both bounds already follow
for large $`N`$. No path from $`u_0`$ can exit the vertices, as
the first exit has a simple path of length at most $`s`$, forcing
the endpoint to be a vertex. The reachable graph is closed.

## Proving (2)

In a sink strongly connected component of the reachable graph,
some $`v`$ has total incoming weight greater than $`e_v`$ from
that component. Otherwise summation with weights $`\log p_v`$
contradicts $`\sigma(p^{e})>p^{e}`$, since every output stays in
the component. Choose at most $`e_v+1`$ of its incoming edges
whose total weight still exceeds $`e_v`$.

For each chosen predecessor $`u`$, take a simple path from $`v`$
to $`u`$ and append the last edge $`u\to v`$. The sources are
distinct. Of the $`m`$ visits to $`v`$, at least $`m-s-B`$
force a contribution of at least $`c_{uv}`$ at the shifted visit
to $`v`$, by the same argument including the test at $`u`$.
These shifted visits are distinct for this fixed path. Thus at
most $`s+B`$ visits of $`v`$ miss that contribution. If all the
contributions arrive at one visit they add, since all predecessors
lie in the same time class and have distinct bases. This costs an
error at $`v`$. Hence
```math
 \eta N\le m\le (e_v+1)(s+B)+b_v\le(E+2)(s+B).
```

## Proving (1)

Partition the segment into $`J=\lfloor c\log\log N\rfloor`$ adjacent
intervals of lengths $`L=\lfloor N/J\rfloor`$ or $`L+1`$, for a small
fixed $`c>0`$. At least $`\eta J/2`$ intervals have $`u_0`$ present
in at least proportion $`\eta`$, for all large $`N`$. Otherwise
the count is at most $`\eta N+(\eta J/2)(L+1)<2\eta N`$.
On any one of these intervals with **no errors**, the closed
reachable graph gives
```math
                  \log a_{N-1}\ge c_1 L\log\log L,           \tag{3}
```
where $`c_1>0`$ depends just on $`\eta,D`$.

Indeed, every reached vertex at distance at most
$`\lfloor\eta L/2\rfloor`$ occurs at least $`\eta L/2`$ times
on that interval. If there are that many distinct vertices use the
factorial estimate with at most $`D`$ copies of each prime. Otherwise
all reachable vertices are reached within this distance. Use the
overloaded vertex in a sink component as above and apply the finite
sumset lemma of [synchronization.md](synchronization.md) to its visits
within the interval. The fixed time classes guarantee that the
return paths end in the correct class, and contributions from the
different immediate predecessors still add. This forces a component
of size $`\gg_\eta L\log\log L/\log L`$. The factorial estimate
again gives (3).

Since $`L\log\log L\sim N/c`$, choosing $`c<c_1/(2C)`$ contradicts
the size hypothesis on every error-free interval with that
frequency. Thus when $`B+s<\eta N`$ we have actually proved the
bound (1) on distinct error times, too.

In the other case $`B+s\ge\eta N`$, the number of distinct
error times is at least $`B/s\gg_{C,\delta,D}\log N`$.

## A check on the obstruction

Take the first 100 terms starting at 2, indices 0 through 99.
The prime 2 occurs 96 times with 42 different positive exponents.
For **every** prime occurring at least 25 times, the gcd of
$`\sigma(p^{v_p(a_t)})`$ over its positive occurrences is 1.
The exact counts are

| prime | visits | different positive exponents | visits at a modal exponent |
|---:|---:|---:|---:|
|2|96|42|6|
|3|91|15|11|
|5|74|6|33|
|7|77|7|33|
|11|50|4|23|
|13|48|4|36|
|19|59|4|29|
|23|25|2|21|
|31|53|2|42|
|61|27|2|23|
|127|37|2|35|

This finite example is verified by trial division in [verify.py](../checks/verify.py).
The proposition is a written proof. It allows extensive switching
of the exponents. A high count of switches at a single small prime
still has bounded contribution per step to the growth average.
