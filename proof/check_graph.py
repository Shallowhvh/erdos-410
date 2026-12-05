"""Enumerate necessary profile words under s <= t < Y^7/64, Y >= 11.

The eleven-step window has mixed roots at positions 0 through 8 and a
rough square at 9. Every edge, even 7 -> 8, has a following rough square.
Additional primality and joint compatibility constraints can only remove words.
Both endpoint modes use the weaker degree-seven size bound for local rows.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd
from functools import reduce

H = F(7)
FACTORS = {1: (3,), 2: (5,), 3: (7,), 4: (3, 9), 5: (11,)}
DEGREE = {3: 2, 5: 4, 7: 6, 9: 6, 11: 10}


def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for tail in partitions(n-a, a):
            yield (a,) + tail


profiles = [p for n in range(2, 7) for p in partitions(n, n) if len(p) > 1]


def rows(src, dst, a, d):
    """Support vectors for Phi_d(p), p^a exactly dividing source."""
    deg = DEGREE[d]
    for v in product(*(range(2*b+1) for b in dst)):
        if not any(v):
            continue
        # Prime divisors have order d since all target primes exceed 11.
        if any(k and (2*b+1) % d == 0 for k, b in zip(v, dst)):
            continue
        # Nagell-Ljunggren: no proper power for Phi3 of a prime; no square
        # for Phi5, Phi7, Phi11 here; no cube for Phi7. Phi9(p) is strictly
        # between (p^3)^2 and (p^3+1)^2.
        g = reduce(gcd, v)
        if (d == 3 and g != 1) or (d in (5, 7, 9, 11) and g%2 == 0) or (d == 7 and g % 3 == 0):
            continue
        c = max(F(k,b) for k,b in zip(v,dst))
        # M <= t^c Y^(sum(v)-c sum(dst)); M > Y^deg.
        if c*(H-sum(dst))+sum(v) <= deg:
            continue
        c = min(F(k,b) for k,b in zip(v,dst))
        # M >= t^c Y^(sum(v)-c sum(dst)); M < 2p^deg.
        # Thus Y^(sum(v)-c sum(dst) + (deg/a)(sum(src)-a))
        # < 2 s^(deg/a-c) if deg/a-c >= 0 (t >= s).
        power = F(deg,a)-c
        lower_exponent = sum(v) - c * sum(dst) + F(deg, a) * (sum(src) - a)
        # If power >= 1/6, the factor 2 is absorbed by R/Y^H < 1/64.
        if power >= F(1, 6) and lower_exponent >= power * H:
            continue
        yield v


def allocations(src, dst):
    factors = [(a,d) for a in src for d in FACTORS[a]]
    choices = {pair: list(rows(src,dst,*pair)) for pair in set(factors)}
    factors.sort(key=lambda k:len(choices[k]))

    def assign(i, left, assigned):
        if i == len(factors):
            if not any(left):
                lower = [F(1)] * len(dst)
                for d,v in assigned:
                    nonzero = [j for j,k in enumerate(v) if k]
                    if len(nonzero) == 1:
                        j = nonzero[0]
                        lower[j] = max(lower[j], F(DEGREE[d],v[j]))
                if sum(x*b for x,b in zip(lower,dst)) < H:
                    yield assigned
            return
        a,d = factors[i]
        for v in choices[a,d]:
            if i+1 == len(factors) and v != left:
                continue
            # Distinct primes cannot have the same Phi_d value.
            if (d,v) in assigned or any(k>b for k,b in zip(v,left)):
                continue
            # Avoid permutations of indistinguishable rows for equal exponents.
            if i and factors[i] == factors[i-1] and v < assigned[-1][1]:
                continue
            yield from assign(i+1, tuple(b-k for k,b in zip(v,left)), assigned+[(d,v)])
    yield from assign(0,tuple(2*b for b in dst),[])


def congruence(dst, allocation):
    for d in (3,5,7,11):
        residues = {1}
        for j,b in enumerate(dst):
            forced = any(k % d == 0 and v[j] for k,v in allocation)
            units = (1,) if forced else range(1,d)
            values = {sum(pow(x,h,d) for h in range(2*b+1)) % d for x in units}
            residues = {x*y % d for x in residues for y in values}
        if not residues & {x*x % d for x in range(1,d)}:
            return False
    return True


def label(p):
    return ''.join(map(str,p))


def path_rules(mode):
    # REPORT.md, sections 5 and 6. Every edge has a following square.
    # P=22, H=33, C=31, T=222.
    blocked = [('22',v,'22') for v in ('11','33')]
    blocked += [('33','2111','33')]
    # A preceding C or T tags both P primes as 1 mod 7. The target
    # 33 gives 1 instead of 4, and 31 gives no next square mod 7.
    # For target 11 the two Phi5 values are z and w^2 z, so
    # z=5 and w=+-1 mod 7. Their Phi3 product is 2 or 3 mod 7.
    for previous in ('31','33'):
        blocked += [(previous,'22',v) for v in ('31','33')]
        blocked += [(previous,'22','11','33')]
    # Three-equation split obstruction. Up to 40/3, size rules out the
    # individual edge. Up to 14, mod 7 rules out its return from C.
    if mode == '40/3':
        blocked.append(('222','31'))
    if mode == '14':
        blocked.append(('31','222','31'))
    return tuple(blocked)


# REPORT.md, section 4. The 32 row is the only complement row.
PROOF_ROWS = {
    '11': '22 33', '21': '33', '111': '22 33',
    '31': '22 221 222 2211', '22': '11 31 33 1111 411 3111 111111',
    '211': '33', '1111': '', '41': '22', '32': '',
    '311': '22 221 222 2211', '221': '33', '2111': '33', '11111': '',
    '51': '22 221 33 222 2211', '42': '2211', '411': '',
    '33': '22 2111 1111 411 2211 111111', '321': '2211', '3111': '',
    '222': '31 1111 411 3111 111111', '2211': '', '21111': '', '111111': '',
}


def layers(graph, mode):
    blocked = path_rules(mode)
    paths = [(s,) for s in graph]
    yield paths
    for _ in range(8):
        next_paths = []
        for path in paths:
            for target in graph[path[-1]]:
                extended = path + (target,)
                if all(extended[-len(word):] != word for word in blocked):
                    next_paths.append(extended)
        paths = next_paths
        yield paths


def main():
    assert len(profiles) == 23
    assert set(PROOF_ROWS) == {label(p) for p in profiles}
    proof_graph = {s: targets.split() for s, targets in PROOF_ROWS.items()}
    proof_graph['32'] = [s for s in PROOF_ROWS if s not in ('22','32','33','222')]
    for mode in ('provisional', '40/3', '14'):
        proof_layers = list(layers(proof_graph, mode))
        print('Hand table', mode, [len(level) for level in proof_layers])
        if mode == 'provisional':
            assert proof_layers[-1]
            assert all(any(path[i:i+3] == ('31','222','31')
                           for i in range(len(path)-2)) for path in proof_layers[-1])
            print('  Example eight-edge word:', ' -> '.join(proof_layers[-1][0]))
        else:
            assert not proof_layers[-1]
            print('  Example seven-edge word:', ' -> '.join(proof_layers[-2][0]))

    # The independent sieve uses different local exclusions from the hand table.
    graph = {label(s): [label(t) for t in profiles if
             any(congruence(t,c) for c in allocations(s,t))] for s in profiles}
    # Verify the specific supports invoked by the path rules.
    def feasible(s, t):
        return [c for c in allocations(s, t) if congruence(t, c)]

    splits = feasible((2, 2, 2), (3, 1))
    assert splits and all(sorted(v for _, v in c) == [(1, 1), (2, 1), (3, 0)]
                          for c in splits)
    tags = feasible((3, 1), (2, 2))
    assert tags and all(all(k > 0 for k in v) for c in tags for d, v in c if d == 7)
    for mode in ('40/3', '14'):
        sieve_layers = list(layers(graph, mode))
        print('Valuation sieve', mode, [len(level) for level in sieve_layers])
        assert not sieve_layers[-1]


if __name__ == '__main__':
    main()
