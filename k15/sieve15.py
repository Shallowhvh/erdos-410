"""Exponent-15 local sieve, adapted from check_graph.py (Codex, k^14).
Changes: weight <= 7, exponent 6 -> Phi_13, H = 15/2 (t < Y^7.5/160), moduli 3,5,7,11,13,
and Nagell-Ljunggren via Bugeaud-Mihailescu Thm 1 + Thm NL(ii): Phi_d(p) is never a proper
perfect power for d in {3,5,7,11,13}, and Phi_9(p)=Phi_3(p^3) never is (Nagell, 3|n).
Flag --classical uses only the classical NL cases (as Neon did)."""
import sys
from fractions import Fraction as F
from itertools import product
from math import gcd
from functools import reduce
CLASSICAL = '--classical' in sys.argv
WMAX = int(next((a.split('=')[1] for a in sys.argv if a.startswith('--w=')), 7))
H = F(15, 2) if WMAX == 7 else F(7)
FACTORS = {1: (3,), 2: (5,), 3: (7,), 4: (3, 9), 5: (11,), 6: (13,)}
DEGREE = {3: 2, 5: 4, 7: 6, 9: 6, 11: 10, 13: 12}
def partitions(n, cap):
    if n == 0: yield ()
    for a in range(min(n, cap), 0, -1):
        for t in partitions(n-a, a): yield (a,) + t
profiles = [p for n in range(2, WMAX+1) for p in partitions(n, n) if len(p) > 1]
def nl_bad(d, g):
    if g == 1: return False
    if not CLASSICAL: return True
    if d == 3: return True
    if d == 9: return g % 2 == 0 or True   # Phi_9(p)=Phi_3(p^3): Nagell 3|n
    if d in (5, 11): return g % 2 == 0
    if d in (7, 13): return g % 2 == 0 or g % 3 == 0
def rows(src, dst, a, d):
    deg = DEGREE[d]
    for v in product(*(range(2*b+1) for b in dst)):
        if not any(v): continue
        if any(k and (2*b+1) % d == 0 for k, b in zip(v, dst)): continue
        if nl_bad(d, reduce(gcd, v)): continue
        c = max(F(k, b) for k, b in zip(v, dst))
        if c*(H-sum(dst)) + sum(v) <= deg: continue
        c = min(F(k, b) for k, b in zip(v, dst))
        power = F(deg, a) - c
        lower = sum(v) - c*sum(dst) + F(deg, a)*(sum(src)-a)
        if power >= F(1, 6) and lower >= power*H: continue
        yield v
def allocations(src, dst):
    factors = [(a, d) for a in src for d in FACTORS[a]]
    choices = {pr: list(rows(src, dst, *pr)) for pr in set(factors)}
    factors.sort(key=lambda k: len(choices[k]))
    def assign(i, left, asg):
        if i == len(factors):
            if not any(left):
                low = [F(1)]*len(dst)
                for d, v in asg:
                    nz = [j for j, k in enumerate(v) if k]
                    if len(nz) == 1: low[nz[0]] = max(low[nz[0]], F(DEGREE[d], v[nz[0]]))
                if sum(x*b for x, b in zip(low, dst)) < H: yield asg
            return
        a, d = factors[i]
        for v in choices[a, d]:
            if i+1 == len(factors) and v != left: continue
            if (d, v) in asg or any(k > b for k, b in zip(v, left)): continue
            if i and factors[i] == factors[i-1] and v < asg[-1][1]: continue
            yield from assign(i+1, tuple(b-k for k, b in zip(v, left)), asg+[(d, v)])
    yield from assign(0, tuple(2*b for b in dst), [])
def congruence(dst, alloc):
    for d in (3, 5, 7, 11, 13):
        res = {1}
        for j, b in enumerate(dst):
            forced = any(k % d == 0 and v[j] for k, v in alloc)
            units = (1,) if forced else range(1, d)
            vals = {sum(pow(x, h, d) for h in range(2*b+1)) % d for x in units}
            res = {x*y % d for x in res for y in vals}
        if not res & {x*x % d for x in range(1, d)}: return False
    return True
lab = lambda p: ''.join(map(str, p))
def feasible(s, t):
    return any(congruence(t, c) for c in allocations(s, t))
graph = {lab(s): [lab(t) for t in profiles if feasible(s, t)] for s in profiles}
E = sum(map(len, graph.values()))
print(f"mode={'classical NL' if CLASSICAL else 'BM Thm1'} w<={WMAX} H={H}: {len(profiles)} profiles, {E} edges")
two = sorted({tuple(sorted((a, b))) for a in graph for b in graph[a] if a < b and a in graph[b]})
loops = [a for a in graph if a in graph[a]]
print("self-loops:", loops); print(f"2-cycles ({len(two)}):", two)
# longest walk / cycle existence
import sys as _s; _s.setrecursionlimit(10000)
color = {}; cyc = False
def dfs(u):
    global cyc
    color[u] = 1
    for w in graph[u]:
        if color.get(w) == 1: cyc = True
        elif w not in color: dfs(w)
    color[u] = 2
for u in graph:
    if u not in color: dfs(u)
print("graph has a cycle:", cyc)
for p in ('52', '322', '61', '331'):
    if p in graph: print(f"  {p} -> {graph[p]}")
    if p in graph: print(f"  -> {p}: {[a for a in graph if p in graph[a]]}")
