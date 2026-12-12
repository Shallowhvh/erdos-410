"""Verify the potential in smallcap.md. Python 3.9+, standard library only.

No optimization or factorization library is used. A complete factorization
of a divisor sum is not needed. We compute every tracked valuation directly.
"""
from collections import Counter
import json
from math import prod
from pathlib import Path


def require(cond, *args):
    if not cond:
        raise ValueError(*args)


def primes(rows):
    # Inductively prove primality. An element of order p-1 modulo p
    # gives at least p-1 units, which is impossible for composite p.
    proven = {2}
    for p, g, fs in rows:
        require(type(p) is int and p > 2 and p not in proven)
        require(type(g) is int and 1 < g < p)
        require(all(type(q) is int and q in proven for q in fs))
        require(prod(fs) == p-1 and pow(g, p-1, p) == 1, p)
        require(all(pow(g, (p-1)//q, p) != 1 for q in set(fs)), p)
        proven.add(p)
    return proven


def check():
    data = json.loads(Path(__file__).with_name("smallcap.json").read_text())
    proven = primes(data["primes"])
    a, extra, b = {}, {}, Counter()
    for p, base, edges in data["weights"]:
        require(type(p) is int and p in proven and p not in a)
        require(type(base) is int and base >= 0)
        a[p] = base
        for q, fee in edges:
            require(type(q) is int and type(fee) is int and fee > 0)
            require((p, q) not in extra)
            extra[p, q] = fee
            b[q] += fee
    require(set(b) <= set(a) and {2, 3, 5} <= set(a))
    bound = sum(5*base + b[p] for p, base in a.items())
    gaps = {}
    overflow = 0
    for p in a:
        for e in range(1, 6):
            n = sum(p**i for i in range(e+1))
            gain = 0
            for q in a:
                power = 0
                while n % q == 0:
                    power += 1
                    n //= q
                if power > 5:
                    overflow += 1
                    break
                if power:
                    gain += a[q]*power + extra.get((p, q), 0)
            else:
                gaps[p, e] = gain - (a[p]*e + b[p])
                require(gaps[p, e] >= 2, p, e, gaps[p, e])
    require(bound == 321615 and len(a) == 317)
    require(len(gaps)+overflow == 5*len(a))
    print(f"Primality certificates passed for {len(proven)-1} odd primes.")
    print(f"{len(a)} tracked primes, {len(extra)} extra weights.")
    print(f"{len(gaps)} inequalities with minimum gain {min(gaps.values())}, "
          f"{overflow} forced overflows. Maximum weight {bound}.")


if __name__ == "__main__":
    check()
