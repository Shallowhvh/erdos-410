"""Exact finite checks for the accompanying research notes. Python 3.9+, stdlib."""
from collections import Counter
from math import gcd, prod, isqrt


def require(condition, *args):
    if not condition:
        raise ValueError(args)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def factor(n):
    require(n >= 1)
    a = Counter()
    p = 2
    while p * p <= n:
        while n % p == 0:
            a[p] += 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        a[n] += 1
    return a


def pp(p, e):
    return (p ** (e + 1) - 1) // (p - 1)


def sigma(a):
    return prod(pp(p, e) for p, e in factor(a).items())


def rough_window():
    """A square followed by a square, with three terms avoiding primes <= 11."""
    primes = list(map(int, """
        29 83 269 461 1049 2393 2609 3347 3359 3527 4073 4283 5711
        6317 6737 8951 10799 12491 14033 14243 15629 22109 36209 38321
        82361 88523 117017 122027 125063 126257 135743 238451 280223
        283097 411809 433847 480101 484259 503207 530669 564437 624401
        654827 664583 686117 742283 807017 1005677 1006193 1043981
        1049963 1247651 1544663 1790771 1805963 1849853 1887737
        2110949 2136371 2239103 2252309 2456033 2759909 2771033
        2827973 3211367 4007519 4078187 5278607 5329217 5604173
        6906677 8257583 8312963 9179171 9197261 9963827 10889273
        11465789 12328163 14127917 14750597 15347219 17021009 17135399
        18445673 20718941 24301049 27624539 31283267 37003613 46513769
        51127679 55861529 67910267 69560471 90039041 98360921 99526001
        103752059 124456961 132296141
    """.split()))
    require(len(primes) == len(set(primes)) == 102)
    require(all(prime(p) and p > 11 for p in primes))
    a = prod(p*p for p in primes)
    fb = Counter()
    for p in primes:
        # Verify each factorization of sigma(p**2) by division.
        u = p*p+p+1
        for q in range(13, 788, 2):
            if u % q:
                continue
            require(prime(q))
            while u % q == 0:
                fb[q] += 1
                u //= q
        require(u == 1)
    b = prod(q**e for q, e in fb.items())
    require(b == prod(p*p+p+1 for p in primes))
    require(len(fb) == 58 and isqrt(b)**2 == b)
    c = prod(pp(q, e) for q, e in fb.items())
    require(all(c % p for p in [2, 3, 5, 7, 11]))
    require(isqrt(c)**2 != c)
    require(10**1189 <= a < 10**1190)
    require(b*1000 < a*1060 and c*1000 < b*1567)
    print("Three terms avoiding primes through 11 passed, with 102 and 58 bases.")


def common_output():
    """Two admissible fourth powers feeding the same larger prime."""
    for p, factors in [
        (228427, [41, 418601, 158638110097241]),
        (279679, [11, 41, 40031, 418601, 809594861]),
    ]:
        require(prime(p) and p % 3 == 1 and p % 5 != 1 and p < 418601)
        require(all(q % 15 == 11 and prime(q) for q in factors))
        require(418601 in factors and pp(p, 4) == prod(factors))
    print("Both inputs to 418601 via the fifth cyclotomic polynomial passed.")


def switching():
    """First 100 iterates from 2, exact tests for variation.md."""
    hist = {}
    f = Counter({2: 1})
    for i in range(100):
        g = Counter()
        for p, e in f.items():
            hist.setdefault(p, Counter())[e] += 1
            if i < 99:
                g.update(factor(pp(p, e)))
        f = g
    table = []
    for p, counts in sorted(hist.items()):
        if sum(counts.values()) >= 25:
            require(gcd(*(pp(p, e) for e in counts)) == 1)
            table.append((p, sum(counts.values()), len(counts), max(counts.values())))
    require(table == [(2, 96, 42, 6), (3, 91, 15, 11), (5, 74, 6, 33),
                      (7, 77, 7, 33), (11, 50, 4, 23), (13, 48, 4, 36),
                      (19, 59, 4, 29), (23, 25, 2, 21), (31, 53, 2, 42),
                      (61, 27, 2, 23), (127, 37, 2, 35)])
    print("Exponent distributions and gcds for the first 100 terms from 2 passed.")


if __name__ == "__main__":
    rough_window()
    common_output()
    switching()
