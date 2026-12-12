"""Finite tests of three identities used for long blocks. No asymptotic claims."""
import sys
from collections import Counter
from math import comb, prod

sys.dont_write_bytecode = True
from verify import factor, pp, prime, require, sigma


def valuation(n, p):
    require(n > 0)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def mixed():
    """Test the triangular mixed differences with actual geometric sums."""
    primes = [2, 3, 5, 7, 11, 13, 17, 19]
    step = 2 * prod(primes)
    q = next(k * step + 1 for k in range(1, 200) if prime(k * step + 1))
    sizes = [2, 3] + [p-1 for p in primes[2:]]
    vectors = []
    for k in sizes:
        vector = []
        for p in primes:
            col = [valuation(pp(q, i), p) for i in range(k+1)]
            require(col == [valuation(i+1, p) for i in range(k+1)])
            vector.append(sum((-1)**(k-i) * comb(k, i) * v for i, v in enumerate(col)))
        vectors.append(vector)
    require(vectors[0][:2] == [-2, 1] and vectors[1][:2] == [5, -3])
    for i, row in enumerate(vectors):
        if i >= 2:
            require(row[i] == 1)
        require(not any(row[max(2, i+1):]))
    print("Triangular mixed differences at", q, "through prime", primes[-1], "passed.")


def descendants():
    """Bounded-scale universal sets, compared with true and auxiliary lists."""
    cutoff, steps, limit = 5, 4, 2**24
    pools = [{2, 3, 5}]
    for _ in range(steps):
        new = pools[-1].copy()
        for p in pools[-1]:
            e = 1
            while p**e <= limit:
                new.update(factor(pp(p, e)))
                e += 1
        pools.append(new)

    def outside(f, i):
        return {p: e for p, e in f.items() if p not in pools[i]}

    compared = informative = 0
    for n in range(2, 5001):
        m, aux = n, factor(n)
        for i in range(steps+1):
            if any(p > cutoff and e > 1 for p, e in aux.items()):
                break
            require(m <= limit and all(p <= limit for p in aux))
            actual = factor(m)
            require(outside(actual, i) == outside(aux, i), n, i)
            compared += 1
            informative += bool(i and outside(actual, i) and actual != aux)
            if i < steps:
                m = sigma(m)
                aux = sum((factor(p+1) for p in aux.elements()), Counter())
    require(informative > 0)
    print(compared, "valid levels compared,", informative, "with a common outside part and differing lists.")


def windows():
    """Check record and maximal estimates by exact products, with threshold log(2)."""
    cases = 0
    for n in range(2, 501):
        a = [n]
        for _ in range(25):
            a.append(sigma(a[-1]))
        for b in range(1, len(a)):
            points = [j for j in range(b)
                      if any(a[l] > a[j] * 2**(l-j) for l in range(j+1, b+1))]
            require(a[0] * 2**len(points) <= a[b])
            record = all(a[b] * 2**i < a[i] * 2**b for i in range(b))
            suffix = all(a[b] < a[b-h] * 2**h for h in range(1, b+1))
            require(record == suffix)
            cases += 1
    print(cases, "prefixes passed the forward maximal and suffix record tests.")


if __name__ == "__main__":
    mixed()
    descendants()
    windows()
