"""Finite consistency checks for pairing.md. No approximation or external packages."""
from fractions import Fraction as Q
from math import gcd


def require(x, *data):
    if not x:
        raise ValueError(data)


def inverse(e, count):
    """Coefficients of v=Z/W in sum t^j v^(e-j)=1 with t=1/W."""
    v = [Q(1)]

    def residual(r):
        # Horner recurrence h_{j+1}=v*h_j+t^{j+1}.
        h = [1] + [0] * r
        for j in range(1, e + 1):
            h = [sum(v[k] * h[i-k] for k in range(min(i+1, len(v))))
                 for i in range(r + 1)]
            if j <= r:
                h[j] += 1
        return h

    for i in range(1, count + 2):
        v.append(-residual(i)[i] / e)
    require(residual(count + 1) == [1] + [0] * (count+1), e, v)
    require(v[1:4] == [-Q(1, e), -Q(e+1, 2*e**2), -Q((e+1)*(e+2), 3*e**3)], e, v)
    return v


def check_terms(e, u, i, j, keep, errors):
    """Project pairs of Laurent exponents and bound discarded monomials.

    Both H_i and H_j have a single positive power and no constant.
    Terms in the negative tails repeat their congruence class under
    a further decrement by e. Taking two periods includes the first
    such decrement. Here the manuscript's analytic convergence proof
    handles summing the infinite tails.
    """
    seen = set()
    for a in [i] + list(range(-1, -2*e-1, -1)):
        for b in [j] + list(range(-1, -2*e-1, -1)):
            if (a+u*b) % e:
                continue
            if (a,b) in keep:
                seen.add((a,b))
                continue
            require(any(a <= c and b <= d for c,d in errors), e, u, i, j, a, b)
    require(seen == set(keep), e, u, seen)


def main():
    for e in range(4, 25, 2):
        inverse(e, 5)
    for e in range(4, 101, 2):
        check_terms(e, 1, 1, 1, {(1,-1), (-1,1)},
                    [(1,-e-1), (-e-1,1)] + [(-i,i-e) for i in range(1,e)])
        check_terms(e, 1, 1, 2, {(1,-1), (-2,2)},
                    [(1,-e-1), (-e-2,2)] + [(-i,i-e) for i in range(1,e)])
        check_terms(e, -1, 1, 1, {(1,1)}, [(1,1-e),(1-e,1),(-1,-1)])
        check_terms(e, -1, 1, 2, {(2-e,2),(-1,-1)},
                    [(1,1-e),(2-2*e,2),(-2,-2),(-1,-e-1),(-e-1,-1)])
        for u in range(2, e-1):
            if gcd(u,e) == 1:
                check_terms(e, u, 1, 1, set(), [(1,-2),(-2,1),(-1,-1)])
    print("Sample exact inverse series through e=24 and phase selections through e=100 passed.")


if __name__ == "__main__":
    main()
