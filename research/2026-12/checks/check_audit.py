"""Independent integer check of the e=6 calculation in AUDIT.md."""
from fractions import Fraction as Q
from math import lcm


def multiply(a, b):
    """Product modulo t^6, low term first."""
    return [sum(a[j] * b[i-j] for j in range(i+1)) for i in range(6)]


def main():
    v = [Q(1), -Q(1, 6), -Q(7, 72), -Q(7, 81), -Q(35, 384), -Q(77, 729)]
    d = lcm(*(q.denominator for q in v))
    u = [int(q*d) for q in v]
    if any(Q(a, d) != q for a, q in zip(u, v)):
        raise ArithmeticError("loss clearing denominators")
    # (d*v)^6 + d*t*(d*v)^5 + ... + (d*t)^6 = d^6 mod t^6
    powers = [[1, 0, 0, 0, 0, 0]]
    for _ in range(6):
        powers.append(multiply(u, powers[-1]))
    left = [sum(d**i * powers[6-i][j-i] for i in range(j+1)) for j in range(6)]
    if left != [d**6, 0, 0, 0, 0, 0]:
        raise ArithmeticError(left)
    a1, a2, a4 = v[2], v[3], v[5]
    if a4 >= 0 or a4 + 2*a1*a2 != -Q(259, 2916):
        raise ArithmeticError("moment coefficient")
    # For M_21 the allowed H2 and H1 exponents a,b satisfy a-b = 0 mod 6.
    # Only a+b >= -3 matters. Then a >= -4 and b >= -5.
    pairs = {(a, b) for a in (2, -1, -2, -3, -4)
             for b in (1, -1, -2, -3, -4, -5)
             if a + b >= -3 and (a - b) % 6 == 0}
    if pairs != {(2, -4), (-1, -1)}:
        raise ArithmeticError(pairs)
    print("e=6 polynomial residual vanishes through degree 5.")
    print("M21 surviving terms through total degree -3:", sorted(pairs))
    print("Upper bound for its scaled leading term:", a4 + 2*a1*a2)


if __name__ == "__main__":
    main()
