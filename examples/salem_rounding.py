"""Exact center-error test for the doubled Salem companion. No external packages."""

from fractions import Fraction


def eye(d):
    return [[int(i == j) for j in range(d)] for i in range(d)]


def mm(a, b, mod=None):
    out = [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]
    return out if mod is None else [[x % mod for x in row] for row in out]


def power(a, n, mod=None):
    res = eye(len(a))
    while n:
        if n & 1:
            res = mm(res, a, mod)
        a = mm(a, a, mod)
        n //= 2
    return res


def minus_one(a):
    return [[x - int(i == j) for j, x in enumerate(row)] for i, row in enumerate(a)]


def mv(a, v):
    return [sum(x*y for x, y in zip(row, v)) for row in a]


def invert(a):
    n = len(a)
    rows = [list(map(Fraction, row + ident)) for row, ident in zip(a, eye(n))]
    for i in range(n):
        p = next((j for j in range(i, n) if rows[j][i]), None)
        if p is None:
            return None
        rows[i], rows[p] = rows[p], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j in range(n):
            if j != i:
                rows[j] = [x - rows[j][i] * h for x, h in zip(rows[j], rows[i])]
    return [row[n:] for row in rows]


def nonsingular_mod(a, p):
    inv = invert(a)
    return inv is not None and all(x.denominator % p for row in inv for x in row)


# a+b*y with y=(1-sqrt(13))/2, so y*y=y+3.
def mul(x, z):
    a, b = x
    c, d = z
    return (a*c + 3*b*d, a*d + b*c + b*d)


def sub(x, z):
    return (x[0] - z[0], x[1] - z[1])


def sign(x):
    a, b = x
    if b == 0:
        return (a > 0) - (a < 0)
    if b < 0:
        return -sign((-a, -b))
    t = 2*a + b
    if t <= 0:
        return -1
    diff = t*t - 13*b*b
    return (diff > 0) - (diff < 0)


def trace_pair(n):
    """P_n,P_(n+1) where P_n=lambda^n+lambda^(-n)."""
    if not n:
        return (2, 0), (0, 1)
    a, b = trace_pair(n // 2)
    cross = sub(mul(a, b), (0, 1))
    if n % 2:
        return cross, sub(mul(b, b), (2, 0))
    return sub(mul(a, a), (2, 0)), cross


def abs_sq(v):
    # Squared modulus of the left-eigenrow (1,lambda,lambda²,lambda³) applied to v.
    a, b = sum(x*x for x in v), 0
    for k in (1, 2, 3):
        t = sum(x*y for x, y in zip(v, v[k:]))
        c, d = trace_pair(k)[0]
        a += t*c
        b += t*d
    return a, b


def compare(norm_squared_num, den, bound):
    return sign(sub(norm_squared_num, ((den * bound)**2, 0)))


def main():
    s = [[0,0,0,-1],[1,0,0,1],[0,1,0,1],[0,0,1,1]]
    c = [row + ident for row, ident in zip(s, eye(4))] + [[0]*4 + row for row in s]
    j = minus_one(power(c, 3))
    j_inv = invert(j)
    assert all(v.denominator == 1 for row in j_inv for v in row)
    j_inv = [[int(v) for v in row] for row in j_inv]
    assert mm(j, j_inv) == eye(8)
    radius_sq = sub((2, 0), trace_pair(3)[0])
    assert radius_sq == (-1, -1) and 0 < sign(radius_sq)
    assert sign(sub(radius_sq, (Fraction(9, 25), 0))) < 0
    fixed = [1, 2, 3, 4, 6, 7, 8, 9]
    den = 11
    for n in range(64000, 65000):
        if (all(nonsingular_mod(minus_one(power(s, n, p)), p) for p in (2, 3))
                and sign(sub((1, 0), trace_pair(n)[0])) >= 0):
            break
    else:
        raise AssertionError("No period with the registered modular and angular conditions")
    assert 40**3 <= n < 41**3
    target = mv(minus_one(power(c, n, den)), fixed)
    print(f"N={n}, det(C^N-I) prime to 6, |lambda^N-1| >= 1 by exact quadratic-field comparison")
    print("J=C^3-I has an integral inverse; |lambda^3-1|^2=(sqrt(13)-3)/2 < (3/5)^2")
    for m in (0, 40):
        residue = [v % den for v in mv(power(j_inv, m, den), target)]
        correction = [-v if 2*v < den else den-v for v in residue]
        err = mv(power(j, m), correction)
        assert all((v+e) % den == 0 for v, e in zip(target, err))
        assert max(abs(v) for v in correction) * 2 <= den
        center = [abs_sq(err[:4]), abs_sq(err[4:])]
        if m == 0:
            assert max(compare(w, den, Fraction(1, 1000)) for w in center) > 0
            print("ordinary rounding: one central coordinate has error > 1/1000")
        else:
            rho = Fraction(3, 5)
            certified = 2*rho**m + 6*m*rho**(m-1)
            assert certified < Fraction(1, 10**6)
            assert all(compare(w, den, certified) <= 0 for w in center)
            assert any(sign(w) > 0 for w in center)
            print(f"adapted rounding, m={m}: both central coordinate errors < 1/1000000; "
                  f"largest lattice-coordinate error numerator uses {max(abs(v).bit_length() for v in err)} bits")
    print("One fixed rational torus input; each sign comparison and lattice congruence is exact.")


if __name__ == "__main__":
    main()
