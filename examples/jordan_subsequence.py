"""Exact checks for the three-dimensional mixed neutral example. Standard library only."""

from fractions import Fraction
from itertools import product


def A(point):
    x, y, z = point
    return (-x + y, -y + z, 2 * z)


def B(point):
    x, y, z = point
    return (y, z, 2 * x)


def adapted(point):
    x, y, z = point
    return (x, y - 3 * x, z - 3 * y)


def residues(point, q):
    return tuple(a % q for a in point)


def arc(a, q):
    return min(a % q, (-a) % q)


def grid(q):
    # A is singular modulo 2. Extract cycles without treating transient points
    # as periodic. Use A squared because the frequency estimate uses that power.
    done = set()
    cycle_points = cycles = off_cycles = near_other_component = 0
    max_freq = Fraction()
    for start in product(range(q), repeat=3):
        if start in done:
            continue
        path = []
        first_seen = {}
        point = start
        while point not in done and point not in first_seen:
            first_seen[point] = len(path)
            path.append(point)
            nx = residues(A(A(point)), q)
            _, u, v = adapted(point)
            assert residues(adapted(nx)[1:], q) == residues((u - 2 * v, v), q)
            point = nx
        done.update(path)
        if point not in first_seen:
            continue
        cycle = path[first_seen[point]:]
        cycles += 1
        cycle_points += len(cycle)
        v0 = adapted(point)[2] % q
        assert all(adapted(p)[2] % q == v0 for p in cycle)
        hits = sum(max(arc(a, q) for a in adapted(p)) <= 1 for p in cycle)
        if 2 * v0 % q == 0:
            if v0:
                near_other_component += hits
            continue
        off_cycles += 1
        frac = Fraction(hits, len(cycle))
        max_freq = max(frac, max_freq)
        # norm(z) = norm(-2v) <= 2/q is necessary for a visit.
        # The original rotation argument yields at most 3*(2/q).
        assert frac <= Fraction(6, q)
    assert len(done) == q**3 and cycle_points < q**3
    assert near_other_component == 0 and 0 < max_freq <= Fraction(6, q)
    print(f"q={q}, {q**3} starting points, {cycle_points} recurrent states, "
          f"{cycles} cycles, {off_cycles} cycles outside the kernel, "
          f"largest ball visit fraction {max_freq}, bound {Fraction(6, q)}, "
          f"visits from the second component {near_other_component}")


def exact_return():
    e = (1, 0, 0)
    p = (0, Fraction(1, 2), 0)
    p1 = residues(A(p), 1)
    assert residues(A(p1), 1) == p
    assert A(e) == (-1, 0, 0) and adapted(p)[2] % 1 == Fraction(1, 2)
    assert A(B(e)) != B(A(e))
    on_subtorus = (Fraction(1, 3), 0, 0)
    assert adapted(on_subtorus)[2] % 1 == 0
    assert adapted(B(on_subtorus))[2] % 1 == Fraction(2, 3)
    for v in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        assert B(B(B(v))) == tuple(2 * a for a in v)
    for j in range(1, 4):
        m = 6 * 4**(j - 1)
        q = 2**m - 1
        den = [2**(6 * 4**i) - 1 for i in range(j)]
        for signs in product((-1, 1), repeat=j):
            head = sum(Fraction(a, b) for a, b in zip(signs, den))
            assert (q * head).denominator == 1
            for offset in (p, p1):
                assert all((2**m * a).denominator == 1 for a in offset)
        # Sum of all subsequent digit magnitudes is <= 2^(2-4m).
        tail_bound = Fraction(4, 2**(4 * m))
        displacement_bound = q * tail_bound
        assert displacement_bound < Fraction(4, 2**(3 * m))
        # Tails are smaller than the next branch gap. This also checks that
        # the estimate used for infinite digit uniqueness is already strict.
        assert tail_bound < Fraction(1, q)
        print(f"j={j}, B exponent {3*m}, {2**j} signed prefixes fixed, "
              f"both two-torsion translates killed, tail displacement < 2^({2-3*m})")


if __name__ == "__main__":
    for side in (30, 36):
        grid(side)
    exact_return()
