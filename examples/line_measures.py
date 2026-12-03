"""Exact finite checks for the four-dimensional example and the period lemma."""

from fractions import Fraction
from itertools import product
from math import comb, gcd


def jordan_image(point):
    x, y, z, w = point
    return 2*x, x + 2*y, y + 2*z, z + 2*w


def test_line_characters():
    # Eight times 2^(-n) B^n e_1 in the integer-valued binomial basis.
    directions = []
    point = (1, 0, 0, 0)
    for n in range(33):
        row = (8, 4*n, 2*comb(n, 2), comb(n, 3))
        assert tuple(8*v for v in point) == tuple((2**n)*v for v in row)
        directions.append(row)
        point = jordan_image(point)

    def exceptional_times(character):
        return [n for n, row in enumerate(directions)
                if sum(k*v for k, v in zip(character, row)) == 0]

    for character in product(range(-2, 3), repeat=4):
        if any(character):
            assert len(exceptional_times(character)) <= 3
    assert exceptional_times((-1, 2, -4, 8)) == [1, 2, 3]
    print("Line Haar: 624 nonzero characters tested at n=0,...,32.")
    print("Character (-1,2,-4,8) survives at precisely n=1,2,3 in this range.")


def test_binary_law():
    length = 8
    step = Fraction(1, 4**length)
    for digits in product(range(2), repeat=length):
        even = sum(Fraction(bit, 4**j) for j, bit in enumerate(digits, 1))
        odd = 2 * even
        assert even + step/3 <= Fraction(1, 3)
        assert odd + 2*step/3 <= Fraction(2, 3)
        after_shift = sum(Fraction(bit, 4**j) for j, bit in enumerate(digits[1:], 1))
        assert 2*odd - digits[0] == after_shift
    print("Alternating digits: both phases and all 256 prefixes satisfy the tail bound.")


def neutral_cycle(start, q):
    point = start
    while True:
        yield point
        x, y, z = point
        point = ((x+2*y) % q, (y+3*z) % q, z)
        if point == start:
            return


def test_neutral_kernel(q, count):
    # Any projected cycle visiting the closed radius-1/q box meets these 27 points.
    near_zero = set(product((q-1, 0, 1), repeat=3))
    seen = set()
    largest = Fraction(0)
    for start in sorted(near_zero):
        if start in seen:
            continue
        cycle = set(neutral_cycle(start, q))
        seen.update(cycle)
        _, y, z = start
        if (2*y) % q == (3*z) % q == 0:
            assert y == z == 0
        else:
            largest = max(largest, Fraction(len(cycle & near_zero), len(cycle)))
    assert 8*count*6 < q
    assert 0 < largest <= Fraction(1, count)
    print(f"Neutral quotient q={q}: largest off-kernel visit fraction {largest}; "
          f"bound 1/{count}; other kernel components miss the box.")


def test_periods():
    # For C = ((3,1),(0,4)), both excluded primes divide det(C) and det(C-I).
    for n in (7, 13, 19, 25):
        a, b = 3**n-1, 4**n-1
        offdiag = 4**n-3**n
        determinant = a*b
        good_order = determinant//6
        assert determinant == 6*good_order and gcd(good_order, 6) == 1
        # Apply (C^n-I)^(-1) to a vector in 6 Z^2, then check the period.
        one = Fraction(6*b-12*offdiag, determinant)
        two = Fraction(12*a, determinant)
        assert good_order % one.denominator == good_order % two.denominator == 0
        assert (a*one + offdiag*two, b*two) == (6, 12)
    print("Periods n=7,13,19,25: removed factor 6; the resulting grid is prime to 6.")


if __name__ == "__main__":
    test_line_characters()
    test_binary_law()
    test_neutral_kernel(180, 3)
    test_neutral_kernel(240, 4)
    test_periods()
