#!/usr/bin/env python3
"""Finite checks for the lifted quadratic factors in Erdős 1060.

Run with Python 3.10 or later. Only the standard library is needed.
These checks do not certify the estimates for primes in progressions,
the sieve errors, or any asymptotic conclusion.
"""

from collections import Counter
from itertools import permutations, product
from math import gcd, isqrt, prod


Y = 2048
PELL_LIMIT = 128


def primes_up_to(n):
    flags = bytearray([1]) * (n + 1)
    flags[0] = flags[1] = 0
    for d in range(2, isqrt(n) + 1):
        if flags[d]:
            flags[d*d::d] = bytes((n - d*d) // d + 1)
    return {i for i in range(2, n + 1) if flags[i]}


PRIMES = primes_up_to(2 * Y)


def quadratic(t):
    return t*t + t + 1


def check_residues():
    """Compare direct residue counts with the two exact local formulas."""
    cases = 0
    reflected_counts = set()
    singular = 0
    for ell in sorted(p for p in PRIMES if 5 <= p <= 23):
        nu = 2 if ell % 3 == 1 else 0
        single = (ell - nu) * (ell - 1)
        ordinary = (ell - nu) * (ell - 2)
        # Omitting a prime dividing v costs at most 1 + 20/ell.
        assert ell**3 <= (ell + 20) * ordinary
        for v in range(1, ell):
            inverse = pow(v, -1, ell)
            # Bit u*ell+k encodes one residue pair. Exclude T=0 first.
            direct = [0] * ell
            reflected = [0] * ell
            for u, k in product(range(ell), repeat=2):
                t = (u*u + u*v + v*v) % ell
                if not t:
                    continue
                z = (u + k*t) * inverse % ell
                bit = 1 << (u * ell + k)
                for i in range(ell):
                    if (z + i*t) % ell:
                        direct[i] |= bit
                    if (-1 - z + i*t) % ell:
                        reflected[i] |= bit
            for i, j in product(range(ell), repeat=2):
                assert direct[i].bit_count() == single
                # The equal residue case represents distinct lifts i and i+ell.
                same = (direct[i] & direct[j]).bit_count()
                assert same == (single if i == j else ordinary)
                assert ell * same <= (ell + 20) * ordinary
                if i == j:
                    assert same > ordinary
                    singular += 1
                # The reflected overlap solves (i+j)T=1. Use the discriminant
                # to count roots independently of the direct enumeration.
                s = (i + j) % ell
                overlap = 0
                if s:
                    disc = (4 * pow(s, -1, ell) - 3*v*v) % ell
                    legendre = pow(disc, (ell - 1) // 2, ell)
                    overlap = {0: 1, 1: 2, ell - 1: 0}[legendre]
                other = (direct[i] & reflected[j]).bit_count()
                assert other == ordinary + overlap
                assert ell**2 - min(other, same) <= 4 * ell
                if (ell, v, i, j) == (5, 1, 0, 1):
                    # Here the ordinary count misses two reflected overlaps.
                    assert same == 15 and other == 17
                    assert (direct[0] & direct[5 % ell]).bit_count() == 20
                reflected_counts.add(overlap)
                cases += 1
    assert reflected_counts == {0, 1, 2} and singular > 0
    print(f"PASS local counts for {cases} shift pairs including {singular} singular pairs")


def check_lifts():
    """Recover every prime pair and ordered triple in the test range."""
    roots = {q: set() for q in PRIMES if q > 5}
    for v in range(2, 2 * isqrt(2 * Y) + 1):
        for u in range(-2*v, 2*v + 1):
            q = u*u + u*v + v*v
            if q not in roots or gcd(u, v) != 1:
                continue
            k = (-pow(u, -1, v)) % v
            z, remainder = divmod(u + k*q, v)
            assert remainder == 0 and 0 < z < q
            assert quadratic(z) % q == 0
            roots[q].add(z)

    pairs = triples = same_count = reflected_count = 0
    for q, zs in roots.items():
        expected = {p for p in PRIMES if p <= Y and quadratic(p) % q == 0}
        assert zs == {t for t in range(q) if quadratic(t) % q == 0}
        lifted = set()
        same = set()
        reflected = set()
        for z in zs:
            shifts = range(Y // q + 2)
            first = {z + i*q for i in shifts if z + i*q <= Y and z + i*q in PRIMES}
            other = {-1 - z + j*q for j in shifts
                     if -1 - z + j*q <= Y and -1 - z + j*q in PRIMES}
            lifted.update(first)
            same.update(permutations(first, 2))
            reflected.update(product(first, other))
        assert lifted == expected
        assert same.isdisjoint(reflected)
        assert same | reflected == set(permutations(expected, 2))
        if q == 7:
            # Either omission loses an actual pair of distinct primes.
            assert (2, 23) in same and (2, 11) in reflected
        pairs += len(lifted)
        triples += len(expected) * (len(expected) - 1)
        same_count += len(same)
        reflected_count += len(reflected)
    assert triples == same_count + reflected_count
    print(f"PASS {pairs} prime pairs, {same_count} same-root and "
          f"{reflected_count} reflected ordered triples for p <= {Y}, 5 < q <= {2*Y}")


def check_spacing():
    """Enumerate positive solutions of x^2-b*y^2=-3 without floating point."""
    adjacent = solutions = 0
    traces = set()
    lifted = set()
    squares = set()
    for b in range(1, PELL_LIMIT + 1):
        previous = None
        for y in range(1, 2*Y + 1):
            square = b*y*y - 3
            if square <= 0:
                continue
            x = isqrt(square)
            if x*x != square:
                continue
            solutions += 1
            if isqrt(b)**2 == b:
                squares.add((b, x, y))
            if previous is not None:
                u, v = previous
                # For t = (x+y sqrt(b))/(u+v sqrt(b)), we have t>1
                # and t+1/t = 2d/3. Its minimum here is 8/3, above 5/2.
                d = b*y*v - x*u
                assert x > u and y > v
                assert d*d - b*(x*v - y*u)**2 == 9
                assert d >= 4 and 4*d > 15
                traces.add(d)
                adjacent += 1
            previous = (x, y)
            if x % 2 == 1 and y % 2 == 0:
                p, q = (x - 1) // 2, y // 2
                if p in PRIMES and p <= Y and q in PRIMES:
                    lifted.add((p, q, b))
    expected = {(p, q, quadratic(p) // (q*q))
                for p in PRIMES if p <= Y for q in PRIMES if q <= Y
                if quadratic(p) % (q*q) == 0 and quadratic(p) <= PELL_LIMIT * q*q}
    assert lifted == expected and (313, 181, 3) in lifted
    assert squares == {(1, 1, 2), (4, 1, 1)}
    # A proposed gap t > 5/2 fails for d=4, since 8/3 < 5/2 + 2/5.
    assert 4 in traces and 8 * 10 < 3 * 29
    print(f"PASS {solutions} positive Pell solutions, {adjacent} successive ratios "
          f"and {len(lifted)} prime square divisors for b <= {PELL_LIMIT}, y <= {2*Y}")


def factor(n):
    """Trial division of the full target, separate from the local formula."""
    result = Counter()
    d = 2
    while d*d <= n:
        while n % d == 0:
            n //= d
            result[d] += 1
        d += 1
    if n > 1:
        result[n] += 1
    return result


def check_target(a, bound, cut):
    target = prod(p*p * quadratic(p) for p in a)
    exponents = factor(target)
    bases = sorted(exponents)
    for q in bases:
        vals = []
        for p in a:
            f = quadratic(p)
            exponent = 0
            while f % q**(exponent + 1) == 0:
                exponent += 1
            vals.append(exponent)
        hits = sum(t > 0 for t in vals)
        r = exponents[q]
        assert r == 2 * (q in a) + sum(vals)
        if a == (181, 313) and q == 181:
            assert hits == 1 and r == 4 and 2 + hits < r
        if q > 2 * bound:
            assert r <= 1
        if q**10 > bound**9:
            assert max(vals, default=0) <= 2 and r <= 2 + 2*hits
        if q > cut and r >= 4:
            assert hits >= 2 or (hits == 1 and max(vals) >= 2)
    # Every input for an odd target is a square. Enumerate all square
    # divisors, even when most of them fail the divisor-sum equation.
    records = set()
    candidates = 0
    for state in product(*(range(0, exponents[q] + 1, 2) for q in bases)):
        candidates += 1
        value = prod(q**e * sum(q**i for i in range(e + 1))
                     for q, e in zip(bases, state) if e)
        if value == target:
            record = tuple(e for q, e in zip(bases, state)
                           if q <= cut or exponents[q] >= 4)
            assert record not in records
            records.add(record)
    assert records
    return candidates, len(records)


def check_exponents():
    odd = sorted(p for p in PRIMES if 2 < p <= 29)
    cases = [(tuple(p for i, p in enumerate(odd) if mask >> i & 1), 29, 8)
             for mask in range(1 << len(odd))]
    cases += [((181, 313), 313, 54), ((109, 499), 499, 80)]
    # Two distinct sources at 19 and one repeated source at 181.
    assert [quadratic(p) % 19 for p in (7, 11)] == [0, 0]
    assert quadratic(313) == 3 * 181**2
    candidates = solutions = 0
    for a, bound, cut in cases:
        c, s = check_target(a, bound, cut)
        candidates += c
        solutions += s
    print(f"PASS {len(cases)} odd targets, {candidates} square divisors, "
          f"{solutions} preimages and no repeated exponent records")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all exact checks are active.")
    check_residues()
    check_lifts()
    check_spacing()
    check_exponents()
    print("Finite checks only. The analytic estimates require a written proof.")
