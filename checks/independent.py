"""Exact random-order profiles for the divisor-sum problem, Erdős 1060.

Run with Python 3 to check the profiles for r from 1 through 6. Pass
--dump to print every nonzero probability in tab-separated form.
This module checks the distributions, leaving logarithmic bounds aside.
It uses only the Python standard library.
"""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import comb, factorial


def _groups(r):
    return tuple(i for i in (1, 2, 4) if i <= r)


def _configs(groups, total):
    """Generate sorted multisets of contributors with the given total mass."""
    row = []
    capacity = list(groups) + [total]

    def extend(left):
        if not left:
            yield tuple(row)
            return
        start, minimum = row[-1] if row else (0, 1)
        for j in range(start, len(capacity)):
            if not capacity[j]:
                continue
            capacity[j] -= 1
            for m in range(minimum if j == start else 1, left + 1):
                row.append((j, m))
                yield from extend(left - m)
                row.pop()
            capacity[j] += 1

    yield from extend(total)


def _slots(groups, config):
    """Give each contributor and each noncontributing base neighbour a slot."""
    slots = list(config)
    for j, size in enumerate(groups):
        occupied = sum(h == j for h, _ in config)
        slots.extend([(j, 0)] * (size - occupied))
    return slots


def _distribution(groups, e, config):
    slots = _slots(groups, config)
    n = len(slots)
    # A prefix is the subset of labelled slots occurring before the centre.
    # The state records its size, the mass still later, and the untouched
    # base groups. The extra group never has a bit in the initial mask.
    total = sum(m for _, m in config)
    prefixes = Counter({(0, total, (1 << len(groups)) - 1): 1})
    for j, m in slots:
        # Preserve the old counts for placing the slot after the centre.
        # The snapshot counts the alternative of placing it before.
        for (k, later, mask), count in list(prefixes.items()):
            prefixes[k + 1, later - m, mask & ~(1 << j)] += count

    # Each k-element subset admits k! orders before the centre and
    # (n-k)! orders afterwards. All (n+1)! permutations have equal weight.
    hidden = 1 << groups.index(e) if e in groups else 0
    counts = Counter()
    sizes = [0] * (n + 1)
    for (k, later, mask), count in prefixes.items():
        sizes[k] += count
        letter = 0 if mask & hidden else e
        counts[mask, later, letter] += count * factorial(k) * factorial(n - k)
    assert sizes == [comb(n, k) for k in range(n + 1)]
    denominator = factorial(n + 1)
    return {key: Fraction(value, denominator) for key, value in sorted(counts.items())}


def profiles(r):
    """Yield (e, config, probabilities) for each possible local configuration.

    Put g = tuple(i for i in (1, 2, 4) if i <= r). A pair (j, m) in
    config means a distinct contributor of multiplicity m in group g[j],
    with j = len(g) for any contributor outside the base groups.
    The tuple is sorted and repetitions denote different contributors.

    Each dictionary maps (mask, S, letter) to a positive Fraction. Bit j
    is set exactly when all of g[j]'s slots come after the centre. S is
    the total multiplicity contributed by later slots. Missing keys have
    probability zero.
    """
    if type(r) is not int or not 1 <= r <= 6:
        raise ValueError("r must be an integer from 1 through 6")
    groups = _groups(r)
    for e in range(r + 1):
        for config in _configs(groups, r - e):
            yield e, config, _distribution(groups, e, config)


def _catalogue_sizes(groups, r):
    # Conjugating a partition exchanges a bound on the number of parts
    # with a bound on the largest part. Multiply the resulting generating
    # series, keeping only coefficients of degree at most r.
    coeff = [1] + [0] * r
    for bound in (*groups, r):
        for part in range(1, bound + 1):
            for degree in range(part, r + 1):
                coeff[degree] += coeff[degree - part]
    return coeff


def _check_profile(groups, r, e, config, table):
    assert tuple(sorted(config)) == config
    assert all(0 <= j <= len(groups) and m > 0 for j, m in config)
    assert all(sum(h == j for h, _ in config) <= size for j, size in enumerate(groups))
    mass = r - e
    assert sum(m for _, m in config) == mass
    assert sum(table.values()) == 1
    for (mask, s, letter), prob in table.items():
        assert isinstance(prob, Fraction) and prob > 0
        assert 0 <= mask < 1 << len(groups) and 0 <= s <= mass
        invisible = any(i == e and mask >> j & 1 for j, i in enumerate(groups))
        assert letter == (0 if invisible else e)

    # If two distinct contributors are later, the centre is first of three.
    second = sum(s * s * p for (_, s, _), p in table.items())
    assert 6 * second == 2 * mass**2 + sum(m * m for _, m in config)
    for subset in range(1 << len(groups)):
        # All b selected slots are later with probability 1/(b+1).
        # For a contributor outside the selection, require one more slot.
        b = sum(i for j, i in enumerate(groups) if subset >> j & 1)
        inside = sum(m for j, m in config if subset >> j & 1)
        terms = [(s, p) for (h, s, _), p in table.items() if h & subset == subset]
        assert sum(p for _, p in terms) == Fraction(1, b + 1)
        assert sum(s * p for s, p in terms) == (
            Fraction(inside, b + 1) + Fraction(mass - inside, b + 2)
        )


def _direct(r, e, config):
    """Small control cases using literal permutations, including the centre."""
    groups = _groups(r)
    slots = _slots(groups, config)
    centre = len(slots)
    counts = Counter()
    for order in permutations(range(centre + 1)):
        cut = order.index(centre)
        seen = {slots[i][0] for i in order[:cut]}
        mask = sum(1 << j for j in range(len(groups)) if j not in seen)
        later = sum(slots[i][1] for i in order[cut + 1:])
        letter = e if e not in groups or groups.index(e) in seen else 0
        counts[mask, later, letter] += 1
    return {key: Fraction(value, factorial(centre + 1)) for key, value in counts.items()}


def check():
    """Check completeness, probability identities and explicit permutations."""
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks are active")
    controls = {
        (1, 0, ((0, 1),)),
        (2, 2, ()),
        (3, 1, ((2, 1), (2, 1))),
        (3, 3, ()),
        (4, 4, ()),
        (6, 2, ((0, 1), (1, 1), (2, 2))),
    }
    summary = []
    for r in range(1, 7):
        groups = _groups(r)
        expected = _catalogue_sizes(groups, r)
        seen = set()
        entries = 0
        for e, config, table in profiles(r):
            assert 0 <= e <= r and (e, config) not in seen
            seen.add((e, config))
            _check_profile(groups, r, e, config, table)
            if (r, e, config) in controls:
                assert table == _direct(r, e, config)
                controls.remove((r, e, config))
            entries += len(table)
        for e in range(r + 1):
            assert sum(i == e for i, _ in seen) == expected[r - e]
        summary.append((r, len(seen), entries))
    assert not controls
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dump", action="store_true", help="print exact probability tables")
    args = parser.parse_args()
    summary = check()
    if args.dump:
        print("r", "e", "config", "mask", "S", "letter", "probability", sep="\t")
        for r, _, _ in summary:
            for e, config, table in profiles(r):
                for key, prob in table.items():
                    print(r, e, config, *key, prob, sep="\t")
    else:
        print("r", "profiles", "nonzero entries", sep="\t")
        for row in summary:
            print(*row, sep="\t")
        print("PASS All profiles and six direct permutation checks")


if __name__ == "__main__":
    main()
