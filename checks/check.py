#!/usr/bin/env python3
"""Verify the finite part of the order-and-chain bound using exact arithmetic."""
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
T = F(245, 1000)
LAMBDA = F(3425, 10000)
BETA = F(8, 1000)
A = F(7775, 100000)
UNIT = 10**12


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


@lru_cache(None)
def log_hi(m, n):
    """Upper bound log(m/n), in units of 10^-12, for integers m >= n >= 1."""
    require(type(m) is int and type(n) is int and m >= n > 0, "weight")
    k = m.bit_length() - n.bit_length()
    if m < n << k:
        k -= 1
    w = n << k
    require(w <= m < 2*w, "binary range reduction")
    t = F(m-w, m+w)
    v = log_part(t) + k * log_part(F(1, 3))
    return -((-v.numerator * UNIT) // v.denominator)


@lru_cache(None)
def log_part(t):
    # 2 atanh t. Terms from degree 29 on are bounded by a geometric series.
    require(0 <= t <= F(1, 3), "atanh interval")
    return 2 * (sum(t**j / j for j in range(1, 29, 2)) + t**29 / (29*(1-t*t)))


def prices(weights):
    require(all(type(i) is int and i > 0 for i in weights), "nonpositive mass")
    n = sum(weights)
    return [log_hi(n, i) for i in weights]


def label(e):
    s = e+1
    while s % 2 == 0:
        s //= 2
    return s


def configs(caps, total, prev=(0, 1)):
    """Sorted multiset of (outgoing group index, contribution) pairs."""
    if not total:
        yield ()
        return
    for j in range(prev[0], len(caps)):
        if caps[j] == 0:
            continue
        rem = list(caps)
        rem[j] -= 1
        for m in range(prev[1] if j == prev[0] else 1, total+1):
            for tail in configs(rem, total-m, (j, m)):
                yield ((j, m),) + tail


@lru_cache(None)
def integral(a, b):
    # Integral of u^a*(1-u)^b over the unit interval.
    return F(1, (a+b+1)*comb(a+b, a))


@lru_cache(None)
def mask_law(g, count, early, later, earlier):
    """Each test records whether its entire group is later."""
    choices = [(0, later, earlier, 1)]
    for j, width in enumerate(g):
        more = []
        for mask, a, b, sign in choices:
            if early >> j & 1:
                more.append((mask, a, b, sign))
                continue
            free = width - count[j]
            more.append((mask | (1 << j), a+free, b, sign))
            if free:
                more.append((mask, a, b, sign))
                more.append((mask, a+free, b, -sign))
        choices = more
    out = defaultdict(F)
    for mask, a, b, sign in choices:
        out[mask] += sign * integral(a, b)
    return tuple(out.items())


def law(g, e, D):
    out = defaultdict(F)
    for bits in range(1 << len(D)):
        s = early = 0
        count = [0] * len(g)
        for k, (j, m) in enumerate(D):
            if bits >> k & 1:
                s += m
                if j < len(g):
                    count[j] += 1
            elif j < len(g):
                early |= 1 << j
        later = bits.bit_count()
        for h, w in mask_law(g, tuple(count), early, later, len(D)-later):
            y = 0 if e in g and h >> g.index(e) & 1 else e
            out[h, s, y] += w
    require(all(z > 0 for z in out.values()) and sum(out.values()) == 1, "law")
    return dict(out)


def profiles(r):
    if r > 6:
        for i in range(r+1):
            yield i, (), {(0, 0, i): F(1)}
        return
    g = tuple(i for i in (1, 2, 4) if i <= r)
    for e in range(r+1):
        for D in configs(g+(r,), r-e):
            yield e, D, law(g, e, D)


def group_cost(r, tables):
    labels = sorted({label(i) for i in range(1, r+1)})
    c, rows = tables[str(r)]
    require(len(c) == len(labels), "chain keys")
    left = dict(zip(labels, prices(c)))
    cost = {}
    for key, w in rows.items():
        h, s = map(int, key.split(','))
        for i, t in zip(w, prices(tuple(w.values()))):
            cost[h, s, int(i)] = t
    return left, cost


def verify(tables, show=True, independent=None):
    require(LAMBDA/2 + A == F(249, 1000), "coefficient")
    require(BETA + T*F(log_hi(2, 1), UNIT)/4 < A, "overflow")
    require(LAMBDA - BETA > F(1, 3) and log_hi(4, 1) < 20*A*UNIT, "tail")
    total = 0
    for r in range(1, 20):
        left, cost = group_cost(r, tables)
        n = 0
        peak = F(-100)
        seen = set()
        other = None
        if independent and r <= 6:
            other = {(e, d): law2 for e, d, law2 in independent.profiles(r)}
        for e, d, prob in profiles(r):
            if other is not None:
                require(other.pop((e, d)) == prob, "independent profile")
            n += 1
            seen.update(prob)
            g = tuple(i for i in (1, 2, 4) if i <= r)
            charge = sum(m for j, m in d if j < len(g) and g[j] <= 2)
            v = left[label(e)] if e else 0
            u = sum(w*cost[k] for k, w in prob.items())
            lhs = ((1-T)*v+T*u)/UNIT - LAMBDA*e + BETA*((e if e >= 3 else 0) - charge)
            require(lhs <= A*r, f"price inequality failed at {r}, {e}, {d}")
            peak = max(peak, lhs/r)
        require(not other and seen == set(cost), "incomplete table")
        total += n
        if show:
            print(f"r={r:2d}  rows={n:3d}  upper bound on cost/r in millionths = "
                  f"{-((-peak.numerator * 10**6)//peak.denominator)}")
    if show:
        print(f"PASS {total} exact comparisons; target {A+LAMBDA/2}")
    return total


def main():
    import independent
    tables = json.loads((ROOT / "prices.json").read_text())
    verify(tables, independent=independent)


if __name__ == "__main__":
    main()
