#!/usr/bin/env python3
"""Check all prices, test the descent, and reject deliberate changes."""
import copy
import json
from check import ROOT, require, verify
import independent
import emit


def descent(multiplier):
    """The first adjacent pairs plus exhaustive small divisibility checks."""
    a, b = 1, 3
    pairs = set()
    for _ in range(32):
        require(a*a+a+b*b+b+1 == multiplier*a*b, "Vieta constant")
        require((b*b+b+1) % a == (a*a+a+1) % b == 0, "reciprocity")
        require(2*a <= b, "growth")
        pairs.add((a, b))
        a, b = b, multiplier*b-a-1
    brute = {(i, j) for j in range(2, 801) for i in range(1, j)
             if (i*i+i+1) % j == 0 and (j*j+j+1) % i == 0}
    require(brute == {pair for pair in pairs if pair[1] <= 800}, "chain")
    require((3, 13) in brute and (13, 61) in brute, "initial values")


def controls(tables):
    def edit(n):
        d = copy.deepcopy(tables)
        if n == 0:
            d["2"][0].reverse()
        elif n == 1:
            d["4"][1]["0,0"]["4"] = 1
        elif n == 2:
            d["1"][1]["0,0"]["1"] = 0
        elif n == 3:
            d["7"][1]["0,0"]["7"] = 10**30
        elif n == 4:
            d["19"][0][0] = 1
        return d
    for i in range(6):
        try:
            if i == 5:
                descent(3)
            else:
                verify(edit(i), show=False)
        except ValueError as ex:
            if str(ex).startswith(("price inequality failed", "nonpositive mass",
                                   "Vieta constant")):
                print(f"PASS rejected control {i+1} ({ex})")
                continue
            raise
        raise ValueError(f"control {i+1} was accepted")


def main():
    descent(5)
    print("PASS reciprocal pairs, growth and direct search through 800")
    f = json.loads((ROOT / "prices.json").read_text())
    require(verify(f, independent=independent) == 1332, "wrong case count")
    require(emit.build() == (ROOT.parent / "formal/Prices.lean").read_text(
        encoding="utf-8"), "stale Lean comparisons")
    print("PASS regenerated inputs of Prices.lean")
    controls(f)


if __name__ == "__main__":
    main()
