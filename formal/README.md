# Checking the finite steps

Use the repository root as the working directory. Section numbers refer to the [paper](../paper.pdf).

## Random orders and rational bounds

* `python3 -B checks/independent.py` counts predecessor sets in a random permutation and checks six small examples by direct enumeration. Add `--dump` to print the 28,632 nonzero probabilities.
* `python3 -B checks/check.py` enumerates 1,150 profiles for capacities 1 to 6. It integrates polynomials in the random position and compares every distribution to the permutation computation. It also checks 182 cases with capacities 7 to 19. All 1,332 comparisons use rational arithmetic and an upper bound for logarithms. The witness is [prices.json](../checks/prices.json).
* `python3 -B checks/emit.py --check` regenerates [Prices.lean](Prices.lean) in memory and checks it against the committed file. Running the command without `--check` prints the generated module. The expected message cost is rounded upwards to a multiple of $10^{-12}$ for the Lean input.
* `python3 -B checks/test.py` runs the profile comparison and the input check together. It also checks small reciprocal pairs, tests the quadratic recurrence from Section 5 and rejects six deliberate changes.

## Lean

`python3 -B formal/verify.py` compiles the three modules in an isolated temporary directory with Lean 4.36.0, checks 13 signatures, requires all 13 altered claims to fail with the expected type errors and runs `leanchecker --fresh` on all three modules and the signature audit. The 58 axiom reports cover the 13 signatures and 45 blocks. The allowed set consists of `propext`, `Classical.choice` and `Quot.sound`.

| Module | What is proved | Input supplied to the proof |
| --- | --- | --- |
| [Decoding](Decoding.lean) | A later message reveals the contribution to an earlier vertex. The context is recoverable, and forward decoding gives a unique assignment. An example witnesses failure without an extra bit. | An ordered finite system with the stated incidence and valuation hypotheses, as in Sections 3 and 4. |
| [Bounds](Bounds.lean) | The extra-bit inequality, the logical implication from a successful table check and the aggregate inequality with coefficient $996/4000$. | Integer rows for the price comparison. The aggregate theorem assumes the displayed summed inequalities after scaling. |
| [Prices](Prices.lean) | Every row in the 45 supplied blocks satisfies the integer price inequality by kernel reduction. | The generated integer inputs, including the rounded costs. |

The construction and exhaustiveness of the profiles, the logarithmic bounds, the entropy inequalities and the asymptotic and number-theoretic arguments remain in the paper. Neither the finite certificate nor the signature checks by themselves prove the three main theorems.

The [workflow](../.github/workflows/check.yml) runs the two parts separately. The Lean job uploads a log named `lean-audit`.
