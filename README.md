# A random order bound for the multiplicity of k σ(k)

Javi Lopez · 23 December 2026

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Verification guide](formal/README.md) · [Public runs](https://github.com/Javilop/erdos-1060-divisor-fibers/actions) · [Erdős #1060](https://www.erdosproblems.com/1060)

Let $f(N)$ count the positive integers $k$ for which $k\sigma(k)=N$, with $\sigma$ the sum of divisors. Write $L_0=\log N/\log\log N$.

## Results

1. **Uniform upper bound.** For every sufficiently large integer $N$, we obtain
   $$f(N)\leq \exp((0.249+o(1))L_0).$$
   The coefficient improves on the $0.262787...$ of [Cinna Davis](https://github.com/1337isnot1337/solved-conjectures/blob/fcb8f0aedc0fc6815ad34e4ae4715a3af0fe1456/research/erdos-1060-divisor-sum/CAPACITY.md) and the $0.265$ in [Fahd AfwAllah's note](https://github.com/srfahd/erdos-1060/blob/64a6044703e5fcb93427a86b73e437af3d9b1ac2/proof.md).
2. **A family with many admissible divisors.** Take any set $A$ of odd primes up to $Y$, and let $N=\prod_{p\in A}p^2(p^2+p+1)$. We obtain $\log f(N)\ll Y/\log^2Y$ uniformly. If $|A|\gg Y/\log Y$, this gives $O(L_0/\log\log N)$. At least $2^{|A|}$ powerful divisors $d$ satisfy $d\sigma(d)\mid N$. Counting those divisors alone gives an exponential overestimate in the dense case.
3. **Primes on the logarithmic scale, after Davis.** Theorem 3 bounds the number of preimages in which at most $\delta L_0$ distinct prime factors violate $p\le C\log N$ or have an exponent outside $\{1,2,3,5\}$. The logarithmic cost is at most $(h(\delta)+o(1))L_0$, with $h$ the binary entropy in nats.

These are partial results. A fixed positive coefficient in Theorem 1 does not establish either of the two proposed uniform bounds in #1060.

## Idea

Order the primes randomly. For each prime, record just enough information to determine its contribution to earlier primes. We can then recover the exponents in forward order. When bounding the entropy in reverse order, the later messages tell us how much of the current valuation is already accounted for. A finite table prices these messages, including the correlations due to reciprocal divisibilities.

The first proof uses the chain argument recorded in the [research note by cubres](https://github.com/cubres/erdos-1060-research/blob/c039361f47e67e10a4672e7259e03868ed093cce/research/report-source.md), with attribution there to the supplied manuscript, and in AfwAllah's note. Proposition 4A of the research note gives the powerful-divisor example in Theorem 2. For the upper bound we extend the [ascending-pair sieve of Davis](https://github.com/1337isnot1337/solved-conjectures/blob/fcb8f0aedc0fc6815ad34e4ae4715a3af0fe1456/research/erdos-1060-divisor-sum/SIEVE.md) to two prime lifts at the same prime modulus, treating both roots. Section 7 follows Davis's earlier [quadratic reduction](https://github.com/1337isnot1337/solved-conjectures/blob/c152af807b65c2799f351f8fee359da4f9a33564/research/erdos-1060-divisor-sum/QUADRATIC.md) using the [equidistribution theorem of Duke, Friedlander and Iwaniec](https://annals.math.princeton.edu/1995/141-2/p08).

## Reproduce the checks

Run in the repository root with Python 3.11 or later and Lean 4.36.0. The Python scripts use the standard library. Lean uses only the bundled toolchain.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B checks/independent.py
python3 -B checks/test.py
python3 -B checks/lifts.py
python3 -B formal/verify.py
```

The Python checks compare two calculations of the random order distribution, verify the rational bounds and regenerate the inputs to the Lean inequalities. The lifts script checks residue exclusions, the two types of lift, the norm equation and recovery on finite examples. It includes four negative controls. The Lean checks cover finite decoding, the integer comparisons and aggregate arithmetic. The entropy argument, number theory and asymptotic deductions are written proofs. See the [verification guide](formal/README.md) for hypotheses and coverage.

To rebuild and inspect the article in a temporary directory, run `bash checks/build.sh` with Poppler and either Tectonic or pdfLaTeX installed.

Javi Lopez used OpenAI Codex extensively in the research, proof development, checking, programming and writing. Anthropic Claude reviewed an earlier draft.

The code is licensed under [MIT](LICENSE). The article, explanatory notes and original data are licensed under [CC BY 4.0](LICENSE-DATA).
