# Two prime lifts at one modulus

A reading guide to [the article, §8](paper.pdf#page=8) for [Erdős #1060, w74c6e](https://erdosproblemaday.com/submission/w74c6e). The statement called “Lemma 10” in the review is [Lemma 7, label `lifts`](paper.tex#L541-L554) in the PDF and source at `7be9a376`. All logs are natural.

## Statement and parameters

Let $Y\ge3$, $Y^{9/10}\le Q\le2Y$, $D=1+Y/Q$, $F(t)=t^2+t+1$. For each prime $Q<q\le2Q$ count the primes $p\le Y$ with $q\mid F(p)$, once each, and call this number $M_q$. Then

$$
\sum_q M_q\ll \frac{DQ}{\log^2 Q},\qquad
\sum_q M_q(M_q-1)\ll\frac{D^2Q}{\log^3 Q}.
$$

The implied constants are absolute. The second sum counts **ordered pairs of distinct sources** for the same $q$. A square factor of $F(p)$ still contributes just one source.

[Cinna Davis, §§2–5](https://github.com/1337isnot1337/solved-conjectures/blob/fcb8f0aedc0fc6815ad34e4ae4715a3af0fe1456/research/erdos-1060-divisor-sum/SIEVE.md) treats ascending prime pairs. We use that parametrization and upper sieve. Here $p$ may exceed $q$. For the second moment we must retain both ways to choose a second lift and average the cost of coincident exclusions.

| Parameter | Value or range |
| --- | --- |
| Number of sources $a$ | 1 or 2 |
| Lift indices | $0,\ldots,\lceil Y/Q\rceil+1$, at most $3D$ choices each |
| Sieve primes | $5\le\ell\le Z=v^{1/10000}$, with $\ell\nmid v$ |
| Weight support | $d\le R=v^{1/100}$, squarefree products of sieve primes |
| Residue error, then total at fixed indices and $v$ | $O(v^{3/5})$ per class, $O(R^6v^{3/5})=O(v^{0.66})$ after squaring |
| Summed error | $O(D^aQ^{0.83})$ |

## 1. Cover the tuples

[Root and shifts](paper.tex#L561-L586). Take $Q\ge64$. Two of the $(\lfloor\sqrt q\rfloor+1)^2>q$ points in the integer square of side $\lfloor\sqrt q\rfloor$ have the same $x-py\bmod q$. Their nonzero difference $(u,v)$ gives $u\equiv pv\bmod q$ and $0<T=u^2+uv+v^2<3q$, divisible by $q$. The alternative $2q$ is impossible. An even $T$ forces both coordinates even, hence $4\mid T$.

If $|u|>|v|$, replace $(u,v)$ by $(-u-v,u)$. The form is unchanged and $-p-1\equiv p^2\bmod q$ preserves the congruence. Change both signs if needed. Now $v>0$, $|u|\le2v$, $\sqrt{Q/7}<v\le\sqrt{2Q}$ and $\gcd(u,v)=1$. Indeed $T\le7v^2$, the new $v$ is an original coordinate up to sign, and a common factor squared divides $q$.

Choose $1\le k<v$ with $uk\equiv-1\bmod v$. Then $z=(u+kT)/v$ is integral since $T\equiv u^2\bmod v$. We have $0<z<q$ since $|u|<q$, and $z\equiv p\bmod q$. The roots are distinct for $q>3$. Sieve $T$ and $P=z+iT$. For $a=2$ sieve one further quantity

$$
P'=z+jT\quad(j\ne i),\qquad\text{or}\qquad P'=-1-z+jT .
$$

In the second case the root representative is $q-1-z$, so the indexing shifts by one. The table covers both ranges. Each parameter tuple including its choice of formula determines the ordered sources. Multiple descriptions can only increase the upper bound. Enlarge to the full box $-2v\le u\le2v$, $1\le k<v$ with the inverse congruence. Each prime sought survives the sieve since $3p^2\ge F(p)\ge q\ge v^2$ for the original tuples, and likewise for the second prime.

## 2. Distribution at fixed v

[Equation (9)](paper.tex#L588-L612). For any $\gcd(d,v)=1$ and any one residue pair modulo $d$, the count in this box is

$$
4\varphi(v)/d^2+\varepsilon,\qquad
|\varepsilon|\le E(v)=13\tau(v)^2\sqrt v\,(1+\log v)^2 .
$$

Here $\tau$ counts divisors. Expand the two progressions by Fourier inversion modulo $v$, allowing multiplicity. Their lengths differ from $4v/d$ and $v/d$ by at most one. The zero frequencies contribute their product times $\varphi(v)/v^2$, within 6 of the displayed main term. For frequency $h\ne0\bmod v$, the geometric series divided by $v$ is at most $1/(2\|dh\|_v)$ in absolute value, with distance to the nearest multiple of $v$. For $b\mid v$ the sum of these bounds over nonzero multiples of $b$ is at most $L/b$, $L=1+\log v$, since multiplication by $d$ permutes them.

The complete sum on $k=-u^{-1}\bmod v$ is a Kloosterman sum. [Iwaniec–Kowalski, Corollary 11.12, (11.16)](https://people.math.ethz.ch/~kowalski/ik-ant-exp-sums.pdf#page=14) bounds it by $\tau(v)\sqrt{v\gcd(h,h',v)}$, including composite $v$. Bound the square root of the gcd by the sum of $\sqrt b$ over its divisors. The normalized zero coefficients are at most 5 and 1, so the two axes and the remaining nonzero frequencies together cost at most

$$
\tau(v)\sqrt v\sum_{b\mid v}\sqrt b\,(6L/b+L^2/b^2).
$$

Adding 6 gives the claimed $E(v)$, which is $O(v^{3/5})$ by the divisor bound. There is no loss depending on the lift indices.

## 3. Count the exclusions

[Local factors](paper.tex#L614-L631). Let $g(\ell)$ be the fraction of excluded residue pairs $(u,k)\bmod\ell$ and $\nu=2\mathbf 1_{\ell\equiv1\bmod3}$. Exactly $\nu$ residues $u$ make $T=0$, since $u/v$ must be a nontrivial cube root of unity. Else $z$ runs over all residues as $k$ varies. The exact **survivor** counts out of $\ell^2$ are

| Forms after $T$ | Surviving pairs |
| --- | --- |
| $P$ | $(\ell-\nu)(\ell-1)$ |
| $P,P'$ from one root, $\ell\nmid(i-j)$ | $(\ell-\nu)(\ell-2)$ |
| $P,P'$ from one root, $\ell\mid(i-j)$ | $(\ell-\nu)(\ell-1)$ |
| $P,P'$ from opposite roots | $(\ell-\nu)(\ell-2)+c_\ell$ |

Here $c_\ell$ counts solutions in $u$ to $(i+j)T=1\bmod\ell$. There are none if $i+j=0\bmod\ell$ and at most two otherwise. This accounts for both possible overlaps. In particular $0<g(\ell)\le4/\ell<1$.

Set $h=|i-j|$ in the two-source same-root case and $h=1$ otherwise. Relative to $(1-\nu/\ell)(1-a/\ell)$, the reflected correction is at most $1+2/(\ell-2)^2$. An omitted prime dividing $v$ costs at most $(1-2/\ell)^{-2}$ and a coincident exclusion at $\ell\mid h$ costs at most $(\ell-1)/(\ell-2)$. Each is at most $1+20/\ell$ for $\ell\ge5$.

## 4. Square the weights

[Upper sieve](paper.tex#L633-L661). Let $W$ be the product of the sieve primes. Extend $g$ and $w(\ell)=g(\ell)/(1-g(\ell))$ multiplicatively on divisors of $W$, with value 1 at 1. For $d\mid W$ the Chinese remainder theorem gives $d^2g(d)$ excluded pairs of residues for which $d$ divides the product of forms. Section 2 gives the count $4\varphi(v)g(d)$ with error at most $d^2E(v)$.

On $\mathcal D=\{d:d\mid W,\ d\le R\}$ put $G=\sum_{d\in\mathcal D}w(d)$. Choose the weights by downward inversion of

$$
\sum_{d\in\mathcal D,\ b\mid d}\lambda_d g(d)=\mu(b)w(b)/G
\quad (b\in\mathcal D).
$$

Inversion gives

$$
\lambda_d=\frac{\mu(d)}{G}
\left(\sum_{s\mid d}w(s)\right)
\sum_{\substack{t\mid W,\ t\le R/d\\ \gcd(t,d)=1}}w(t).
$$

Indeed $w(d)/g(d)=\prod_{\ell\mid d}(1+w(\ell))$. Thus $\lambda_1=1$ and $|\lambda_d|\le1$ because all the $st$ here are distinct members of $\mathcal D$. On a survivor the sum of weights over divisors of the product is 1. Its square is nonnegative everywhere. The identity

$$
g([d,e])=g(d)g(e)\sum_{b\mid\gcd(d,e)}1/w(b)
$$

holds prime by prime, with $[d,e]$ the least common multiple. Hence the quadratic main factor is $\sum_{b\in\mathcal D}(\mu(b)w(b)/G)^2/w(b)=1/G$. There are at most $R^2$ pairs $d,e$ and $[d,e]\le R^2$. The resulting bound per box is exactly the upper estimate

$$
4\varphi(v)/G+R^6 E(v).
$$

## 5. Sum without losing the third logarithm

[Truncation and averages](paper.tex#L662-L682). Give all divisors of $W$ probability proportional to $w$. The expected logarithm is $\sum_{\ell\mid W}g(\ell)\log\ell\le8\log Z$. Indeed for $m=\lfloor Z\rfloor$ each prime $\ell\le m$ occurs at least $\lfloor m/\ell\rfloor\ge m/(2\ell)$ times in $m!$ and $\log(m!)\le m\log m$. Since $\log R=100\log Z$, Markov gives $1/G\le2\prod_{\ell\mid W}(1-g(\ell))$.

The Mertens estimates for all primes and for primes $1\bmod3$ give respectively $a$ logarithms from $1-a/\ell$ and one from $1-\nu/\ell$. The reflected corrections have bounded product. With $B(t)=\prod_{\ell\mid t,\ \ell\ {\rm prime},\ \ell\ge5}(1+20/\ell)$, the fixed-box bound becomes

$$
\ll \frac{vB(v)B(h)}{(\log v)^{a+1}}+v^{0.66}.
$$

Expanding the product gives $\sum_{t\le H}B(t)\le H\prod_{\ell\ge5}(1+20/\ell^2)$ over primes. For $J$ shift choices the same-root sum is $2\sum_{1\le h<J}(J-h)B(h)=O(J^2)$, with the diagonal absent. The reflected sum costs $J^2$. Thus the index cost is $O(D^a)$. Summing $vB(v)$ up to $\sqrt{2Q}$ costs $O(Q)$, and $\log v\ge(\log Q)/4$ for $Q\ge64$. The total error $O(D^a Q^{0.83})$ is absorbed in either main bound. For $Q<64$ use $M_q\le2D$ by counting the two residue classes. This proves both estimates.

## 6. Where the two moments enter Theorem 2

[Proof](paper.tex#L684-L737). Let $A$ be any set of odd primes at most $Y$, $N=\prod_{p\in A}p^2 F(p)$, $r_q=v_q(N)$ and $H=Y/\log Y$. The product of the $p^2$ itself gives a preimage under $k\mapsto k\sigma(k)$. Every preimage is an odd square, since $N$ is odd and $1+p+\cdots+p^e$ is odd for odd $p$ precisely when $e$ is even.

For $q>2Y$, $q^2>F(p)$ and distinct sources would force $q\mid p+p'+1\le2Y$ by subtraction. Thus $r_q\le1$ and the preimage has no such factor. Record exponents for $q\le H$ and for $H<q\le2Y$ with $r_q\ge4$. Each recorded prime costs at most $\log(1+r_q)$ nats.

1. Below $2Y^{9/10}$ this costs $O(Y^{9/10}\log Y)$ since $\log N=O(Y)$ by the prime number theorem. Above $Y^{9/10}$ we have $q^3>F(p)$ for large $Y$, so $r_q\le2+2M_q$. The second 2 is necessary when a single source contributes twice.
2. **Below $H$.** Take $Q=H/2^j$ for $j\ge1$ while $Q\ge Y^{9/10}$. A last uncovered piece lies below $2Y^{9/10}$. Divide the first moment by the number of primes in the block, comparable to $Q/\log Y$. Concavity gives a cost at most a constant times $(Q/\log Y)\log(3+Y/(Q\log Y))$. Sum using $\sum_{j\ge1}(1+j)2^{-j}<\infty$.
3. **Above $H$, two or more sources.** Use $\log(3+2M_q)\ll M_q(M_q-1)$ here. At $Q=2^jH\le2Y$ we have $D\le3Y/Q$. The second moment gives a total $O(Y^2/(H\log^3Y))=O(Y/\log^2Y)$. Counting each source separately would lose one logarithm.
4. **Above $H$, one source.** A recorded prime must satisfy $F(p)=bq^2$ with $b\ll\log^2Y$. Set $x=2p+1$, $y=2q$, so $x^2-by^2=-3$. For fixed $b$, if two values $x+y\sqrt b$ have ratio $t>1$, conjugation gives $t+1/t=2(by_1y_2-x_1x_2)/3\ge8/3$, hence $t>2$. Each value determines its conjugate by the norm and thus both coordinates, also for square $b$. There are $O(\log Y)$ values per $b$ since $x+y\sqrt b=O(Y)$. Total cost $O(\log^3 Y)$. No recorded prime above $H$ can have zero sources.

Only exponents 0 and 2 can differ outside the record. Cancel common local factors of two preimages to leave coprime squares $U^2,V^2$ with $U^2\sigma(U^2)=V^2\sigma(V^2)$. Coprimality makes $t=\sigma(U^2)/V^2=\sigma(V^2)/U^2$ an integer. A difference would give

$$
1<t^2=\frac{\sigma(U^2)}{U^2}\frac{\sigma(V^2)}{V^2}
\le\prod_{H<q\le2Y}(1-1/q)^{-1}=1+o(1)
$$

by Mertens since $\log(2Y)/\log H\to1$. Hence the records are injective for large $Y$. This proves $\log f(N)\ll Y/\log^2Y$ uniformly. If $|A|\gg Y/\log Y$, discarding $p\le Y^{1-\epsilon}$ and then letting $\epsilon\downarrow0$ gives $\log N\sim4|A|\log Y$. Each subset gives a different powerful divisor by taking the product of its squares, as in [cubres, Proposition 4A](https://github.com/cubres/erdos-1060-research/blob/c039361f47e67e10a4672e7259e03868ed093cce/research/report-source.md).

## 7. Two separate checks

- **Rounding in Theorem 1.** For a mass ratio $M/m=2^k x$, $1\le x<2$, let $z=(x-1)/(x+1)$. In $2\operatorname{atanh}(z)$ retain odd powers through 27. The rest is at most $2z^{29}/(29(1-z^2))$ by bounding all remaining denominators below by 29. Apply the same bound at $z=1/3$ for $\log2$. [The checker](checks/check.py#L24-L47) adds $k$ times that bound before taking the ceiling in units of $10^{-12}$. [The Lean input generator](checks/emit.py#L22-L42) takes a further ceiling of the rational expected cost in the same units. Both coefficients of the costs in [the price inequality](paper.tex#L366-L374) are positive. Neither rounding can make the check easier. The displayed millionths are for reporting only.
- **The external equidistribution input.** [Duke–Friedlander–Iwaniec](https://annals.math.princeton.edu/1995/141-2/p08) enters [§7, Lemma 6](paper.tex#L471-L497) for the exceptional-exponent result, Theorem 3 in the PDF. The modulus $M$ and reduced polynomial there are fixed before the limit. The two-lift proof above uses the complete-sum estimate in §2 of this guide independently of that result.

Run `python3 -B checks/lifts.py` for finite tests of the local exclusions, ordered tuples, norm spacing and records. Run `python3 -B checks/test.py` and `python3 -B checks/emit.py --check` for all 1,332 price comparisons and the Lean inputs. The [Lean audit](formal/README.md) covers finite statements. The sieve estimates and the deduction of Theorem 2 are written proofs.

An optional explicit value, $10^{24}$, for both implied constants of the lemma is derived in [APPENDIX-constant.md](APPENDIX-constant.md). It is intentionally loose and nothing above depends on it.
