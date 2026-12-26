# An explicit constant for the two-lift lemma

Optional supplement to [§8, Lemma 7](paper.tex#L548-L554). In the [sieve guide](TWO-LIFT-SIEVE-w74c6e.md) either implied constant can be taken to be $10^{24}$ for all the stated $Y,Q$. This intentionally loose bound uses the finite error $E(v)$ and the local counts of that guide.

**Finite products.** Let $\chi$ be the nonprincipal character modulo 3, with values $1,-1,0$ on $1,2,0$. For $Z>1$ and every integer $m\ge1$,

$$
\sum_{b\le m}\chi(b)/b\ge 1/2.
$$

At $m=1$ the sum is 1. The first pair contributes $1-1/2$, and each later pair $1/(3j+1)-1/(3j+2)$ is positive, as is a last unpaired term. Thus

$$
\sum_{n\le Z}\frac{(1*\chi)(n)}{n}
=\sum_{d\le Z}\frac1d\sum_{b\le Z/d}\frac{\chi(b)}b
\ge \tfrac12\log Z.
$$

The convolution coefficients are nonnegative by inspection at prime powers. The finite Euler product over primes up to $Z$ majorizes this sum. Its factor at 3 is at most $3/2$, the factors for primes $2\bmod3$ together cost at most $\prod_{n\ge2}(1-n^{-2})^{-1}=2$, and each factor for a prime $1\bmod3$ is $(1-1/\ell)^{-2}\le(1-2/\ell)^{-1}$. Therefore, with both products over primes $5\le\ell\le Z$ (for $Z<5$ both products are empty and the bounds are trivial, since $Z<e^3$),

$$
\prod(1-\nu_\ell/\ell)\le6/\log Z,\qquad
\prod(1-a/\ell)\le(3/\log Z)^a .
$$

The latter follows by bounding the harmonic sum up to $Z$ by the finite Euler product, removing 2 and 3, and using $1-a/\ell\le(1-1/\ell)^a$. Here $\nu_\ell=2$ for $\ell\equiv1\bmod3$, zero otherwise. No limiting value of a character series is used.

**Main term.** Take $Q\ge64$, $X=\sqrt{2Q}$. By integral comparison, $\sum_{n\ge3}n^{-2}\le1/2$ and $\sum_{n\ge5}n^{-2}\le1/4$. The reflected correction is bounded by $\exp(2\sum_{n\ge3}n^{-2})\le e$. The mean of $B$ up to any cutoff $H$ is bounded in the form $\sum_{t\le H}B(t)\le He^5$, since $20\sum_{n\ge5}n^{-2}\le5$. Hence $\sum_{v\le X}vB(v)\le2Qe^5$. With $J\le3D$, the sum of $B(h)$ over all choices in either moment is at most $27e^5D^a$, using $J$ for one source and $(2e^5+1)J^2$ for two. Since $\log Z\ge(\log Q)/40000$ and $1/G\le2\prod(1-g)$, which gives the factor $8=4\cdot2$, the $4\varphi(v)/G$ terms together cost at most

$$
8\cdot54\cdot e\cdot40000^3\cdot2e^5\cdot27e^5
\frac{D^a Q}{\log^{a+1}Q}
<10^{23}\frac{D^a Q}{\log^{a+1}Q}.
$$

This holds for both $a\in\{1,2\}$.

**Errors.** We have $\tau(v)^2\le\tau_4(v)$ since $(j+1)^2\le\binom{j+3}3$ at every prime power. Counting ordered quadruples by their first three entries gives $\sum_{v\le X}\tau_4(v)\le X(1+\log X)^3$. Thus the $R^6 E(v)$ terms over at most $18D^a$ index choices at each $v$ contribute at most

$$
18D^a\cdot13 X^{1.56}(1+\log X)^5 .
$$

After division by $D^a Q/\log^{a+1}Q$ this is at most $18\cdot13\cdot 2\cdot 2^5(8/(0.22e))^8<10^{14}$, using $X^{1.56}=2^{0.78}Q^{0.78}\le2Q^{0.78}$ and $1+\log X\le2\log Q$ for $Q\ge64$, by maximizing $t^8 e^{-0.22t}$ for $t=\log Q$. For $Q<64$ the trivial bound $2Q(2D)^a$ gives a ratio at most $8\log^3 64<600$. This proves the claimed common constant.
