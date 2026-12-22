# Proofs: inert p

The statements are on [cm.md](../docs/cm.md): (48), and the inert lines of (59), (60) and (61). The consequences of (48) at inert $`p`$ are (39), the first line of (40) and the squares of (46), which [hexagonal-congruences.md](hexagonal-congruences.md) reduces to it. The check is [inert-p/rubin.py](inert-p/rubin.py), with output in [proofs_inert-p.txt](../results/proofs_inert-p.txt).

Rubin proves congruences mod $`p`$ at inert $`p`$ among the values $`L(\bar\psi^k \varepsilon^k \chi, k)`$, $`k \ge 0`$, of a CM curve. This is one variable: these values are Eisenstein sums $`\sum' \chi(\beta) \beta^{-k}`$ at the lattice. The inert lines of (59)–(61) compare $`L(\varphi_e, 1)`$ with such sums, and Rubin's congruence reaches them where $`p \gt 2n`$. (48) compares the central value $`L(\psi^p, (p+1)/2)`$ with $`L(E^{(p^*)}, 1)`$. The first is a value of two variables, and no result at inert $`p`$ reaches it.

| Law | Status | Rests on |
|---|---|---|
| (59), (60), (61) at inert $`p`$, the congruence with its sign, where $`p \gt 2n`$ | proved, citing Rubin | Theorem R, Proposition P′, Lemma C; rubin.py |
| (59): $`e_{k_e}`$ is $`p`$-integral, where $`p \gt 2^{w+1}`$ | proved, citing Rubin | Theorem R |
| $`\prod_e V_e \ge 0`$, so $`\tilde N = (-1)^{f/4} N`$, at every inert $`p`$ | proved | Lemma C |
| (59)–(61) at inert $`p \lt 2n`$ | no route found: some weight $`r`$ is $`\equiv 1`$ or $`2 \pmod p`$, where Rubin's congruence holds only up to a factor $`p`$ or leaves a term of order 0 | last section |
| $`N, \tilde N \in \mathbb Z`$ at inert $`p`$ | no route found: not addressed | |
| (48) at inert $`p`$ | no route found: its left side is a central value, of two variables, and every congruence at inert $`p`$ in the literature is in one | the (48) section |
| (39) at $`p \equiv 2 \pmod 3`$, (40) first line at $`p \equiv 11 \pmod{12}`$, (46) squared at $`p \equiv 5 \pmod{12}`$ | no route found: they wait on (48) at inert $`p`$ | hexagonal-congruences.md |
| (140), (141), (145), (150), (151) | no route found: central values on the diagonal, as in (48) | the $`X_j`$ section |
| (139) at $`a = 2`$ | no route found: split $`p`$, and the measure gives only mod $`p`$ | the $`X_j`$ section |

$`n`$ is the order of $`\chi`$, so $`n = 2^w`$ in (59). Over the laws' ranges, rubin.py finds $`p \gt 2n`$ at 143 of the 166 $`(d, p)`$ of (59) with $`11 \le p \lt 250`$ and $`w \le 6`$, at 67 of the 126 $`(d, p, n)`$ of (60), and at 151 of the 235 of (61). At $`n = 8`$ that is every inert $`p \ge 19`$ with $`8 \,\|\, p^2 - 1`$.

References:

- [Rubin], K. Rubin, Congruences for special values of $`L`$-functions of elliptic curves with complex multiplication, Invent. Math. 71 (1983), 339–364, [pdf](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0071/LOG_0020.pdf). §1 defines $`L^*`$, $`\Pi`$, $`g`$, $`r(\chi)`$, $`\iota`$ and $`S`$ and states Theorem 4 (p. 343). §3 has (13) and Lemma 13 (pp. 350–351) and Theorem 14 (p. 352); §4 fixes $`u`$ in (27); §5 has Lemma 21 (p. 359), Proposition 22 (p. 360), Theorem 23 (p. 361) and the proof of Theorem 4 (pp. 362–363).
- [Katz75], N. Katz, The congruences of Clausen–von Staudt and Kummer for Bernoulli–Hurwitz numbers, Math. Ann. 216 (1975), 1–4, [pdf](https://web.math.princeton.edu/~nmk/old/congKlvS.pdf).
- [Katz81], N. Katz, Divisibilities, congruences, and Cartier duality, J. Fac. Sci. Univ. Tokyo 28 (1982), 667–678, [pdf](https://web.math.princeton.edu/~nmk/old/divcongCartier.pdf).
- [BK], K. Bannai and S. Kobayashi, Algebraic theta functions and the $`p`$-adic interpolation of Eisenstein–Kronecker numbers, Duke Math. J. 153 (2010), [arXiv:math/0610163](https://arxiv.org/abs/math/0610163).
- [AI], F. Andreatta and A. Iovita, [Katz type p-adic L-functions for primes p non-split in the CM field](https://arxiv.org/abs/1905.00792).
- [BKO], A. Burungale, S. Kobayashi and K. Ota, [The p-adic valuation of local resolvents, generalized Gauss sums and anticyclotomic Hecke L-values of imaginary quadratic fields at inert primes](https://arxiv.org/abs/2507.08221).
- [congruences.md](congruences.md): Lemma A, Theorem C, Proposition P and "The laws of Proposition P".

## Setting

Let $`d`$, $`K`$, $`\mathcal O`$, $`E`$, $`c_E`$, $`e_k`$ and $`\chi_E`$ be as in the Setting of congruences.md, with its Lemma A. So $`\mathcal O^\times = \{\pm 1\}`$, $`\Lambda_E = c_E \mathcal O`$ and $`\psi_E((\beta)) = \chi_E(\beta)\beta`$ with $`\chi_E(\beta) = \pm 1`$. Let $`p \ge 5`$ be inert in $`K`$. Then $`\mathcal O/p = \mathbb F_{p^2}`$, $`E`$ has good supersingular reduction at $`p`$, and $`\pi = \psi_E((p))`$ generates $`p\mathcal O`$, so $`\pi = \pm p`$. Below, $`\pi`$ is this generator, except in $`\pi \lvert\eta(z_d)\rvert^2`$, where it is the real number. Complex conjugation induces the Frobenius of $`\mathcal O/p`$: $`\bar\beta \equiv \beta^p \pmod p`$.

Fix an embedding $`i_p`$ of $`\bar{\mathbb Q}`$ into $`\bar{\mathbb Q}_p`$, and let $`\mathfrak D`$ be the integers of $`\bar{\mathbb Q}_p`$. As in [Rubin] §1, $`\omega`$ is the Teichmüller character of $`(\mathcal O/p)^\times`$ through $`i_p`$, and $`\varepsilon`$ is the character of $`\mathrm{Gal}(\bar K/K)`$ on $`E[p]`$. By [Rubin], Lemma 21(ii), $`\varepsilon((\beta)) \equiv \psi_E((\beta)) \pmod p`$ for $`(\beta)`$ prime to $`p\mathfrak f_E`$. As $`\varepsilon`$ takes values in $`\mu_{p^2-1}`$, $`\varepsilon((\beta)) = \omega(\chi_E(\beta)\beta) = \chi_E(\beta)\, \omega(\beta)`$.

Let $`n \mid p^2 - 1`$ with $`n \lt p^2 - 1`$ and $`(p^2 - 1)/n`$ odd, $`\chi`$ a character of $`\mathbb F_{p^2}^\times`$ of order $`n`$, $`M = (p^2 - 1)/n`$ and $`f = \varphi(n)`$. Then $`v_2(n) = v_2(p^2 - 1) \ge 3`$, so $`\chi(-1) = -1`$ and $`4 \mid f`$. Number the powers of $`\chi`$ so that $`i_p \circ \chi = \omega^M`$. For $`e`$ prime to $`n`$, $`\varphi_e((\beta)) = \chi(\beta)^e \beta`$ has conductor $`(p)`$, and the laws' weights are $`k_e = eM + 1`$.

Rubin uses a model $`y^2 = x^3 + a_2 x^2 + a_4 x + a_6`$ whose discriminant has only bad primes and primes over 2. From the minimal model of $`E`$, put $`X = 4x`$ and $`Y = 4(2y + a_1 x + a_3)`$. Then $`Y^2 = X^3 + b_2 X^2 + 8b_4 X + 16 b_6`$, with discriminant $`2^{12}\Delta_E`$, and $`dX/2Y`$ is half the Néron differential. So its lattice is $`\Omega_R \mathcal O`$ with $`\Omega_R = c_E/2`$. Write $`e_k(\Omega_R) = \sum'_\beta (\Omega_R \beta)^{-k} = 2^k e_k`$.

## Rubin's Theorem 4

The definitions are those of [Rubin] §1 at $`q = N(p) = p^2`$, with $`\psi = \psi_E`$ and $`\Omega = \Omega_R`$. For a character $`\chi'`$ of $`\mathrm{Gal}(\bar K/K)`$ of finite order, at most tamely ramified at $`p`$, $`r(\chi')`$ is the $`r \in [0, q - 2]`$ with $`\varepsilon^r \chi'`$ unramified at $`p`$. With $`r = r(\chi')`$, $`m(r, k) = \lfloor (k - r + q - 2)/(q - 1) \rfloor`$, $`\iota(r) = 1`$ if $`r \equiv 0, 1 \pmod p`$ and 0 otherwise, $`\delta = -p^{p-1}`$, and $`u`$ the root of $`t^{q-1} + \pi = 0`$ fixed in §4 (27):

```math
\Pi(\chi', k) = \frac{r!}{r(\varepsilon^k\chi')!}\, \bar\pi^{\,m(r,k) - \iota(r)}\, \delta^{m(r,k)}\, u^{r(\varepsilon^k\chi')}, \qquad L^*(\bar\psi^k \varepsilon^k \chi', k) = (-1)^{k-1} (k-1)!\, \Pi(\chi', k)^{-1}\, g(\chi', k)\, \Omega_R^{-k}\, L(\bar\psi^k \varepsilon^k \chi', k)
```

for $`k \ge 1`$. Here $`g(\chi', k) = \pi^k`$ if $`r \not\equiv k \pmod{q-1}`$, and $`-\varepsilon^k\chi'(\mathfrak p)\bigl(1 - \psi^k \varepsilon^{-k} \chi'^{-1}(\mathfrak p)/q\bigr)`$ if $`r \equiv k`$. The $`L`$ are primitive. $`S`$ is the set of $`r \equiv 2, 3 \pmod p`$.

**Theorem 4 of [Rubin].** If $`\chi' \ne 1`$, $`\chi' \ne \omega_K^{-1}\rho`$ for every $`\rho`$ of $`p`$-power order, and $`r(\chi') \notin S`$, then for all $`k \ge 0`$, $`L^*(\bar\psi^k \varepsilon^k \chi', k)`$ is integral at $`p`$ and $`\equiv L^*(\chi', 0) \pmod p`$.

$`\omega_K`$ is the Teichmüller character of $`\mathbb Q`$ restricted to $`\mathrm{Gal}(\bar K/K)`$, so $`\omega_K((\beta)) = \omega(N\beta) = \omega(\beta)^{p+1}`$. The proof in §5 gives the congruence mod $`\pi`$ in the integers of a finite extension of $`K_p`$.

**Lemma R.** Let $`\chi'`$ be as in Theorem 4, with $`r(\chi') \notin S`$ replaced by $`r = r(\chi') \ge 2`$ and $`r \not\equiv 0, 1, 2 \pmod p`$. Then $`L^*(\bar\psi \varepsilon \chi', 1)`$ and $`L^*(\bar\psi^r \varepsilon^r \chi', r)`$ are integral at $`p`$ and congruent mod $`p\mathfrak D`$.

*Proof.* Where $`r \not\equiv 3`$, this is Theorem 4. In general, follow its proof. Rubin applies Theorem 14 to $`f = \Lambda_{\chi'}`$, or to $`\Lambda_{\chi'^*}`$ for an imprimitive $`\chi'^*`$ where $`\chi'`$ has conductor $`\mathfrak p`$. By Proposition 22, $`f`$ satisfies (12) and $`f(\zeta t) = \zeta^r f(t)`$ for $`\zeta \in \mu_{q-1}`$. Theorem 23 gives $`D^k f(u) = a(k)\, \Pi(\chi', k)\, L^*(\bar\psi^k \varepsilon^k \chi', k)`$, with $`a(k)`$ units and $`a(k) \equiv a(0) \pmod \pi`$ by Lemma 21 and the choice of $`\mathfrak b`$. In the imprimitive case $`L^*`$ gains the factor $`1 - \bar\psi^k\varepsilon^k\chi'(\mathfrak q) N\mathfrak q^{-k} \equiv 1 - \chi'(\mathfrak q)`$, a unit, the same mod $`\pi`$ at every $`k`$. So it suffices that $`d(k) = \Pi(\chi', k)^{-1} D^k f(u)`$ be integral at $`k = 1`$ and $`k = r`$, with $`d(1) \equiv d(r) \pmod \pi`$.

Here $`m(r, 1) = m(r, r) = 0`$, $`\iota(r) = 0`$, $`r(\varepsilon\chi') = r - 1`$ and $`r(\varepsilon^r\chi') = 0`$, so $`\Pi(\chi', 1) = r\, u^{r-1}`$ and $`\Pi(\chi', r) = r!`$. Write $`D^k f = \sum_n a_n^{(k)} t^n`$. By the symmetry of $`f`$, $`a_n^{(k)} = 0`$ unless $`n \equiv r - k \pmod{q-1}`$, and $`u^{q-1} = -\pi`$, so

```math
d(1) = \frac1r \sum_{l \ge 0} a^{(1)}_{r-1+l(q-1)} (-\pi)^l, \qquad d(r) = \frac{1}{r!} \sum_{l \ge 0} a^{(r)}_{l(q-1)} (-\pi)^l .
```

By (13), $`a^{(1)}_{r-1} = r\, a^{(0)}_r`$ and $`a^{(r)}_0 = r!\, a^{(0)}_r`$, so both sums start with $`a_r^{(0)}`$. Lemma 13(i) gives $`a_n^{(k)} \in \pi^{j(n,k)} A`$ with $`j(n, k) = \lfloor p(n' + k - 2)/(q-1) \rfloor`$, $`n' \equiv n \pmod p`$, $`0 \le n' \lt p`$.

- $`a_r^{(0)}`$ is integral, as $`j(r, 0) = -\iota(r) = 0`$.
- In $`d(1)`$, $`r`$ is a unit, as $`r \not\equiv 0`$. $`j(n, 1) \ge -1`$, with equality only at $`n' = 0`$. At $`l = 1`$, $`n = r + q - 2 \equiv r - 2 \pmod p`$, so $`n' \ne 0`$ as $`r \not\equiv 2`$. So the term at $`l`$ lies in $`\pi A`$ at $`l = 1`$ and in $`\pi^{l-1} A`$ at $`l \ge 2`$.
- In $`d(r)`$, write $`r = ap + b`$ with $`2 \le b \le p - 1`$. As $`r \lt p^2`$, $`v_p(r!) = a`$, and $`a = j(0, r)`$ as $`0 \le p(b - 2) + a \lt p^2 - 1`$. Also $`j(l(q-1), r) \ge j(0, r)`$, as $`j`$ grows with $`n' \ge 0`$. So the term at $`l`$ lies in $`\pi^l A`$.

So $`d(1) \equiv a_r^{(0)} \equiv d(r) \pmod \pi`$, and all three are integral. ∎

## Theorem R

Let $`\chi`$ be a character of $`\mathbb F_{p^2}^\times`$ with $`\chi(-1) = -1`$ and $`i_p \circ \chi = \omega^s`$, $`s \ne p, p^2 - 2`$. Let $`\varphi = \chi\beta`$, of conductor $`(p)`$, and $`r \in [0, p^2 - 2]`$ with $`r \equiv 1 - ps \pmod{p^2 - 1}`$. If $`r \not\equiv 1, 2 \pmod p`$, then $`e_r(\Omega_R)`$ is $`p`$-integral and

```math
\frac{\pi\, L(\varphi, 1)}{u^{r-1}\, \Omega_R} \equiv \frac{e_r(\Omega_R)}{2} \pmod{p\mathfrak D} .
```

*Proof.* $`s`$ is odd, so $`ps - 1`$ is even, and $`\chi'((\beta)) = \omega(\beta)^{ps-1}`$ is a character of ideals prime to $`p`$, of conductor dividing $`\mathfrak p = (p)`$.

- $`\bar\psi \varepsilon \chi' = \varphi \circ c`$. On $`(\beta)`$, $`\bar\psi_E((\beta)) = \chi_E(\beta)\bar\beta`$, so the product is $`\bar\beta\, \omega(\beta)^{ps} = \bar\beta\, \omega(\bar\beta)^s = \bar\beta\, \chi(\bar\beta)`$, using $`\omega(\bar\beta) = \omega(\beta)^p`$. Characters that agree on ideals prime to $`\mathfrak f_E p`$ have the same primitive $`L`$-function, and $`L(\varphi \circ c, s) = L(\varphi, s)`$.
- $`r`$ is even, since $`p^2 - 1`$ is even and $`1 - ps`$ is. So $`\varepsilon^r \chi' = \chi_E^r\, \omega^{r + ps - 1} = 1`$. Hence $`r(\chi') = r`$, and $`\varepsilon^r\chi'(\mathfrak p) = 1`$.
- $`\bar\psi^r \varepsilon^r \chi' = \bar\psi^r`$ is $`(\beta) \mapsto \bar\beta^r`$, of conductor 1. So $`L(\bar\psi^r, r) = \sum_{(\beta)} \bar\beta^r (\beta\bar\beta)^{-r} = \tfrac12 \sum'_\beta \beta^{-r} = \tfrac12\, \Omega_R^r\, e_r(\Omega_R)`$.
- The hypotheses of Theorem 4 other than $`r \notin S`$ hold. $`\chi' = 1`$ would need $`ps \equiv 1`$, so $`s = p`$. If $`\chi' = \omega_K^{-1}\rho`$, then $`\rho = \chi'\omega_K`$ has order prime to $`p`$, so $`\rho = 1`$, and $`ps - 1 \equiv -(p+1)`$ gives $`s = p^2 - 2`$. And $`r`$ is even and not $`\equiv 2 \pmod p`$, so $`r \ge 4`$.

Let $`\iota = \iota(r)`$, which is 1 if $`r \equiv 0`$ and 0 otherwise. As $`0 \lt r \lt p^2`$, $`v_p(r) = \iota`$. With $`\Pi(\chi', 1) = r\, \bar\pi^{-\iota} u^{r-1}`$ and $`g(\chi', 1) = \pi`$, as $`r \not\equiv 1 \pmod{q - 1}`$,

```math
L^*(\bar\psi\varepsilon\chi', 1) = \frac{\bar\pi^{\iota}}{r} \cdot \frac{\pi\, L(\varphi, 1)}{u^{r-1}\, \Omega_R} .
```

With $`\Pi(\chi', r) = r!\, \bar\pi^{-\iota}`$ and $`g(\chi', r) = -(1 - \pi^r/p^2) = -(1 - p^{r-2})`$, as $`\psi^r\varepsilon^{-r}\chi'^{-1}(\mathfrak p) = \pi^r = p^r`$,

```math
L^*(\bar\psi^r\varepsilon^r\chi', r) = (-1)^{r-1}\frac{(r-1)!\, \bar\pi^{\iota}}{r!} \bigl(-(1 - p^{r-2})\bigr) \frac{e_r(\Omega_R)}{2} = \frac{\bar\pi^{\iota}}{r} \cdot \frac{(1 - p^{r-2})\, e_r(\Omega_R)}{2} .
```

If $`r \not\equiv 0`$, Lemma R makes both integral and congruent mod $`p\mathfrak D`$. If $`r \equiv 0`$, then $`r \notin S`$, and Theorem 4 does. Multiply by the unit $`r/\bar\pi^{\iota}`$, and use $`1 - p^{r-2} \equiv 1`$ as $`r \ge 4`$. ∎

## Proposition P′

In the Setting, if $`p \gt 2n`$, then every $`e_{k_e}`$ is $`p`$-integral, and

```math
p^{f/2} \prod_e \frac{L(\varphi_e, 1)}{c_E} \equiv 2^{-f} \prod_e e_{k_e} \pmod{p\mathfrak D}. \tag{†′}
```

*Proof.* For $`e`$ prime to $`n`$, $`i_p \circ \chi^e = \omega^{eM}`$. Since $`1 \lt M`$ and $`M \mid p^2 - 1`$, $`M`$ divides neither $`p`$ nor $`p^2 - 2`$, so $`s = eM`$ is allowed. Its $`r_e \equiv 1 - peM`$ is $`1 + e'M`$ with $`e' \equiv -pe \pmod n`$, so $`r_e = k_{e'}`$. As $`e \mapsto e'`$ permutes $`(\mathbb Z/n)^\times`$, the $`r_e`$ are the $`k_e`$ in another order.

No $`k_e`$ is $`\equiv 1`$ or $`2 \pmod p`$. Indeed $`nM = p^2 - 1 \equiv -1`$, so $`k_e - 1 = eM \equiv -e/n \pmod p`$, and $`k_e \equiv 1, 2`$ means $`e \equiv 0, -n \pmod p`$. With $`1 \le e \lt n \lt p/2`$, neither holds. So Theorem R applies at every $`e`$. Multiply the congruences, all between integral numbers:

```math
\pi^f\, u^{-\sum_e (r_e - 1)} \prod_e \frac{L(\varphi_e, 1)}{\Omega_R} \equiv 2^{-f} \prod_e e_{k_e}(\Omega_R) .
```

$`\sum_e (r_e - 1) = \sum_e eM = M n f/2 = (p^2 - 1) f/2`$, pairing $`e`$ with $`n - e`$. So $`u^{\sum} = (-\pi)^{f/2} = \pi^{f/2}`$, as $`f/2`$ is even, and $`\pi^f/\pi^{f/2} = p^{f/2}`$. With $`\Omega_R = c_E/2`$ the left side gains $`2^f`$ and the right side $`2^{\sum_e k_e} = 2^{(p^2-1)f/2 + f}`$, and $`2^{p^2 - 1} \equiv 1 \pmod p`$. ∎

Where $`p \gt 3n`$, no $`k_e`$ is $`\equiv 3 \pmod p`$ either, since that would need $`e \equiv -2n`$, and Theorem 4 applies alone. For $`2n \lt p \lt 3n`$, $`e = p - 2n`$ is prime to $`n`$ and has $`k_e \in S`$, and Lemma R is needed. Where $`p \lt 2n`$, $`e = p - n`$ or $`e = p`$ is prime to $`n`$ and has $`k_e \equiv 2`$ or $`1`$. So the cases covered are exactly $`p \gt 2n`$, and those of Theorem 4 alone exactly $`p \gt 3n`$, as rubin.py confirms.

## Lemma C: conjugate pairs

Let $`V_e = q^{1/4} L(\varphi_e, 1)/(\pi \lvert \eta(z_d) \rvert^2)`$, times $`\sqrt 2`$ at $`d = 2`$, as in (61). Then $`\overline{V_e} = V_{-pe}`$, and $`e \mapsto -pe`$ has no fixed point in $`(\mathbb Z/n)^\times`$. So $`\prod_e V_e = \prod \lvert V_e \rvert^2 \ge 0`$ over the pairs, $`N = \prod_e U_e = \prod_e V_e`$, and $`\tilde N = (-1)^{f/4} N`$ in (61).

*Proof.* $`\overline{L(\varphi_e, 1)} = L(\bar\varphi_e, 1)`$ with $`\bar\varphi_e((\beta)) = \chi(\beta)^{-e}\bar\beta`$. Summing over conjugate ideals, this is $`L(\bar\varphi_e \circ c, 1)`$, and $`\bar\varphi_e \circ c((\beta)) = \chi(\bar\beta)^{-e}\beta = \chi(\beta)^{-pe}\beta = \varphi_{-pe}((\beta))`$. A fixed point needs $`(p + 1)e \equiv 0 \pmod n`$, so $`n \mid p + 1`$. But $`v_2(n) = v_2(p - 1) + v_2(p + 1) \gt v_2(p + 1)`$. At inert $`p`$, $`\pi_{\mathfrak p} = \pm p`$, so $`\bar\pi_{\mathfrak p}/\pi_{\mathfrak p} = 1`$ in the definition of $`\tilde N`$. ∎

So $`\prod_e V_e \gt 0`$ wherever $`N \ne 0`$, at every inert $`p`$, as cm.md records for (61).

## The laws at inert p

As in "The laws of Proposition P" of congruences.md, with $`q^{1/4} = p^{1/2}`$ for $`p^{1/4}`$, Lemma A there gives $`V_e = c\, p^{1/2} \zeta_E L(\varphi_e, 1)/(r c_E)`$, with $`c = 2`$ at $`d = 2`$ and 1 otherwise, $`c^f r^{-f} = 2^f d^{-f/4}`$, and $`\zeta_E^f = 1`$ as $`4 \mid f`$. So (†′) gives, where $`p \gt 2n`$,

```math
\prod_e V_e \equiv d^{-f/4} \prod_e e_{k_e} \pmod{p\mathfrak D}. \tag{‡′}
```

$`\sum_e k_e = (p^2 - 1)f/2 + f`$, and $`(-d)^{(p^2-1)/2} \equiv 1 \pmod p`$, as $`-d \in \mathbb F_p^\times`$ is a square in $`\mathbb F_{p^2}`$. So $`(-d)^{-\sum_e k_e/4} \equiv (-d)^{-f/4}`$, since $`(p^2 - 1)f/8 = \tfrac{p^2-1}{2} \cdot \tfrac f4`$, and $`(-d)^{-\sum_e k_e/2} \equiv d^{-f/2}`$.

**(61).** By Lemma C and (‡′), $`\tilde N = (-1)^{f/4} \prod_e V_e \equiv (-d)^{-f/4} \prod_e e_{k_e} \equiv (-d)^{-\sum_e k_e/4} \prod_e e_{k_e}`$. ∎

**(60).** $`N^2 = \tilde N^2 \equiv d^{-f/2} \prod_e e_{k_e}^2 \equiv \prod_e (-d)^{-k_e/2} e_{k_e}^2`$. ∎

**(59).** Here $`n = 2^w`$ and $`f = 2^{w-1}`$. By Lemma C and (‡′), $`N = \prod_e V_e \equiv d^{-f/4} \prod_e e_{k_e} = (-1)^{f/4} (-d)^{-f/4} \prod_e e_{k_e} \equiv (-1)^{f/4} (-d)^{-\sum_e k_e/4} \prod_e e_{k_e}`$, and $`(-1)^{f/4}`$ is $`-1`$ at $`w = 3`$ and $`+1`$ at $`w \ge 4`$, the law's sign. The integrality of $`e_{k_e}`$ is in Proposition P′. ∎

Each congruence holds in $`\mathfrak D`$ through $`i_p`$. Where $`N`$ and $`\tilde N`$ are rational, as the laws assert, it is the congruence mod $`p`$ of the law.

## (48) at inert p

**What the split proof uses.** Let $`\lambda_A = \psi^p N^{-(p+1)/2}`$ and $`\lambda_B = \psi\, (N(\cdot)/p)\, N^{-1}`$, as in the (48) section of [weights-p-adic.md](weights-p-adic.md). At split $`p`$ their avatars agree mod $`p`$, and both lie in the range of one Katz measure. At inert $`p`$, on $`\beta \equiv 1 \bmod \mathfrak f_E`$, $`\bar\beta \equiv \beta^p`$ gives

```math
\lambda_A((\beta)) = \beta^{(p-1)/2}\, \bar\beta^{-(p+1)/2} \equiv \beta^{-(p^2+1)/2}, \qquad \lambda_B((\beta)) = \bar\beta^{-1} \Bigl(\frac{\beta\bar\beta}{p}\Bigr) \equiv \beta^{(p^2 - 2p - 1)/2} \pmod p .
```

So $`\lambda_A/\lambda_B \equiv \beta^{p-1} \equiv \bar\beta/\beta`$, not 1. What agrees with $`\lambda_A`$ is $`\lambda_B \circ c`$, whose $`L`$-function is that of $`\lambda_B`$. Both are $`\equiv \beta^{-(p^2+1)/2}`$, the character of the Eisenstein sum of weight $`(p^2+1)/2`$.

**The right side.** Let $`E`$ have CM by $`\mathcal O_K`$, which (48) allows, as it depends only on the isogeny class. Then $`L(E^{(p^*)}, 1) = L(\bar\psi \varepsilon \chi', 1)`$ with $`\chi' = \varepsilon^{-1} (N(\cdot)/p)`$, and $`r = r(\chi') = (p^2 + 1)/2 \equiv (p+1)/2 \pmod p`$. That is never 0, 1 or 2 at $`p \ge 5`$, and 3 only at $`p = 5`$. So Theorem 4, or Lemma R at $`p = 5`$, gives $`\pi L(E^{(p^*)}, 1)/(u^{r-1}\Omega_R) \equiv -\varepsilon^r\chi'(\mathfrak p)\, \Omega_R^{-r} L(\bar\psi^r\varepsilon^r\chi', r) \pmod{p\mathfrak D}`$. The right side is an Eisenstein sum of weight $`(p^2+1)/2`$ twisted by a character of finite order, $`\varepsilon^r\chi'(\mathfrak p)`$ is a root of unity, and $`(\pi/u^{r-1})^2 = -\pi`$.

**The left side.** $`V((p+1)/2)`$ is a multiple of $`L(\lambda_A, 0)`$, a sum $`\sum'_\beta \epsilon(\beta)\, \beta^m \bar\beta^{-m-1}`$ with $`m = (p-1)/2`$ and $`\epsilon`$ of finite order. This is a twisted Eisenstein–Kronecker number on the diagonal of the two-variable family. So (48) at inert $`p`$ asks for a congruence between this diagonal value and the Eisenstein sum of weight $`(p^2+1)/2`$ above. No source found gives it. What each candidate gives:

- [Katz75], Theorem: $`BH_{k+p-1}/(k+p-1) \equiv A \cdot BH_k/k`$ with $`A`$ the Hasse invariant, which is 0 at supersingular $`p`$. These are the values $`G_k`$ at the lattice, $`j = 0`$.
- [Katz81], Main Theorem 3.11 and §IV: $`L(n) \equiv L(n + p^a(p^2 - 1)) \pmod{p^a}`$, and $`L(n) \equiv L(n + p^2 - 1) \pmod p`$ for $`n \not\equiv 0, p, \ldots, (p-1)p`$, for the Bernoulli–Hurwitz numbers of a CM curve at an inert prime, through the Lubin–Tate group of height 2. Again $`j = 0`$, one variable.
- [Rubin], Theorem 4: the values $`L(\bar\psi^k\varepsilon^k\chi, k)`$, one variable, used above.
- [BK] §4: at supersingular $`p`$ the two-variable generating function $`\hat\Theta(s, t)`$ of the Eisenstein–Kronecker numbers is not integral, and has radius of convergence $`p^{-p/(p^2-1)} \lt 1`$. The denominators of its diagonal coefficients, which carry the central values, grow without bound. Their sequel on inert $`p`$, announced there, was not found. The earlier results at inert $`p`$ that they cite are one-variable congruences or lower bounds on valuations.
- [AI] and Kriz: as in [p-adic-triage.md](p-adic-triage.md), only characters ramified at $`p`$, which leaves out $`\lambda_A`$.
- Pollack–Rubin and Kobayashi: their $`\pm`$ $`p`$-adic $`L`$-functions interpolate $`L(E, \chi, 1)`$ at characters $`\chi`$ of $`p`$-power order. The weight stays 2, so $`\psi^p`$ is out of reach.
- [BKO]: the $`p`$-adic valuation of $`L`$-values of finite-order anticyclotomic twists at inert $`p`$, not residues, and not at characters unramified at $`p`$ of nonzero weight.
- A direct Lubin–Tate argument is what [Rubin] §3 carries out, after Katz: the $`\pi`$-torsion of the Lubin–Tate group is 0 and $`\mu_{q-1} u`$, and sums over it pick out one class of derivatives mod $`q - 1`$. It reaches values of infinity type $`\beta^{-k}`$, such as the right side of (48), but not $`\lambda_A`$, of infinity type $`\beta^m \bar\beta^{-m-1}`$.

So (48) at inert $`p`$ has no route, and with it (39) at $`p \equiv 2 \pmod 3`$, the first line of (40) at $`p \equiv 11 \pmod{12}`$ and the squares of (46) at $`p \equiv 5 \pmod{12}`$.

## The values X_j at inert p

(140), (141), (145), (150) and (151) on [cm8.md](../docs/cm8.md) compare the values $`X_j(u)`$ of (134) at inert $`p`$. $`X_j`$ is $`L(\varphi_u^{(j)}, j + 1)`$ with $`\varphi_u^{(j)}((\beta)) = \varepsilon(\beta)(\beta/\mathfrak n)\beta^{2j+1}`$, so $`\varphi_u^{(j)} N^{-(j+1)}`$ has infinity type $`\beta^j \bar\beta^{-j-1}`$. These are central values on the diagonal, as in (48), and the anticyclotomic twists $`(\beta/\bar\beta)^j`$ run along the second variable. Rubin's congruences move only along $`\beta^{-k}`$, so they do not reach these laws, and [BK] §4 is the obstacle again. (141) is at $`p = 2`$, where Theorem 4 does not apply. (139) is at split $`p`$, outside this file's method: at $`a = 2`$, $`p^2 \mid N_{\mathfrak q} N_{\bar{\mathfrak q}}`$, but the Katz measure gives $`X_{p-1} \equiv \pm N_{\mathfrak q} N_{\bar{\mathfrak q}} X_0`$ only mod $`p`$. All six stay at no route found.

## What the proof does not cover

- (59)–(61) where $`p \lt 2n`$. There some $`k_e`$ is $`\equiv 1`$ or $`2 \pmod p`$: $`e = p`$ if $`p \lt n`$, and $`e = p - n`$ if $`n \lt p \lt 2n`$. At $`r \equiv 1`$, $`\iota(r) = 1`$ while $`r`$ is a unit, so Theorem 4 compares $`\bar\pi`$ times the two sides of Theorem R: it shows only that their difference is integral. At $`r \equiv 2`$, $`r \in S`$. In Lemma R the term $`l = 1`$ of $`d(1)`$ is $`a^{(1)}_{r+q-2}(-\pi)/r`$, and Lemma 13(i) allows $`a^{(1)}_{r+q-2}`$ a pole, as $`n' = 0`$ there, so the term may be a unit. The laws' checks include such cases, so the gap is in the method.
- $`N, \tilde N \in \mathbb Z`$, as at split $`p`$.
- (48) at inert $`p`$, above.

## Checks

rubin.py checks, at every case of the laws' ranges and at 4,264 further $`(p, n)`$ with $`p \lt 3000`$ and $`n \lt 4p`$: $`r_e = k_{e'}`$ with $`e' \equiv -pe`$, each $`r_e`$ even and at least 4; $`\sum_e (r_e - 1) = (p^2 - 1)f/2`$ and $`4 \mid f`$; $`e \mapsto -pe`$ without fixed points; $`\chi' \ne \omega_K^{-1}`$; that no $`r_e`$ is $`\equiv 1, 2 \pmod p`$ exactly when $`p \gt 2n`$, and none is $`\equiv 1, 2, 3`$ exactly when $`p \gt 3n`$; and that an $`r_e \equiv 0`$ occurs only where $`p \lt n`$, beside an $`r_e \equiv 1`$. It lists the covered primes of each law.

The proof reproduces each law's exact form, its sign $`(-1)^{f/4}`$ included, and the laws' own checks pass at every covered case. That is a check on the normalizations taken from [Rubin].
