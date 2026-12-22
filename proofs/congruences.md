# Proofs: the congruences of (52)–(63)

The statements are on [cm.md](../docs/cm.md) and, for (52), [sqrt-7.md](../docs/sqrt-7.md). [congruences-4.md](congruences-4.md) removes the condition on the Euler factors, by the trivial zeros of the measure, and proves the integrality of $`N`$ and $`\tilde N`$; its table supersedes the rows below where they differ. The finite checks are [congruences/signs.py](congruences/signs.py) and [congruences/kappa.py](congruences/kappa.py), with output in [proofs_congruences.txt](../results/proofs_congruences.txt) and [proofs_congruences-kappa.txt](../results/proofs_congruences-kappa.txt). The method is the Katz measure of [weights-p-adic.md](weights-p-adic.md), as in its proof of (48): Theorem C below compares the central value of a character ramified at one prime over $`p`$ with an Eisenstein sum.

"The Euler factors are units" means $`p \nmid E_\varphi`$ for every character $`\varphi`$ of the law, with $`E_\varphi`$ as in Theorem C. For (53) and (55) this fails exactly where $`\mathrm{Tr}\, \pi_{\mathfrak p} = \pm 1`$, and for (58) it never fails.

| Law | Status | Rests on |
|---|---|---|
| (53), the congruence, where $`\mathrm{Tr}\, \pi_{\mathfrak p} \ne \pm 1`$ | proved, citing Hida–Tilouine, Betina–Hsieh and Tate | Theorem C, Proposition T of [root-numbers.md](root-numbers.md), Corollary Q; signs.py |
| (53) where $`\mathrm{Tr}\, \pi_{\mathfrak p} = \pm 1`$ | proved, citing Hida–Tilouine, Betina–Hsieh, Tate, Gross and Katz | Theorem C\* of [congruences-4.md](congruences-4.md); occurs only at $`d \ge 11`$, as at $`(d, p) = (43, 11)`$, $`(19, 43)`$, $`(11, 223)`$ |
| (53), the second form | proved from the first, citing Serre and Washington | Remark E |
| (52) squared | proved, citing Hida–Tilouine, Betina–Hsieh and Tate | (53) at $`d = 7`$, where $`\mathrm{Tr}\, \pi_{\mathfrak p} \ne \pm 1`$ always |
| (55) squared | proved, citing Hida–Tilouine, Betina–Hsieh and Tate | Corollary Q at $`d = 2`$, where $`\mathrm{Tr}\, \pi_{\mathfrak p}`$ is even |
| the signs $`H^*`$ of (52) and $`n^*`$ of (55) | no route found: Theorem C fixes them only up to the sign of $`\Omega_p^{(p-1)/2}`$, which Lemma H does not fix | last section |
| (56), where $`\mathrm{Tr}\, \pi_{\mathfrak p} \ne \pm 1`$ and $`p \nmid U`$ | proved, citing Hida–Tilouine, Betina–Hsieh, Tate and Hecke | Theorem D and Lemma K; [kappa.py](congruences/kappa.py) |
| (56) where $`\mathrm{Tr}\, \pi_{\mathfrak p} = \pm 1`$ or $`p \mid U`$ | proved where $`Q_j`$ is $`p`$-integral, which includes $`p \nmid U`$, citing the same and Gross and Katz; $`p \mid U`$ only where $`U = 0`$, by Lemma U; the squared line also where $`U = 0`$ | (56) revised and Corollary S of [congruences-4.md](congruences-4.md) |
| (56): $`G_2^* = \kappa_d G_6/G_4`$ at $`\Lambda_E`$ | proved, citing Hecke | Lemma K; kappa.py |
| (57), the congruence | proved, citing Hida–Tilouine, Betina–Hsieh and Tate, and Gross and Katz where an Euler factor vanishes | Corollary Q at $`v = 1`$; the square of (61) or (62), with Lemma W |
| (57), the second form | proved from the first, citing Serre and Washington | Remark E |
| (58), the congruence | proved, citing Hida–Tilouine, Betina–Hsieh and Tate | Corollary Q; signs.py |
| (59), and (60), (61) at inert $`p`$ | proved where $`p \gt 2n`$ in [inert-p.md](inert-p.md), citing Rubin | |
| (60) at split $`p`$ | proved, citing the same | as (57) |
| (61) at split $`p`$, the congruence | proved, citing the same | Proposition P, with Theorem C\* where an Euler factor vanishes |
| (62), the congruence | proved, citing the same | Proposition P, with Theorem C\* where an Euler factor vanishes; signs.py |
| (63), the congruence | proved, citing the same, and Katz where an Euler factor vanishes | Proposition P, with Theorem C\* and Theorem V of [congruences-5.md](congruences-5.md) where an Euler factor vanishes; signs.py |
| $`N, \tilde N \in \mathbb Z`$ in (57), (59)–(63) | proved at split $`p`$ in (57), (60), (61), (62), citing Rubin, Serre–Tate and Silverman; in (63), citing also Hida–Tilouine, Betina–Hsieh, Katz and Tate; at inert $`p`$ reduced to $`v_p(\tilde N) \ge 0`$, which [inert-p.md](inert-p.md) gives where $`p \gt 2n`$ | Theorem I of [congruences-4.md](congruences-4.md), Theorem I′ of [congruences-5.md](congruences-5.md) |

The integrality of $`U`$, $`H`$, $`n`$ and $`W`$ in (52), (53), (55) and (58) is proved elsewhere, as [status.md](../docs/status.md) records. Each congruence below holds in $`\mathfrak D`$ through $`i_p`$, for the algebraic values. Where the values are rational, as the laws assert, it is the congruence mod $`p`$ of the law.

The Euler factors fail to be units at a thin set of primes. signs.py lists them below 50,000 for $`n = 2`$, and below 3,000 for $`3 \le n \le 48`$. $`\mathrm{Tr}\, \pi_{\mathfrak p} = \pm 1`$ never holds at $`d = 2`$, where the trace is even, nor at $`d = 7`$, where $`4p = 1 + 7b^2`$ would make $`p`$ even. For $`3 \le n \le 48`$ and $`p \lt 3000`$ there are 123 cases over the seven fields, such as $`(d, p, n) = (7, 11, 5)`$, where $`\mathrm{Tr}\, \pi_{\mathfrak p} = 4`$ and $`4^5 \equiv 1 \pmod{11}`$. At $`n = p - 1`$ the Teichmüller character always gives a vanishing factor. The laws' scripts skip that case.

References:

- [HT], H. Hida and J. Tilouine, Anti-cyclotomic Katz p-adic L-functions and congruence modules, Ann. Sci. ÉNS 26 (1993), Theorem II, as used in weights-p-adic.md. For $`\varepsilon = \chi_E`$, where $`\mathfrak C = (\sqrt{-d})`$ is ramified, [BH] §4.3 does not apply, and the measure of Theorem C is that of [HT, Theorem II]; see [congruences-5.md](congruences-5.md).
- [BH], A. Betina and M.-L. Hsieh, [CM congruence and trivial zeros of the Katz p-adic L-functions for CM fields](https://arxiv.org/abs/2202.07286), (4.13), read as in the (48) section of weights-p-adic.md.
- [Tate] and [Neukirch], as in [root-numbers.md](root-numbers.md).
- [Serre], J.-P. Serre, A Course in Arithmetic, VII §4.
- [Silverman], J. Silverman, Advanced Topics in the Arithmetic of Elliptic Curves, II.10.5.
- [Washington], L. Washington, Introduction to Cyclotomic Fields, 2nd ed., Theorem 4.17 and Corollary 5.15.
- [Zagier], D. Zagier, Elliptic modular forms and their applications, in The 1-2-3 of Modular Forms, Springer 2008: Hecke's trick for $`G_2^*`$, §2.3, and Ramanujan's equations, Proposition 15.

## Setting

Let $`d \in \{2, 7, 11, 19, 43, 67, 163\}`$, $`K = \mathbb Q(\sqrt{-d})`$ with $`\sqrt{-d}`$ in the upper half plane, $`\mathcal O = \mathcal O_K`$, and $`E`$ the curve of (53), or of (55) at $`d = 2`$. It has complex multiplication by $`\mathcal O`$, so its Néron lattice is $`\Lambda_E = c_E \mathcal O`$, and $`e_k = \sum'_{\beta} (c_E \beta)^{-k}`$. By [Silverman], its Hecke character is $`\psi_E((\beta)) = \chi_E(\beta)\, \beta`$, with $`\chi_E(\beta) = \pm 1`$.

**Lemma A.**

- $`\zeta_E = c_E/\lvert c_E \rvert`$ has $`\zeta_E^2 = 1`$ at $`d = 7`$ and $`\zeta_E^2 = -1`$ at the other six.
- $`r = \pi\Omega/\lvert c_E \rvert`$, with $`\Omega = \lvert \eta(z_d) \rvert^2`$, times $`\sqrt 2`$ at $`d = 2`$, has $`r^4 = d/16`$ at $`d \ge 7`$ and $`r^4 = 2`$ at $`d = 2`$.
- At $`d \ge 7`$, $`\chi_E(\beta) = (\beta/\sqrt{-d})`$, the Legendre symbol of $`\beta \bmod \sqrt{-d}`$. At $`d = 2`$, $`\chi_E`$ is the odd quadratic character of $`(\mathcal O/4\sqrt{-2})^*`$ that signs.py finds.

*Proof.* $`\Lambda_E`$ is stable under complex conjugation, so $`\bar c_E/c_E \in \mathcal O^\times = \{\pm 1\}`$ and $`\zeta_E^2 = \pm 1`$. signs.py finds $`c_E`$ as a shortest vector of PARI's lattice, checks that $`\omega_1/c_E`$ and $`\omega_2/c_E`$ form a basis of $`\mathcal O`$, and reads the sign, at 60 digits.

As $`\Lambda_E = c_E(\mathbb Z + z_d \mathbb Z)`$, $`\Delta_E = (2\pi/c_E)^{12} \eta(z_d)^{24}`$, so $`r^{12} = \lvert \Delta_E \rvert / 2^{12}`$, times $`2^6`$ at $`d = 2`$. With $`\lvert \Delta_E \rvert = d^3`$, or $`2^9`$ at $`d = 2`$, this is the value of $`r^4`$. signs.py confirms it.

$`\chi_E`$ is a quadratic character of $`(\mathcal O/\mathfrak f)^*`$, with $`\mathfrak f`$ supported on the primes over $`d`$, and $`\chi_E(-1) = -1`$. At $`d \ge 7`$ the kernel of $`(\mathcal O/(\sqrt{-d})^j)^* \to \mathbb F_d^*`$ has odd order, so $`\chi_E`$ factors through $`\mathbb F_d^*`$, where the Legendre symbol is the only odd quadratic character. At $`d = 2`$, $`1 + 4\sqrt{-2}\,\mathcal O_v`$ consists of squares by Hensel's lemma, so $`\chi_E`$ factors through $`(\mathcal O/4\sqrt{-2})^*`$. signs.py finds four odd quadratic characters there. $`\chi_E`$ must give $`a_p(E) = \chi_E(\pi)\, \mathrm{Tr}\, \pi`$, and exactly one of the four does at all 35 split $`p \lt 400`$. At $`d \ge 7`$ signs.py checks the same identity as a test. ∎

Let $`p \ge 5`$ be split in $`K`$ and prime to $`d`$, $`\mathfrak p = (\pi)`$ a prime over $`p`$, and $`a = \mathrm{Tr}\, \pi`$. Below, $`\pi`$ is this generator, except in $`\pi\Omega`$, $`\pi \lvert\eta(z_d)\rvert^2`$ and $`\pi/\mathrm{Im}\,\vartheta`$, where it is the real number. Then $`0 \lt \lvert a \rvert \lt p`$. Fix an embedding $`i_p`$ that induces $`\bar{\mathfrak p}`$, and let $`\mathfrak D`$, $`\Omega_p`$ and $`\Omega_\infty = c_E`$ be as in Steps 3 and 4 of weights-p-adic.md. Their proofs hold for every $`d`$ here.

- As $`\pi \equiv a \pmod{\bar{\mathfrak p}}`$, $`i_p(\pi) \equiv a`$, and $`i_p(\bar\beta) \equiv \beta \bmod \mathfrak p`$ for $`\beta \in \mathcal O`$. Let $`\sigma \equiv \sqrt{-d} \pmod{\mathfrak p}`$, the root of the laws. Then $`i_p(\sqrt{-d}) \equiv -\sigma`$.
- By Lemma H there, $`\Omega_p \in \mathfrak D^\times`$ and $`\Omega_p^{p-1} \equiv a_p(E)^{-1}`$, with $`a_p(E) = \chi_E(\pi)\, a`$ by Lemma A.

## Theorem C

Let $`\varepsilon`$ be trivial or, at $`d \ge 7`$, $`\chi_E`$. Let $`\chi`$ be a character of $`(\mathcal O/\mathfrak p)^* = \mathbb F_p^*`$ with $`\varepsilon(-1)\chi(-1) = -1`$. Then $`\varphi((\beta)) = \varepsilon(\beta)\chi(\beta)\beta`$ is a Hecke character of conductor $`\mathfrak f_\varepsilon \mathfrak p`$. Write $`i_p \circ \chi = \omega^s`$ with $`\omega`$ the Teichmüller character and $`1 \le s \le p - 3`$, and let

```math
m = p - s \ge 3, \qquad R_m = {\sum_{\beta \in \mathcal O}}' \varepsilon(\beta)\, (c_E \beta)^{-m}, \qquad E_\varphi = 1 - \varepsilon(\pi)\, a^{-m}.
```

So $`R_m = e_m`$ for trivial $`\varepsilon`$, and $`R_m = \pm S_m`$ of (58) for $`\varepsilon = \chi_E`$, as $`\omega = \pm c_E`$ there. Let $`\lambda`$ be the idele class character of $`\varphi N^{-1}`$, and $`\lambda_{\mathfrak p}`$ its component on $`K_{\mathfrak p}^* = \mathbb Q_p^*`$. If $`p \nmid E_\varphi`$, then

```math
(-1)^{m-1}\, (m-1)!\; \Omega_p^{m-1}\, \frac{R_m}{2} \equiv \frac{\lambda_{\mathfrak p}(2\vartheta)}{\varepsilon(0, \lambda_{\mathfrak p})}\, \frac{L(\varphi, 1)}{c_E} \pmod{p\mathfrak D}, \qquad \vartheta = -\sqrt{D_K}/2 .
```

*Proof.* Let $`\lambda_B = \varphi N^{-1}`$, so $`\lambda_B((\beta)) = \varepsilon(\beta)\chi(\beta)\bar\beta^{-1}`$. It has weight $`\Sigma`$ in the notation of [BH], with $`\Sigma = \{c\}`$, and $`\mathfrak P = \mathfrak p`$ is the prime that $`i_p \circ c`$ induces. Among the primes over $`p`$ it is ramified at $`\mathfrak P`$ only. Let $`\lambda_A((\beta)) = \varepsilon(\beta)\, \bar\beta^{-m}`$. It is well defined, since $`(-1)^m = (-1)^{s+1} = -\chi(-1) = \varepsilon(-1)`$, and it has weight $`m\Sigma`$ and conductor $`\mathfrak f_\varepsilon`$. Both are critical with $`j = 0`$.

The avatars agree mod $`p`$. On $`(\beta)`$ prime to $`\mathfrak f_\varepsilon p`$,

```math
i_p\Bigl(\frac{\lambda_A}{\lambda_B}\Bigr) = i_p(\bar\beta)^{1-m}\, i_p(\chi(\beta))^{-1} \equiv (\beta \bmod \mathfrak p)^{1 - m - s} = 1 \pmod p ,
```

and these ideals are dense, as in Step 2 of weights-p-adic.md. The measure is $`\mathfrak D`$-valued, so the two sides of (4.13) of [BH] at $`\lambda_A`$ and $`\lambda_B`$ agree mod $`p`$. Their factors are as follows.

- The period factor is $`\Omega_p^m/\Omega_\infty^m`$ for $`\lambda_A`$ and $`\Omega_p/\Omega_\infty`$ for $`\lambda_B`$.
- $`(-1)^{k\Sigma}(2\pi)^k\, \Gamma_{\mathbb C}(k) = 2(-1)^k (k-1)!`$, at $`k = m`$ and $`k = 1`$.
- The factor at $`\mathfrak C = \mathfrak f_\varepsilon`$ is 1 for both, as both are ramified there. The constant in front is $`1/2`$ for both.
- $`L_{\mathrm{fin}}(0, \lambda_A) = \tfrac12 \sum'_\beta \varepsilon(\beta) \bar\beta^{-m} = c_E^m R_m/2`$, since $`\varepsilon(\bar\beta) = \varepsilon(\beta)`$. $`L_{\mathrm{fin}}(0, \lambda_B) = L(\varphi, 1)`$.
- The Euler factor of $`\lambda_A`$ is $`(1 - \lambda_A(\bar{\mathfrak p}))(1 - \lambda_A(\mathfrak p)^{-1} p^{-1})`$. Here $`\lambda_A(\bar{\mathfrak p}) = \varepsilon(\pi)\pi^{-m}`$ maps to $`\varepsilon(\pi) a^{-m}`$, and $`\lambda_A(\mathfrak p)^{-1}p^{-1} = \varepsilon(\pi)\bar\pi^m/p`$ has valuation $`m - 1 \ge 1`$. So it is $`\equiv E_\varphi`$.
- For $`\lambda_B`$ the factor at $`\bar{\mathfrak p}`$ is $`1 - \varepsilon(\pi)\chi(\bar\pi)/\pi \equiv 1 - \varepsilon(\pi) a^{s-1} = E_\varphi`$, as $`a^{s - 1 + m} = a^{p-1} = 1`$. At $`\mathfrak P`$, where it is ramified, it is $`\varepsilon(0, \lambda_{\mathfrak p})^{-1}`$.
- The factor $`\lambda((2\vartheta)_{\mathfrak P})`$ is $`\lambda_{\mathfrak p}(2\vartheta)`$ for $`\lambda_B`$ and 1 for $`\lambda_A`$, as $`2\vartheta`$ is a unit at $`\mathfrak P`$.

Divide both sides by $`-\Omega_p E_\varphi`$, a unit. ∎

The uses below take products over Galois orbits, or squares. In both the factor $`\lambda_{\mathfrak p}(-1)`$ that separates (4.13) from (0.10) of [HT] cancels, and so does the sign $`(-1)^{m-1}`$.

The local constant is explicit. With $`c = p`$, (3.2.6.2) of [Tate] gives $`\varepsilon(0, \lambda_{\mathfrak p}) = \lambda_{\mathfrak p}(p) \sum_{u \in \mathbb F_p^*} \lambda_{\mathfrak p}^{-1}(u)\, e^{\mp 2\pi i u/p}`$. Triviality of $`\lambda`$ on $`K^*`$, with $`\lambda_\infty(z) = \bar z`$, gives $`\lambda_{\mathfrak p} = \chi^{-1}`$ on units and $`\lambda_{\mathfrak p}(\pi) = \varepsilon(\pi)\bar\pi^{-1}`$. So $`\lambda_{\mathfrak p}(p) = \varepsilon(\pi)\chi^{-1}(\bar\pi)\,\bar\pi^{-1}`$.

## Proposition P: orbits

Let $`n \ge 3`$ divide $`p - 1`$ with $`n \lt p - 1`$, $`\chi`$ a character of $`\mathbb F_p^*`$ of order $`n`$, and $`\varepsilon = 1`$ if $`\chi`$ is odd, $`\varepsilon = \chi_E`$ if $`\chi`$ is even, with $`d \ge 7`$ there. Let $`\varphi_e = \varepsilon\chi^e\beta`$ for $`e \in (\mathbb Z/n)^*`$, $`f = \varphi(n)`$ and $`k_e = e(p-1)/n + 1`$. If the Euler factors $`E_{\varphi_e}`$ are units,

```math
\bar\pi^{f/2} \prod_e \frac{L(\varphi_e, 1)}{c_E} \equiv \bigl(-\chi_E(\pi)\bigr)^{f/2}\, 2^{-f} \prod_e R_{k_e} \pmod{p\mathfrak D}. \tag{†}
```

*Proof.* Multiply Theorem C over $`e`$. The $`s`$ of $`\chi^e`$ run over the $`e(p-1)/n`$, all at most $`p - 3`$. So the $`m = p - s`$ run over the $`k_e`$, with $`\sum_e (k_e - 1) = (p-1)f/2`$.

- $`\prod_e (-1)^{k_e - 1} = 1`$, and $`\Omega_p^{(p-1)f/2} \equiv a_p(E)^{-f/2}`$.
- Wilson's theorem gives $`x!\,(p-1-x)! \equiv -(-1)^x`$. Pair $`e`$ with $`n - e`$. With $`x = e(p-1)/n`$, odd for odd $`\chi`$ and even for even $`\chi`$, $`\prod_e (k_e - 1)! \equiv 1`$ or $`(-1)^{f/2}`$.
- $`\prod_e \lambda_{e,\mathfrak p}(2\vartheta) = 1`$ and $`\prod_e \chi^{-e}(\bar\pi) = 1`$, as $`\sum_e e \equiv 0 \pmod n`$. $`\varepsilon(\pi)^f = 1`$.
- The Gauss sums pair as $`g(\chi^e)\, g(\chi^{-e}) = \chi(-1)\, p`$, so $`\prod_e \varepsilon(0, \lambda_{e,\mathfrak p}) = \bar\pi^{-f} (\chi(-1)p)^{f/2}`$, for either sign of the additive character.

So $`\prod_e L(\varphi_e,1)/c_E \equiv (-p)^{f/2}\, \bar\pi^{-f}\, a_p(E)^{-f/2}\, 2^{-f} \prod_e R_{k_e}`$ in both cases. As $`p/\bar\pi = \pi`$ and $`i_p(\pi)/a_p(E) \equiv \chi_E(\pi)`$, this is (†). ∎

**Lemma W.** In Proposition P with $`\chi`$ odd, let $`W_e`$ be the root number of $`\varphi_e`$, so that $`L(\varphi_e, 1) = W_e \overline{L(\varphi_e, 1)}`$. Then $`\prod_e W_e = (-\pi/\bar\pi)^{f/2}`$.

*Proof.* As in the proof of Proposition T, (3.5.4) of [Tate] gives $`L(\varphi_e,1) = W_e\overline{L(\varphi_e,1)}`$, and $`W_e`$ is the product of the phases of the local constants of $`\Phi_e = \lambda_e N^{1/2}`$.

- At $`\infty`$ the phase is $`\pm i`$ by (3.2.5), so the product is $`(-1)^{f/2}`$.
- At $`\mathfrak p`$, (3.2.6.2) with $`c = \pi`$ gives $`\Phi_e(\pi)\, \tau_e/\lvert\tau_e\rvert`$. Here $`\Phi_e(\pi) = \lambda_{\mathfrak p}(\pi)\sqrt p = \pi/\lvert\pi\rvert`$. $`\tau_e`$ is $`g(\chi^e)`$ times $`\chi^{-e}(\mp a)`$, as $`1/\pi = \bar\pi/p`$ with $`\bar\pi \equiv a`$ in $`\mathbb Z_p`$. The product is $`(\pi/\bar\pi)^{f/2} (\chi(-1))^{f/2}`$.
- At the prime $`v`$ over $`d`$, $`\Phi_e`$ is unramified and $`n_v = 1`$, or 3 at $`d = 2`$, so (3.2.6.1) gives $`\Phi_{e,v}(\varpi_v)^{n_v}`$. $`\Phi_{e,v}(\sqrt{-d}) = \lambda_e((\sqrt{-d}))\sqrt d = i\, \chi^e(\sqrt{-d})`$. The product is $`i^{\pm n_v f} = (-1)^{f/2}`$.
- Elsewhere $`n_v = 0`$ and $`\Phi_e`$ is unramified, so the phase is 1.

With $`\chi(-1) = -1`$ the product is $`(-1)^{f/2}(\pi/\bar\pi)^{f/2}`$. ∎

So $`\tilde N`$ of (61) and (62) is real. In (61), $`\tilde N/\bar{\tilde N} = (\bar\pi/\pi)^{f/2}\prod_e W_e = (-1)^{f/2} = 1`$. In (62), it is $`(-\bar\pi/\pi)^{f/2}\prod_e W_e = 1`$. So $`\tilde N^2 = N^2`$ there.

## The laws of Proposition P

In (61) and (62), $`V_e = p^{1/4} L(\varphi_e, 1)/(\pi \lvert\eta(z_d)\rvert^2)`$, times $`\sqrt 2`$ at $`d = 2`$, and in (63) it is $`(dp)^{1/4}`$ times this. With $`\Omega`$ of Lemma A, $`\pi\Omega = r \lvert c_E \rvert`$, so $`V_e = c\, \kappa^{1/4} p^{1/4} \zeta_E L(\varphi_e, 1)/(r c_E)`$ with $`\kappa = 1`$ in (61), (62), $`\kappa = d`$ in (63), and $`c = 2`$ at $`d = 2`$, else 1. By Lemma A, $`c^f \kappa^{f/4} (2r)^{-f} = (d/\kappa)^{-f/4}`$, so (†) gives

```math
\prod_e V_e \equiv (d/\kappa)^{-f/4} \bigl(-\zeta_E^2 \chi_E(\pi)\bigr)^{f/2} \Bigl(\frac{\sqrt p}{\bar\pi}\Bigr)^{f/2} \prod_e R_{k_e}. \tag{‡}
```

**(61), at split $`p`$.** Here $`\chi`$ is odd, $`4 \mid f`$ and $`\tilde N = (-1)^{f/4} (\bar\pi/\sqrt p)^{f/2} \prod_e V_e`$. By (‡), with $`f/2`$ even, $`\tilde N \equiv (-1)^{f/4} d^{-f/4} \prod_e e_{k_e} = (-d)^{-f/4} \prod_e e_{k_e}`$. As $`(-d/p) = 1`$ and $`\sum_e k_e/4 = \tfrac{p-1}{2}\cdot\tfrac f4 + \tfrac f4`$, this is the law's $`(-d)^{-\sum_e k_e/4} \prod_e e_{k_e}`$. ∎

**(62).** Here $`\chi`$ is odd, $`f \equiv 2 \pmod 4`$ and $`\tilde N = \mu(\pi)(i\bar\pi/\sqrt p)^{f/2} \prod_e V_e`$. By (‡), with $`f/2`$ odd and $`(i/\sqrt d)^{f/2} = -(\sqrt{-d})^{-f/2}`$,

```math
\tilde N \equiv \mu(\pi)\, \zeta_E^2\, \chi_E(\pi)\, i_p(\sqrt{-d})^{-f/2} \prod_e e_{k_e} \equiv -\mu(\pi)\, \zeta_E^2\, \chi_E(\pi)\, \sigma^{-f/2} \prod_e e_{k_e} .
```

The law's right side is $`\sigma^{-\sum_e k_e/2} \prod_e e_{k_e} = (\sqrt{-d}/\mathfrak p)\, \sigma^{-f/2} \prod_e e_{k_e}`$, as $`\sigma^{(p-1)/2} = (\sqrt{-d}/\mathfrak p)`$ and $`f/2`$ is odd. So (62) holds if

```math
\mu(\pi) = -\zeta_E^2\, \chi_E(\pi) \Bigl(\frac{\sqrt{-d}}{\mathfrak p}\Bigr). \tag{∗}
```

**(63).** Here $`\chi`$ is even, $`\varepsilon = \chi_E`$, and $`\tilde N = \mu(\pi)(\bar\pi/\sqrt p)^{f/2} \prod_e V_e`$ with $`\mu = 1`$ where $`4 \mid f`$. With $`\omega = \pm c_E`$ the law's $`S_k`$ is $`\pm R_k`$, with one sign for all odd $`k`$, and $`f`$ is even. So (‡) gives $`\tilde N \equiv \mu(\pi)(-\zeta_E^2\chi_E(\pi))^{f/2} \prod_e S_{k_e}`$.

The law's $`T_k`$ is $`-(\sqrt{-d})^k S_k`$ at odd $`k \ge 3`$. Indeed, write $`\beta = t + \sqrt{-d}\gamma`$, so that $`\omega\beta = \sqrt{-d}\,(P_t + \omega\gamma)`$ with $`P_t = t\omega/\sqrt{-d}`$. Then $`\sum_{\lambda \in \Lambda}(z + \lambda)^{-k} = (-1)^k \wp^{(k-2)}(z)/(k-1)!`$ gives $`S_k = -(\sqrt{-d})^{-k} \sum_t (t/d)\, \wp^{(k-2)}(P_t)/(k-1)!`$. The terms at $`t`$ and $`-t`$ are equal, as $`(-1/d) = -1`$ and $`\wp^{(k-2)}`$ is odd, so the sum is $`T_k`$.

So $`\prod_e T_{k_e} = (-d)^{\sum_e k_e/2} \prod_e S_{k_e}`$, as $`\sum_e k_e`$ is even. Both are rational. Over $`K`$, Galois moves $`P_t`$ to $`P_{ut}`$ for some $`u \in \mathbb F_d^*`$, as it commutes with $`\mathcal O`$, and $`\wp^{(k-2)}`$ is a polynomial over $`\mathbb Q`$ in the coordinates. So it multiplies each $`T_k`$ by $`(u/d)`$, and $`f`$ is even. And $`\prod_e S_{k_e}`$ is real, as $`\bar S_k = \zeta_E^{2k} S_k`$. The law's right side is $`\sigma^{-\sum_e (k_e + 1)/2} \prod_e T_{k_e} = \sigma^{\sum_e (k_e - 1)/2} \prod_e S_{k_e} = (\sqrt{-d}/\mathfrak p)^{f/2} \prod_e S_{k_e}`$. Where $`4 \mid f`$ both constants are 1. Where $`f \equiv 2 \pmod 4`$ the law is again (∗). ∎

**The identity (∗).** By reciprocity [Neukirch VI (8.1)] for $`(\sqrt{-d}, \pi)`$ and the tame formula at $`\mathfrak p`$ and $`\sqrt{-d}`$, $`\chi_E(\pi)(\sqrt{-d}/\mathfrak p) = \prod_{v \mid 2} (\sqrt{-d}, \pi)_v`$ at $`d \ge 7`$. At $`d = 2`$, $`(\sqrt{-2}/\mathfrak p) = (\sqrt{-2}, \pi)_{\sqrt{-2}}`$. These symbols depend on $`\pi`$ mod 8, or mod $`4\sqrt{-2}`$, as $`1 + 8\mathcal O_v`$ and $`1 + 4\sqrt{-2}\,\mathcal O_v`$ consist of squares. $`\mu(\pi)`$ depends on $`\pi`$ mod 4, or on $`B`$ mod 4.

signs.py checks (∗) at every unit class, with both definitions of $`\mu`$, at $`N\pi \equiv 1`$ and $`3 \pmod 4`$. It holds at all 48 classes in each field where 2 is inert, at all 16 at $`d = 7`$, and at all 8 at $`d = 2`$. With $`+\zeta_E^2`$ it holds at none, and without the symbols at half.

**(57) and (60) at split $`p`$.** At $`n = 2`$ they are (53), which Corollary Q proves. At $`n \ge 3`$, $`N^2 = \tilde N^2`$ by Lemma W, with $`\tilde N`$ of (61) where $`4 \mid f`$ and of (62) where $`f \equiv 2 \pmod 4`$. The square of either congruence is $`N^2 \equiv \prod_e (-d)^{-k_e/2} e_{k_e}^2`$. ∎

## Corollary Q: the quadratic characters

Let $`\chi = (\cdot/\mathfrak p)`$, so $`s = (p-1)/2`$ and $`m = k = (p+1)/2`$. Theorem C needs $`p \nmid E_\varphi = 1 - \varepsilon(\pi) a^{-k}`$, and $`a^k = \pm a`$.

- For (53) and (55), $`\varepsilon = 1`$ and $`k`$ is even, so this fails exactly where $`a = \pm 1`$.
- For (58), $`k`$ is odd and $`\varepsilon(\pi) = \chi_E(\pi) = (a/d)(2/d)`$, as $`\pi \equiv a/2 \pmod{\sqrt{-d}}`$. At $`a = \pm 1`$ this gives $`\varepsilon(\pi) a^{-k} = (2/d)`$, which is $`-1`$ at $`d \equiv 3 \pmod 8`$, and $`a = \pm 1`$ cannot occur at $`d = 7`$. So it never fails.

Squaring Theorem C removes the signs. With $`((p-1)/2)!^2 \equiv -(-1/p)`$, $`\lambda_{\mathfrak p}(2\vartheta)^2 = 1`$ and $`\varepsilon(0,\lambda_{\mathfrak p})^2 = \bar\pi^{-2} (-1/p)\, p`$,

```math
-\Bigl(\frac{-1}{p}\Bigr) \frac{R_k^2}{4\, \chi_E(\pi)\, a} \equiv \Bigl(\frac{-1}{p}\Bigr) \frac{\bar\pi}{\pi}\, \frac{L(\varphi,1)^2}{c_E^2} .
```

Write $`L(\varphi,1)^2 = W \lvert L(\varphi,1) \rvert^2`$, with $`W`$ the root number. Proposition T of [root-numbers.md](root-numbers.md) gives $`W \bar\pi/\sqrt p = i\, (-1/p)\, \varepsilon(\pi)\, \Pi_S`$, with $`\Pi_S = \prod_{v \in S} e_v(\Phi_v)/e_v(\eta_v\omega_{1/2})`$, $`\eta = (\pi, \cdot)`$ and $`S`$ the primes over $`2d`$. At $`v \mid 2`$, $`\Phi_v`$ is unramified and $`n_v = 0`$ for $`d \ge 7`$, so $`e_v(\Phi_v) = 1`$. At $`\sqrt{-d}`$, $`\eta`$ is unramified with $`e(\eta\omega_{1/2}) = (\pi, \sqrt{-d})_{\sqrt{-d}} = \chi_E(\pi)`$. With the formula for $`\Phi^u_v(\varpi_v)`$ there:

| Law | $`e_{\sqrt{-d}}(\Phi)`$ | normalization | reduces, with Lemma A, to |
|---|---|---|---|
| (53), $`d \ge 7`$, $`p \equiv 3 \pmod 4`$ | $`i\, (\sqrt{-d}/\mathfrak p)`$ | $`\lvert L \rvert = U r \lvert c_E \rvert p^{-1/4}`$ | $`\prod_{v \mid 2} e_v(\eta\omega_{1/2}) = -i\zeta_E^2`$ |
| (55), $`d = 2`$, $`p \equiv 3 \pmod 8`$ | $`-i\, (\sqrt{-2}/\mathfrak p)`$, from $`n_v = 3`$ | $`\lvert L \rvert = n r \lvert c_E \rvert p^{-1/4}`$, $`U = 2n`$ | $`e_{\sqrt{-2}}(\eta\omega_{1/2}) = i\, \chi_E(\pi)\, \zeta_E^2`$ |
| (58), $`d \ge 7`$, $`p \equiv 1 \pmod 4`$ | $`-i\, (2/d)`$: $`\Phi^u(-d) = -1`$ and $`\tau = (2/d)\, i\sqrt d`$ | $`\lvert L \rvert = W(p)\, r \lvert c_E \rvert (dp)^{-1/4}`$ | $`\prod_{v \mid 2} e_v(\eta\omega_{1/2})(\sqrt{-d}, \pi)_v = (2/d)\, \zeta_E^2`$ |

For (53), substituting and using $`4r^2 = \sqrt d`$ and $`a \equiv i_p(\pi)`$ gives $`e_k^2 \equiv i\sqrt d\, \chi_E(\pi)\, \Pi_S\, \zeta_E^{-2}\, U^2`$. Here $`\Pi_S = i(\sqrt{-d}/\mathfrak p)\chi_E(\pi) \prod_{v\mid 2} e_v^{-1}`$, and with the identity of the table $`e_k^2 \equiv -\sqrt{-d}\, (\sqrt{-d}/\mathfrak p)\, U^2`$. The law asks $`e_k^2 \equiv (-d)^{(p+1)/4} U^2`$, and $`(-d)^{(p+1)/4} = i_p(\sqrt{-d})^{(p+1)/2} \equiv i_p(\sqrt{-d})\, (-\sigma)^{(p-1)/2} = -i_p(\sqrt{-d})\, (\sqrt{-d}/\mathfrak p)`$, as $`(-1/p) = -1`$. (55) is the same computation with $`4r^2 = 4\sqrt 2`$ and $`U = 2n`$.

For (58), the same steps give $`S_k^2 \equiv -i\, \Pi_S\, \zeta_E^{-2}\, W(p)^2`$. Here $`\Pi_S = -i(2/d)\chi_E(\pi) \prod_{v\mid 2} e_v^{-1}`$. The identity of the table and $`\prod_{v \mid 2}(\sqrt{-d}, \pi)_v = \chi_E(\pi)(\sqrt{-d}/\mathfrak p)`$, from (∗), give $`S_k^2 \equiv -(\sqrt{-d}/\mathfrak p)\, W(p)^2`$. The law asks $`S_k^2 \equiv -(-d)^{-(p-1)/4} W(p)^2`$, and $`(-d)^{(p-1)/4} \equiv (-\sigma)^{(p-1)/2} = (\sqrt{-d}/\mathfrak p)`$ at $`p \equiv 1 \pmod 4`$.

Each identity in the last column depends only on $`\pi`$ mod 8, or mod $`4\sqrt{-2}`$. signs.py computes the phases $`e_v(\eta\omega_{1/2}) = \eta_v(c)\, \tau/\lvert\tau\rvert`$ with $`c = \varpi_v^{a + n_v}`$ exactly in $`\mathbb Q(\zeta_{2^j})`$, checking $`\tau\bar\tau = N\mathfrak p_v^a`$, and the Hilbert symbols by PARI's nfhilbert. It checks the three identities at every unit class of the right norm mod 4 or 8: 24 in each field where 2 is inert, 8 at $`d = 7`$, and 8 at $`d = 2`$. All hold. With $`+i`$ for $`-i`$ none does, and (58) without the symbols holds at half.

So (53) and (55) squared hold where $`a \ne \pm 1`$, and (58) at every split $`p \equiv 1 \pmod 4`$. (52) squared is (53) at $`d = 7`$. ∎

**Remark E: the second forms of (53) and (57).** By [Serre, VII §4], $`G_k(\mathbb Z + \tau\mathbb Z) = 2\zeta(k) E_k(\tau)`$. For $`\Lambda = \omega(\mathbb Z + \tau\mathbb Z)`$ the lattice of $`(E, \omega_E)`$, $`c_4 = (2\pi/\omega)^4 E_4(\tau)`$ and $`c_6 = (2\pi/\omega)^6 E_6(\tau)`$. With $`2\zeta(k) = (-1)^{k/2+1}(2\pi)^k B_k/k!`$ this gives $`e_k = (-1)^{k/2+1}(B_k/k!)\, E_k(c_4, c_6)`$.

Let $`F`$ be the imaginary subfield of $`\mathbb Q(\zeta_p)`$ of degree $`n = 2^v \lt p - 1`$, with odd characters $`\chi^e`$, and $`h^-`$ its relative class number. $`F`$ has $`w = 2`$, as $`\zeta_p \notin F`$. It has $`Q = 1`$: a unit with $`\bar u = -u`$ would make $`F = F^+(\sqrt{u^2})`$ unramified over $`F^+`$ at $`p`$, while $`F/\mathbb Q`$ is totally ramified at $`p`$. So [Washington, Theorem 4.17] gives $`h^- = 2 \prod_e (-B_{1,\chi^e}/2)`$, which is $`h(-p) = -B_{1,\chi}`$ at $`v = 1`$.

[Washington, Corollary 5.15] gives $`B_{1,\omega^{k-1}} \equiv B_k/k`$ for even $`k`$ with $`p - 1 \nmid k`$, and $`i_p \circ \chi^e = \omega^{k_e - 1}`$ for a suitable $`\chi`$. With $`k! = k\,(k-1)!`$ and $`\prod_e (k_e - 1)! \equiv 1`$ from Proposition P, this gives $`\prod_e e_{k_e}^2 \equiv 4^{2^{v-1} - 1} (h^-)^2 \prod_e E_{k_e}(c_4, c_6)^2`$. At $`v = 1`$ this is (53)'s $`e_k^2 \equiv h(-p)^2 E_k(c_4, c_6)^2`$, as $`((p-1)/2)!^2 \equiv 1`$ at $`p \equiv 3 \pmod 4`$. ∎

## (56): weight $`2j + 2`$

Keep the setting of (53), or of (55) at $`d = 2`$, with $`\chi = (\cdot/\mathfrak p)`$, $`k = (p+1)/2`$ and $`G_k = e_k`$. Here $`\pi_{\mathfrak p}`$ is the generator of trace $`a_p`$, so $`a = a_p`$. Let $`\delta`$ and $`\kappa_d`$ be as in (56), and $`\delta_S = (2\pi i)^{-1}(\partial_\tau + k/(2i y))`$ the Maass–Shimura operator on weight $`k`$, $`y = \mathrm{Im}\, \tau`$.

**Lemma K.** $`G_2^*(\Lambda_E) = \kappa_d G_6/G_4`$, with $`\kappa_d`$ of the table of (56).

*Proof.* By Hecke's trick [Zagier, §2.3], $`G_2^*(\Lambda) = \lim_{s \to 0^+} \sum'_{\lambda} \lambda^{-2} \lvert\lambda\rvert^{-2s}`$, which is $`\omega^{-2}((\pi^2/3) E_2(\tau) - \pi/y)`$ for $`\Lambda = \omega(\mathbb Z + \tau\mathbb Z)`$. Let $`\Lambda \subset \Lambda'`$ have index $`N`$, and $`f_s(z) = z^{-2}\lvert z \rvert^{-2s}`$, $`f_s(0) = 0`$. For $`s \gt 0`$, summing over representatives $`t`$ of $`\Lambda'/\Lambda`$,

```math
G_{2,s}(\Lambda') - N\, G_{2,s}(\Lambda) = \sum_{t \ne 0} \sum_{\lambda \in \Lambda} \bigl(f_s(t + \lambda) - f_s(\lambda)\bigr).
```

The terms are $`O(\lvert\lambda\rvert^{-3})`$ uniformly for $`0 \le s \le 1`$, so $`s \to 0`$ gives $`\sum_{t \ne 0} \wp_\Lambda(t) = G_2^*(\Lambda') - N\, G_2^*(\Lambda)`$. Take $`\Lambda = \Lambda_E`$ and $`\Lambda' = \Lambda_E/\sqrt{-d}`$, of index $`d`$, with $`G_2^*(\Lambda') = -d\, G_2^*(\Lambda)`$. Then $`G_2^*(\Lambda_E) = -\tfrac{1}{2d} \sum_{t \ne 0} \wp(t)`$ over $`E[\sqrt{-d}]`$.

Complex conjugation maps $`E[\sqrt{-d}]`$ to $`E[-\sqrt{-d}]`$, so it is the kernel of a rational $`d`$-isogeny. kappa.py finds by PARI's ellisomat that $`E`$ has exactly one, takes its exact kernel polynomial, and checks that its roots are the $`\wp(P_s) - b_2/12`$. The trace gives $`G_2^*`$ exactly, and $`G_2^* G_4/G_6 = \kappa_d`$ at all seven $`d`$. The $`q`$-series value agrees to $`10^{-35}`$. ∎

**Theorem D.** For $`j \ge 1`$, let $`\lambda_{j,\mathfrak p}`$ be the component at $`\mathfrak p`$ of $`\varphi_j N^{-1-j}`$. Then, with no condition on the Euler factors,

```math
(-1)^{k-1} (k-1)!\, (-4)^j\, \Omega_p^{k-1} \frac{\delta^j G_k}{2} \equiv j! \Bigl(\frac{\pi}{\mathrm{Im}\,\vartheta}\Bigr)^j \frac{\lambda_{j,\mathfrak p}(2\vartheta)}{\varepsilon(0, \lambda_{j,\mathfrak p})}\, \frac{L(\varphi_j, j+1)}{c_E^{1+2j}} \pmod{p\mathfrak D}, \qquad \mathrm{Im}\,\vartheta = \tfrac12 \sqrt{\lvert D_K \rvert}.
```

*Proof.* As for Theorem C, with $`\lambda_B((\beta)) = (\beta/\mathfrak p)\, \beta^j \bar\beta^{-1-j}`$ of weight $`\Sigma + j(1-c)`$ and $`\lambda_A((\beta)) = \beta^j \bar\beta^{-k-j}`$ of weight $`k\Sigma + j(1-c)`$. Their ratio is $`\bar\beta^{1-k} (\beta/\mathfrak p)`$, whose avatar is $`\equiv 1`$.

- The factor $`(-1)^{m_0}\Gamma(m_0 + j)\, \pi^j/\mathrm{Im}(\vartheta)^j`$ of (4.13), as in weights-p-adic.md, has $`m_0 = k`$ and 1. The periods are $`(\Omega_p/c_E)^{k+2j}`$ and $`(\Omega_p/c_E)^{1+2j}`$.
- At $`\bar{\mathfrak p}`$, $`\lambda_A(\bar{\mathfrak p}) = \bar\pi_{\mathfrak p}^j\pi_{\mathfrak p}^{-k-j}`$ and $`\lambda_B(\bar{\mathfrak p}) = (\bar\pi_{\mathfrak p}/\mathfrak p)\, \bar\pi_{\mathfrak p}^j \pi_{\mathfrak p}^{-1-j}`$ have valuation $`j \ge 1`$, and $`\lambda_A(\mathfrak p)^{-1}p^{-1}`$ has valuation $`k + j - 1`$. So every Euler factor is $`\equiv 1`$.
- $`\delta_S^j (m\tau + n)^{-k} = (k)_j\, (-4\pi y)^{-j} (m\bar\tau + n)^j (m\tau + n)^{-k-j}`$, by induction on $`j`$. Summed over $`(m, n)`$, absolutely as $`k \ge 3`$, it gives $`\sum'_{\omega \in \Lambda} \bar\omega^j \omega^{-k-j} = (-4\pi A)^j\, \delta_S^j G_k(\Lambda)/(k)_j`$, with $`A`$ the covolume of $`\Lambda`$.
- Ramanujan's equations [Zagier, Proposition 15], with $`E_2^* = E_2 - 3/(\pi y)`$, give $`\delta_S E_2^* = (E_2^{*2} - E_4)/12`$, $`\delta_S E_4 = (E_2^* E_4 - E_6)/3`$ and $`\delta_S E_6 = (E_2^* E_6 - E_4^2)/2`$. With $`G_2^* = (\pi^2/3) E_2^*`$, $`G_4 = (\pi^4/45) E_4`$ and $`G_6 = (2\pi^6/945) E_6`$, they show $`\delta = \pi^2 \delta_S`$.
- $`L_{\mathrm{fin}}(0, \lambda_A) = \tfrac12 \sum'_\beta \bar\beta^j \beta^{-k-j}`$. With $`A = \lvert c_E \rvert^2\, \mathrm{Im}\,\vartheta`$ it is $`\tfrac12 c_E^{k+2j} (\mathrm{Im}\,\vartheta/\pi)^j (-4)^j \delta^j G_k/(k)_j`$, evaluated by Lemma K. $`L_{\mathrm{fin}}(0, \lambda_B) = L(\varphi_j, j+1)`$.

Divide both sides by $`-\Omega_p^{1+2j}`$. ∎

**(56).** Let $`p \nmid U`$ and $`a \ne \pm 1`$. Then $`Q_j G_k \equiv (-8\varepsilon\, a_p)^j\, \delta^j G_k`$.

*Proof.* Let $`A_j`$ and $`B_j`$ be the left and right sides of Theorem D, and $`A_0`$, $`B_0`$ those of Theorem C, which has the same form at $`j = 0`$. As $`a \ne \pm 1`$, (53) holds, so $`p \nmid U`$ gives $`p \nmid e_k`$. So $`A_0`$ and $`B_0 \equiv A_0`$ are units, and $`A_j/A_0 \equiv B_j/B_0`$.

$`A_j/A_0 = (-4)^j \delta^j G_k/G_k`$. On the other side, $`\lambda_{j,\mathfrak p}`$ agrees with $`\lambda_{0,\mathfrak p}`$ on units and has $`\lambda_{j,\mathfrak p}(\pi_{\mathfrak p}) = \pi_{\mathfrak p}^j \bar\pi_{\mathfrak p}^{-1-j}`$, so $`\varepsilon(0, \lambda_{0,\mathfrak p})/\varepsilon(0, \lambda_{j,\mathfrak p}) = (\bar\pi_{\mathfrak p}/\pi_{\mathfrak p})^j`$. With $`\pi \lvert\eta(z_d)\rvert^2 = r \lvert c_E \rvert`$, divided by $`\sqrt 2`$ at $`d = 2`$, and $`4r^2 = \sqrt d`$, or $`r^2 = \sqrt 2`$ at $`d = 2`$, this gives $`B_j/B_0 = Q_j\, (\zeta_E^2/2\pi_{\mathfrak p})^j`$. So $`Q_j G_k \equiv (2\zeta_E^2 a_p)^j (-4)^j \delta^j G_k`$. Lemma A gives $`\zeta_E^2 = +1`$ at $`d = 7`$ and $`-1`$ at the other six, which is $`\mathrm{sgn}\, c_6`$ by the values kappa.py prints. ∎

Theorem D needs no condition on the Euler factors. With the root numbers at weight $`2j + 2`$ it gives the squared line of (56), $`X_j^2 \equiv 64^j a_p^{2j} (-d)^{-k/2} (\delta^j G_k)^2`$, also where $`U = 0`$: Corollary S of [congruences-4.md](congruences-4.md). There the proof of (56) above is also freed of $`a \ne \pm 1`$ and $`p \nmid U`$.

## What is not covered

- **The Euler factors.** Where $`E_\varphi \equiv 0 \pmod p`$ both sides of Theorem C vanish mod $`p`$, and it says nothing about $`L(\varphi, 1)`$. Theorem C\* of [congruences-4.md](congruences-4.md) removes the condition for $`\varepsilon = 1`$, and reduces $`\varepsilon = \chi_E`$ to a vanishing statement (V).
- **Inert $`p`$**, (59), and (60), (61) there. Katz's measure needs $`p`$ split. [inert-p.md](inert-p.md) proves them where $`p \gt 2n`$ from Rubin's congruences; at $`p \lt 2n`$ no route was found.
- **The signs of (52) and (55).** Unsquared, Theorem C gives $`L(\varphi, 1)/c_E`$ against $`((p-1)/2)!\, \Omega_p^{(p-1)/2} e_k/2`$. Lemma H fixes $`\Omega_p^{p-1}`$ mod $`p`$, the inverse Hasse invariant, but not the sign of $`\Omega_p^{(p-1)/2}`$. That sign is tied to the trivialization of the formal group behind the measure, and it was not computed. The laws fix their sign by $`H^* \equiv 1 \pmod 4`$, a 2-adic condition. In (61)–(63) the period enters as $`\Omega_p^{(p-1)f/2}`$, which Lemma H fixes. That is why the signed products are proved and the signed $`n = 2`$ lines are not. In (56) the period cancels in the ratio of Theorems D and C.
- **Betina–Hsieh and the signs.** [BH] has no result on the sign of a square root. Its use here is the local factor of (4.13) at $`\mathfrak P`$. In the (48) section it fixed the sign of a congruence between two $`L`$-values, against (0.10) of [HT]. In (61)–(63) the sign is that of a product over a Galois orbit. There that factor and the period's sign both cancel, so the sign follows from Theorem C at split $`p`$ for either reading of the factor. At inert $`p`$, as in (59), it does not apply.
- **Integrality.** The measure shows that the values are $`p`$-integral, not that $`N`$ or $`\tilde N`$ is an integer. Theorem I of [congruences-4.md](congruences-4.md) adds the other primes, by a torsion formula for $`L(\varphi_e, 1)`$.
