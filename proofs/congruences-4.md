# Proofs: trivial zeros, the squared line of (56), and integrality in (52)–(63)

This page continues [congruences.md](congruences.md) and keeps its setting, notation and results: Lemma A, Theorem C, Proposition P, Lemma W, Corollary Q, Lemma K and Theorem D. Here $`\pi_{\mathfrak p}`$ is the generator of $`\mathfrak p`$ and $`\pi`$ the real number. The statements are on [cm.md](../docs/cm.md). The checks are [congruences/xsq.py](congruences/xsq.py), [congruences/trivial.py](congruences/trivial.py), [congruences/torsion.py](congruences/torsion.py), [congruences/integral.py](congruences/integral.py) and [congruences/ubound.py](congruences/ubound.py), with output in [proofs_congruences-xsq.txt](../results/proofs_congruences-xsq.txt), [proofs_congruences-trivial.txt](../results/proofs_congruences-trivial.txt), [proofs_congruences-torsion.txt](../results/proofs_congruences-torsion.txt), [proofs_congruences-integral.txt](../results/proofs_congruences-integral.txt) and [proofs_congruences-ubound.txt](../results/proofs_congruences-ubound.txt).

| Law | Status | Rests on |
|---|---|---|
| (56), the squared line $`X_j^2 \equiv 64^j a_p^{2j} (-d)^{-k/2} (\delta^j G_k)^2`$, at $`d \ge 7`$, also where $`U = 0`$ | proved, citing Hida–Tilouine, Betina–Hsieh, Tate and Hecke | Corollary S: Theorem D, Lemma R, Corollary Q |
| the same line at $`d = 2`$ | proved as $`2X_j^2 \equiv 64^j a_p^{2j} (-2)^{-k/2} (\delta^j G_k)^2`$; with $`X_j^2`$ as written it fails at all 59 primes $`p \equiv 3 \pmod 8`$ below 1,500 | Corollary S; xsq.py |
| (53) where $`\mathrm{Tr}\, \pi_{\mathfrak p} = \pm 1`$ | proved, citing Hida–Tilouine, Betina–Hsieh, Tate, Gross and Katz | Theorem C\*, Corollary Q; trivial.py |
| (56) at every $`p \gt 3`$ with $`U \ne 0`$, any trace | proved, citing the same and Hecke | Theorem C\*, Theorem D; (56) revised; Lemma U |
| $`p \mid U(p)`$ only where $`U(p) = 0`$, at $`p \gt 3`$ in (53) and (55) | proved, citing Hecke's functional equation, with exact arithmetic at 77 primes | Lemma U; [ubound.py](congruences/ubound.py) |
| (57), (60) at split $`p`$, (61) at split $`p`$, (62): the congruences where an Euler factor vanishes | proved, citing Hida–Tilouine, Betina–Hsieh, Tate, Gross and Katz | Theorem C\*, Proposition P |
| (63) where an Euler factor vanishes | proved, citing Hida–Tilouine, Betina–Hsieh, Tate and Katz | Theorem C\*, with (V) proved as Theorem V of [congruences-5.md](congruences-5.md) |
| $`\tilde N \in \mathbb Z`$ in (61) at split $`p`$ and (62); $`N \in \mathbb Z`$ in (57), and (60) at split $`p`$ | proved, citing Rubin, Serre–Tate, Silverman, Betina–Hsieh, Gross, Katz and Tate | Theorem I; torsion.py, integral.py |
| $`\tilde N \in \mathbb Z`$ in (61) at inert $`p`$; $`N \in \mathbb Z`$ in (59), and (60) at inert $`p`$ | reduced to $`v_p(\tilde N) \ge 0`$: $`\tilde N \in \mathbb Z[1/p]`$ is proved | Theorem I |
| $`\tilde N \in \mathbb Z`$ in (63) | proved, citing Rubin, Serre–Tate, Silverman, Hida–Tilouine, Betina–Hsieh, Katz and Tate | Theorem I, Lemma W′, and Lemma L and Theorem V of [congruences-5.md](congruences-5.md) |
| $`X_j \in \mathbb Z`$ and $`Q_j \in \mathbb Q`$ in (56) | no route found: the torsion formula of Theorem I has no weight $`2j + 2`$ form here | |
| the signs $`H^*`$ of (52) and $`n^*`$ of (55) | no route found: no new idea since congruences.md | |

No law is false. The squared line of (56) is a remark on cm.md, not the law, and the remark's own normalization at $`d = 2`$, $`U = 2n`$ as in (55), gives the factor 2: there $`Q_j = \pm\sqrt 2\, X_j/U`$.

References, beyond those of congruences.md:

- [Gross], B. H. Gross, On the factorization of p-adic L-series, Invent. Math. 57 (1980), 83–95: Theorem 2.3, and formula 2) of §2.5.
- [Katz76], N. Katz, p-adic interpolation of real analytic Eisenstein series, Ann. of Math. 104 (1976), 459–571: 8.3.17 and 10.4.10.
- [Katz78], N. Katz, p-adic L-functions for CM fields, Invent. Math. 49 (1978), 199–297: (5.2.26) and (5.2.29).
- [Rubin], K. Rubin, Elliptic curves with complex multiplication and the conjecture of Birch and Swinnerton-Dyer, in Arithmetic Theory of Elliptic Curves, LNM 1716 (1999): Proposition 5.4, Definition 7.11, Proposition 7.12, and the proof of Proposition 7.15.
- [ST], J.-P. Serre and J. Tate, Good reduction of abelian varieties, Ann. of Math. 88 (1968), 492–517, §2, Corollary 3.
- [AEC], J. Silverman, The Arithmetic of Elliptic Curves, 2nd ed., III.1, VI.3 and VII.3.1.
- [Neukirch], J. Neukirch, Algebraic Number Theory, Springer 1999, VII §8: the functional equation of Hecke L-series.
- [AS], M. Abramowitz and I. Stegun, Handbook of Mathematical Functions, 5.1.20.
- [Washington], §7.1: measures as power series, and Weierstrass division. The proofs hold over the complete discrete valuation ring $`\mathfrak D`$.

## Lemma R: root numbers in weight $`2j + 2`$

**Lemma R.** In (56), let $`W_j`$ be the root number of $`\varphi_j`$, so that $`L(\varphi_j, j+1) = W_j \overline{L(\varphi_j, j+1)}`$. Then $`W_j = W_0\, (\pi_{\mathfrak p}/\bar\pi_{\mathfrak p})^j`$.

*Proof.* As in Lemma W, $`W_j`$ is the product of the phases of the local constants of $`\Phi_j = \lambda_j N^{1/2}`$, with $`\lambda_j = \varphi_j N^{-1-j}`$. $`\Phi_j/\Phi_0`$ is the unitary character $`(\beta) \mapsto (\beta/\bar\beta)^j`$, unramified at every finite place. Place by place, against $`j = 0`$:

- At $`\infty`$, (3.2.5) of [Tate] gives the phase $`i^{\pm(2j+1)}`$ against $`i^{\pm 1}`$, a ratio $`(-1)^j`$.
- At $`\mathfrak p`$, (3.2.6.2) with $`c = \pi_{\mathfrak p}`$ gives $`\Phi_j(\pi_{\mathfrak p})\, \tau/\lvert\tau\rvert`$. $`\tau`$ depends only on $`\Phi_j`$ on units, which is $`\Phi_0`$ there. $`\Phi_j(\pi_{\mathfrak p}) = \lambda_{j,\mathfrak p}(\pi_{\mathfrak p}) \sqrt p = \pi_{\mathfrak p}^j \bar\pi_{\mathfrak p}^{-1-j} \sqrt p`$, as in the proof of (56). The ratio is $`(\pi_{\mathfrak p}/\bar\pi_{\mathfrak p})^j`$.
- At the prime $`v`$ over $`d`$, both are unramified, with $`n_v = 1`$, or 3 at $`d = 2`$. The phase is $`\Phi_{j,v}(\varpi_v)^{n_v}`$, and the ratio is $`((\sqrt{-d})/(-\sqrt{-d}))^{\pm j n_v} = (-1)^j`$.
- Elsewhere both phases are 1.

The product is $`(\pi_{\mathfrak p}/\bar\pi_{\mathfrak p})^j`$. ∎

## Corollary S: the squared line of (56)

**Corollary S.** In the setting of (56), at every $`p`$ and $`j \ge 1`$,

```math
c_d\, X_j^2 \equiv 64^j a_p^{2j} (-d)^{-k/2} (\delta^j G_k)^2 \pmod p, \qquad c_d = 1 \text{ at } d \ge 7, \quad c_2 = 2 .
```

No condition on $`U`$ or $`\mathrm{Tr}\, \pi_{\mathfrak p}`$ enters. So $`L(\varphi_j, j+1) = 0`$ forces $`p \mid \delta^j G_k`$, as cm.md notes.

*Proof.* Let $`A_j`$ and $`B_j`$ be the left and right sides of Theorem D, and $`A_0`$, $`B_0`$ those of Theorem C at $`\chi = (\cdot/\mathfrak p)`$. Theorem D needs no condition, so $`A_j^2 \equiv B_j^2`$. Write $`X_0 = p^{1/4} \lvert L(\varphi, 1) \rvert/(\pi \lvert\eta(z_d)\rvert^2)`$, which is $`U`$ at $`d \ge 7`$ and $`U/\sqrt 2`$ at $`d = 2`$, with $`U = 2n`$ of (55).

Each square is an explicit unit times the law's quantity. With $`\Psi = ((k-1)!\, \Omega_p^{k-1}/2)^2`$, $`A_j^2 = 16^j\, \Psi\, (\delta^j G_k)^2`$. For $`B_j^2`$, use $`L(\varphi_j, j+1)^2 = W_j \lvert L(\varphi_j, j+1) \rvert^2`$ and the definition of $`X_j`$. Against $`j = 0`$ the factors of $`B_j^2/X_j^2`$ change as follows.

- $`(j!)^2`$ of $`B_j^2`$ cancels the $`(j!)^2`$ of $`X_j^2`$.
- $`\lambda_{j,\mathfrak p}(2\vartheta) = \lambda_{0,\mathfrak p}(2\vartheta)`$, as $`2\vartheta`$ is a unit at $`\mathfrak p`$.
- $`\varepsilon(0, \lambda_{j,\mathfrak p})^{-2} = \varepsilon(0, \lambda_{0,\mathfrak p})^{-2} (\bar\pi_{\mathfrak p}/\pi_{\mathfrak p})^{2j}`$, as in the proof of (56), and $`W_j = W_0 (\pi_{\mathfrak p}/\bar\pi_{\mathfrak p})^j`$ by Lemma R.
- The rest gives $`(\pi^2 \lvert\eta(z_d)\rvert^4/(\mathrm{Im}\,\vartheta\; c_E^2))^{2j} p^{-j}`$.

With $`\pi \lvert\eta(z_d)\rvert^2 = r \lvert c_E \rvert`$, divided by $`\sqrt 2`$ at $`d = 2`$, $`\lvert c_E \rvert^2 = \zeta_E^{-2} c_E^2`$ and $`(\mathrm{Im}\,\vartheta)^2 = d/4`$, or 2 at $`d = 2`$, Lemma A gives $`(\pi^2\lvert\eta\rvert^4/(\mathrm{Im}\,\vartheta\, c_E^2))^2 = 1/4`$ at every $`d`$. The third bullet nets $`(\bar\pi_{\mathfrak p}/\pi_{\mathfrak p})^j`$, and $`(\bar\pi_{\mathfrak p}/\pi_{\mathfrak p})^j p^{-j} = \pi_{\mathfrak p}^{-2j}`$. So $`B_j^2 = F_0\, (4\pi_{\mathfrak p}^2)^{-j} X_j^2`$, where $`F_0`$ is the unit with $`B_0^2 = F_0 X_0^2`$.

Corollary Q computes $`F_0`$ from these factors alone, using of $`L(\varphi, 1)`$ only $`L^2 = W \lvert L \rvert^2`$, and finds $`F_0 \equiv c_d (-d)^{k/2}\, \Psi`$: that is its proof of $`c_d X_0^2 \equiv (-d)^{-k/2} G_k^2`$, with $`c_2 = 2`$ from $`U = 2n`$. So it holds where $`U = 0`$ too. With $`i_p(\pi_{\mathfrak p}) \equiv a_p`$, $`A_j^2 \equiv B_j^2`$ becomes

```math
16^j\, \Psi\, (\delta^j G_k)^2 \equiv c_d (-d)^{k/2}\, \Psi\, (4 a_p^2)^{-j} X_j^2 .
```

Divide by the unit $`c_d (-d)^{k/2} \Psi (4a_p^2)^{-j}`$. ∎

xsq.py checks the constant at $`d = 2`$, where $`X_j/\sqrt 2`$ is the integer: $`2X_j^2`$ matches at all 59 primes $`p \equiv 3 \pmod 8`$ below 1,500 for $`j = 1`$ and 2, and $`X_j^2`$ at none. heegner3.py checks the line at $`d \ne 2`$ only.

## Theorem C\*: the trivial zeros

**Theorem C\*.** In Theorem C, let $`\varepsilon = 1`$ and $`s \ge 2`$, so $`i_p \circ \chi \ne \omega`$. Then its congruence holds without the condition $`p \nmid E_\varphi`$.

The case $`s = 1`$, the Teichmüller character, is the one the laws' scripts skip.

*Proof.* **The family.** Let $`H = \mathrm{Gal}(K(\mathfrak p^\infty)/K)`$. As $`h_K = 1`$ and $`\mathcal O^\times = \{\pm 1\}`$, class field theory gives $`H \cong \mathbb Z_p^\times/\{\pm 1\}`$, with $`\mathrm{Frob}_{(\beta)} \mapsto \pm i_p(\bar\beta)`$ for $`\beta`$ prime to $`\mathfrak p`$. Write $`x = \omega(x) \langle x \rangle`$ and $`\ell(x) = \log_p \langle x \rangle/\log_p(1+p) \in \mathbb Z_p`$. $`\lambda_A`$ and $`\lambda_B`$ of Theorem C factor through $`H`$, with avatars $`x^{-m}`$ and $`\omega^s(x)\, x^{-1}`$. With $`\theta = \omega^{s-1} = \omega^{-m}`$, both are $`\psi_w = \theta \langle\cdot\rangle^{-w}`$, at $`w = m`$ and $`w = 1`$. $`\theta`$ is a character of $`\mu_{p-1}/\{\pm 1\}`$, nontrivial as $`s \ne 1`$.

Let $`\mu`$ be the measure of (4.13) of [BH], pushed to $`H`$, and

```math
\nu(T) = \int_H \theta(x)\, (1+T)^{\ell(x)}\, d\mu(x) \in \mathfrak D[[T]], \qquad \nu\bigl(\xi(1+p)^{-w} - 1\bigr) = \int_H \theta\, \xi^{\ell}\, \langle\cdot\rangle^{-w}\, d\mu ,
```

for $`\xi \in \mu_{p^\infty}`$, by [Washington, §7.1].

**The Euler factor.** $`\theta\xi^\ell\langle\cdot\rangle^{-w}`$ is the avatar of $`\lambda((\beta)) = \rho(\beta)\, \bar\beta^{-w}`$, with $`\rho`$ of finite order mod a power of $`\mathfrak p`$, $`i_p \circ \rho = \omega^{s-1+w} \xi^\ell`$. $`\mathrm{Frob}_{\bar{\mathfrak p}}`$ maps to $`\pm i_p(\pi_{\mathfrak p})`$, a unit $`\equiv a`$. So the factor $`1 - \lambda(\bar{\mathfrak p})`$ of (4.13) is $`F(T)`$ at $`T = \xi(1+p)^{-w} - 1`$, with

```math
F(T) = 1 - \zeta\, (1+T)^c, \qquad \zeta = \omega(a)^{s-1}, \quad c = \ell(i_p \pi_{\mathfrak p}) .
```

$`\zeta \equiv a^{-m}`$, so $`p \mid E_\varphi`$ exactly where $`\zeta = 1`$. Otherwise Theorem C applies. Let $`\zeta = 1`$. $`c \ne 0`$, as $`\pi_{\mathfrak p}`$ is not a root of unity. Write $`c = p^e c_0`$ with $`c_0 \in \mathbb Z_p^\times`$. Then $`F = -\omega_e(T)\, v(T)`$ with $`\omega_e = (1+T)^{p^e} - 1`$ and $`v \in \mathbb Z_p[[T]]^\times`$. $`\omega_e`$ is a distinguished polynomial with the simple roots $`\xi - 1`$, $`\xi^{p^e} = 1`$.

**The claim.** $`\nu(\xi - 1) = 0`$ for every $`\xi`$ with $`\xi^{p^e} = 1`$; this is proved below. Then Weierstrass division [Washington, §7.1] gives $`\omega_e \mid \nu`$, so $`\nu = F L^*`$ with $`L^* \in \mathfrak D[[T]]`$. Let $`T_w = (1+p)^{-w} - 1`$. $`F(T_m)`$ and $`F(T_1)`$ are nonzero, as $`\langle i_p\pi_{\mathfrak p} \rangle \ne 1`$. The proof of Theorem C writes $`\nu(T_m)`$ and $`\nu(T_1)`$ as $`F(T_m)(1 - \lambda_A(\mathfrak p)^{-1}p^{-1})`$ and $`F(T_1)`$ times $`-\Omega_p`$ times its left and right sides. So $`L^*(T_m)`$ and $`L^*(T_1)`$ are $`-\Omega_p`$ times the two sides, the first up to a factor $`\equiv 1`$. As $`T_m \equiv T_1 \pmod p`$, $`L^*(T_m) \equiv L^*(T_1) \pmod{p\mathfrak D}`$. Divide by $`-\Omega_p`$.

**Proof of the claim.** Fix $`\xi`$, and let $`w_n = (p-1)p^n`$ and $`T_n = \xi(1+p)^{-w_n} - 1`$, so $`T_n \to \xi - 1`$. Let $`\lambda_n`$ be the character with avatar $`\theta\xi^\ell\langle\cdot\rangle^{-w_n}`$. As $`\omega^{w_n} = 1`$, its finite part $`\rho`$ is the same for every $`n`$, and so is its conductor $`\mathfrak p^f`$.

By (4.13), with $`k = w_n`$ and $`j = 0`$,

```math
\nu(T_n) = \Omega_p^{w_n} (-1)^{w_n} (w_n - 1)!\; \lambda_{n,\mathfrak p}(2\vartheta)\, \varepsilon(0, \lambda_{n,\mathfrak p})^{-1}\, F(T_n)\, \frac{L(0, \lambda_n)}{c_E^{w_n}} .
```

Take [Gross, Theorem 2.3] with $`\mathrm{incl}(p) = i_p`$, so that his $`\mathfrak p`$ is our $`\bar{\mathfrak p}`$, and with $`(E, \omega) = (E, \omega_E)`$. His $`c \in \mathfrak D^\times`$, and his $`\Omega = \pm c_E`$, by [Katz76, 8.3.17] with $`M = \mathcal O`$. Let $`\mu_G`$ be his measure, pushed to $`\mathrm{Gal}(K(\bar{\mathfrak p}^\infty)/K)`$ and pulled back to $`H`$ by $`c_*`$, conjugation by complex conjugation, and $`\nu'`$ its power series as above. Then $`\nu'(T_n)`$ is his value at $`\lambda_n \circ c`$, of type $`a^{-w_n}`$ and conductor $`\bar{\mathfrak p}^f`$, and $`L(0, \lambda_n \circ c) = L(0, \lambda_n)`$. His Euler factor is $`(1 - \lambda_n(\bar{\mathfrak p}))\cdot 1 = F(T_n)`$, so

```math
\nu'(T_n) = c^{w_n} (-1)^{w_n} (w_n - 1)!\; \mathrm{Local}(\lambda_n \circ c)\, F(T_n)\, \frac{L(0, \lambda_n)}{(\pm c_E)^{w_n}} .
```

So $`\nu(T_n) = R_n \nu'(T_n)`$, with $`R_n = (\pm\Omega_p/c)^{w_n} \lambda_{n,\mathfrak p}(2\vartheta)/(\varepsilon(0, \lambda_{n,\mathfrak p})\, \mathrm{Local}(\lambda_n \circ c))`$. Its valuation does not depend on $`n`$:

- $`\Omega_p`$ and $`c`$ are units, and $`\lambda_{n,\mathfrak p}(2\vartheta)`$ is a root of unity.
- By (3.2.6.2) of [Tate], $`\varepsilon(0, \lambda_{n,\mathfrak p}) = \lambda_{n,\mathfrak p}(p^f)\, \mathcal G`$, with $`\mathcal G`$ a Gauss sum of $`\lambda_{n,\mathfrak p}`$ on units, which is $`\rho^{-1}`$. As in Theorem C, $`\lambda_{n,\mathfrak p}(p)`$ is a root of unity times $`\bar\pi_{\mathfrak p}^{-w_n}`$, of valuation $`-w_n`$.
- By (5.2.26) of [Katz78], with $`\bar{\mathfrak p}^f = (\bar\pi_{\mathfrak p}^f)`$, $`\mathrm{Local}(\lambda_n \circ c) = P\, \bar\pi_{\mathfrak p}^{f w_n}`$. $`P`$ is a value of the partial Fourier transform of the finite part, so it does not depend on $`n`$, and it is nonzero by (5.2.29).

So $`v(R_n) = -v(\mathcal G) - v(P)`$. Now $`\nu'(\xi - 1) = \langle \eta', \mu_G \rangle`$ with $`\eta' = \theta\xi^\ell \circ c_*^{-1}`$, of finite order. $`\eta' \ne 1`$, as $`\theta \ne 1`$, and $`\eta'(\mathrm{Frob}_{\mathfrak p}) = \theta(i_p\pi_{\mathfrak p})\, \xi^c = \zeta \xi^c = 1`$. Formula 2) of [Gross, §2.5], which he takes from Katz's 10.4.9–10.4.12 [Katz76], gives $`L_p(0, \eta') = (8/w)\langle \eta', \mu_G \rangle`$ with the factor $`1 - \eta'(\bar{\mathfrak p}_G)`$, and $`\bar{\mathfrak p}_G = \mathfrak p`$. So $`\nu'(\xi - 1) = 0`$. As $`\nu`$ and $`\nu'`$ are continuous and $`\lvert R_n \rvert`$ is constant, $`\nu(\xi - 1) = \lim \nu(T_n) = 0`$. ∎

- trivial.py lists the vanishing factors with $`\chi`$ odd: 102 cases $`(p, n)`$ over the seven fields. $`e = 0`$ at all but $`(d, p) = (43, 1741)`$, with $`n = 4, 12, 20`$, where $`e = 1`$ and the zeros at $`\xi \ne 1`$ occur. At $`n = 2`$, $`\zeta = 1`$ means $`a = \pm 1`$, where $`v(i_p\pi_{\mathfrak p} - a) = v(\bar\pi_{\mathfrak p}) = 1`$, so $`e = 0`$.
- trivial.py also checks (53) at the 20 primes with $`\mathrm{Tr}\,\pi_{\mathfrak p} = \pm 1`$ below 20,000. It holds, with $`U \ne 0`$ at all, so the new range is not empty of content.
- [BH] Theorem 4.9 and the trivial zeros of Büyükboduk and Sakamoto concern characters unramified at $`p`$. Here the zeros sit at $`\eta`$ ramified at $`\mathfrak p`$ with $`\eta(\bar{\mathfrak p}) = 1`$, outside the range of interpolation.

**Consequences.**

- **(53) and (55).** Corollary Q uses Theorem C only. With Theorem C\* its proof holds at every split $`p \equiv 3 \pmod 4`$, so (53) holds where $`\mathrm{Tr}\, \pi_{\mathfrak p} = \pm 1`$ too.
- **(57), (60), (61), (62) at split $`p`$.** For odd $`\chi`$, Proposition P uses Theorem C once per $`e`$, with $`\varepsilon = 1`$ and $`s = e(p-1)/n \ge 2`$ as $`n \lt p - 1`$. So (†) holds without condition on the Euler factors, and the proofs of these laws in congruences.md carry over.
- **(63).** Here $`\varepsilon = \chi_E`$, and the zeros sit at characters of conductor $`(\sqrt{-d})\, \mathfrak p^f`$. Gross's formula covers only conductors dividing $`p^\infty`$. The proof goes through, with $`\mu`$ the measure of (4.13) for $`\mathfrak C = (\sqrt{-d})`$ and branch $`\chi_E`$, given

  (V) that measure vanishes at every finite-order character $`\eta`$ of conductor $`(\sqrt{-d})\, \mathfrak p^f`$ with $`\eta(\bar{\mathfrak p}) = 1`$.

  Then $`\nu(\xi - 1) = 0`$ directly, and the rest of the proof is unchanged.

  [Katz76] 10.4.10 gives the value at such $`\eta`$ for a prime-to-$`p`$ conductor $`N_0`$, with the factor $`1 - \rho(\bar\lambda)/\varepsilon_1(\bar\lambda)`$, in the normalization of his Eisenstein measure. Theorem V of [congruences-5.md](congruences-5.md) matches it to (4.13) at $`N_0 = d`$ and proves (V).

## (56), revised

**(56).** Let $`Q_j`$ be $`p`$-integral, which holds wherever $`p \nmid U`$. Then $`Q_j G_k \equiv (-8\varepsilon\, a_p)^j \delta^j G_k`$, with no condition on $`\mathrm{Tr}\, \pi_{\mathfrak p}`$.

*Proof.* With $`A_j, B_j, A_0, B_0`$ as in Corollary S, Theorem C\* gives $`A_0 \equiv B_0`$ and Theorem D gives $`A_j \equiv B_j`$. The proof of (56) in congruences.md shows $`B_j = Q_j \kappa_j B_0`$ with $`\kappa_j = (\zeta_E^2/2\pi_{\mathfrak p})^j`$, a unit, and $`A_j = \alpha (-4)^j \delta^j G_k`$, $`A_0 = \alpha G_k`$ with $`\alpha = (-1)^{k-1}(k-1)!\, \Omega_p^{k-1}/2`$, a unit. If $`Q_j \in \mathfrak D`$,

```math
\alpha (-4)^j \delta^j G_k \equiv B_j = Q_j \kappa_j B_0 \equiv Q_j \kappa_j\, \alpha G_k ,
```

so $`Q_j G_k \equiv (-4)^j (2\zeta_E^2 a_p)^j \delta^j G_k`$, and $`\zeta_E^2 = \varepsilon`$. Where $`p \nmid U`$, $`B_0^2 = F_0 X_0^2`$ is a unit, so $`Q_j = B_j/(\kappa_j B_0) \in \mathfrak D`$. ∎

Where $`U = 0`$, $`Q_j`$ is not defined, and Corollary S is the statement. By Lemma U, $`p \nmid U`$ wherever $`U \ne 0`$, so (56) holds at every $`p \gt 3`$ with $`U \ne 0`$.

**Lemma U.** Let $`p \gt 3`$. Then $`p \mid U(p)`$ only where $`U(p) = 0`$, in (53), and in (55) with $`n(p)`$ for $`U(p)`$.

*Proof.* Let $`D = \lvert d_K \rvert`$, $`A = \sqrt{Dp}/2\pi`$, and $`\delta`$ the covering radius of $`\mathcal O_K`$: $`(1 + d)/(4\sqrt d)`$, the circumradius of the triangle $`0, 1, z_d`$, and $`\sqrt 3/2`$ at $`d = 2`$. $`L(\varphi, s)`$ has conductor $`Dp`$ and weight 2 [Neukirch, VII §8], so splitting its Mellin integral at 1 gives

```math
L(\varphi, 1) = \sum_{n \ge 1} \frac{a_n + W \bar a_n}{n}\, e^{-n/A}, \qquad \lvert W \rvert = 1 .
```

$`\lvert a_n \rvert`$ is at most $`\sqrt n`$ times the number of ideals of norm $`n`$. The Voronoi cell of a point of $`\mathcal O_K`$ has area $`\sqrt D/2`$ and lies within $`\delta`$ of it, so at most $`(\pi/\sqrt D)(\sqrt x + \delta)^2`$ ideals have norm $`\le x`$. Partial summation against $`x^{-1/2} e^{-x/A}`$, with $`\Gamma(s, 1/A) \le \Gamma(s)`$, $`E_1(1/A) \lt \ln(1 + A)`$ [AS 5.1.20] and $`\int_1^\infty x^{-3/2}\, dx = 2`$, gives

```math
\lvert U(p) \rvert \le B(p) = \frac{2c\, p^{1/4}}{\sqrt D\, \lvert \eta(z_d) \rvert^2} \Bigl( \sqrt{\pi A} + \delta \bigl( \ln(1 + A) + 2 \bigr) + \delta^2 \bigl( 1 + \sqrt{\pi/A} \bigr) \Bigr),
```

with $`c = 1`$, and $`1/\sqrt 2`$ at $`d = 2`$. Each of the three terms over $`p`$ decreases in $`p`$, so $`B(p) \lt p`$ from the root $`p_0`$ of $`B(p) = p`$ on, and there $`U \ne 0`$ forces $`p \nmid U`$. $`p_0`$ is 13.3, 19.0, 23.9, 36.1, 91.0, 182.0 and 1,260.0 at $`d = 2, 7, 11, 19, 43, 67, 163`$. Below it lie 77 primes $`p \gt 3`$ of (53) and (55), and [ubound.py](congruences/ubound.py) finds $`e_k \not\equiv 0 \pmod p`$ at all of them, in exact arithmetic. By (53), or (55) at $`d = 2`$, $`U^2`$ is a unit times $`e_k^2`$ mod $`p`$, so $`p \nmid U`$ there too. ∎

At the 102 to 112 primes below 3,000 of each field, $`\lvert U \rvert \le 0.22\, B(p)`$. As controls, $`\lvert U \rvert \gt \sqrt p`$ at 133 of them, so the growth is that of $`B`$, and $`\lvert U \rvert \ge p/4`$ at 24, all but one at $`d \ge 43`$. At $`p = 3`$, $`U(3) = 2/3`$ at $`d = 11`$ and $`n(3) = 1/3`$ at $`d = 2`$, so (53) and (55) need $`p \gt 3`$, as the proofs assume.

## Theorem I: integrality

Let $`\mathfrak p`$ be a prime of $`K`$ prime to $`2d`$, of norm $`q`$, $`\chi`$ a character of $`(\mathcal O/\mathfrak p)^\times`$ of order $`n \ge 3`$, $`f = \varphi(n)`$, and $`\varphi_e = \xi_e \beta`$ with $`\xi_e = \chi^e`$ in (61), (62), and $`\xi_e = \chi_E \chi^e`$ in (63). Its conductor is $`\mathfrak f = \mathfrak f_0 \mathfrak p`$, with $`\mathfrak f_0 = 1`$ or $`(\sqrt{-d})`$. Let $`g`$ generate $`\bar{\mathfrak f}`$: $`g = \bar\pi_{\mathfrak p}`$ at split $`\mathfrak p`$, $`p`$ at inert $`\mathfrak p = (p)`$, and $`\sqrt{-d}\, \bar\pi_{\mathfrak p}`$ in (63). Let $`P = c_E/g`$, a generator of the $`\mathcal O`$-module $`E[\bar{\mathfrak f}] \cong \mathcal O/\bar{\mathfrak f}`$ [Rubin, Proposition 5.4], and $`N_P`$ its order: $`p`$, or $`dp`$ in (63).

**Lemma E.** With $`\xi'_e(t) = \xi_e(\bar t)`$ and $`E_1`$ of [Rubin, Definition 7.11] on $`\Lambda_E`$,

```math
Y_e := \frac{g\, L(\varphi_e, 1)}{c_E} = \frac12 \sum_{t \in (\mathcal O/\bar{\mathfrak f})^\times} \xi'_e(t)\, E_1(tP) = -\frac{1}{2N_P} \sum_t \xi'_e(t) \sum_{i=1}^{N_P - 2} A(itP, tP),
```

with $`A(u, v) = \zeta(u+v) - \zeta(u) - \zeta(v)`$. In a Weierstrass model of $`E`$ with differential $`\omega' = \mu\, \omega_E`$, $`A(u, v) = \mu\, (\lambda'(u,v) + a'_1/2)`$, with $`\lambda'`$ the slope of the chord through $`u`$ and $`v`$, or of the tangent at $`u = v`$.

*Proof.* For $`\mathrm{Re}\, s`$ large, $`L(\varphi_e, s) = \frac12 \sum_\beta \xi_e(\beta) \beta \lvert\beta\rvert^{-2s} = \frac12 \sum_\gamma \xi'_e(\gamma) \bar\gamma \lvert\gamma\rvert^{-2s}`$, with $`\gamma = \bar\beta`$. Split by $`\gamma \equiv t \pmod{\bar{\mathfrak f}}`$ and write $`\gamma = (g/c_E)(tP + \omega)`$, $`\omega \in \Lambda_E`$. At $`s = 1`$ each class gives $`(c_E/g)\, E_1(tP)`$, as in the proof of [Rubin, Proposition 7.15]. That is the first formula.

By [Rubin, Proposition 7.12], $`E_1(z) = \zeta(z) - s_2 z - \bar z/\mathcal A`$ for constants $`s_2`$, $`\mathcal A`$, and it is periodic and odd. Its last two terms are additive, so $`E_1(u + v) = E_1(u) + E_1(v) + A(u, v)`$. For $`Q`$ of order $`N`$, summing from $`Q`$ to $`(N-1)Q = -Q`$ gives $`E_1(Q) = -\frac1N \sum_{i=1}^{N-2} A(iQ, Q)`$.

For $`2v \ne 0`$, $`A(u, v) = (\wp'(u) - \wp'(v))/(2(\wp(u) - \wp(v)))`$: both sides are elliptic in $`u`$, with simple poles of residue $`-1`$ at $`u = 0`$ and $`+1`$ at $`u = -v`$ and no other, so they differ by a constant, and at $`u \to 0`$ both are $`-1/u + O(u)`$. At $`u = v`$ the limit is $`\wp''(u)/(2\wp'(u))`$. The lattice of $`\omega'`$ is $`\mu\Lambda_E`$, and $`\zeta_{\mu\Lambda}(\mu z) = \mu^{-1}\zeta_\Lambda(z)`$. In the model of $`\omega'`$, $`\wp = x' + b'_2/12`$ and $`\wp' = 2y' + a'_1 x' + a'_3`$ [AEC, III.1 and VI.3], so $`(\wp'(u) - \wp'(v))/(\wp(u) - \wp(v)) = 2\lambda' + a'_1`$, and the tangent case is the limit. ∎

torsion.py checks the first formula against the $`L`$-value of heegner.py, and the second against $`E_1`$ itself, at 15 cases with $`\chi = (\cdot/\mathfrak p)`$: to $`10^{-14}`$ and $`10^{-36}`$. integral.py checks it with the characters of (61) at split and inert $`p`$, (62) and (63), at 19 cases in five fields, against the $`L`$-values of heegner4.py, heegner6.py and heegner10.py: to $`2 \cdot 10^{-13}`$.

**Lemma W′.** In (63), $`\prod_e W_e = (\pi_{\mathfrak p}/\bar\pi_{\mathfrak p})^{f/2}`$, so $`\tilde N`$ is real.

*Proof.* As in Lemma W, with $`\Phi_e = \lambda_e N^{1/2}`$, now ramified at $`v = (\sqrt{-d})`$.

- At $`\infty`$ the product is $`(\pm i)^f = (-1)^{f/2}`$.
- At $`\mathfrak p`$, $`\Phi_e(\pi_{\mathfrak p}) = \chi_E(\pi_{\mathfrak p})\, \pi_{\mathfrak p}/\lvert\pi_{\mathfrak p}\rvert`$, and the Gauss sums pair to $`(\chi(-1)p)^{f/2}`$ with $`\chi`$ even. The product is $`(\pi_{\mathfrak p}/\bar\pi_{\mathfrak p})^{f/2}`$.
- At $`v`$, $`n_v = 1`$ and the conductor exponent is 1, so (3.2.6.2) with $`c = -d`$ gives $`\Phi_{e,v}(-d)\, \tau_v/\lvert\tau_v\rvert`$. $`\Phi_{e,v}`$ is $`\chi_{E,v}`$ on units for every $`e`$, quadratic, so $`(\tau_v/\lvert\tau_v\rvert)^2 = \Phi_{e,v}(-1)`$. Triviality on $`-1`$ gives $`\Phi_{e,v}(-1) = -\Phi_{e,\mathfrak p}(-1) = -1`$. Triviality on $`\sqrt{-d}`$ gives $`\Phi_{e,v}(-d) = \Phi_{e,v}(\sqrt{-d})^2 = -\chi^{\pm 2e}(\sqrt{-d})`$, whose product over $`e`$ is 1. The product is $`(-1)^{f/2}`$.
- At $`v \mid 2`$, $`\Phi_e`$ is unramified and $`n_v = 0`$.

So $`\prod_e W_e = (\pi_{\mathfrak p}/\bar\pi_{\mathfrak p})^{f/2}`$, and $`\tilde N/\overline{\tilde N} = (\bar\pi_{\mathfrak p}/\pi_{\mathfrak p})^{f/2} \prod_e W_e = 1`$. ∎

**Theorem I.**

1. $`\tilde N \in \mathbb Q`$ in (61), at split and inert $`p`$, (62) and (63).
2. $`\tilde N`$ is $`\ell`$-integral at every prime $`\ell \ne p`$ in (61), (62), and at every $`\ell \nmid dp`$ in (63).
3. At split $`p`$, $`\tilde N`$ is $`p`$-integral in (61), (62), and in (63) where its Euler factors are units.

So $`\tilde N \in \mathbb Z`$ in (61) at split $`p`$ and in (62), $`\tilde N \in \mathbb Z[1/p]`$ in (61) at inert $`p`$, and $`\tilde N \in \mathbb Z[1/d]`$ in (63) where the Euler factors are units. As $`N = \lvert \tilde N \rvert`$ in (57), (59) and (60), with (53) at $`n = 2`$, the same holds for $`N`$.

*Proof.* **The constant.** In congruences.md, $`V_e = c\, \kappa^{1/4} q^{1/4} \zeta_E L(\varphi_e, 1)/(r c_E)`$ and $`c^f \kappa^{f/4} r^{-f} = 2^f (d/\kappa)^{-f/4}`$. So $`\prod_e V_e = 2^f (d/\kappa)^{-f/4} \zeta_E^f q^{f/4} g^{-f} \prod_e Y_e`$, and

```math
\tilde N = \pm\, 2^f\, d^{-f/4}\, \bar\pi_{\mathfrak p}^{-f/2} \prod_e Y_e \ \text{(61) split}, \qquad \pm\, 2^f\, d^{-f/4}\, p^{-f/2} \prod_e Y_e \ \text{(61) inert}, \qquad \pm\, 2^f\, (-d)^{-f/2}\, \bar\pi_{\mathfrak p}^{-f/2} \prod_e Y_e \ \text{(63)},
```

and in (62) the first form times $`i^{f/2}`$, with $`i^{f/2} d^{-f/4} = (-1/\sqrt{-d})^{f/2}`$. Each constant lies in $`K`$. integral.py checks the product formula at its 19 cases, to $`10^{-12}`$, and that $`\tilde N`$ of the laws is an integer there, (63) included.

**1.** Let $`\sigma \in \mathrm{Gal}(\bar{\mathbb Q}/K)`$. It commutes with $`\mathcal O`$, so $`\sigma(tP) = u_\sigma tP`$ for some $`u_\sigma \in (\mathcal O/\bar{\mathfrak f})^\times`$, and $`\sigma(\xi'_e(t)) = \xi'_{eb}(t)`$ for some $`b`$ prime to $`n`$. $`A`$ is a rational function over $`\mathbb Q`$ of the coordinates in the minimal model, so Lemma E gives $`\sigma(Y_e) = \xi'_{eb}(u_\sigma)^{-1} Y_{eb}`$. Over $`e`$, $`\prod_e \xi'_{eb}(u_\sigma) = \chi'(u_\sigma)^{b \sum_e e}`$, times $`\chi_E(\bar u_\sigma)^f`$ in (63), which is 1: $`f`$ is even and $`\sum_e e \equiv 0 \pmod n`$. So $`\prod_e Y_e \in K`$ and $`\tilde N \in K`$. It is real: in (61) and (62) at split $`p`$ by Lemma W, in (63) by Lemma W′. At inert $`p`$, $`\bar P = \zeta_E^2 P`$ and conjugation is the Frobenius of $`\mathcal O/p`$, so $`\overline{E_1(tP)} = E_1(\bar t \bar P)`$ gives $`\bar Y_e = \pm Y_{-ep}`$ with one sign, and $`\prod_e \bar Y_e = \prod_e Y_e`$. So $`\tilde N \in K \cap \mathbb R = \mathbb Q`$.

**2.** Fix $`\ell`$ and a prime $`\mathfrak l \mid \ell`$ of a field containing $`P`$ over which $`E`$ has a model of good reduction. For $`\ell \nmid d`$, or $`\ell \ne 2`$ at $`d = 2`$, take the minimal model, with $`\mu = 1`$. $`E`$ has good reduction at 2 for $`d \ge 7`$, as its conductor is $`d^2`$. For $`\ell \mid d`$, $`E`$ has potentially good reduction, as it has complex multiplication, and good reduction over $`K_{\mathfrak l}(E[m])`$ for $`m = 3`$ or 4 prime to $`\ell`$ [ST]. There $`\Delta' = \mu^{-12}\Delta_E`$ is a unit, so $`v_\ell(\mu) = v_\ell(\Delta_E)/12`$: $`1/4`$ at $`d \ge 7`$ and $`3/4`$ at $`d = 2`$, by $`\lvert\Delta_E\rvert = d^3`$ or $`2^9`$ of Lemma A.

In such a model, as $`\ell \nmid N_P`$, reduction is injective on $`E[N_P]`$ [AEC, VII.3.1]. So the points $`itP`$ have integral coordinates, distinct points reduce to distinct points, and none reduces into $`\tilde E[2]`$, as $`N_P`$ is odd. For $`itP \ne \pm tP`$, the chord slope has a unit denominator $`x(itP) - x(tP)`$. For $`i = 1`$, the tangent slope has denominator $`2y + a'_1 x + a'_3`$, a unit off $`\tilde E[2]`$. So every $`\lambda'`$ is $`\mathfrak l`$-integral. The terms $`\mu a'_1/2`$ of Lemma E sum to zero, as $`\sum_t \xi'_e(t) = 0`$. So $`2N_P Y_e = -\mu \sum_t \xi'_e(t) \sum_i \lambda'(itP, tP)`$ has $`v_{\mathfrak l} \ge v_{\mathfrak l}(\mu)`$.

Write $`\tilde N`$ as its constant times $`(2N_P)^{-f} \prod_e (2N_P Y_e)`$. In (61), (62), $`2^f (2p)^{-f}`$ and $`\bar\pi_{\mathfrak p}`$ are $`\ell`$-units. $`d^{-f/4}`$ is a unit off $`d`$, and at $`\ell = d`$ the product has $`v_d \ge f/4`$. At $`d = 2`$, $`\ell = 2`$, the constant is $`2^{3f/4}`$ times a unit, against $`2^{-f}`$ and $`v_2 \ge 3f/4`$ from the product. In (63), $`(2N_P)^{-f} = (2dp)^{-f}`$, and for $`\ell \nmid dp`$ every factor is an $`\ell`$-unit.

**3.** As in Theorem C or C\*, $`-\Omega_p \lambda_{e,\mathfrak p}(2\vartheta)\, \varepsilon(0, \lambda_{e,\mathfrak p})^{-1} L(\varphi_e, 1)/c_E`$ lies in $`\mathfrak D`$: it is $`L^*(T_1)`$, or $`\nu(T_1)/F(T_1)`$ with $`F(T_1)`$ a unit. By Theorem C and Proposition P, $`\varepsilon(0, \lambda_{e,\mathfrak p})`$ is a Gauss sum $`\mathcal G_e`$ times $`\lambda_{e,\mathfrak p}(p)`$, of valuation $`-1`$, and $`\prod_e \mathcal G_e = (\chi(-1)p)^{f/2}`$. So $`v(\prod_e L(\varphi_e, 1)/c_E) \ge -f/2`$, and with $`v(g) = v(\bar\pi_{\mathfrak p}) = 1`$, $`v(\bar\pi_{\mathfrak p}^{-f/2} \prod_e Y_e) \ge 0`$. The other factors of the constant are $`p`$-units. In (63) at a vanishing Euler factor, $`F(T_1)`$ is not a unit and this fails. ∎

**What is left.**

- At inert $`p`$, $`E[p]`$ lies in the formal group at $`p`$, and Lemma E gives no bound on $`v_p(\tilde N)`$. Where $`p \gt 2n`$, Theorem R of [inert-p.md](inert-p.md) gives it: there $`\prod_e V_e`$ is $`p`$-integral, so $`N`$ and $`\tilde N`$ are integers. Katz's measure does not exist there.
- In (63), $`P`$ has order $`dp`$, and its $`\sqrt{-d}`$-part lies in the formal group at $`d`$, while $`\tilde N`$ carries $`d^{-f/2}`$. Lemma L of [congruences-5.md](congruences-5.md) gives $`v_d(\tilde N) \ge 0`$: the quadratic character $`\chi_E`$ kills the pole and every power of the formal parameter below $`(d-1)/2`$.
- $`X_j`$ in (56) would need the torsion formula for $`E_{j+1}`$ of weight $`(j+1, j)`$, the non-holomorphic Eisenstein–Kronecker values, with denominators to bound. That was not done.
