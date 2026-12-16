# Proofs: the 2-adic laws

The statements are on the pages listed in the [README](../README.md#1-laws), and the notation is on [notation.md](../docs/notation.md). The scripts are in [two_adic/](two_adic), and their output is in [proofs_two_adic.txt](../results/proofs_two_adic.txt). Throughout, $`\mathfrak n = \mathfrak p_1 \cdots \mathfrak p_k`$ with $`k \ge 1`$, as at every value the laws were checked on.

| Law | New status | Rests on |
|---|---|---|
| (123), (124), (125) | proved, citing Burungale–Flach and Burungale–Tian | Theorem 1, Lemmas 5 and 6 |
| (72), (73), (103)–(107) | proved, citing Burungale–Flach and Burungale–Tian | (125), Lemma 7, [inert0.py](two_adic/inert0.py) |
| (74): $`4 \mid U`$ and $`8 \mid W`$ at every $`\mathfrak n`$; $`8 \mid U`$ and $`16 \mid W`$ where $`g`$ has no root mod two or more $`p_i`$; $`16 \mid W`$ where $`\pi_{\mathfrak n}^3 \equiv -1`$ and $`n \ne 1`$ | proved, citing Burungale–Flach | (125), Lemma 7 |
| (74), the rest | reduced to $`\rho`$ at $`n = 1`$ | Section 3 |
| (52): $`H(p)`$ is an odd integer | proved, citing Burungale–Flach and Burungale–Tian | (123), Lemma 8, [oneprime7.py](two_adic/oneprime7.py) |
| (53) at $`d = 7`$: $`U(p) \in \mathbb Z`$ and the BSD line | proved, citing Burungale–Flach and Burungale–Tian | (123), Lemma 8 |
| (58): $`W(p) \in \mathbb Z`$ | proved, citing Burungale–Flach | Theorem 1 |
| (64) at $`p \equiv 1 \pmod 4`$: $`16 \mid W(p)`$ where $`\pi_{\mathfrak p}^3 \equiv -1`$ and $`g`$ has one root | proved, citing Burungale–Flach | (125), Lemma 7 |
| (64) at $`p \equiv 1 \pmod 4`$, the rest | reduced to $`\rho`$ at one three-root prime | Section 4 |
| (55): $`n(p) \in \mathbb Z`$ | proved, citing Burungale–Flach | Theorem 1 |
| (55): $`n(p)`$ odd | proved, citing Burungale–Flach and Burungale–Tian | Theorem 1, Lemma 6, [oneprime2.py](two_adic/oneprime2.py) |
| (126) | proved, citing Burungale–Flach and Burungale–Tian, for $`k \ge 1`$; false at $`D = -1`$ with $`a = 1 + [-D \in K^{*2}]`$ | Section 6, [periods.py](two_adic/periods.py) |
| (128), (129) | proved, citing Burungale–Flach | Section 6, [periods.py](two_adic/periods.py) |
| (77)–(80), (93)–(102), (111)–(115): the floors | proved, citing Burungale–Flach | Theorem 1, (123), (124) |
| (83), (84), (85), (93)–(102): equality, for $`u`$ and $`\bar u`$ | proved, citing Burungale–Flach and Burungale–Tian | Lemma 11, [redei7.py](two_adic/redei7.py) |
| (118) at $`d = 7`$ | proved, citing Burungale–Flach | Lemma 11 |
| (111)–(115): equality, and (118) over $`\mathbb Q(\sqrt{-3})`$ | proved, citing Burungale–Flach and Burungale–Tian | Lemma 12, [redei3.py](two_adic/redei3.py) |
| (77)–(80): equality | proved, citing Burungale–Flach and Burungale–Tian | Lemma 13, [redei2.py](two_adic/redei2.py) |
| (108), (109), (120), (121) | proved, citing Burungale–Flach and Burungale–Tian | Theorem 1, Lemmas 9 and 10, [qi_selmer.py](two_adic/qi_selmer.py) |
| the rest of the scope | no route found | Section 8 |

One statement fails at an edge: the formula for $`a`$ in (126) at $`D = -1`$, Section 6.

## 1. The twists

Each law of (93)–(125) is about $`L(\varphi_u, 1)`$ for a Hecke character $`\varphi_u`$ of $`K`$ of infinity type $`\beta \mapsto \beta`$. This section shows that $`\varphi_u`$ is the character of a quadratic twist $`E_D`$ of a curve $`E`$ with CM by $`\mathcal O_K`$, and gives its local data.

| Laws | $`K`$ | $`E`$ | $`D`$ | value |
|---|---|---|---|---|
| (93)–(102), (123) | $`\mathbb Q(\sqrt{-7})`$ | 49a1 | $`uw\pi_{\mathfrak n}`$, $`w\pi_{\mathfrak n} \equiv 1 \pmod 4`$ at $`z_7`$ | $`V_u = V`$ |
| (72)–(76), (103)–(107), (125) | $`\mathbb Q(\sqrt{-d})`$, $`d = 11, 19, 43, 67, 163`$ | conductor $`d^2`$ | $`uw\pi_{\mathfrak n}`$, $`w\pi_{\mathfrak n}^3 \equiv 1 \pmod 4`$ | $`V_u = V`$ |
| (111)–(115), (124) | $`\mathbb Q(\sqrt{-3})`$ | $`y^2 = x^3 + 1`$ | $`uw\pi_{\mathfrak n}`$, $`w\pi_{\mathfrak n} \equiv 1 \pmod 4`$ | $`Y_u = 2^{2/3} V^2`$ |
| (108), (109), (120), (121) | $`\mathbb Q(i)`$ | $`y^2 = x^3 - x`$ | $`u\pi_{\mathfrak n}`$ | $`V_u = 2^{t/4} V`$ |
| (55), (77)–(80) | $`\mathbb Q(\sqrt{-2})`$ | $`y^2 = x^3 + x^2 - 3x + 1`$ | $`ux\pi_{\mathfrak n}`$, $`x \in \langle -1, \sqrt{-2} \rangle`$ | $`V_u = V/\sqrt 2`$ |

Here $`w = \pm 1`$ where $`k_3`$ is even and $`w = \pm\sqrt{-d}`$ where it is odd, $`x`$ is fixed in the proof of Lemma 1, and $`V = (N\mathfrak f\, N\mathfrak n)^{1/4} |L(\varphi_u, 1)|/(\pi |\eta(\omega_K)|^2)`$ with $`\mathfrak f\mathfrak n`$ the conductor of $`\varphi_u`$. In each row $`E_D: y^2 = D^3 h(x/D)`$ for the cubic $`h`$ of $`E`$.

**Lemma 1.** $`\varphi_u`$ is the Hecke character of $`E_D`$ over $`K`$.

*Proof.* Let $`\psi_E((\beta)) = \chi_E(\beta)\beta`$ be the character of $`E`$. At $`d = 7`$ and the inert fields $`E`$ has conductor $`d^2`$ over $`\mathbb Q`$, so $`\psi_E`$ has conductor $`\sqrt{-d}`$ and $`\chi_E`$ is the one odd quadratic character of $`\mathbb F_d^*`$, $`(\cdot/\sqrt{-d})`$. Elsewhere $`\chi_E`$ is $`\chi_0`$ or $`\varepsilon_E`$ of the law's page. The character of $`E_D`$ is $`\psi_E \chi_D`$ with $`\chi_D(\mathfrak q) = (D/\mathfrak q)`$, and for $`\beta`$ prime to $`2dD`$ Hilbert reciprocity gives

```math
\chi_D((\beta)) = \Bigl(\frac{\beta}{\mathfrak n}\Bigr) \Bigl(\frac{\beta}{\sqrt{-d}}\Bigr)^{v_{\sqrt{-d}}(D)} \prod_{v \mid 2} (D, \beta)_v .
```

Let $`\varepsilon'_u(\beta) = \prod_{v \mid 2d} (u, \beta)_v`$, an even quadratic character with $`\varepsilon'_u(\lambda) = (u/\mathfrak p)`$ at every generator of every split $`\mathfrak p`$. Write $`D = uy`$. As $`(u, \beta)_{\sqrt{-d}} = (\beta/\sqrt{-d})^{v(u)}`$, $`\psi_E\chi_D = \varphi_u`$ comes down to the following.

- $`d = 7`$. $`\varepsilon_u = \varepsilon'_u`$, as both are even and agree at all split primes. $`y \equiv 1 \pmod 4`$ in $`K_{z_7} = \mathbb Q_2`$, and in $`K_{\bar z_7}`$, $`y = N(y)/\bar y`$ with $`N(y) = 7^{[k_3 \text{ odd}]}\prod p_i \equiv 1 \pmod 4`$. A unit $`\equiv 1 \pmod 4`$ of $`\mathbb Q_2`$ pairs trivially with units, so the product over $`v \mid 2`$ is 1. The exponent $`1 + v(y) \equiv [k_3 \text{ even}]`$ of $`(\cdot/\sqrt{-7})`$ is that of (93).
- Inert fields. The same, with 2 inert: $`y \in \pi_{\mathfrak n}^{-2}(1 + 4\mathcal O)`$, which pairs trivially with units as $`K_2(\sqrt{1 + 4a})/K_2`$ is unramified. The exponent of $`\sqrt{-d}`$ in $`\pi_{\mathfrak n}^3 \bmod 4`$ is the number of $`p_i \equiv 3 \pmod 4`$, as $`N(\lambda^3) = p^3`$.
- $`\mathbb Q(\sqrt{-3})`$. Again the product over $`v \mid 2`$ is 1, so the claim is $`\varepsilon_u = \varepsilon'_u (\cdot/\sqrt{-3})^{[k_3 \text{ odd}]}`$. A quadratic character is fixed on a subgroup of odd index, here the primary classes and $`-1`$. At $`-1`$ both sides are $`(-1)^{k_3}`$. At primary $`\lambda = \psi_E(\mathfrak p)`$, $`12 \mid p + 1 - a_p`$ as $`E(\mathbb Q)_{\mathrm{tors}} = \mathbb Z/6`$ and $`E[2]`$ is rational mod $`p`$, so $`2\lambda \equiv a_p \equiv 2 \pmod{\sqrt{-3}}`$ and $`(\lambda/\sqrt{-3}) = 1`$.
- $`\mathbb Q(i)`$. Evaluate both sides at the primary generator $`\beta`$ of an odd ideal. $`(u, \beta)_{1+i} = \varepsilon_u(\beta)`$, as both are characters of the primary classes equal at primary primes. $`(\pi_{\mathfrak n}, \beta)_{1+i} = 1`$, as the Hilbert pairing is trivial on $`1 + (1+i)^3\mathcal O`$ (bridge.py checks the 16 pairs of classes); this is quadratic reciprocity in $`\mathbb Z[i]`$.
- $`\mathbb Q(\sqrt{-2})`$. $`\varphi_u/\psi_E = \varepsilon_u \varepsilon_E^{[k_3 \text{ odd}]} (\cdot/\mathfrak n)`$ is quadratic, unramified outside $`2\mathfrak n`$ and ramified at each $`\mathfrak p_i`$, so it is $`\chi_D`$ with $`D = ux\pi_{\mathfrak n}`$ for a 2-unit $`x`$. Then $`(x\pi_{\mathfrak n}, \beta)_{\sqrt{-2}} = \varepsilon_E(\beta)^{[k_3 \text{ odd}]}`$ at odd $`\beta`$, which fixes the class of $`x\pi_{\mathfrak n}`$ up to the unramified class. ∎

**Lemma 2 (local data).** At $`\mathfrak p_i`$, $`E_D`$ is minimal of type $`I_0^*`$, with conductor exponent 2, $`v(\Delta) = 6`$ and Tamagawa number $`1 + r_i`$, $`r_i`$ the number of roots of $`h`$ mod $`p_i`$. It is good at every place prime to $`2d\mathfrak n`$. At the places over 2 and $`d`$ its data depend only on the class of $`D`$ in $`K_v^*/K_v^{*2}`$.

*Proof.* $`p_i > 3`$ is prime to the conductor of $`E`$ and $`v_{\mathfrak p_i}(D) = 1`$, so $`E_D`$ is a ramified quadratic twist of a good curve there: $`I_0^*`$, minimal as $`6 < 12`$. The cubic of Tate's algorithm is $`D^{-3}`$ times $`h`$ at $`x/D`$, with $`r_i`$ roots. At other odd places $`D`$ is a unit. $`E_{Dc^2} \cong E_D`$. ∎

So $`r_i = 3`$ at $`d = 7`$, over $`\mathbb Q(\sqrt{-3})`$ and over $`\mathbb Q(i)`$, where $`E[2] \subset E(K)`$. At the inert fields $`L = K(E[2])`$ is the ray class field of $`K`$ mod 2, cyclic of degree 3, so $`r_i \in \{0, 3\}`$, and $`n`$ counts $`r_i = 3`$. At $`d = 2`$, $`h = (x - 1)(x^2 + 2x - 1)`$, so $`r_i = 3`$ at $`p_i \equiv 1`$ and $`1`$ at $`p_i \equiv 3 \pmod 8`$.

**Lemma 3 (torsion).** $`E_D(K)_{\mathrm{tors}} = E_D(K)[2]`$, of order 4 at $`d = 7`$, over $`\mathbb Q(\sqrt{-3})`$ and over $`\mathbb Q(i)`$, 2 at $`d = 2`$, and 1 at the inert fields.

*Proof.* $`E_0(K_{\mathfrak p_1})`$ is an extension of $`\mathbb F_{p_1}^+`$ by a pro-$`p_1`$ group, so $`E_D(K_{\mathfrak p_1})[2^\infty]`$ embeds in the component group of $`I_0^*`$, which is killed by 2. So there is no point of order 4. Let $`P \in E_D(K)`$ have odd prime order $`\ell`$. Frobenius at $`\mathfrak q \nmid \ell\mathfrak f\mathfrak n`$ acts on $`E_D[\ell^\infty]`$ as $`\varphi_u(\mathfrak q)`$, so $`\varphi_u(\mathfrak a) \equiv 1`$ mod a prime $`\mathfrak l \mid \ell`$ for every $`\mathfrak a`$ prime to $`\ell\mathfrak f\mathfrak n`$. Take $`\mathfrak a = (m)`$ for an integer $`m \equiv 1 \pmod{24d}`$, so that the characters mod $`\mathfrak f`$ are 1 at $`m`$ and $`\varphi_u((m)) = (m/\mathfrak n)\, m`$. If some $`p_i \ne \ell`$, choose also $`m \equiv 1 \pmod \ell`$ and $`\prod (m/p_i) = -1`$: then $`-1 \equiv 1 \pmod{\mathfrak l}`$, which is false. If $`k = 1`$ and $`\ell = p_1`$, choose $`m`$ a primitive root mod $`p_1`$: then $`-m \equiv 1 \pmod{p_1}`$, false as $`p_1 > 3`$. ∎

**Lemma 4 (period).** For $`E'/K`$ with CM by $`\mathcal O_K`$ and minimal discriminant $`\Delta`$, the covolume of its Néron period lattice over that of $`\mathcal O_K`$ is $`\Omega(E') = 4\pi^2 |\eta(\omega_K)|^4 / N(\Delta)^{1/12}`$.

*Proof.* As $`K`$ has class number 1 the lattice is $`z\mathcal O_K`$. The discriminant of a model is that of the period lattice of its differential, $`\Delta = (2\pi/z)^{12}\eta(\omega_K)^{24}`$. So $`|z|^2 = 4\pi^2|\eta(\omega_K)|^4/|\Delta|^{1/6}`$, and $`|\Delta|^2 = N(\Delta)`$. ∎

## 2. The BSD formula

[Burungale and Flach](https://arxiv.org/abs/2206.09874), Corollary 1 and the remark after it: an $`E'/K`$ with CM by $`\mathcal O_K`$ and $`L(E'/K, 1) \ne 0`$ has $`E'(K)`$ and Ш finite, and $`L(E'/K, 1)/\Omega(E') = |Ш| \prod_v c_v / |E'(K)|^2`$. The proof is uniform in the prime, 2 included.

[Burungale and Tian](https://arxiv.org/abs/2506.03465), Theorem 1.1: for $`E'`$ over an imaginary quadratic $`K`$ with CM by an order of $`K`$, and any prime $`p`$, $`\mathrm{corank}\, \mathrm{Sel}_{p^\infty}(E'/K) = 0`$ implies $`L(E'/K, 1) \ne 0`$.

**Theorem 1.** Where $`L(\varphi_u, 1) \ne 0`$,

```math
V^2 = 4 \prod_v N(v)^{f_v/4 - \delta_v/12} \cdot \frac{|Ш(E_D/K)| \prod_v c_v}{|E_D(K)_{\mathrm{tors}}|^2}
```

with $`f_v`$, $`\delta_v`$, $`c_v`$ the conductor exponent, minimal discriminant valuation and Tamagawa number of $`E_D`$ at $`v`$. Only the places over 2 and $`d`$ and the $`\mathfrak p_i`$ contribute, the $`\mathfrak p_i`$ by $`c = 1 + r_i`$ alone.

*Proof.* By Lemma 1, $`L(E_D/K, s) = L(\varphi_u, s) L(\bar\varphi_u, s)`$, so $`L(E_D/K, 1) = |L(\varphi_u, 1)|^2`$ and the conductor of $`E_D/K`$ is the square of that of $`\varphi_u`$. Put Lemma 4 into the formula of Burungale and Flach. At $`\mathfrak p_i`$, $`f/4 - \delta/12 = 0`$ by Lemma 2. ∎

By Lemma 2 the factor at $`v \mid 2d`$ is a function of the class of $`D`$ there. [bridge.py](two_adic/bridge.py) runs PARI's Tate algorithm on $`E_D`$ over every class $`D = uy`$ that Lemma 1 allows, for every unit and parity, and finds one constant for each. With Lemmas 2 and 3:

| Laws | where $`L \ne 0`$ | cases |
|---|---|---|
| (123) | $`v_2(V_u) = k + f_u + \tfrac12 v_2\lvert Ш\rvert`$, $`f_u`$ of the table of (123) | 16 units, 2 parities, 8 classes |
| (125) | $`v_2(V_u) = 1 + a + [k_3 \equiv b] + n + \tfrac12 v_2\lvert Ш\rvert`$ | 5 fields, 8 units, 2 parities, 4 classes |
| (124) | $`v_2(Y_u) = 2k + f_u + v_2\lvert Ш\rvert`$, $`f_u`$ of (124) | 8 units, 2 parities, 4 classes |
| (120), (121) | $`v_2(V_u) = k + f_u + \tfrac12 v_2\lvert Ш\rvert`$, $`f_u`$ of (121) | 4 units, 2 parities, 2 classes |
| (77)–(80) | $`v_2(V_u) = k_1 + \lfloor k_3/2 \rfloor + \delta_u + \tfrac12 v_2\lvert Ш\rvert`$, $`\delta_u`$ the shift of each line | 4 units, 2 parities, 2 classes |

At $`\sqrt{-d}`$, $`f_v/4 - \delta_v/12 = 0`$ in every class met, and every $`c_v`$ is a power of 2 but $`c_2 = 3`$ at some classes over $`\mathbb Q(\sqrt{-3})`$, where the value $`Y_u`$ is linear in $`V^2`$. So each value is an integer where $`L \ne 0`$, as $`|Ш|`$ is a square. With $`k = 1`$ this gives $`W(p) \in \mathbb Z`$ in (58) and $`n(p) \in \mathbb Z`$ in (55), the latter with $`n(p)^2 = |Ш|`$.

**Lemma 5 (Ш and Selmer).** Let $`L(\varphi_u, 1) \ne 0`$, $`t = \dim E_D(K)[2]`$, and $`\dim \mathrm{Sel}_2(E_D/K) = t + 2\rho`$. Then $`v_2|Ш| \ge 2\rho`$, and $`v_2|Ш| = 0`$ exactly where $`\rho = 0`$.

*Proof.* $`E_D(K)`$ is finite, so $`\dim E_D(K)/2 = t`$ and $`\dim Ш[2] = 2\rho`$. The Cassels–Tate pairing on the finite Ш is alternating, so $`Ш[2^\infty] \cong M \times M`$ with $`\dim M[2] = \rho`$, and $`v_2|Ш| = 2 v_2|M| \ge 2\rho`$. ∎

**Lemma 6.** If $`\dim \mathrm{Sel}_2(E_D/K) = \dim E_D(K)[2]`$, then $`L(\varphi_u, 1) \ne 0`$.

*Proof.* $`E_D(K)/2 \subset \mathrm{Sel}_2`$ has dimension at least the rank plus $`\dim E_D(K)[2]`$, so the rank is 0 and $`Ш[2] = 0`$. Then $`\mathrm{Sel}_{2^\infty}(E_D/K) = 0`$, and Burungale–Tian gives $`L(E_D/K, 1) \ne 0`$. ∎

## 3. The Selmer-group laws

**(123), (124), (125).** They are stated with $`\rho`$ of Lemma 5, with $`t = 2`$ at $`d = 7`$ and over $`\mathbb Q(\sqrt{-3})`$, and $`t = 0`$ at the inert fields. Where $`L = 0`$ the value is 0, and $`\rho \ge 1`$ by Lemma 6. Where $`L \ne 0`$, Theorem 1 and Lemma 5 give $`v_2 \ge`$ floor $`+ \rho`$, with $`2\rho`$ for $`Y_u`$, and equality with the floor exactly at $`\rho = 0`$. That is each law, at every unit and parity. ∎

**(72), (73), (103)–(107).** By (125), $`v_2(V_u) \ge c + n`$ with $`c = 1 + a + [k_3 \equiv b]`$, and $`v_2(V_u) = c`$ exactly where $`n = 0`$ and $`\rho = 0`$. It remains to show that at $`n = 0`$, $`\rho = 0`$ exactly where the rule of the table holds.

**Lemma 7.** At $`n = 0`$, $`\dim \mathrm{Sel}_2(E_D/K)`$ depends only on $`u`$, $`k_3 \bmod 2`$, $`\sigma`$ and the class of $`y = w\pi_{\mathfrak n}`$ at 2, which is $`1`$ or $`1 + 4\omega`$.

*Proof.* As in [heegner35.py](../laws/heegner35.py), $`\mathrm{Sel}_2`$ is the group of S-units $`\alpha`$ of $`L`$ mod squares with $`N_{L/K}(\alpha)`$ a square, in the local images. At $`n = 0`$ each $`\mathfrak p_i`$ is inert in $`L`$, with prime $`\lambda_i\mathcal O_L`$ of degree 3. The norm condition makes $`v(\alpha)`$ even there, so $`\lambda_i`$ drops out. A unit of the unramified cubic extension of $`K_{\mathfrak p_i}`$ is a square exactly where its norm is, so the condition at $`\mathfrak p_i`$ holds. What is left is the $`\{2, \sqrt{-d}\}`$-units of $`L`$, which do not depend on $`\mathfrak n`$, and the local images at 2 and $`\sqrt{-d}`$, which depend only on the classes of $`D = uy`$ there (Lemma 2). At $`\sqrt{-d}`$, $`y = \sigma\sqrt{-d}^{\,v}\pi_{\mathfrak n}`$ with $`v = [k_3 \text{ odd}]`$, and $`(\sigma\pi_{\mathfrak n}/\sqrt{-d}) = \sigma`$ as $`(\lambda_i/\sqrt{-d}) = 1`$. At 2, $`y \in \pi_{\mathfrak n}^{-2}(1 + 4\mathcal O)`$. ∎

[inert0.py](two_adic/inert0.py) builds $`\mathrm{Sel}_2`$ with the local images of heegner35.py at all 320 cases: five fields, 8 units, 2 parities, 2 signs $`\sigma`$ and 2 classes at 2. Each image is found by a search for points and has the order of $`E_D(K_v)/2`$, 4 at both places, so it is the whole image. At every case, $`\rho = 0`$ exactly where the table's rule holds, at both classes at 2, and $`\rho \ge 1`$ at every case of the 24 classes the table leaves out. In (73), $`\pi_{\mathfrak n}^3 \equiv \sigma(-d)^{k_3/2} \equiv \sigma \pmod 4`$. ∎

**(74).** At $`d = 43, 163`$ and $`u = 1`$, $`c = 1`$ for $`U`$ and $`c = 2`$ for $`W`$. inert0.py gives $`\rho \ge 1`$ at every case at $`n = 0`$, and $`\rho = 2`$ at $`k_3`$ even with $`\sigma = -1`$. With (125):

- $`v_2(U) \ge 2`$ and $`v_2(W) \ge 3`$ at every $`\mathfrak n`$.
- $`g`$ of (64) has 0 or 4 roots mod $`p_i`$ exactly where $`h`$ has three, so no root mod two or more $`p_i`$ gives $`n \ge 2`$: $`8 \mid U`$ and $`16 \mid W`$.
- $`\pi_{\mathfrak n}^3 \equiv -1`$ is $`\sigma = -1`$, which gives $`16 \mid W`$ at $`n = 0`$, and $`n \ge 2`$ gives it too. ∎

The rest of (74) needs $`\rho`$ at $`n = 1`$.

## 4. One prime

**Lemma 8.** At $`d = 7`$ and $`k = 1`$, $`\dim \mathrm{Sel}_2(E_D/K)`$ depends only on $`u`$ and the classes of $`\lambda`$ in $`\mathbb Q_2^*/\mathbb Q_2^{*2}`$ at $`z_7`$ and $`\bar z_7`$.

*Proof.* In the descent of [heegner33.py](../laws/heegner33.py), the local images at $`z_7`$, $`\bar z_7`$ and $`\sqrt{-7}`$ depend on the class of $`D`$ there, and $`w`$ on $`\lambda \bmod 4`$. Every other entry is a Legendre symbol at $`\mathfrak p`$ of one of $`-1, z_7, \bar z_7, \sqrt{-7}, 7, -\sqrt{-7}\,e_2, uwe_2`$. These are $`\{z_7, \bar z_7, \sqrt{-7}\}`$-units, as $`N(e_2) = 112`$. By Hilbert reciprocity $`(x/\mathfrak p) = \prod_v (x, \lambda)_v`$ over $`v = z_7, \bar z_7, \sqrt{-7}`$, and the class of $`\lambda`$ at $`\sqrt{-7}`$ is fixed by $`(\lambda/\sqrt{-7}) = 1`$. ∎

[oneprime7.py](two_adic/oneprime7.py) finds a prime in each of the 16 classes and prints $`\rho`$ there for all 16 units. As a control, the 16 values agree at the first 20 primes of each class, 320 primes in all.

**(52) and (53) at $`d = 7`$.** Here $`p \equiv 3 \pmod 4`$, $`u = 1`$ and $`k_3 = 1`$, so $`\varphi = \varphi_1`$ and $`U(p) = V_1(\mathfrak p)`$. $`H(p) = U(p)`$, as $`\Omega = 7^{1/4}|\eta(z_7)|^2`$ by the Chowla–Selberg formula, which bridge.py checks to 38 digits. oneprime7.py gives $`\rho = 0`$ at all 8 classes with $`p \equiv 3 \pmod 4`$. So $`L(\varphi, 1) \ne 0`$ by Lemma 6, and Theorem 1 with $`f_1 = -1`$, $`c_{\mathfrak p} = 4`$ and torsion of order 4 gives $`U(p)^2 = |Ш(E_D/K)|`$, odd by Lemma 5. $`E_D`$ is good at 2 and $`\sqrt{-7}`$, so $`D`$ is the $`\gamma`$ of (53), and this is its BSD line $`U(p)^2 = 4t_{\mathfrak p}|Ш|/|E_\gamma(K)_{\mathrm{tors}}|^2`$. ∎

**(55).** $`n(p) = V_1(\mathfrak p)`$ at $`k_1 = 0`$, $`k_3 = 1`$, and $`n(p)^2 = |Ш|`$ by Theorem 1. So $`n(p)`$ is odd exactly where $`\mathrm{Sel}_2(E_D/K) = E_D(K)[2]`$, and then $`L \ne 0`$ by Lemma 6.

After $`x \mapsto x + D`$, $`E_D: y^2 = x(x^2 + 4Dx + 2D^2)`$, with one rational point $`T = (0, 0)`$ of order 2, as $`\sqrt 2 \notin K`$. Let $`\varphi: E_D \to E'`$, $`E': Y^2 = X(X^2 - 8DX + 8D^2)`$, be the 2-isogeny with kernel $`T`$. The maps $`x`$ and $`X`$ mod squares compute $`E_D/\hat\varphi E'`$ and $`E'/\varphi E_D`$, with $`T \mapsto 2D^2 \equiv -1`$ and $`T' \mapsto 8D^2 \equiv -1`$, as $`-2`$ is a square. At each place the two local images have orders of product $`|E_D(K_v)/2| \cdot [E'(K_v)[\hat\varphi] : \varphi E_D(K_v)[2]]`$, which is $`8 \cdot 2`$ at $`\sqrt{-2}`$ and $`2 \cdot 2`$ at odd places.

- At $`\mathfrak p`$ both images contain $`-1`$, a non-square unit as $`p \equiv 3 \pmod 8`$, so both are $`\{1, -1\}`$, and $`\lambda`$ drops out.
- At $`\sqrt{-2}`$, [oneprime2.py](two_adic/oneprime2.py) finds both images by a search for points, at all four classes of $`D = \pm\sqrt{-2}\,(A + B\sqrt{-2})`$ with $`A`$, $`B`$ odd, and checks that their orders multiply to 16, so they are the whole images.

Both isogeny Selmer groups then lie in $`\langle -1, \sqrt{-2} \rangle`$, and the script finds each is $`\langle -1 \rangle`$. The exact sequence $`0 \to E'(K)[\hat\varphi]/\varphi(E_D(K)[2]) \to \mathrm{Sel}^{\varphi} \to \mathrm{Sel}_2(E_D/K) \to \mathrm{Sel}^{\hat\varphi}`$ gives $`\dim \mathrm{Sel}_2 \le 1 - 1 + 1`$. So $`\mathrm{Sel}_2(E_D/K) = E_D(K)[2]`$ and $`n(p)`$ is odd at every $`p \equiv 3 \pmod 8`$. ∎

**(64) at $`p \equiv 1 \pmod 4`$.** $`W(p) = V_1(\mathfrak p)`$ at $`k_3 = 0`$, with $`c = 2`$. Where $`g`$ has one root, $`h`$ has none, $`n = 0`$, and inert0.py gives $`\rho = 2`$ at $`\sigma = -1`$: $`16 \mid W`$. Where $`g`$ has 0 or 4 roots, $`n = 1`$ and $`v_2(W) = 3 + \tfrac12 v_2|Ш|`$, so the rest of the line is: $`\rho = 0`$ exactly where $`g`$ has no root and $`\pi_{\mathfrak p}^3 \equiv 1 \pmod 4`$. That is Theorem A of [cm-twists-mod-8](https://github.com/nmoinvaz/cm-twists-mod-8) for $`D = \pm\lambda`$ in place of $`\pm\sqrt{-d}\,\lambda`$. Its descent then has the three primes of $`L`$ over $`\sqrt{-d}`$ in its support, and its reciprocity step needs Hilbert symbols there too. It was not built here.

## 5. The Selmer matrix over Q(i)

**Lemma 9 (over $`\mathbb Q(i)`$).** Let $`\sigma' = \dim \mathrm{Sel}_{1+i}(E_D/K)`$, for the endomorphism $`1 + i`$.

1. Where $`L(\varphi_u, 1) \ne 0`$, $`v_2|Ш| \ge 2\lfloor \sigma'/2 \rfloor`$, and $`v_2|Ш| = 0`$ exactly where $`\sigma' = 1`$.
2. If $`\sigma' = 1`$, then $`L(\varphi_u, 1) \ne 0`$.

*Proof.* $`2 = -i(1+i)^2`$, so $`Ш[2^\infty] = Ш[(1+i)^\infty]`$. (1) $`E_D(K) = E_D[2] \cong \mathcal O/(1+i)^2`$ by Lemma 3, so $`E_D(K)/(1+i)`$ has dimension 1 and $`\dim Ш[1+i] = \sigma' - 1 =: m`$. $`\mathbb Z_2[i]`$ is a discrete valuation ring, so $`Ш[(1+i)^\infty] \cong \bigoplus_{j \le m} \mathcal O/(1+i)^{a_j}`$ with $`a_j \ge 1`$, of order $`2^{\sum a_j}`$, a square. So $`\sum a_j`$ is even and at least $`m`$, hence at least $`2\lfloor \sigma'/2 \rfloor`$. (2) $`E_D(K)/(1+i) \subset \mathrm{Sel}_{1+i}`$ forces rank 0 and $`Ш[1+i] = 0`$, so $`\mathrm{Sel}_{2^\infty} = 0`$ and Burungale–Tian applies. ∎

With Theorem 1, (121) holds with $`\sigma'`$ in place of $`\sigma`$, and $`v_2(V_u) = k + f_u`$ exactly where $`\sigma' = 1`$, which is (120). The linear algebra of the page then gives (108) and (109). $`L\mathbf 1 = 0`$, so at $`u \ne 1`$, $`s = (L + \mathrm{diag}\, s)\mathbf 1`$ is in the column space and $`\sigma = 1 \iff \det(L + \mathrm{diag}\, s) = 1`$. At $`u = 1`$, $`k_5`$ odd, $`L`$ is symmetric by quadratic reciprocity in $`\mathbb Z[i]`$, so its columns lie in $`\mathbf 1^\perp`$, which does not contain $`m`$, and $`\sigma = 1 \iff \mathrm{rank}\, L = k - 1`$. So all four laws follow from Lemma 10, which the page checked at 123,668 values with [heegner31.py](../laws/heegner31.py).

**Lemma 10.** $`\mathrm{Sel}_{1+i}(E_D/K) \cong \ker S_u`$, so $`\sigma' = \sigma`$.

*Proof.* $`E_D: y^2 = x(x^2 - D^2)`$ is 2-isogenous to $`y^2 = x(x^2 + 4D^2)`$, its twist by $`2i = (1+i)^2`$, so the isogeny is $`1 + i`$ up to an automorphism, and $`P \mapsto x(P)`$ maps $`E_D(K_v)/(1+i)`$ into $`K_v^*/K_v^{*2}`$, with $`(0, 0) \mapsto -D^2 \equiv 1`$. $`\mathrm{Sel}_{1+i}`$ lies in $`K(S, 2) = \langle i, 1 + i, \lambda_1, \ldots, \lambda_k \rangle`$, as $`-1`$ is a square. Write $`d = i^a(1+i)^b\prod \lambda_j^{x_j}`$.

- At $`\mathfrak p_j`$ the image has the order 2 of $`E_D(K_v)[1+i]`$, as $`p_j`$ is odd, and contains $`x(D, 0) = D`$, so it is $`\{1, D\}`$. That gives the row $`((L + \mathrm{diag}\, s)x)_j + a m_j + b\alpha'_j = 0`$, $`\alpha'_j = [((1+i)/\mathfrak p_j) = -1]`$. As $`L`$ is symmetric with zero row sums, the rows sum to $`s \cdot x + a\chi_i(\pi_{\mathfrak n}) + b\chi_{1+i}(\pi_{\mathfrak n})`$, with $`\chi_e(z) = [(e, z)_{1+i} = -1]`$.
- At $`1 + i`$ the image $`I`$ has order $`2 \cdot |1 + i|^{-1} = 4`$ and depends on the class of $`D`$. $`d \in I`$ exactly where $`(d, e)_{1+i} = 1`$ for all $`e \in I^\perp`$. As $`\lambda_j \equiv 1 \pmod{(1+i)^3}`$, $`(\lambda_j, e)`$ is a character of the class of $`\lambda_j`$ in $`C = (1 + (1+i)^3\mathcal O)/\square`$, of order 4. It equals $`(\lambda_j, e')`$ for one 2-unit $`e' \in \{1, i, 1 + i, 1 - i\}`$, and $`(\lambda_j, e') = (e'/\mathfrak p_j)`$ by reciprocity. So $`e`$ gives the Legendre column of $`e'`$ against $`x`$, plus a form in $`(a, b)`$.

[qi_selmer.py](two_adic/qi_selmer.py) finds $`I`$ by a search for points at each of the 16 cases of $`u`$ and the class of $`\pi_{\mathfrak n}`$ in $`C`$, and finds:

- every $`e'`$ is 1 or $`u`$, or $`i`$ at $`u = 1`$;
- the forms in $`(a, b)`$ left from $`e' = 1`$, and from $`e' = u`$ after taking off the sum of the rows at the $`\mathfrak p_j`$, cut $`(a, b)`$ to the line of the unit of $`S_u`$: $`u`$ at $`u \ne 1`$, $`i`$ at $`u = 1`$ with $`k_5`$ even, and 0 at $`u = 1`$ with $`k_5`$ odd;
- $`e' = i`$ occurs at $`u = 1`$ exactly where $`k_5`$ is even, with the row $`m \cdot x + c\,\chi_{1-i}(\pi_{\mathfrak n})`$ at $`d = i^c\prod\lambda_j^{x_j}`$, and $`\chi_{1-i}(\pi_{\mathfrak n}) = \sum_i \alpha_i`$.

With $`(a, b) = c`$ times the unit, the rows at the $`\mathfrak p_j`$ are those of $`(L + \mathrm{diag}\, s \mid s)`$ or $`(L \mid m)`$, and with the last row at $`u = 1`$, $`k_5`$ even, the system is $`S_u`$. At $`u = 1`$, $`k_5`$ odd, the kernel of $`(L \mid m)`$ has $`c = 0`$, as its rows sum to $`c \sum_i m_i = c`$, so it matches $`c = 0`$. ∎



## 6. Quartic and sextic twists

**(126).** $`E_D: y^2 = x^3 + Dx`$ over $`K = \mathbb Q(i)`$ has CM by $`\mathcal O_K`$, and $`\psi_D`$ is its character (Ireland and Rosen, Chapter 18, Theorem 5), so $`L(E_D/K, 1) = |L(\psi_D, 1)|^2`$. Over $`\mathbb C`$, $`(x, y) \mapsto (\mu^2 x, \mu^3 y)`$ with $`\mu^4 = -D`$ takes $`E_{-1}`$ to $`E_D`$ and pulls $`dx/2y`$ back to $`\mu^{-1} dx/2y`$. The model is minimal at each $`\pi_j`$, as $`v(\Delta) = 3e_j < 12`$. A minimal model at $`1 + i`$ is $`x = u^2x' + r`$ with $`v_{1+i}(u) = k`$, and its differential is $`u\, dx/2y`$. So the Néron lattice is $`u\mu^{-1}\Lambda_{-1}`$, and Lemma 4's $`\Omega(E_D)`$ is $`2^k |D|^{-1/2}\, \Omega(E_{-1})`$.

[periods.py](two_adic/periods.py) gives $`\Omega(E_{-1}) = \Omega^2`$. The lattice $`\Lambda_{-1}`$ is an $`\mathcal O_K`$-module, so it is $`z\mathcal O_K`$, and it contains $`\Omega`$. So $`\Omega(E_{-1})/\Omega^2 = 1/N(\Omega/z)`$, the reciprocal of an integer, which a value within $`10^{-55}`$ of 1 fixes. By Burungale–Flach, where $`L \ne 0`$,

```math
|V_D|^2 = |D|^{1/2}\, \frac{L(E_D/K, 1)}{\Omega^2} = 2^k\, \frac{|Ш| \prod_v c_v}{|E_D(K)_{\mathrm{tors}}|^2}.
```

At $`\pi_j`$, $`c = 2^{t_j}`$ by Tate's algorithm: types III, I0* and III* at $`e_j = 1, 2, 3`$, and at I0* $`c = 1 + \#\{T : T^3 + (D/\pi_j^2)T = 0\}`$, with $`-1 = i^2`$ a square. periods.py checks this at $`\pi = -3`$, of residue characteristic 3, at every class of $`D/\pi^e`$, which decides $`c`$ as $`E_D \cong E_{D\mu^4}`$. So $`v = f + v_2|Ш|`$, with $`2^a = |E_D(K)[2^\infty]|`$.

That $`a`$ is $`1 + [-D \in K^{*2}]`$ wherever $`k \ge 1`$. A point $`P`$ with $`2P = (0, 0)`$ has $`x(P)^2 = D`$ and $`y(P)^2 = 2x(P)^3`$, so $`D \in -K^{*4}`$. A point with $`2P = (x_0, 0)`$, $`x_0^2 = -D`$, needs $`x_0`$ and $`2x_0`$ to be squares, and 2 is not a square in $`K`$. Both fail once some $`e_j \in \{1, 2, 3\}`$.

As in Lemma 9, with one change: $`E_D(K)[2^\infty]`$ is a finite submodule of $`E_D[(1+i)^\infty] \cong K_{1+i}/\mathcal O_{1+i}`$, so it is $`\mathcal O/(1+i)^a`$, with $`a \ge 1`$ by $`(0, 0)`$. So $`\dim Ш[1+i] = \sigma - 1`$, $`Ш[2^\infty] \cong \bigoplus_{j < \sigma} \mathcal O/(1+i)^{a_j}`$, and $`\sum a_j`$ is even and at least $`\sigma - 1`$. That gives $`v \ge f + 2\lfloor \sigma/2 \rfloor`$, $`v \equiv f \pmod 2`$, and $`v = f \iff \sigma = 1`$ where $`L \ne 0`$. Where $`\sigma = 1`$, $`L \ne 0`$ by Lemma 9 (2), whose proof holds for every $`D`$. ∎

At $`D = -1`$, with no $`\pi_j`$, the formula for $`a`$ fails: $`E_{-1}(K)_{\mathrm{tors}} = \mathbb Z/4 \times \mathbb Z/2`$, $`|V_{-1}|^2 = 1/16`$ and $`c = 4`$, so $`v = -4`$. With $`a = 3`$ from the torsion, $`f = -4`$ and (126) holds. With $`a = 1 + [-D \in K^{*2}] = 2`$, $`f = -2 > v`$. The data of [heegner36.py](../laws/heegner36.py) has at least one prime, so it never meets $`D = -1`$.

**(128), (129).** $`E_D: y^2 = x^3 + D`$ over $`\mathbb Q(\sqrt{-3})`$, and the same steps with $`\mu^6 = D`$ and the lattice $`\Lambda_1`$ of $`y^2 = x^3 + 1`$ give $`\Omega(E_D) = N(u)\, |D|^{-1/3}\, \Omega(E_1)`$. periods.py gives $`\Omega(E_1) = \Omega^2/3`$. The model is minimal at each $`\pi_j`$, as $`v(\Delta) = 2e_j < 12`$. So, where $`L \ne 0`$,

```math
|V_D|^2 = \frac{N(u)}{3} \cdot \frac{|Ш| \prod_v c_v}{T^2}, \qquad v_3 = f_3 + v_3|Ш|, \qquad v_2 = f_2 + v_2|Ш|.
```

$`|Ш|`$ is a square, which gives both laws. ∎

As a control of both constants, periods.py finds $`|Ш|`$ from these formulas and PARI's $`L(E_D/K, 1)`$ at 49 sample $`D`$, scalings $`N(u) \in \{1, 2, 3, 4, 12\}`$ among them. Each is a square integer, 0 at the 15 zeros.

## 7. The Rédei matrices

Here $`E_D: y^2 = x(x - De_2)(x - De_3)`$ with $`e_2 = -10 - z_7`$ and $`e_3 = \bar e_2 = -11 + z_7`$, and $`D = uw\pi_{\mathfrak n}`$ as in [heegner33.py](../laws/heegner33.py), so $`k_3 \equiv \sum m_i`$. [redei7.py](two_adic/redei7.py) checks on the lattice that $`z_7`$ kills $`(De_3, 0)`$ and $`\bar z_7`$ kills $`(De_2, 0)`$.

**Lemma 11.** For $`u`$ and $`k_3`$ of a line of (93)–(102), or of its conjugate, or $`u = 1`$ in (83) and (84), $`\dim \mathrm{Sel}_2(E_D/K) = 2 + 2\,\mathrm{corank}\, R`$. So $`\rho = \mathrm{corank}\, R`$, with $`\mathrm{corank}\, R = k + q - \delta - \mathrm{rank}\, R`$, and $`\mathrm{corank}\, M`$ in (83) and (84).

*Proof.* $`E[2] = E[z_7] \oplus E[\bar z_7]`$ and $`E/2E = E/z_7E \oplus E/\bar z_7E`$ for $`\mathcal O`$-modules, so $`\mathrm{Sel}_2 = \mathrm{Sel}_{z_7} \oplus \mathrm{Sel}_{\bar z_7}`$. The Kummer map of $`z_7`$ is $`x - De_2`$ mod squares, and that of $`\bar z_7`$ is $`x - De_3`$. They send the other 2-torsion point to $`\delta = \pm D\sqrt{-7}`$.

Write an element as $`\varepsilon \prod \mu_j^{x_j}`$ with $`\mu_j = (-1)^{t_j}\lambda_j`$ and $`\varepsilon \in \langle -1, z_7, \bar z_7, \sqrt{-7} \rangle`$. Its conditions form a square matrix of size $`k + 4`$.

- At $`\mathfrak p_i`$ the image is $`\langle \delta \rangle`$, as $`\delta`$ has odd valuation and the image has order 2. The row is $`\sum_{j \ne i} R_{ij}(x_j + x_i) + s_i x_i + (\varepsilon/\mathfrak p_i) = 0`$, with $`R_{ij} = [(\mu_j/\mathfrak p_i) = -1]`$ and $`s_i`$ the symbol of $`(-1)^{\sum t_j} uw\kappa`$, $`\kappa = \pm\sqrt{-7}`$.
- By Hilbert reciprocity with the $`\lambda_i`$, $`(-1/\mathfrak p_i)`$, $`(z_7/\mathfrak p_i)`$, $`(\bar z_7/\mathfrak p_i)`$ and $`(\sqrt{-7}/\mathfrak p_i)`$ are $`(-1)^x`$ with $`x = m_i = a_i + a'_i`$, $`\ell_i = a_i + b_i + a'_i`$, $`\ell'_i = a_i + a'_i + b'_i`$ and $`a_i`$. The same gives $`c_{ij} + c_{ji} = a_ia_j + a'_ia'_j`$.
- At $`z_7`$, $`\bar z_7`$ and $`\sqrt{-7}`$ the images have orders 4, 2, 2 for $`z_7`$ and 2, 4, 2 for $`\bar z_7`$, by [Schaefer](https://arxiv.org/abs/1507.08324), Lemma 3.8: $`|E(K_v)/\varphi E(K_v)| = |E(K_v)[\varphi]|\, |\varphi'(0)|_v^{-1}`$ for an endomorphism $`\varphi`$. redei7.py finds them by the point search of heegner33.py, at every class of $`D`$, and checks these orders. A row per vector of the annihilator gives 4 rows, whose entries on $`x`$ are $`a + t`$, $`b`$, $`a' + t`$, $`b'`$ or $`t`$, since $`\lambda_j`$ is a square at $`\sqrt{-7}`$.

So both this matrix and the page's $`R`$ are a core $`A`$ on the $`\mathfrak p_i`$, with $`A_{ij} = c_{ij} + m_it_j`$ and row sums $`s`$, and a border. The border's columns on the $`\mathfrak p_i`$ and its rows on the $`x_j`$ lie in the span of $`a, b, a', b'`$, and its corner is a function of the classes of $`D`$ at $`z_7`$, $`\bar z_7`$, $`\sqrt{-7}`$. Those classes are functions of $`u`$ and the sums $`\sum a, \sum b, \sum a', \sum b'`$ mod 2. Of $`A`$ the reduction below uses only $`A\mathbf 1 = s`$ and

```math
\mathbf 1^{\mathsf T} A = \bigl(\textstyle\sum a + 1\bigr)\, a + \bigl(\textstyle\sum a' + 1\bigr)\, a' + \bigl(\textstyle\sum m\bigr)\, t + \bigl(\textstyle\sum t\bigr)\, m + s,
```

which is $`c_{ij} + c_{ji} = a_ia_j + a'_ia'_j`$. The moves are border row and column operations; adding all $`\mathfrak p`$-rows to a border row, or all $`x`$-columns to a border column; deleting a corner pivot whose row is 0 on the $`x_j`$ or whose column is 0 on the $`\mathfrak p_i`$; and deleting a zero column. Only the last changes the corank, by 1.

For each line, conjugate and class of the four sums, the script takes $`t`$ of the line and the Selmer group whose $`s`$ equals the page's $`s + \sum_b x_b`$. That is $`\mathrm{Sel}_{z_7}`$ or $`\mathrm{Sel}_{\bar z_7}`$, by the class. It reduces both matrices until no move applies, and finds the results equal up to the moves, with one more zero column on the Selmer side where $`\delta = 0`$. This holds in all 160 cases, so $`\dim \mathrm{Sel} - 1 = \mathrm{corank}\, R`$ for every $`k`$.

$`\dim \mathrm{Sel}_{z_7} = \dim \mathrm{Sel}_{\bar z_7}`$, as Cassels' formula predicts, since the local factors $`|z_7|_v^{-1}`$ at $`z_7`$ and $`1/2`$ at $`\infty`$ cancel. The script proves it the same way as above: the transpose of the $`\bar z_7`$ matrix with $`t = a'`$ has the core of the $`z_7`$ matrix with $`t = a`$, and the two reduce to equal forms in all 320 cases. ∎

As controls, redei7.py checks every step against heegner33.py's full 2-descent at 360 $`\mathfrak n`$ with $`k`$ up to 4, 4,348 cases, and both matrices at 9,600 random bits and symbols with $`k`$ up to 7. Toggling $`s`$ by $`m`$ or dropping the last border breaks the formal match in every case.

With Theorem 1 and Lemmas 5 and 6, Lemma 11 proves the equality of (83), (84) and (93)–(102), for $`u`$ and $`\bar u`$. Where $`L \ne 0`$, $`v_2(V_u) = k + f + \tfrac12 v_2|Ш| \ge k + f + \rho`$, which is (118) at $`d = 7`$ and (85).

**Lemma 12 (over $`\mathbb Q(\sqrt{-3})`$).** For each line of (111)–(115), $`\dim_{\mathbb F_4} \mathrm{Sel}_2(E_D/K) = 1 + \mathrm{corank}\, M`$, with $`\hat M`$ for $`M`$ where there is a border. So $`\rho = \mathrm{corank}\, M`$.

*Proof.* $`E_D: y^2 = x^3 + D^3`$ with $`D = uw\pi_{\mathfrak n}`$ as in [heegner34.py](../laws/heegner34.py), and 2-torsion $`e_i = -D\zeta^{i-1}`$, $`\zeta = \omega^2`$. The automorphism $`(x, y) \mapsto (\zeta x, y)`$ acts on $`(x - e_1, x - e_2)`$ mod squares by $`(X_1, X_2) \mapsto (X_1X_2, X_1)`$. So $`X_2 + wX_1`$, with $`w^2 = w + 1`$ in $`\mathbb F_4`$, makes $`\mathrm{Sel}_2`$ and every local image $`\mathbb F_4`$-subspaces of $`K_v^*/K_v^{*2} \otimes \mathbb F_4`$. The Hilbert symbol gives a nondegenerate sesquilinear form there, so each local condition is $`\mathbb F_4`$-linear.

- At $`\mathfrak p_i`$ the image is spanned by $`(3D^2, -D(1 - \zeta))`$, and $`1 - \zeta = \zeta^2\sqrt{-3}`$. The row has $`c_{ij}`$ off the diagonal and row sum $`s_i + w\,m_i`$, with $`s_i`$ the symbol of $`-uw\sqrt{-3}`$.
- A primary $`\lambda`$ is $`1 \bmod \sqrt{-3}`$, a check on $`(\mathcal O/24)^*`$. By reciprocity its symbols at 2 with $`-1, 2, \sqrt{-3}`$ are $`m, \ell', \ell`$, which fix its class at 2. That gives $`c_{ij} + c_{ji} = m_j\ell_i + m_i\ell_j + m_im_j`$.
- At 2 and $`\sqrt{-3}`$ the images have orders 16 and 4, by Schaefer's Lemma 3.8, and the point search of heegner34.py finds them.

As in Lemma 11, the matrix is the core of $`M`$ with a border in the span of $`m, \ell, \ell'`$, and [redei3.py](two_adic/redei3.py) runs the same moves over $`\mathbb F_4`$, with the Frobenius $`x \mapsto x^2`$ added. In all 56 cases of a line and the classes of $`\sum m, \sum \ell, \sum \ell'`$, it reduces the Selmer matrix to $`M`$ or $`\hat M`$, with one zero column more. Half the cases need the Frobenius, which turns $`s + m + wm`$ into $`s + wm`$. ∎

redei3.py checks this against heegner34.py's 2-descent at 2,562 cases with $`k`$ up to 4, and at 8,400 random bits and symbols. Dropping $`wm`$, toggling $`s`$, or $`M`$ for $`\hat M`$ breaks the formal match in every case. With Theorem 1 and Lemmas 5 and 6, Lemma 12 proves the equality of (111)–(115), and $`v_2(Y_u) \ge g + 2\rho`$ gives (118) over $`\mathbb Q(\sqrt{-3})`$.

**Lemma 13 (over $`\mathbb Q(\sqrt{-2})`$).** For each line of (77)–(80), $`\dim \mathrm{Sel}_{\sqrt{-2}}(E_D/K) = 1 + \mathrm{corank}`$ of its matrix, $`R_s`$ or $`\hat R_z`$. This dimension is 1 exactly where $`\rho = 0`$.

*Proof.* After $`x \mapsto x + D`$, $`E_D: y^2 = x(x^2 + 4Dx + 2D^2)`$, and $`T = (0, 0)`$ spans $`E_D(K)_{\mathrm{tors}}`$ by Lemma 3. Its 2-isogenous curve is $`E_D`$ again by $`X = -2x`$, so the isogeny is $`\sqrt{-2}`$ up to an automorphism. $`P \mapsto x(P)`$ maps $`E_D(K_v)/\sqrt{-2}`$ onto a subgroup $`W_v`$ of $`K_v^*/K_v^{*2}`$, with $`T \mapsto 2D^2 \equiv -1`$. By Schaefer's Lemma 3.8, $`|W_v| = 2`$ at odd $`v`$ and 4 at $`\sqrt{-2}`$, and $`W_v = W_v^\perp`$ under the Hilbert symbol. Write $`d = (-1)^a\sqrt{-2}^{\,b}\prod\lambda_j^{x_j}`$.

- At $`p_i \equiv 3 \pmod 8`$, 2 is not a square, so $`W = \langle 2 \rangle`$ and $`x_i = 0`$.
- At $`p_i \equiv 1 \pmod 8`$, $`W`$ is spanned by $`x = D(-2 + \sqrt 2)`$, a root of $`x^2 + 4Dx + 2D^2`$. With $`\sqrt 2 = \zeta + \zeta^{-1}`$ for $`\zeta`$ of order 8, $`-2 + \sqrt 2 = \zeta^{-1}(1 - \zeta)^2`$, whose symbol is $`(-1)^{(p-1)/8} = (2/p)_4(-4/p)_8`$. With $`(\sqrt{-2}/\mathfrak p_i) = (2/p_i)_4`$ and $`(-1/\mathfrak p_i) = 1`$, the row is that of $`R_s`$ plus $`\alpha_i b`$, where $`s = \alpha + \beta`$ plus $`\alpha`$ if $`\sqrt{-2} \mid ux`$.
- At $`\sqrt{-2}`$, $`W = \langle -1, w \rangle`$, and $`(\cdot, -1)`$ vanishes on $`-1`$, $`\sqrt{-2}`$ and these $`\lambda_j`$, so the one row is $`(d, w) = 0`$.

[redei2.py](two_adic/redei2.py) checks the facts at $`\sqrt{-2}`$ on the 16 classes mod $`4\sqrt{-2}`$. Let $`\eta = -3`$, the unramified class. A unit of square norm is $`\pm\eta^c`$, so $`\lambda_j \equiv \pm\eta^{\alpha_j}`$ at $`p_j \equiv 1`$, as $`(\lambda_j, \sqrt{-2}) = (\sqrt{-2}/\mathfrak p_j)`$. At $`p_j \equiv 3`$, $`\lambda_j \equiv \pm\mu\eta^{e_j}`$ with $`\mu = 1 + \sqrt{-2}`$. Lemma 1 puts $`x\pi_{\mathfrak n}`$ in $`\{1, \eta\}`$ at $`k_3`$ even and in $`\{y_0, y_0\eta\}`$ at $`k_3`$ odd, $`y_0 = -\sqrt{-2}\mu`$. So $`D \equiv u\eta^c`$ or $`uy_0\eta^c`$, with $`c = \sum_j e_j`$. The search for points gives $`w = \sqrt{-2}\,\eta^{z + c}`$ at $`D \equiv (-1)^z\eta^c`$ and $`w = \eta`$ at the other 12 classes.

In (77)–(79), $`D`$ is never $`\pm\eta^c`$, so the row at 2 is $`b = 0`$ and the matrix is $`R_\beta`$, $`R_\beta`$ and $`R_{\alpha+\beta}`$. In (80), $`(\lambda_j, w) = \alpha_j`$ and $`(\sqrt{-2}, w) = z + c`$, which is $`\hat R_z`$. The column of $`a`$ is zero, which adds 1.

$`2 = -\sqrt{-2}^{\,2}`$, so $`\mathrm{Sel}_{2^\infty}`$ is a module over the discrete valuation ring $`\mathbb Z_2[\sqrt{-2}]`$. By Lemma 3, $`\dim \mathrm{Sel}_{\sqrt{-2}} = 1 + \dim \mathrm{Sel}_{2^\infty}[\sqrt{-2}]`$ and $`\dim \mathrm{Sel}_2 = 1 + \dim \mathrm{Sel}_{2^\infty}[2]`$. Both are 1 exactly where $`\mathrm{Sel}_{2^\infty} = 0`$. ∎

redei2.py checks the lemma against a direct descent at 2,480 cases of $`\mathfrak n`$ with $`k`$ up to 5. It also checks $`D`$ of Lemma 1 by $`a_{\mathfrak q}(E_D)`$ at 1,800 split $`\mathfrak q`$. With Theorem 1 and Lemmas 5 and 6, Lemma 13 proves the equality of (77)–(80): where the determinant is 1, $`\rho = 0`$, so $`L \ne 0`$ and $`v_2`$ is the floor. Where it is 0, $`\mathrm{Sel}_{2^\infty} \ne 0`$, so $`L = 0`$ or $`v_2|Ш| \ge 2`$.

## 8. No route found

- **Congruences**: those of (52), (53), (55), (56)–(63), with the signs $`H^*`$, $`n^*`$. Each gives a central value mod $`p`$ or $`\mathfrak p`$ by an Eisenstein or Hurwitz number. The BSD formula gives $`|Ш|`$, not its residue mod $`p`$, and no interpolation result found reaches these central values. The integrality of $`N(p)`$ and $`\tilde N`$ in (57) and (61)–(63) involves characters of order 4 and more, outside the quadratic twists here.
- **The next power of 2**: (67)–(71), (75), (76), (81), (82), (86), (87), (110), (116), (117), (119), (122), and the third lines of (26) and (27). By Theorem 1 each says whether $`Ш[2^\infty]`$ is killed by 2 where $`\dim Ш[2] = 2`$. That is the Cassels–Tate pairing on $`\mathrm{Sel}_2`$, or a 4-descent, and neither is computed here.
- **(127), (130)–(136)**: root-number laws and weight-4 and weight-6 floors, left to another pass.
- **(26) and (27), first and second lines**: twists over $`\mathbb Q`$ by $`p^3`$. A 2-isogeny descent over $`\mathbb Q`$ with the 2-converse might give the first lines. It was not attempted.
