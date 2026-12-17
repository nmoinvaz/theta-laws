# Proofs: root numbers of the S-unit twists

The statements are on [cm5.md](../docs/cm5.md), [cm6.md](../docs/cm6.md) and [cm7.md](../docs/cm7.md), and the notation is on [notation.md](../docs/notation.md). The finite check is [root-numbers/local.py](root-numbers/local.py), with output in [proofs_root-numbers.txt](../results/proofs_root-numbers.txt).

| Law | Status | Rests on |
|---|---|---|
| (131) | proved, citing Tate and Neukirch | Proposition T and Lemma C below; local.py at the 16 or 48 classes of $`\pi_{\mathfrak n}`$ mod 8 |
| (136) at $`j = 1, 2`$ | proved, citing Tate and Neukirch | the same |
| (132) | proved, citing Tate and Neukirch | Proposition T and Lemma C; local.py at the 8 classes mod $`4\sqrt{-2}`$ |
| (133) over $`\mathbb Q(i)`$ | proved, citing Tate and Neukirch | Proposition T and Lemma C; local.py at the 8 classes mod 8 |
| (133) over $`\mathbb Q(\sqrt{-3})`$ | proved, citing Tate, Neukirch and Ireland–Rosen | the same, at the 48 classes mod 24; Lemma E and chi0.py: the $`\chi_0`$ of eisenstein.py is the character of $`y^2 = x^3 + 1`$ |
| (127) | no route found: not carried out; the Jacobi-sum extension of Proposition T and the match with $`f`$ at the primes over 2 and 3 remain | last section |
| (130) | no route found: not carried out; the Jacobi-sum extension of Proposition T and the match with $`f`$ at the primes over 2 and 3 remain | last section |

References:

- [Tate], J. Tate, Number theoretic background, Proc. Sympos. Pure Math. 33 (1979), part 2, 3–26, [PDF](https://ncatlab.org/nlab/files/TateNumberTheory.pdf). We use (3.1.2), (3.2.5), (3.2.6.1)–(3.2.6.3), (3.5.2) and (3.5.4).
- [Neukirch], J. Neukirch, Algebraic Number Theory, Springer 1999. We use the Hilbert symbol of Ch. V §3: its properties (3.2), the tame formula (3.4), and the reciprocity law VI (8.1), $`\prod_v (a, b)_v = 1`$ for $`a, b \in K^*`$.
- [IR], K. Ireland and M. Rosen, A Classical Introduction to Modern Number Theory, 2nd ed., Springer 1990. We use Gauss and Jacobi sums, Ch. 8 §§2–3, and the cubic reciprocity law, Ch. 9 §3, Theorem 1.

## Setting

Let $`K = \mathbb Q(\sqrt{-d})`$ with $`d \in \{1, 2, 3, 7, 11, 19, 43, 67, 163\}`$, of class number 1, embedded in $`\mathbb C`$ with $`\sqrt{-d}`$ in the upper half plane. Let $`S`$ be the set of primes of $`K`$ over 2 and $`d`$. For $`v \in S`$ let $`\varpi_v \in \mathcal O`$ generate $`\mathfrak p_v`$ and let $`n_v`$ be the valuation of the different at $`v`$.

Let $`\mathfrak M`$ be an ideal supported on $`S`$ and $`\chi`$ a character of $`(\mathcal O/\mathfrak M)^*`$, with local components $`\chi_v`$ by the Chinese remainder theorem, so $`\chi = \prod_{v \in S} \chi_v`$. Let $`\mathfrak n = \mathfrak p_1 \cdots \mathfrak p_k`$ be a product of distinct split primes prime to $`2d`$, $`\pi_i`$ a generator of $`\mathfrak p_i`$, $`\pi_{\mathfrak n} = \pi_1 \cdots \pi_k`$, and $`(\beta/\mathfrak n) = \prod_i (\beta/\mathfrak p_i)`$ the quadratic symbol. Let $`j \ge 0`$, and suppose

```math
\varphi((\beta)) = \chi(\beta) \left(\frac{\beta}{\mathfrak n}\right) \beta^{2j+1}
```

is a Hecke character, that is, $`\chi(\zeta)(\zeta/\mathfrak n)\zeta^{2j+1} = 1`$ for every unit $`\zeta`$. Every law below is about such a $`\varphi`$.

Let $`\Phi`$ be its idele class character, normalized as in Lemma R of [weights-p-adic.md](weights-p-adic.md): $`\Phi_\infty(z) = z^{-(2j+1)} \lVert z \rVert^{j+1}`$, and $`\Phi_v(\varpi) = \varphi(\mathfrak p_v)/N\mathfrak p_v^{j+1}`$ at unramified $`v`$. Lemma R shows that the root number $`W_j`$, defined by $`L(\varphi, j + 1) = W_j\, \overline{L(\varphi, j + 1)}`$, is Tate's $`\varepsilon(\Phi, 0) = \prod_v \varepsilon(\Phi_v, \psi_v, dx_v)`$, by (3.5.2) and (3.5.4). Here $`\psi = \psi_{\mathbb Q} \circ \mathrm{Tr}`$ and $`dx_v`$ is self-dual. The scripts compute this $`W`$ from the functional equation.

Write $`\Phi = \Phi^u \omega_{1/2}`$ with $`\Phi^u`$ unitary. As $`\Phi`$ is trivial on $`K^*`$, and by the Chinese remainder theorem, its local components are as follows.

- At $`v \in S`$, $`\Phi_v = \chi_v^{-1}`$ on $`\mathcal O_v^*`$.
- At $`\mathfrak p_i`$, $`\Phi_{\mathfrak p_i} = (\cdot/\mathfrak p_i)`$ on $`\mathcal O_{\mathfrak p_i}^*`$.
- At every other finite $`v`$, $`\Phi_v`$ is unramified.

Triviality on $`\varpi_v \in K^*`$ then gives its value at the uniformizer:

```math
\Phi^u_v(\varpi_v) = \Bigl(\frac{\varpi_v}{\lvert \varpi_v \rvert}\Bigr)^{2j+1} \prod_{w \in S,\, w \ne v} \chi_w(\varpi_v) \cdot \Bigl(\frac{\varpi_v}{\mathfrak n}\Bigr), \qquad \Bigl(\frac{\varpi_v}{\mathfrak n}\Bigr) = \prod_{w \in S} (\varpi_v, \pi_{\mathfrak n})_w .
```

The second identity is reciprocity [Neukirch VI (8.1)] for the pair $`(\varpi_v, \pi_{\mathfrak n})`$. At $`\mathfrak p_i`$ its symbol is $`(\varpi_v/\mathfrak p_i)`$ by the tame formula [Neukirch V (3.4)], at the other primes outside $`S`$ both entries are units, and the complex place gives 1. All Hilbert symbols here are quadratic.

Let $`\eta`$ be the character of $`K(\sqrt{\pi_{\mathfrak n}})/K`$, with $`\eta_v = (\pi_{\mathfrak n}, \cdot)_v`$. For a quasi-character $`\xi`$ of $`K_v^*`$ let $`e_v(\xi)`$ be the phase of $`\varepsilon(\xi, \psi_v, dx_v)`$. By (3.2.6.1) and (3.2.6.2), with $`a = a(\xi)`$ and $`c = \varpi_v^{a + n_v}`$,

```math
e_v(\xi) = \xi^u(c) \cdot \frac{\tau}{\lvert \tau \rvert}, \qquad \tau = \sum_{y \in (\mathcal O/\mathfrak p_v^{a})^*} \xi^{-1}(y)\, \psi_v(y/c), \qquad \psi_v(y/c) = e^{-2\pi i\, \mathrm{Tr}_{K/\mathbb Q}(y/c)},
```

with $`\tau = 1`$ where $`\xi`$ is unramified. The last identity holds for $`y \in \mathcal O`$, because $`\psi`$ is trivial on $`K`$ and $`y/c`$ lies in the inverse different at every finite place but $`v`$.

**Proposition T.** With this notation,

```math
W_j \Bigl(\frac{\bar\pi_{\mathfrak n}}{\lvert \pi_{\mathfrak n} \rvert}\Bigr)^{2j+1} = i^{2j+1} \Bigl(\frac{-1}{\mathfrak n}\Bigr) \chi(\pi_{\mathfrak n}) \prod_{v \in S} \frac{e_v(\Phi_v)}{e_v(\eta_v \omega_{1/2})}.
```

*Proof.* Each local constant is a positive real times its phase. $`\lvert W_j \rvert = 1`$, by (3.5.4) for $`\Phi`$ and for $`\bar\Phi = \Phi^{-1}\omega_1`$, whose constant is the conjugate of $`\varepsilon(\Phi, 0)`$ as $`\Phi(-1) = 1`$. So $`W_j`$ is the product of the phases. The same holds for $`\eta`$, whose root number is 1, by the last step below.

- At $`v \notin S`$ with $`v \nmid \mathfrak n \infty`$, $`n_v = 0`$ and $`\Phi_v`$ is unramified, so the phase is 1 by (3.2.6.1). The same holds for $`\eta_v`$, as $`\pi_{\mathfrak n}`$ is a unit there and $`v`$ is odd.
- At $`\infty`$, (3.2.5) with $`N = 2j + 1`$ gives $`i^{2j+1}`$, and $`N = 0`$ gives 1 for $`\eta`$.
- At $`\mathfrak p_i`$, $`\eta_{\mathfrak p_i} = (\cdot/\mathfrak p_i)`$ on units by the tame formula. So $`\mu_i = \Phi^u_{\mathfrak p_i} \eta_{\mathfrak p_i}`$ is unramified, and (3.2.6.3) with $`a = 1`$, $`n = 0`$ gives $`e(\Phi_{\mathfrak p_i}) = \mu_i(\pi_i)\, e(\eta_{\mathfrak p_i} \omega_{1/2})`$.

Triviality of $`\Phi^u`$ on $`\pi_i`$ gives $`\Phi^u_{\mathfrak p_i}(\pi_i) = (\pi_i/\lvert \pi_i \rvert)^{2j+1} \chi(\pi_i) \prod_{l \ne i} (\pi_i/\mathfrak p_l)`$. The tame formula gives $`\eta_{\mathfrak p_i}(\pi_i) = (\pi_i, \pi_i)_{\mathfrak p_i} \prod_{l \ne i} (\pi_l, \pi_i)_{\mathfrak p_i} = (-1/\mathfrak p_i) \prod_{l \ne i} (\pi_l/\mathfrak p_i)`$. In the product over $`i`$, each $`(\pi_i/\mathfrak p_l)`$ with $`i \ne l`$ appears twice, so

```math
\prod_i \mu_i(\pi_i) = \Bigl(\frac{\pi_{\mathfrak n}}{\lvert \pi_{\mathfrak n} \rvert}\Bigr)^{2j+1} \chi(\pi_{\mathfrak n}) \Bigl(\frac{-1}{\mathfrak n}\Bigr).
```

It remains to show $`\prod_i e(\eta_{\mathfrak p_i} \omega_{1/2}) = \prod_{v \in S} e_v(\eta_v \omega_{1/2})^{-1}`$, which is $`\varepsilon(\eta, 1/2) = 1`$ by the first two items. Let $`L = K(\sqrt{\pi_{\mathfrak n}})`$, a quadratic extension as $`\pi_{\mathfrak n}`$ is not a square. By [Neukirch V (3.2)], $`\eta_v(x) = 1`$ exactly where $`x`$ is a norm from $`L_v`$, so the Euler factors of $`\zeta_L`$ over each prime of $`K`$ are those of $`\zeta_K L(\eta)`$. $`L`$ has two complex places and $`K`$ one, so $`\Lambda_L = \Lambda_K \Lambda(\eta)`$ for the completed functions with the factors $`\Gamma_{\mathbb C}`$ of (3.1.2). (3.5.4) for $`\Lambda_L`$, $`\Lambda_K`$ and $`\Lambda(\eta)`$, with $`\eta = \eta^{-1}`$, gives $`\varepsilon(1_L, s) = \varepsilon(1_K, s)\, \varepsilon(\eta, s)`$. By (3.2.6.1) and (3.2.5), every local factor of $`\varepsilon(1_F, 1/2)`$ is positive, for every number field $`F`$. So $`\varepsilon(\eta, 1/2) > 0`$, and as its absolute value is 1, it is 1.

At $`\mathfrak p_i`$ the norm is $`p_i`$, so $`(-1/\mathfrak p_i) = (-1/p_i)`$, and $`(-1/\mathfrak n) = (-1)^{k_3}`$ with $`k_3`$ the number of $`p_i \equiv 3 \pmod 4`$. ∎

**Lemma C.** The right side of Proposition T depends on $`\mathfrak n`$ only through the class of $`\pi_{\mathfrak n}`$ mod $`\mathfrak M'`$, the least common multiple of $`\mathfrak M`$, of $`4\mathfrak p_v`$ for $`v \mid 2`$, and of $`\mathfrak p_v`$ for odd $`v \in S`$.

*Proof.* $`\chi(\pi_{\mathfrak n})`$ depends on $`\pi_{\mathfrak n}`$ mod $`\mathfrak M`$, and $`(-1/\mathfrak n)`$ on $`N\pi_{\mathfrak n}`$ mod 4. The factors at $`v \in S`$ depend on $`\pi_{\mathfrak n}`$ only through the Hilbert symbols $`(\cdot, \pi_{\mathfrak n})_w`$ with $`w \in S`$. These depend on $`\pi_{\mathfrak n}`$ mod squares in $`K_w^*`$. By Hensel's lemma $`1 + 4\mathfrak p_w`$ consists of squares where $`w \mid 2`$, and $`1 + \mathfrak p_w`$ where $`w`$ is odd. ∎

## The laws

In each law $`D = u w \pi_{\mathfrak n}`$, with $`u`$ an S-unit, $`w`$ an S-unit fixed by the parity and the class of $`\pi_{\mathfrak n}`$, and $`\pi_{\mathfrak n} = \lambda_1 \cdots \lambda_k`$ a product of normalized generators. Since $`\bar D/\lvert D \rvert`$ is $`\bar u \bar w/\lvert u w \rvert`$ times $`\bar\pi_{\mathfrak n}/\lvert \pi_{\mathfrak n} \rvert`$, Proposition T gives

```math
W_j \Bigl(\frac{\bar D}{\lvert D \rvert}\Bigr)^{2j+1} = \Bigl(\frac{\bar u \bar w}{\lvert u w \rvert}\Bigr)^{2j+1} \cdot i^{2j+1} \Bigl(\frac{-1}{\mathfrak n}\Bigr) \chi(\pi_{\mathfrak n}) \prod_{v \in S} \frac{e_v(\Phi_v)}{e_v(\eta_v \omega_{1/2})}.
```

By Lemma C this is a function of $`u`$ and the class of $`\pi_{\mathfrak n}`$ mod $`\mathfrak M'`$. The parity in each law, $`k_3`$ or $`(i/\mathfrak n)`$, is a function of $`N\pi_{\mathfrak n}`$ mod 8, and so of that class. The right side of each law is a function of the same data: its symbols $`(x/\mathfrak n)`$, for $`x`$ an S-unit, are $`\prod_{w \in S}(x, \pi_{\mathfrak n})_w`$ by reciprocity, as above.

Products of normalized generators are normalized. So the classes that $`\pi_{\mathfrak n}`$ meets are among the classes of normalized elements. local.py finds a normalized split prime in every one of those classes, so it is enough to prove each law at those primes. At each, the script computes the right side above exactly and compares it with the law's right side.

The script works in $`\mathbb Q(\zeta_M)`$ with $`M = 32`$, 32, 144 and $`8d`$ at $`d = 1`$, 2, 3 and $`d \ge 7`$. $`K`$ embeds by $`i = \zeta_4`$, $`\sqrt{-2} = \zeta_8 + \zeta_8^3`$, $`e^{i\pi/3} = \zeta_6`$, and at $`d \ge 7`$ by $`\sqrt{-d} = g = \sum_t (t/d)\, \zeta_d^t`$. There $`g^2 = -d`$ holds exactly, so $`g = \pm i\sqrt d`$, and its imaginary part is positive numerically. With $`\zeta_M = e^{2\pi i/M}`$ these are the embeddings with $`\sqrt{-d}`$ in the upper half plane.

The Gauss sums are exact sums of roots of unity. The script checks $`\tau \bar\tau = N\mathfrak p_v^a`$ exactly and divides by the square root, which lies in $`\mathbb Q(\zeta_M)`$. Hilbert symbols come from PARI's nfhilbert, and the characters $`\chi`$ from the tables of the law's own script.

Where the prime of a class has norm below 400, the script also compares $`W_j`$ from Proposition T with the root number that the law's script computes from the functional equation. They agree at every such value, which checks the conventions: $`i^{2j+1}`$, the sign of $`\psi`$, and the local components.

### (131) and (136)

Here $`d = 7, 11, 19, 43, 67, 163`$ and, from twist.py, $`\chi = \varepsilon_u (\cdot/\sqrt{-d})^e`$, with $`e`$ fixed by the parity and $`\varepsilon_u`$ the even quadratic character mod 8 with $`\varepsilon_u(\lambda) = (u/\mathfrak p)`$ at every normalized split $`\lambda`$. twist.py fits $`\varepsilon_u`$ at the split $`p < 3000`$. The fit is the character of the definition: the script checks $`\varepsilon_u = \prod_{v \mid 2}(u, \cdot)_v`$ on $`(\mathcal O/8)^*`$, and for normalized $`\lambda`$, reciprocity gives $`(u/\mathfrak p) = \prod_{v \in S}(u, \lambda)_v`$, whose factor at $`\sqrt{-d}`$ is $`(\lambda/\sqrt{-d})^{v(u)} = 1`$.

$`\lambda`$ is normalized by $`(\lambda/\sqrt{-d}) = 1`$, and $`w = \pm 1`$ or $`\pm\sqrt{-d}`$ as in (123) and (125). So $`\mathfrak M = \mathfrak M' = 8\sqrt{-d}`$. Mod $`\sqrt{-d}`$ the right side sees $`\pi_{\mathfrak n}`$ only through $`(\pi_{\mathfrak n}/\sqrt{-d}) = 1`$, so only its class mod 8 matters: 16 classes at $`d = 7`$, where 2 splits, and 48 at the inert fields.

| $`d`$ | Classes | Values of (131) | Values of (136), $`j = 1, 2`$ |
|---|---|---|---|
| 7 | 16 | 256 | 512 |
| 11, 19, 43, 67, 163 | 48 each | 384 each | 768 each |

All 2,176 values of (131) and 4,352 of (136) hold exactly. Without $`(-1)^{[d \mid N(D)]}`$ the check passes at a quarter of them, and at $`d = 7`$ without $`(z_7/\bar z_7)^s`$ at 160 of 256.

### (132)

Here $`d = 2`$ and, from heegner18.py, $`\chi = \varepsilon_u`$ where $`k_3`$ is odd and $`\varepsilon_E \varepsilon_u`$ where it is even, tables mod $`4\sqrt{-2}`$. $`\lambda`$ is normalized by $`\varepsilon_E(\lambda) = 1`$ and $`w = \sqrt{-2}^{[k_3 \text{ odd}]}`$. The script checks $`\varepsilon_u = (u, \cdot)_{\sqrt{-2}}`$, the character of the definition by reciprocity, and $`c = -(-1)^{[t > 0] v_{\sqrt{-2}}(D)}`$ for heegner39.py's table. $`\mathfrak M' = (\sqrt{-2})^5 = 4\sqrt{-2}`$, with 8 normalized classes. All 32 values hold exactly; without $`(\sqrt{-2}/\mathfrak n)`$, 16 do.

### (133)

Over $`\mathbb Q(i)`$, from gaussian.py, $`\chi = \chi_0 \varepsilon`$, with $`\chi_0(\beta) = \zeta^{-1}`$ for $`\beta \equiv \zeta \pmod{2 + 2i}`$, and $`\varepsilon`$ quadratic mod 8 with $`\varepsilon(\lambda) = (u/\mathfrak p)`$ at primary $`\lambda`$ and $`\varepsilon(i) = (i/\mathfrak n)`$. Here $`w = 1`$, $`\mathfrak M' = 8`$, and there are 8 primary classes. All 32 values hold exactly.

Over $`\mathbb Q(\sqrt{-3})`$, from eisenstein.py, $`\chi = \chi_0 \varepsilon`$ mod 24, with $`\chi_0`$ of order 6 fitted to the $`a_p`$ of $`y^2 = x^3 + 1`$, $`\lambda`$ primary by $`\chi_0(\lambda) = 1`$, and $`\varepsilon(-1) = (-1/\mathfrak n)`$. Here $`w = 1`$, $`\mathfrak M' = 24`$, and there are 48 primary classes. All 384 values hold exactly. Without $`(-\sqrt{-3}/\mathfrak n)`$, 192 do.

At both fields the script checks $`\varepsilon = \prod_{v \in S}(u, \cdot)_v`$ on the primary classes, and the sign of $`\varepsilon`$ on units. This is the character of the definition, by reciprocity. The law is proved for the character that eisenstein.py uses, and Lemma E shows that it is the character of $`y^2 = x^3 + 1`$.

**Lemma E.** Let $`\psi_0((\beta)) = \chi_0(\beta)\beta`$ with $`\chi_0`$ the table of eisenstein.py, and let $`E: y^2 = x^3 + 1`$. At every prime $`\mathfrak p`$ of degree 1 over $`p \ge 5`$, $`\psi_0(\mathfrak p)`$ generates $`\mathfrak p`$ and has trace $`a_p(E)`$. At $`p \equiv 2 \pmod 3`$, $`\psi_0((p)) = -p`$ and $`a_p = 0`$. So $`L(\psi_0, s) = L(E, s)`$, Euler factor by Euler factor.

*Proof.* Let $`p \equiv 1 \pmod 3`$ and $`\mathfrak p = (\pi)`$ with $`\pi \equiv 2 \pmod 3`$. Exactly one generator is, as 1 is the only unit $`\equiv 1 \pmod 3`$. Let $`\chi`$ be the cubic character of $`\mathcal O/\mathfrak p = \mathbb F_p`$ with $`\chi(a) \equiv a^{(p-1)/3} \pmod \pi`$, $`\rho`$ the quadratic one, and $`g`$, $`J`$ the Gauss and Jacobi sums of [IR, Ch. 8].

- The number of $`(x, y) \in \mathbb F_p^2`$ with $`y^2 - x^3 = 1`$ is $`\sum_{u - v = 1} (1 + \rho(u))(1 + \chi(v) + \bar\chi(v)) = p + 2\,\mathrm{Re}\, J(\chi, \rho)`$, with $`v = -t`$, $`u = 1 - t`$ and $`\chi(-1) = 1`$. With the point at infinity, $`a_p = -2\,\mathrm{Re}\, J(\chi, \rho)`$.
- $`J(\chi, \rho) = \chi(4) J(\chi, \chi)`$. Indeed $`J(\chi, \chi) = \sum_t \chi(t)\, \#\{a : a(1-a) = t\} = \sum_t \chi(t) (1 + \rho(1 - 4t)) = \bar\chi(4) J(\chi, \rho)`$.
- $`J(\chi, \chi) = \pi`$. By [IR, Ch. 8 §§2–3], $`g(\chi)^2 = J(\chi, \chi)\, g(\bar\chi)`$ and $`g(\chi) g(\bar\chi) = p`$, so $`g(\chi)^3 = p J(\chi, \chi)`$. Mod 3, $`g(\chi)^3 \equiv \sum_a \chi(a)^3 \zeta_p^{3a} = -1`$, so $`J \equiv -1 \pmod 3`$. Mod $`\pi`$, $`J \equiv \sum_a a^m (1 - a)^m = 0`$ with $`m = (p-1)/3`$, as $`2m < p - 1`$. As $`\lvert J \rvert^2 = p`$, $`J`$ is the generator of $`\mathfrak p`$ that is $`\equiv 2 \pmod 3`$.
- $`\chi(4) = \bar c`$, with $`c`$ the cube root of unity $`\equiv \pi \pmod 2`$. By cubic reciprocity [IR, Ch. 9 §3, Theorem 1] for the primary primes $`\pi`$ and 2, $`\chi(2) = (2/\pi)_3 = (\pi/2)_3 \equiv \pi^{(4-1)/3} \pmod 2`$. So $`\chi(2) = c`$ and $`\chi(4) = c^2 = \bar c`$.

So $`a_p = \mathrm{Tr}(-\bar c \pi)`$. For $`\beta = \zeta\pi`$ let $`F(\beta) = -\bar c\, \zeta^{-1}`$, a function of $`\beta`$ mod 6 with $`F(\beta)\beta = -\bar c \pi`$. [chi0.py](root-numbers/chi0.py) checks $`\chi_0 = F`$ at all 288 classes of $`(\mathcal O/24)^*`$, with output in [proofs_root-numbers-chi0.txt](../results/proofs_root-numbers-chi0.txt). So $`\psi_0(\mathfrak p) = -\bar c\pi`$ for every generator $`\beta`$ of $`\mathfrak p`$.

At $`p \equiv 2 \pmod 3`$, $`x \mapsto x^3`$ is a bijection of $`\mathbb F_p`$, so there are $`p`$ affine points and $`a_p = 0`$. The script checks $`F(p) = -1`$ there. At 2 and 3, $`E`$ has additive reduction, as its conductor is 36. The script checks that $`F`$ is nontrivial on $`\beta \equiv 1 \pmod 3`$ and on $`\beta \equiv 1 \pmod 2`$, so $`\psi_0`$ is ramified at 2 and at $`\sqrt{-3}`$, and both Euler factors are 1. ∎

A generator $`x`$ of $`\mathfrak p`$ is fixed by its trace: another one with the same trace and norm would be $`\bar x`$, which generates $`\bar{\mathfrak p} \ne \mathfrak p`$. So $`\psi_0(\mathfrak p)`$ is the Frobenius of $`E`$ at $`\mathfrak p`$, and $`\psi_0`$ is the character of $`E`$ in Deuring's sense. As a check of the transcription, chi0.py also finds $`\mathrm{Tr}\, F(\lambda)\lambda = a_p`$ at both generators of every split $`p < 3000`$.

## (127) and (130)

These are the quartic twists over $`\mathbb Q(i)`$ and the sextic twists over $`\mathbb Q(\sqrt{-3})`$, by any $`D`$. Proposition T extends in part, with $`\eta`$ the quartic or sextic Kummer character of $`\prod_j \pi_j^{e_j}`$.

- At $`\pi_j`$ with $`e_j`$ prime to the order, $`e(\Phi_{\pi_j})`$ carries a quartic or sextic Gauss sum, whose phase is not a function of the class of $`\pi_j`$. The laws state $`W^2`$ and $`W^3`$, where $`g(\chi)^2 = J(\chi, \chi)\, g(\chi^2)`$ and its cubic analogue turn these into Jacobi sums, explicit at primary $`\pi_j`$. $`\eta^2`$ and $`\eta^3`$ are quadratic, with root number 1, which removes the remaining Gauss sums as in Proposition T.
- At $`e_j = 2`$ (and $`e_j = 3`$ for sextic twists), the square of the local constant carries $`(D/\pi_j^{e_j} \,/\, \pi_j)`$, which is where $`t_j`$ of (127) enters.
- At inert $`\pi_j`$ the Gauss sums are pure, by Stickelberger's theorem.
- What remains is to match the local constants at $`1 + i`$, or at 2 and $`\sqrt{-3}`$, with the Tamagawa numbers, torsion and minimal-model terms in $`f`$ and $`f_3`$, class by class of $`D`$ mod fourth or sixth powers.

None of these steps was carried out, so both laws stay open here.
