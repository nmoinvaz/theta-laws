# Proofs: the integers of (165) over Q(√−2)

The statements are on [sqrt-2.md](../docs/sqrt-2.md), the notation is on [notation.md](../docs/notation.md), the phases are proved on [sqrt-2.md](sqrt-2.md#the-phases-of-laws-164-and-165), the $`L`$ lines on [sqrt-2-lines.md](sqrt-2-lines.md#the-l-lines-of-159-163165-and-168), and the congruences on [sqrt-2-congruences.md](sqrt-2-congruences.md).

Let $`n`$, $`b`$, $`\lambda`$, $`w`$, $`\vartheta^{(j)}_n`$, $`u_{n,j}`$ and $`c_n`$ be those of (165), $`j = 2r + \delta`$, $`K = \mathbb Q(\sqrt{-2})`$ and $`\mathcal O = \mathbb Z[\sqrt{-2}]`$. By the phase of (165), $`m_{n,j}`$, defined by

```math
\vartheta^{(j)}_n = m_{n,j} \sqrt{u_{n,j}\, c_n/2^{(9j - 3\delta)/2}}\ \theta_4(\sqrt{-2})^{2j+1} \lambda^j \sqrt\lambda,
```

is real. This page proves that it is an integer up to a power of $`\sqrt2`$ wherever $`L(E^{(-n)}, 1) \ne 0`$, and records what remains.

- Theorem 1: $`m_{n,j}`$ is algebraic and integral at every prime over every odd $`p`$.
- Theorem 2: $`m_{n,j}^2`$ is rational, so it lies in $`\mathbb Z[\tfrac12]`$.
- Theorem 3: at fixed $`n`$, the nonzero $`m_{n,j}`$ lie in one class of $`\mathbb R^\times`$ modulo $`\mathbb Q^\times \cup \sqrt2\,\mathbb Q^\times`$, which by (158) contains $`\sqrt{Ш}`$ where $`L(E^{(-n)}, 1) \ne 0`$.
- So where $`L(E^{(-n)}, 1) \ne 0`$, $`m_{n,j} = \pm a\, 2^{e/2}`$ with $`a`$ an odd integer or 0 and $`e \in \mathbb Z`$. That $`e`$ is even and not negative is what remains of $`m_{n,j} \in \mathbb Z`$.

## Theorem 1

*$`m_{n,j}`$ is a real algebraic number, and $`v_{\mathfrak P}(m_{n,j}) \ge 0`$ at every prime $`\mathfrak P`$ of $`\overline{\mathbb Q}`$ over an odd prime $`p`$.*

*Proof.* As in [sqrt-2-congruences.md](sqrt-2-congruences.md#laws-166-167-and-170-mod-p-at-every-n), $`\vartheta^{(j)}_n = \partial^r F(w) = F_{[r]}(w)`$, with $`F`$ the theta of weight $`\kappa/2`$ and the modified derivatives of $`P = (E_2 - g_n)/24`$. $`F_{[r]}`$ is a modular form with the multiplier of $`F`$: the step $`D - (\kappa + 4i)P`$ is the Serre derivative plus a multiple of $`g_n`$, and $`Q = 2P^2 - DP`$ is $`(E_4 + 12\,\vartheta_2 g_n + g_n^2)/288`$ with $`\vartheta_2`$ the Serre derivative. Its coefficients are polynomials in those of $`F`$, $`E_2`$ and $`g_n`$ with coefficients in $`\mathbb Z[\tfrac16]`$, so they are rational and $`p`$-integral for $`p \ge 5`$. At $`p = 3`$ they are 3-integral, as $`P`$ is ([twists166.py](sqrt-2/twists166.py) (e)).

$`H = F_{[r]}^2`$ has the integral weight $`2j + 1`$ and rational $`p`$-integral coefficients. With $`\langle G \rangle = G(w)/(\lambda\,\theta_4(\sqrt{-2}))^{2\,\mathrm{wt}\,G}`$ as on the congruences page, the $`q`$-expansion principle ([Katz](https://web.math.princeton.edu/~nmk/old/padicinterp.pdf)) makes $`\langle H \rangle`$ algebraic and integral at every prime over $`p \nmid 2n`$: $`\mathbb C/(\mathbb Z + \mathbb Z w) = \lambda^{-2}\,\mathbb C/\mathcal O`$ has good reduction there, with period $`(\lambda\,\theta_4(\sqrt{-2}))^2`$ up to a $`p`$-unit. By the square line of (165),

```math
\langle H \rangle = \frac{u_{n,j}\, c_n\, m_{n,j}^2}{2^{(9j - 3\delta)/2}\, \lambda^{2j+1}}.
```

$`u_{n,j}`$ is a root of unity, $`c_n`$ a power of 2, and $`\lambda`$ a unit at $`p \nmid n`$. So $`m_{n,j}^2`$ is algebraic and integral over $`p`$, and so is $`m_{n,j}`$.

At $`p \mid n`$, $`p`$ splits and $`\lambda`$ lies in one prime $`\mathfrak p`$ over $`p`$, once. At a prime $`\mathfrak P`$ over $`\bar{\mathfrak p}`$, the $`p`$-part of the level structure at $`w`$ is $`E[\bar{\mathfrak p}^2]`$, the canonical subgroup, and Katz's $`p`$-adic modular forms give $`\langle H \rangle`$ integral there, as in the proof of (167) at $`p \mid n`$. $`\lambda`$ is a unit at $`\mathfrak P`$, so $`m_{n,j}`$ is integral at $`\mathfrak P`$. Let $`L \subset \mathbb C`$ be a Galois closure of $`\mathbb Q(m_{n,j}, \sqrt{-2})`$ and $`\rho`$ complex conjugation. $`\rho`$ maps the primes over $`\bar{\mathfrak p}`$ onto those over $`\mathfrak p`$, and $`\rho(m_{n,j}) = m_{n,j}`$, so $`v_{\rho\mathfrak P}(m_{n,j}) = v_{\mathfrak P}(m_{n,j}) \ge 0`$. ∎

## Theorem 2

*$`m_{n,j}^2 \in \mathbb Q`$ at every $`n`$, $`b`$ and $`j`$, so $`m_{n,j}^2 \in \mathbb Z[\tfrac12]`$ by Theorem 1.*

*Proof.* On odd $`\beta = x + y\sqrt{-2}`$ let $`\varepsilon_E(\beta) = \chi_{-8}(x)`$ at $`4 \mid y`$ and $`-\chi_{-8}(x)`$ otherwise, and $`e_n = 1`$ when $`j + (n - 1)/2`$ is even and 0 when it is odd. The $`L`$ line of (165) is that of $`\varphi_j((\beta)) = \varepsilon_E(\beta)\, (-1)^{y e_n} (N\beta/n)\, \beta^{2j+1}`$. As $`(-1)^y = \chi_{-4}(N\beta)`$ and $`e_n - e_1 \equiv (n - 1)/2 \pmod 2`$,

```math
\varphi_j^{(n)}(\beta) = \varphi_j^{(1)}(\beta)\, \chi(N\beta), \qquad \chi = \Bigl(\frac{\cdot}{n}\Bigr) \text{ at } n \equiv 1, \qquad \chi = \chi_{-4} \Bigl(\frac{\cdot}{n}\Bigr) \text{ at } n \equiv 3 \pmod 4.
```

$`\chi`$ is even, real and primitive, of conductor $`N_\chi = n`$ or $`4n`$, so its Gauss sum is $`\sqrt{N_\chi}`$. The finite part $`\varepsilon_E(\beta)(-1)^{y e_1}`$ of $`\varphi^{(1)}_j`$ is a character mod $`4\sqrt{-2}`$, nontrivial at $`5 \equiv 1 \pmod 4`$, so $`\varphi^{(1)}_j`$ is primitive of conductor $`(\sqrt{-2})^5`$; it takes the same value at $`\beta`$ and $`\bar\beta`$, so $`\varphi^{(1)}_j(\bar{\mathfrak a}) = \overline{\varphi^{(1)}_j(\mathfrak a)}`$. Hecke's $`f_j = \sum_{\mathfrak a} \varphi^{(1)}_j(\mathfrak a)\, q^{N\mathfrak a}`$ is then a newform of weight $`2j + 2`$ and level 256 with rational coefficients (Miyake, *Modular Forms*, Theorem 4.8.2; new as the character is primitive, by Ribet, as [arXiv:1206.0177](https://arxiv.org/abs/1206.0177) states it), and $`L(\varphi^{(n)}_j, s) = \sum \chi(m)\, a_m(f_j)\, m^{-s}`$.

[Shimura](https://eudml.org/doc/163017), *On the periods of modular forms*, Theorem 1(ii): for a primitive $`f`$ of weight $`k`$, a Dirichlet character $`\psi`$ and $`1 \le m \le k - 1`$, $`(2\pi i)^{-m} \mathfrak g(\psi)^{-1} \sum \psi(t) a_t t^{-m}`$ lies in $`u^\pm K_f K_\psi`$, with the sign that of $`\psi(-1)(-1)^m`$. Here $`k = 2j + 2`$, $`m = j + 1`$, $`K_f = K_\chi = \mathbb Q`$, and $`\chi`$ and the trivial character are both even, so one $`u`$ serves both:

```math
\frac{\lvert L(\varphi^{(n)}_j, j + 1) \rvert}{\lvert L(\varphi^{(1)}_j, j + 1) \rvert} \in \sqrt{N_\chi}\; \mathbb Q,
```

provided $`L(\varphi^{(1)}_j, j + 1) \ne 0`$. By the $`L`$ line and the square line of (165), $`\lvert L(\varphi^{(n)}_j, j + 1) \rvert = C_j\, c_n\, m_{n,j}^2\, n^{-(2j+1)/2}`$ with $`C_j`$ independent of $`n`$. So

```math
m_{n,j}^2 \in \frac{m_{1,j}^2}{c_n} \sqrt{N_\chi\, n^{2j+1}}\ \mathbb Q = \frac{m_{1,j}^2}{c_n}\, n^{j+1} s\ \mathbb Q \subset \mathbb Q, \qquad N_\chi = n s^2, \ s \in \{1, 2\}.
```

It remains that $`m_{1,j} \ne 0`$. $`m_{1,j} = q_{\lfloor j/2 \rfloor}(1)`$ is an integer by (168), and (167) at $`p = 3`$ and $`n = 1`$, proved on the congruences page, gives $`m_{1,j+2} \equiv a_3\, m_{1,j} = -2\, m_{1,j} \equiv m_{1,j} \pmod 3`$ for $`j \ge 1`$. With $`m_{1,0} = m_{1,1} = 1`$ and $`m_{1,2} = -1`$, $`m_{1,j} \equiv \pm1 \pmod 3`$ at every $`j`$. ∎

So $`L(\varphi_j, j + 1) \ne 0`$ at $`n = 1`$ for every $`j \ge 0`$, by the $`L`$ line of (168).

## Theorem 3

*Lemma.* Let $`f`$ be a modular function with rational Fourier coefficients, $`f(\gamma z) = f(z)`$ for every $`\gamma \in \Gamma_0(N)`$ with $`d \equiv 1 \pmod{2^a}`$, $`2^a \parallel N`$, and $`z_0 \in K`$ in the upper half-plane with $`f(z_0)`$ finite. If the orders of $`\mathbb Z + \mathbb Z z_0`$ and $`\mathbb Z + \mathbb Z N z_0`$ have conductors prime to every odd $`q \mid N`$, then $`f(z_0)`$ lies in an abelian extension of $`K`$ unramified outside 2.

*Proof.* By Shimura reciprocity (Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Theorem 6.31(i)), $`f(z_0)^{[s^{-1}, K]} = f^{\tau(q(s))}(z_0)`$ for ideles $`s`$, with $`q(s)`$ the matrix of $`s`$ on the basis $`(z_0, 1)`$. Take $`s`$ a unit at one odd prime $`q`$ and 1 elsewhere. The order of $`z_0`$ is maximal at $`q`$, so $`q(s) \in \mathrm{GL}_2(\mathbb Z_q)`$, and $`s`$ also preserves $`\mathbb Z_q + \mathbb Z_q N z_0`$, so the lower left entry of $`q(s)`$ is divisible by the $`q`$-part of $`N`$. So $`f^{\tau(q(s))} = f \circ \gamma`$ for a $`\gamma \in \Gamma_0(N)`$ that is $`\equiv 1`$ mod the prime-to-$`q`$ part of $`N`$, with the rational coefficients unchanged, and $`f \circ \gamma = f`$. So every unit at an odd prime fixes $`f(z_0)`$. ∎

*Theorem 3.* *Fix $`n`$ and $`b`$. If $`m_{n,j'} \ne 0`$, then $`m_{n,j}/m_{n,j'} \in \mathbb Q \cup \sqrt2\,\mathbb Q`$. The odd squarefree part $`d_n`$ of $`m_{n,j}^2 \in \mathbb Z[\tfrac12]`$ is the same at every $`j`$ with $`m_{n,j} \ne 0`$, and $`d_n \mid n`$.*

*Proof.* Let $`b_1`$ be the odd lift of $`b`$ mod $`n^2`$, $`w_1 = (b_1 + \sqrt{-2})/n^2`$, and $`z = w/8`$, so $`z_0 = w_1/8 = (b_1 + \sqrt{-2})/(8n^2)`$. In $`q = e(z)`$ the four thetas of (165) are

```math
A = \sum_k \Bigl(\frac kn\Bigr) q^{4k^2}, \qquad B = \sum_{k \text{ odd}} k\, \chi_{-4}(k) \Bigl(\frac{n}{\lvert k \rvert}\Bigr) q^{k^2}, \qquad C = \sum_{k \text{ odd}} \Bigl(\frac{n}{\lvert k \rvert}\Bigr) q^{k^2}, \qquad D = \sum_k k \Bigl(\frac kn\Bigr) q^{4k^2},
```

which are $`\theta(\tau)`$ and $`T'_n(w)`$ at $`n \equiv 1`$, and $`\Theta_n(w)`$ and $`T_n(\tau)`$ at $`n \equiv 3 \pmod 8`$, for even and odd $`j`$. Each is $`\sum \psi(k) k^\delta q^{tk^2}`$ with $`t \in \{1, 4\}`$ and $`\psi`$ a character whose part mod $`n`$ is $`(\cdot/n)`$, as $`(n/\lvert k \rvert) = (k/n)\chi_{-4}(k)^{(n-1)/2}`$ for odd $`k`$. So on $`\Gamma_0(64n^2)`$ each transforms by $`\psi'(d)\, j(\gamma, z)^{2\delta + 1}`$, with $`j`$ Shimura's theta multiplier and $`\psi'`$ a character with the same part $`(\cdot/n)`$ mod $`n`$. $`B`$ and $`C`$ are taken at $`b_1`$, where they are $`\zeta_8^t`$ times their values at the lift $`b_1 - tn^2 \equiv 0 \pmod 8`$ of (165), as every exponent is $`k^2/8 \equiv 1/8`$ mod 1; the Maass derivatives commute with the shift. $`P = (E_2 - g)/24`$, with $`g`$ the form of the congruences page at $`w_1`$, is a form of weight 2 on $`\Gamma_0(16)`$ in $`z`$ up to $`E_2`$, with rational coefficients.

Let $`F`$ and $`F'`$ be the thetas of $`j`$ and $`j'`$ and $`G = \theta_0(\tau) = \sum q^{4k^2}`$, and put

```math
R = \frac{F_{[r]}}{F'_{[r']}\; G^{2(j - j')}}.
```

$`R`$ has weight 0, rational coefficients and, by the above, $`R(\gamma z) = R(z)`$ for $`\gamma \in \Gamma_0(64n^2)`$ with $`d \equiv 1 \pmod{64}`$: the parts mod $`n`$ of the characters cancel, and what is left of $`j(\gamma, z)^2`$ is $`\chi_{-4}(d)`$. $`z_0`$ is a root of $`[64n^2, -16b_1, m]`$ with $`b_1^2 + 2 = n^2 m`$, of discriminant $`-512`$ and primitive, as $`m`$ is odd and a common odd prime of $`n`$ and $`b_1`$ would divide 2. $`64n^2 z_0 = 8(b_1 + \sqrt{-2})`$ has the order $`\mathbb Z[8\sqrt{-2}]`$. Both conductors are 8, so the lemma puts $`R(z_0)`$ in an abelian extension of $`K`$ unramified outside 2.

By (157) at odd $`b`$, $`G(z_0) = \theta_0(w_1/2) = \pm\lambda\,\theta_4(\sqrt{-2})`$. With the definition of $`m_{n,j}`$ above,

```math
\frac{m_{n,j}}{m_{n,j'}} = \xi\, \lambda^{j - j'}\, R(z_0), \qquad \xi \in \mathbb Q(\zeta_{16})^\times,
```

where $`\xi`$ collects $`\pm1`$, $`\zeta_8^t`$, the factor $`\tfrac12`$ of $`T'_n/2`$, $`\sqrt{u_{n,j'}/u_{n,j}}`$ with $`u`$ fourth roots of unity, and $`2^{(9(r - r') + 3(\delta - \delta'))/2}`$. So $`\rho = m_{n,j}/m_{n,j'}`$ lies in a field unramified outside 2. It is real, and $`\rho^2 \in \mathbb Q`$ by Theorem 2. If $`\rho \notin \mathbb Q`$, $`\mathbb Q(\rho)`$ is a real quadratic field unramified outside 2, so $`\mathbb Q(\sqrt2)`$, as $`\mathbb Q(\sqrt e)`$ has discriminant $`e`$ or $`4e`$. So $`\rho \in \mathbb Q \cup \sqrt2\,\mathbb Q`$, and the odd squarefree parts of $`m_{n,j}^2`$ and $`m_{n,j'}^2`$ agree.

For $`d_n \mid n`$, take $`R' = F_{[r]}/G^{2j+1}`$. The same argument without the condition at $`q \mid n`$ puts $`R'(z_0)`$ in an abelian extension of $`K`$ unramified outside $`2n`$, and $`m_{n,j} = \xi'\, \lambda^{j+1} \lambda^{-1/2} R'(z_0)`$ with $`\xi' \in \mathbb Q(\zeta_{16})`$. $`K(\sqrt\lambda)`$ is unramified outside $`2n`$, so $`\mathbb Q(m_{n,j})`$ is too, and $`d_n \mid n`$. ∎

*Corollary.* Where $`L(E^{(-n)}, 1) \ne 0`$, $`m_{n,0}^2 = Ш`$ by (158), the true order of Ш by Burungale and Flach, a square by Cassels. So $`d_n = 1`$, and by Theorems 1–3, $`m_{n,j} = \pm a\, 2^{e/2}`$ with $`a`$ an odd integer or 0, at every $`j`$ and $`b`$. ∎

## What remains

- **The power of 2.** $`m_{n,j} \in \mathbb Z`$ is $`v_2(m_{n,j}^2) \ge 0`$ and even. At $`j = 0`$ that is the 2-part of the formula of Birch and Swinnerton-Dyer, with $`c_n`$ the Tamagawa factor, which (158) takes from Burungale and Flach. At $`j \ge 1`$ it is the 2-part of the Bloch–Kato conjecture for $`\varphi_j`$ at $`j + 1`$, open: [Han](https://arxiv.org/abs/math/9707236) proves the $`p`$-part for split $`p \nmid 6`$ only. The methods above fail at 2: the level is a power of 2 times $`n^2`$, so the $`q`$-expansion principle does not reach 2; $`E`$ has additive reduction at 2, where 2 ramifies in $`K`$; and the lemma allows any character mod 64, whose Galois action decides between $`\mathbb Q`$ and $`\sqrt2\,\mathbb Q`$. The parities of (159), odd at primes and even at composite $`n`$, are statements about $`v_2`$ and remain checked only.
- **$`d_n`$ where $`L(E^{(-n)}, 1) = 0`$.** There Theorem 3 fixes one class $`d_n \mid n`$ for all $`j`$, but nothing above gives $`d_n = 1`$. The 12 such $`(n, b)`$ of the checks have integer $`m_{n,j}`$ for $`1 \le j \le 7`$.
- **(166) and (170) beyond mod $`p`$.** Theorem 1 makes $`v_{\mathfrak P}(m_{n,j})`$ the valuation of an algebraic integer. The bound of (166) above 1, from $`j = p^2`$ on, and (170) where its bound is positive need congruences mod $`p^2`$ at the supersingular CM point. The shift of (172) is a statement mod $`p`$ and the Hasse invariant, and [Larson and Smith](https://arxiv.org/abs/1406.2999), Theorems 1.1 and 1.2, give $`p^m`$ only after about $`(m - 1)p^2`$ Maass steps, at integral weight. No source found gives the exact valuation. The same holds for (171) at all four discriminants.

## Checks

[integrality165.py](sqrt-2/integrality165.py), output in [proofs_sqrt-2-integrality.txt](../results/proofs_sqrt-2-integrality.txt), checks the finite steps:

| Part | Step | Cases | Control |
|---|---|---|---|
| (a) | Theorem 1 at $`p \mid n`$: $`1/p^2`$ has order $`p^2`$ in $`\mathbb C/\lambda^{-2}\mathcal O`$ and annihilator $`\bar{\mathfrak p}^2`$ | 206 of 206 $`(n, b, p)`$, $`n \le 399`$ | $`\mathfrak p^2`$: 0 |
| (b) | Theorem 1 at $`p = 3`$: $`P`$ is 3-integral for the three $`g`$ | 3 of 3 | |
| (c) | Theorem 2: $`\varphi^{(n)}_j = \varphi^{(1)}_j\, \chi \circ N`$, $`\chi`$ even, primitive, Gauss sum $`\sqrt{N_\chi}`$; $`\varepsilon'`$ a character of conductor $`(\sqrt{-2})^5`$, equal at $`\beta`$ and $`\bar\beta`$ | 52 of 52 $`n \le 399`$, both parities of $`j`$; 512 of 512 products | $`(\cdot/n)`$ alone at $`n \equiv 3 \pmod 4`$: half of 152,512; $`-\varepsilon'(\beta)`$: 0 of 32 |
| (d) | Theorem 2: $`f_j`$ in the new subspace of level 256, integral | 8 of 8, $`j \le 3`$ | level 128: 0 |
| (e) | Theorem 2: $`m_{1,j} \equiv \pm1 \pmod 3`$ by the rule above | every $`j \le 2000`$ | the same rule mod 5: fails |
| (f) | Theorem 3: $`B/(AG^2)`$ and $`D/(CG^2)`$ invariant under $`\Gamma_0(64n^2)`$, $`d \equiv 1 \pmod{64}`$ | 28 of 28 at seven $`n`$ | $`A/G`$, $`C/G`$ where $`(d/n) = -1`$: 0 of 13 |
| (g) | Theorem 3: $`z_0`$ and $`64n^2 z_0`$ of conductor 8 | 138 of 138 $`(n, b)`$, $`n \le 399`$ | $`b + 2`$: conductor prime to $`n`$ at 0 |
| (h) | Theorem 3: $`m_{n,1}/m_{n,0} = 2^{k/2} \zeta_{16}^s \lambda R(z_0)`$ | 24 of 24 $`(n, b)`$, $`n \le 59`$ | $`\bar\lambda`$: 0 |

[Law165Int.lean](../lean/ThetaLaws/Sqrt2/Law165Int.lean) proves the step $`m_{1,j}^2 \equiv 1 \pmod 3`$ in any ring where $`3 = 0`$, with a model in $`\mathbb F_3`$, the identity $`n^{2j+1} \cdot n s^2 = (n^{j+1} s)^2`$ of Theorem 2, and the discriminants and the parity of $`m`$ for the forms of $`z_0`$ and $`64n^2 z_0`$. The $`q`$-expansion principle, Shimura's period theorem, Shimura reciprocity and Burungale and Flach are cited.
