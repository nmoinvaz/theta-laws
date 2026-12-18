# Proofs: the L line of (158)

The statement of (158) is on [sqrt-2.md](../docs/sqrt-2.md), its phase is proved on [sqrt-2.md](sqrt-2.md#the-phase-of-law-158-at-n--1-mod-8), and the notation is on [notation.md](../docs/notation.md). The proof is that of (19) on [composite-19.md](composite-19.md), over $`\mathbb Z[\sqrt{-2}]`$.

Let $`n`$ be odd and squarefree with every prime $`\equiv 1`$ or $`3 \pmod 8`$, $`b^2 \equiv -2 \pmod{n^2}`$ and $`\tau = (b + \sqrt{-2})/(2n^2)`$. Let $`q = \prod_{p \mid n} q_p`$ with $`q_p^2 \mid b - \sqrt{-2}`$, so $`\sqrt{-2} \equiv b \pmod q`$, and let $`\varphi`$ be a character of $`(\mathbb Z/n)^\times`$ that is nontrivial at each prime of $`n`$. $`E`$ has Hecke character $`\varepsilon(\beta)\, \beta`$ on odd $`\beta = x + y\sqrt{-2}`$, with $`\varepsilon(\beta) = \chi_{-8}(x)`$ at $`4 \mid y`$ and $`-\chi_{-8}(x)`$ otherwise ([Hashimoto, Long and Yang](https://arxiv.org/abs/1110.5815), Lemma 3). Put

```math
L(E \otimes \varphi, s) = \frac12 \sum_\beta \varepsilon(\beta)\, \varphi(\bar\beta/\beta \bmod q)\, \beta\, N\beta^{-s},
```

over odd $`\beta`$ prime to $`n`$, and let $`E^{(-1)} \otimes \varphi`$ multiply each term by $`(-4/N\beta) = (-1)^y`$. With $`\vartheta_\varphi(z) = \sum_k (-4/k)\, \varphi(k)\, e^{2\pi i k^2 z}`$,

```math
L(E^{(-1)} \otimes \varphi, 1) = \frac{\pi\, |\theta_\varphi(\tau)|^2}{2^{3/4}\, n} \quad (b \text{ odd}), \qquad L(E \otimes \varphi, 1) = \frac{\pi\, |\vartheta_\varphi(\tau/4)|^2}{2^{3/4}\, n}.
```

At $`\varphi = (\cdot/n)`$, $`\varphi(\bar\beta/\beta) = (N\beta/n)`$, the character of $`\mathbb Q(\sqrt n)`$ at $`n \equiv 1`$ and of $`\mathbb Q(\sqrt{-n})`$ at $`n \equiv 3 \pmod 4`$. So $`E^{(-1)} \otimes \varphi = E^{(-n)}`$ at $`n \equiv 1 \pmod 8`$, with $`\theta_\varphi(\tau) = \vartheta_n`$, and $`E \otimes \varphi = E^{(-n)}`$ at $`n \equiv 3 \pmod 8`$, with $`\vartheta_\varphi(\tau/4) = \Theta_n(w)`$. That is the $`L`$ line of (158).

**Lines.** For $`u \in (\mathbb Z/n)^\times`$ let $`m`$ be the product of the $`p \mid n`$ with $`u \not\equiv 1 \pmod p`$, and $`n' = n/m`$. Take $`x \equiv 0 \pmod 8`$ with $`x \equiv b(1 + u)/(1 - u) \pmod m`$, and put $`\mathfrak b = m\mathbb Z + n'(x + \sqrt{-2})\mathbb Z`$. A $`\beta = a + c\sqrt{-2}`$ prime to $`n`$ has $`\bar\beta/\beta \equiv u \pmod{q_p}`$ exactly when $`a(1 - u) \equiv cb(1 + u) \pmod p`$: $`a \equiv cx`$ at $`p \mid m`$ and $`p \mid c`$ at $`p \mid n'`$. That is $`\beta \in \mathfrak b`$. As in [composite-19.md](composite-19.md), a $`\beta`$ divisible by $`q_p`$ but not by $`p`$ lies in no $`\mathfrak b`$, and the $`\beta`$ divisible by some $`p`$ cancel against $`\varphi`$. So with Hecke's limit at $`s = 1`$, and $`T_u = \sum_{k \equiv ul\ (n)} e^{2\pi i (k^2\tau - l^2\bar\tau)}`$,

```math
L = \frac12 \sum_u \varphi(u)\, E(\mathfrak b_u), \qquad E(\mathfrak b) = \sum_{\beta \in \mathfrak b,\ \beta \text{ odd}} \frac{w(\beta)}{\bar\beta}, \qquad |\theta_\varphi(\tau)|^2 = \sum_u \varphi(u)\, T_u,
```

with $`w = \varepsilon\, (-1)^y`$ on the first line and $`w = \varepsilon`$ on the second.

**Expansion.** Let $`z = n'(x + \sqrt{-2})/m`$ and $`\Theta(z) = \sum_{\gamma \in \mathbb Z[\sqrt{-2}]} e^{2\pi i N(\gamma) z}`$. Then $`\beta = m(j + kz) = (mj + kn'x) + kn'\sqrt{-2}`$, odd exactly at $`j`$ odd. As $`8 \mid x`$, $`n'`$ is odd and $`\chi_{-8}(m) = 1`$, $`w(\beta) = \chi_{-8}(j)\, s(k)`$, with $`s_1(k) = 1 - 2[k \equiv 2 \ (4)]`$ on the first line and $`s_2(k) = -1 + 2[4 \mid k]`$ on the second. Let

```math
G_1(z) = \Theta(z/8) - 2\Theta(z/4) + 2\Theta(z/2), \qquad G_2(z) = 2\Theta(z/2) - \Theta(z/8).
```

- For $`\mathrm{Im}\, w > 0`$, $`\pi\cot`$ and the Gauss sum $`\sum_{r \bmod 8} \chi_{-8}(r)\, e^{2\pi i \nu r/8} = 2\sqrt2\, i\, \chi_{-8}(\nu)`$ give $`\sum_j \chi_{-8}(j)/(j + w) = (\pi/\sqrt2) \sum_{\nu \ge 1} \chi_{-8}(\nu)\, e^{2\pi i \nu w/8}`$. The $`k = 0`$ term is $`2L(1, \chi_{-8}) = \pi/\sqrt2`$, and $`\pm k`$ give the same sum.
- Hecke's correction term of weight 1 is the same at every class of $`(j, k)`$ mod 8, and cancels as $`\sum_j \chi_{-8}(j) = 0`$.
- So $`\sum \chi_{-8}(j)\, s(k)/(j + kz) = (\pi/\sqrt2)\bigl(1 + 2\sum_N c(N)\, e^{2\pi i N z/8}\bigr)`$ with $`c(N) = \sum_{k\nu = N} s(k)\, \chi_{-8}(\nu)`$. As $`\Theta`$ has $`r(N) = 2\sum_{d \mid N} \chi_{-8}(d)`$ terms of norm $`N`$, splitting $`s`$ into indicators makes $`2c(N)`$ the coefficient of $`G`$.

As $`1/\bar\beta = \overline{1/(m(j + kz))}`$,

```math
\frac{\sqrt2\, m}{\pi}\, E(\mathfrak b) = \overline{G(z)}.
```

**Poisson.** $`k \equiv ul \pmod n`$ exactly when $`n' \mid d = k - l`$ and $`l \equiv d/(u - 1) \pmod m`$. Put $`d = n't`$ and $`L = (k + l)/2`$, so $`k^2 - l^2 = 2dL`$ and $`k^2 + l^2 = 2L^2 + d^2/2`$, and take $`h`$ odd with $`h \equiv (1 + u)/(1 - u) \pmod m`$. Poisson summation over $`L`$ in its class mod $`m`$, with $`\int e^{-2\pi\sqrt2 L^2/n^2}\, dL = n/2^{3/4}`$, gives

```math
2^{3/4}\, T_u = \frac nm \sum_{M, t} e^{\pi i h n' t M/m}\, e^{-\pi N(\alpha)/(2\sqrt2\, m^2)}, \qquad \alpha = nM + t(b + \sqrt{-2}).
```

- The $`\alpha`$ form $`\bar q\, \mathbb Z[\sqrt{-2}]`$: $`\alpha = \bar q\gamma`$ with $`\gamma = Mq + t\gamma_0`$, $`\gamma_0 = (b + \sqrt{-2})/\bar q`$, so $`N(\alpha) = nN(\gamma)`$, and $`\gamma`$ runs over $`\mathbb Z[\sqrt{-2}]`$ once. $`N(\gamma) = nM^2 + 2bMt + nct^2`$ with $`c = (b^2 + 2)/n^2`$.
- As $`b^2 \equiv -2`$, $`xb + 2h \equiv 0 \pmod m`$. With $`8 \mid x`$, the phase is $`e^{-2\pi i x n' N(\gamma)/(8m)}\, (-1)^{Mt}`$, so the term of $`\gamma`$ is $`(-1)^{Mt}`$ times that of $`\overline{\Theta(z/8)}`$.
- $`q \equiv 1 + q_2\sqrt{-2}`$ and $`\gamma_0 = (b + \sqrt{-2})\, q/n \equiv b + (1 + bq_2)\sqrt{-2} \pmod 2`$ are a basis mod 2. At $`b`$ odd, $`Mt`$ is odd exactly at $`\gamma \equiv \sqrt{-2} \pmod 2`$. These $`\gamma = \sqrt{-2}\,\delta`$ with $`\delta`$ odd give $`-2(\Theta(z/4) - \Theta(z/2))`$, and the sum is $`\overline{G_1(z)}`$.
- Let $`T''_u = \sum (-4/k)(-4/l)\, e^{2\pi i (k^2\tau - l^2\bar\tau)/4}`$ over odd $`k \equiv ul`$, so $`|\vartheta_\varphi(\tau/4)|^2 = \sum_u \varphi(u)\, T''_u`$. Here $`d = 2n't`$ and $`(-4/k)(-4/l) = (-1)^t`$. The sum over odd $`l`$ in a class mod $`2m`$ has the Gaussian of $`T_u`$. The class of $`L`$ mod $`2m`$ has the residue mod $`m`$ that $`k + l`$ has in $`T_u`$ and the other parity, so it is shifted by $`m`$, which gives $`(-1)^M`$. The sign $`(-1)^{Mt + M + t}`$ is $`+1`$ exactly at $`\gamma \in 2\mathbb Z[\sqrt{-2}]`$, which gives $`\overline{G_2(z)}`$ at every $`b`$.
- At $`m = 1`$ the same holds with $`x = 0`$ and $`h = 1`$.

So $`2^{3/4}\, T_u = (n/m)\, \overline{G_1(z)}`$ at odd $`b`$ and $`2^{3/4}\, T''_u = (n/m)\, \overline{G_2(z)}`$. With the expansion, at every line,

```math
T_u = 2^{-1/4}\, \frac n\pi\, E(\mathfrak b_u), \qquad T''_u = 2^{-1/4}\, \frac n\pi\, E(\mathfrak b_u),
```

each with the weights of its line. Summing against $`\varphi`$ gives both lines. ∎

## The second line of (158)

$`E^{(-n)}`$ is $`y^2 = x^3 - 4nx^2 + 2n^2x`$, with $`\Delta = 2^9 n^6`$ and $`c_4 = 160n^2`$, so the model is minimal.

- **Period.** The roots are $`0 < n(2 - \sqrt2) < n(2 + \sqrt2)`$, so $`E^{(-n)}(\mathbb R)`$ has two components and $`\Omega = 4K(k)/\sqrt{n(2 + \sqrt2)}`$ with $`k = \sqrt2 - 1`$. This $`k`$ is the singular modulus with $`K'/K = \sqrt2`$, and Jacobi's $`\theta_4(\sqrt{-2})^2 = 2k'K/\pi`$ gives $`\Omega\sqrt n = 2^{1/4}\, \pi\, \theta_4(\sqrt{-2})^2`$.
- **Torsion.** $`(0, 0)`$ has order 2. At the inert primes 5 and 7, $`a_p = 0`$, so $`\# E(\mathbb F_5) = 6`$ and $`\# E(\mathbb F_7) = 8`$, and the torsion, which injects at odd primes of good reduction, has order 2.
- **Tamagawa numbers.** At $`p \mid n`$ the type is $`I_0^*`$, and $`c_p`$ is 1 plus the number of roots of $`x^3 - 4x^2 + 2x`$ mod $`p`$: 4 at $`p \equiv 1`$ and 2 at $`p \equiv 3 \pmod 8`$. Over $`\mathbb Q_2`$ the curve depends on $`-n`$ mod 8 only, and Tate's algorithm gives $`c_2 = 2`$ at $`n = 1`$ and $`n = 3`$.

The formula of Birch and Swinnerton-Dyer then reads $`L(E^{(-n)}, 1) = \Omega\, c_n\, Ш/2`$, and with the $`L`$ line,

```math
|\vartheta_n|^2 = \frac{2^{3/4}\, n}{\pi}\, L(E^{(-n)}, 1) = c_n\, Ш\, \theta_4(\sqrt{-2})^2\, \sqrt n.
```

Where $`L \ne 0`$, [Burungale and Flach](https://arxiv.org/abs/2206.09874), Corollary 2, prove the formula for every CM elliptic curve over $`\mathbb Q`$, so $`Ш`$ is the order of the Tate–Shafarevich group, a square by Cassels–Tate. Where $`L = 0`$, $`\vartheta_n = 0`$. With the phase, $`\vartheta_n^2 = \sigma_n\, c_n\, Ш\, \theta_4(\sqrt{-2})^2\, \lambda`$, and (158) is proved. ∎

## Checks

[sqrt2lines.py](../laws/sqrt2lines.py), output in [sqrt2lines.txt](../results/sqrt2lines.txt):

- Each step at all 1,596 lines of 14 $`n`$, 372 of them mixed ($`1 < m < n`$), up to $`561 = 3 \cdot 11 \cdot 17`$ and $`697 = 17 \cdot 41`$, on the first line, on the second at $`b \equiv 0 \pmod 8`$, and on the second at odd $`b`$.
- Both lines and the summed Hecke step against PARI at all 90 characters of $`n = 3, 11, 17, 19, 41, 33`$.
- The period, the torsion and the Tamagawa numbers at all 53 $`n`$ below 400, and $`K'/K = \sqrt2`$ and Jacobi's identity in mpmath at 40 digits.

Controls, counted where they predict a different value: $`x \equiv 4 \pmod 8`$ in the expansion, the other $`G`$ in the Poisson step and the other weights in the per-line identity hold at none of the lines; $`\theta_{\bar\varphi}`$ for $`\theta_\varphi`$ against PARI at none of the 80 pairs of a complex $`\varphi`$ and a line with $`L \ne 0`$.

[Law158Line.lean](../lean/ThetaLaws/Sqrt2/Law158Line.lean) proves the norm of $`\gamma`$, the phase congruence mod $`8m`$, the classes mod 2, the weight $`\chi_{-8}(mj) = \chi_{-8}(j)`$, the sign of $`T''_u`$, and the coefficients of both expansions against the points of $`a^2 + 2c^2 = N`$ for $`N \le 300`$.
