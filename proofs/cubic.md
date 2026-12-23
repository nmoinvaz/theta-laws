# Proofs: sums of two cubes

The statements are on the pages listed in the [README](../README.md#1-laws), and the notation is on [notation.md](../docs/notation.md).

## Law (19)

Both $`L`$-value lines follow from one identity per line of $`\mathbb{Z}[\omega]/p`$.

Let $`\lambda`$ run over the $`p - 1`$ lines other than $`q`$ and $`\bar q`$: $`\lambda = 1`$, and $`\lambda = x + \omega`$ with $`x \equiv 2 \pmod 3`$. Let $`\mathfrak{b}_\lambda = \mathbb{Z}\lambda + p\,\mathbb{Z}[\omega]`$ and $`u \equiv \bar\lambda/\lambda \pmod q`$. Each $`\beta`$ prime to $`p`$ lies in one $`\mathfrak{b}_\lambda`$, and $`\bar\beta/\beta \equiv u`$ there. The $`\beta \in p\,\mathbb{Z}[\omega]`$ lie in every $`\mathfrak{b}_\lambda`$ and cancel, since $`\lambda \mapsto u`$ is onto $`(\mathbb{Z}/p)^\times`$ and $`\varphi \ne 1`$. So, with Hecke's limit at $`s = 1`$,

```math
L(E \otimes \varphi, 1) = \sum_\lambda \varphi(u)\, E(\mathfrak{b}_\lambda), \qquad L(E^{(-2)} \otimes \varphi, 1) = \sum_\lambda \varphi(u)\, E'(\mathfrak{b}_\lambda),
```

with $`E(\mathfrak{b}) = \sum 1/\bar\beta`$ over $`\beta \in \mathfrak{b}`$, $`\beta \equiv 1 \pmod{2\sqrt{-3}}`$, and $`E'(\mathfrak{b})`$ the same with weights $`(-2/N\beta)`$. On the theta side let $`T_u = \sum_{k \equiv ul\ (p)} e^{2\pi i (k^2 \tau - l^2 \bar\tau)}`$, and $`T'_u`$ the same at $`\tau + \frac12`$. As $`\varphi(0) = 0`$, $`|\theta_\varphi(\tau)|^2 = \sum_u \varphi(u)\, T_u`$ and $`|\theta_\varphi(\tau + \frac12)|^2 = \sum_u \varphi(u)\, T'_u`$.

**Cube roots.** Each $`\beta`$ prime to 6 is $`\equiv \pm\zeta \pmod{2\sqrt{-3}}`$ for one cube root of unity $`\zeta`$. Let $`E_m(\mathfrak{b}) = \sum \bar\zeta^m/\bar\beta`$ over $`\beta \in \mathfrak{b}`$, $`\beta \equiv \zeta`$. Then $`E = (E_0 + E_1 + E_2)/3`$. As $`\zeta(\varepsilon\beta) = \varepsilon\, \zeta(\beta)`$ and $`1/\overline{\varepsilon\beta} = \varepsilon/\bar\beta`$, $`E_m(\varepsilon\mathfrak{b}) = \varepsilon^{1-m} E_m(\mathfrak{b})`$ for $`\varepsilon^3 = 1`$.

**Expansion.** For $`\lambda = x + \omega`$ put $`z = (x + \omega)/p`$, $`\eta = (-1)^x i`$ and $`\nu = p`$. For $`\lambda = 1`$ put $`z = p(\omega - 1)`$, $`\eta = -i`$ and $`\nu = 1`$. Then $`\beta = \nu(j + kz)`$ with $`j, k \in \mathbb{Z}`$. Mod $`\sqrt{-3}`$, $`\beta \equiv j`$. Mod 2, $`\beta \equiv j`$ for even $`k`$, and $`j + x + \omega`$ for odd $`k`$ (with $`x = 1`$ for $`\lambda = 1`$). Let $`A(z) = \sum e^{2\pi i N(\gamma) z}`$ over $`\gamma \equiv 1 \pmod 2`$, and $`A_\chi(z)`$ the same with weights $`(-1/N\gamma)`$. Put

```math
a = \overline{\Theta_K(2z/3)}, \qquad \alpha = \overline{A(z/6)}, \qquad a' = \overline{\Theta_K(8z/3) - A(2z/3)}, \qquad \alpha' = \overline{A_\chi(z/6)}.
```

Hecke's Fourier expansion of $`\sum 1/(j + kz)`$ over residue classes of $`(j, k)`$ gives

```math
\frac{2\sqrt3\, \nu}{\pi}\, E_1 = a + \sqrt3\, \eta\alpha, \qquad \frac{2\sqrt3\, \nu}{\pi}\, E_2 = a - \sqrt3\, \eta\alpha, \qquad \frac{2\sqrt3\, \nu}{\pi}\, E' = a' + (-1/p)\, \eta\alpha'.
```

- Let $`r(n) = \sum_{d \mid n} (d/3)`$. $`\Theta_K`$ has $`6r(n)`$ terms of norm $`n`$, and each odd class mod 2 has $`2r(n)`$.
- In $`\sum \zeta^m/(j + kz)`$, the coefficient of $`e^{\pi i n z/3}`$ is $`\pi\sqrt3\, r(n/4)`$ for $`4 \mid n`$, 0 for $`n \equiv 2 \pmod 4`$, and $`\mp(-1)^x \pi i\, r(n)`$ for odd $`n`$, for $`m = 1, 2`$. The weights $`\zeta^m`$ enter through $`\sin(\pi n j/3)`$ summed over $`j \in \{1, 4\}`$ mod 6.
- With $`(-2/N\beta)`$, $`k \equiv 0 \pmod 4`$ has $`(-2/N\beta) = +1`$ for $`8 \mid k`$ and $`-1`$ otherwise, which gives $`\Theta_K(8z/3) - A(2z/3)`$. $`k \equiv 2 \pmod 4`$ gives $`(-2/N\beta) = -(-1/\tfrac{k}{2}\, j\, p\, (2x - 1))`$, and so the odd-norm terms of $`A_\chi`$.

**Poisson.** For $`u \ne 1`$, put $`d = k - l`$ and sum over $`l \equiv d/(u-1) \pmod p`$ by Poisson summation. With $`h \equiv (1+u)/(1-u) \pmod p`$ odd, this gives

```math
\sqrt{2\sqrt3}\; T_u = \sum_{m, t} e^{\pi i h t m / p}\, e^{-\pi N(\alpha)/(2\sqrt3\, p^2)}, \qquad \alpha = pm + t(b + \sqrt{-3}),
```

and the same for $`T'_u`$ with an extra $`(-1)^t`$, since $`(-1)^{k+l} = (-1)^d`$.

- The $`\alpha`$ are $`\bar q\gamma`$ with $`\gamma = mq + 2t\gamma_0`$, $`\gamma_0 = (b + \sqrt{-3})/(2\bar q)`$, and $`N(\alpha) = pN(\gamma)`$. As $`b \equiv 2w + 1 \pmod q`$, $`h/b \equiv (1 - 2x)/3 \pmod p`$. The phase is then $`e^{\pi i (1-2x)(N(\gamma) - pm^2)/(6p)}`$.
- Even $`m`$ give $`\gamma \in 2\mathbb{Z}[\omega]`$, and so $`a`$. Odd $`m`$ give $`\gamma \in q + 2\mathbb{Z}[\omega]`$, with the extra phase $`i^{(2x-1)/3} = \eta`$, and so $`\eta\alpha`$. Multiplying by $`\omega`$ permutes the three odd classes, so each sums to $`A`$.
- In $`T'_u`$, for even $`m`$, $`(-1)^t`$ is $`+1`$ on $`\gamma/2 \in 2\mathbb{Z}[\omega] \cup (q + 2\mathbb{Z}[\omega])`$ and $`-1`$ on the other two odd classes. That gives $`a'`$. For odd $`m`$, $`\gamma = q + 2\delta`$ has $`N(\gamma) = p + 2\,\mathrm{Tr}(\bar q\delta) + 4N(\delta)`$ and $`t \equiv \mathrm{Tr}(\bar q \delta) \pmod 2`$. So $`(-1)^t = (-1)^{(N(\gamma) - p)/2}`$, which gives $`(-1/p)\, \eta\alpha'`$.
- For $`\lambda = 1`$, Poisson summation along $`(1, 1)`$ gives the same with a factor $`p`$.

So $`\sqrt{2\sqrt3}\, T_u = (p/\nu)(a + \eta\alpha)`$ and $`\sqrt{2\sqrt3}\, T'_u = (p/\nu)(a' + (-1/p)\, \eta\alpha')`$. With the expansion, at every line,

```math
\sqrt{2\sqrt3}\; T_u = \frac{p}{\pi} \bigl[(\sqrt3 + 1)\, E_1(\mathfrak{b}_\lambda) + (\sqrt3 - 1)\, E_2(\mathfrak{b}_\lambda)\bigr], \qquad T'_u = 12^{1/4}\, \frac{p}{\pi}\, E'(\mathfrak{b}_\lambda).
```

**Summing against $`\varphi`$.** The second identity gives the third line of (19) for every $`\varphi`$. For the first, the lines $`\varepsilon\lambda`$ have $`u w^j`$ for $`\varepsilon = \omega^j`$. So by $`E_m(\varepsilon\mathfrak{b}) = \varepsilon^{1-m}E_m(\mathfrak{b})`$, $`\sum_\lambda \varphi(u)\, E_m(\mathfrak{b}_\lambda) = 0`$ unless $`\varphi(w) = \omega^{m-1}`$.

- If $`\varphi(w) = 1`$, only $`E_1`$ is left: $`L = \frac13 \sum \varphi(u) E_1`$ and $`|\theta_\varphi|^2 = 3(\sqrt3 + 1)\, pL/(\pi\sqrt{2\sqrt3}) = \sqrt{9 + 6\sqrt3}\, pL/\pi`$.
- If $`\varphi(w) = \omega`$, only $`E_2`$ is left, and $`3(\sqrt3 - 1)/\sqrt{2\sqrt3} = \sqrt{6\sqrt3 - 9}`$.
- If $`\varphi(w) = \omega^2`$, neither is left, so $`\theta_\varphi(\tau) = 0`$. Let $`R(r) = \theta_r + \omega^2\theta_{wr} + \omega\theta_{w^2 r}`$. Then $`\sum_r \varphi(r) R(r)`$ is $`3\theta_\varphi(\tau)`$ if $`\varphi(w) = \omega^2`$ and 0 otherwise. So $`R = 0`$, the second line. ∎

The proof needs no Shimura reciprocity, which Guo–Ye–Yin use at discriminant $`-4`$: each $`T_u`$ matches one line. For $`\varphi(w) = \omega^2`$, $`L(E \otimes \varphi, 1)`$ comes from $`E_0`$ alone, and $`(2\sqrt3\, \nu/\pi)\, E_0 = \overline{\Theta_K(z/3)}`$.

**$`L = 0`$ at even $`\varphi`$ with $`\varphi(w) = \omega^2`$.** Let $`\chi'(\beta) = \beta\, \varphi(\bar\beta/\beta \bmod q)\, \epsilon'(\beta)`$, with $`\epsilon'(\beta) = \pm 1`$ for $`\beta \equiv \pm 1 \pmod{\sqrt{-3}}`$. It is 1 at the units, since $`\chi'(\omega) = \omega\, \varphi(w) = 1`$ and $`\chi'(-1) = (-1)(-1)`$. So $`\chi'`$ is a Hecke character of conductor $`\mathfrak{f} = \sqrt{-3}\, p`$. It agrees with the terms of $`L(E \otimes \varphi, s)`$, which omit the $`\beta`$ divisible by 2. As 2 is inert and $`\chi'(2) = -2`$,

```math
L(E \otimes \varphi, s) = (1 + 2 \cdot 4^{-s})\, L(\chi', s).
```

Both are real on the real line, so the sign $`W`$ of the functional equation is $`\pm 1`$. By Hecke, $`W`$ is a fourth root of unity fixed by the type at infinity and by $`\gamma`$, times $`\tau(\varepsilon)/\sqrt{N\mathfrak{f}}`$. Here $`\varepsilon(x) = \chi'(x)/x`$, $`\mathfrak{f}\mathfrak{d} = (\gamma)`$ with $`\gamma = -3p`$, and $`\tau(\varepsilon) = \sum_{x \bmod \mathfrak{f}} \varepsilon(x)\, e^{2\pi i\, \mathrm{Tr}(x/\gamma)}`$. Split $`x`$ into $`x \bmod \sqrt{-3}`$ and $`(s, t) = (x \bmod q,\ x \bmod \bar q)`$. Then $`\varepsilon(x) = \pm\varphi(t)\, \bar\varphi(s)`$, $`\mathrm{Tr}(x) \equiv s + t \pmod p`$ and $`\mathrm{Tr}(x) \equiv \pm 2 \pmod 3`$. With $`1/(3p) = a/3 + c/p`$ and $`a \equiv 1 \pmod 3`$,

```math
\tau(\varepsilon) = \bigl(e^{-4\pi i/3} - e^{4\pi i/3}\bigr)\, g(\bar\varphi)\, g(\varphi) = i\sqrt3\, \varphi(-1)\, p,
```

with $`g`$ the Gauss sum mod $`p`$. So $`W = \kappa\, \varphi(-1)`$ for one $`\kappa = \pm 1`$ at every $`p`$. At $`p = 7`$ the odd $`\varphi`$ has $`L(E \otimes \varphi, 1) = 1.8138\ldots \ne 0`$, so $`\kappa = -1`$. Hence $`W = -\varphi(-1)`$, and $`L(E \otimes \varphi, 1) = 0`$ for even $`\varphi`$. ∎

At $`\varphi(w) \ne \omega^2`$, $`\mathfrak{f} = 2\sqrt{-3}\, p`$, and the same sum, with a factor 2 from $`\mathbb{F}_4`$ and $`a \equiv 2 \pmod 3`$, gives $`W = \varphi(-1)`$. With PARI's normalization, $`W = i\,\tau(\varepsilon)/\sqrt{N\mathfrak{f}}`$ at all 197 characters.

(19) at composite $`n`$, with a fourth line, is proved in [composite-19.md](composite-19.md).

## Law (20)

Take $`q = \bar\pi_1`$, so that $`\varphi(\beta/\bar\beta \bmod \pi_1) = \varphi(\bar\beta/\beta \bmod q)`$ and $`w = w_1^2`$. The Hecke step of (19), with $`\beta \equiv 1 \pmod 3`$ in place of $`\beta \equiv 1 \pmod{2\sqrt{-3}}`$, gives $`L(F \otimes \varphi, 1) = \sum_\lambda \varphi(u)\, F(\mathfrak{b}_\lambda)`$, with $`F(\mathfrak{b}) = \sum 1/\bar\beta`$ over $`\beta \in \mathfrak{b}`$, $`\beta \equiv 1 \pmod 3`$.

**Sixth roots.** Each $`\beta`$ prime to 3 is $`\equiv \zeta_\beta \pmod 3`$ for one sixth root of unity $`\zeta_\beta`$. Let $`G_a(\mathfrak{b}) = \sum \zeta_\beta^a/\bar\beta`$ over $`\beta \in \mathfrak{b}`$ prime to 3. The terms of $`\beta`$ and $`-\beta`$ cancel for even $`a`$, so $`F = (G_1 + G_3 + G_5)/6`$. As $`\zeta_{\omega\beta} = \omega\, \zeta_\beta`$, $`G_a(\omega\mathfrak{b}) = \omega^{a+1} G_a(\mathfrak{b})`$. The line $`\omega\lambda`$ has $`u w`$, so $`\sum_\lambda \varphi(u)\, G_a(\mathfrak{b}_\lambda) = 0`$ unless $`\varphi(w_1) = \omega^{a+1}`$: $`G_5`$ serves $`\varphi(w_1) = 1`$, $`G_3`$ serves $`\omega`$ and $`G_1`$ serves $`\omega^2`$.

**The sign.** Let $`\chi((\beta)) = \beta\, \varphi(\beta/\bar\beta \bmod \pi_1)`$ for $`\beta \equiv 1 \pmod 3`$, so $`L(F \otimes \varphi, s) = L(\chi, s)`$. The generator $`\beta \equiv 1 \pmod 3`$ of $`(x)`$ is $`\bar\zeta_x x`$, so $`\chi((x)) = \varepsilon(x)\, x`$ with

```math
\varepsilon(x) = \bar\zeta_x\, \varphi(\bar\zeta_x^2 \bmod \pi_1)\, \varphi(x/\bar x \bmod \pi_1).
```

Its part mod 3, $`\bar\zeta\, \varphi(\bar\zeta^2 \bmod \pi_1)`$ at a unit $`\zeta`$, is trivial on the cube roots of unity, which are $`\equiv 1 \pmod{\sqrt{-3}}`$, only when $`\varphi(w_1) = \omega`$. Then $`\chi`$ is the $`\chi'`$ of (19), as $`\beta\, \varphi(\beta/\bar\beta \bmod \pi_1) = \beta\, \varphi(\bar\beta/\beta \bmod q)`$, and $`W = -\varphi(-1)`$. Otherwise $`\mathfrak{f} = 3p`$ and $`\gamma = 3\sqrt{-3}\, p`$. Write $`x = py + 3z`$, with $`y \bmod 3`$ and $`z \bmod p`$. As $`p \equiv 1 \pmod 3`$, $`x \equiv y \pmod 3`$ and $`x/\bar x \equiv z/\bar z \pmod{\pi_1}`$, so $`\varepsilon(x)`$ is a factor at $`y`$ times $`\varphi(z/\bar z \bmod \pi_1)`$, and $`\mathrm{Tr}(x/\gamma) = \mathrm{Tr}(y/3\sqrt{-3}) + \mathrm{Tr}(z/\sqrt{-3}\, p)`$.

- For $`z = c + d\omega`$, $`\mathrm{Tr}(z/\sqrt{-3}) = d`$, and $`d \equiv (s - t)/r \pmod p`$, with $`(s, t) = (z \bmod \pi_1,\ z \bmod \bar\pi_1)`$ and $`r \equiv \sqrt{-3} \pmod{\pi_1}`$. So the sum over $`z`$ is $`\varphi(-1)\, g(\varphi)\, g(\bar\varphi) = p`$.
- The sum over $`y`$ runs over the six units, and $`\mathrm{Tr}(y/3\sqrt{-3}) = d_y/3`$.

```math
\tau(\varepsilon) = p\, (\omega - \omega^2)\, \bigl(\omega^2 \varphi(w_1) - \omega\, \varphi(w_1)^2\bigr) = \begin{cases} 3p & \varphi(w_1) = 1 \\ -3p & \varphi(w_1) = \omega^2. \end{cases}
```

$`L(\chi, s)`$ is real on the real line, so $`W = \pm 1`$. By Hecke, $`W = \kappa'' \tau(\varepsilon)/(3p)`$, with $`\kappa''`$ fixed by the type at infinity and the argument of $`\gamma`$, so the same at every $`p`$. At $`p = 7`$ the quadratic $`\varphi`$ has $`\varphi(w_1) = 1`$ and $`L(F \otimes \varphi, 1) = 1.1565\ldots \ne 0`$, so $`\kappa'' = 1`$. Hence $`W = -1`$ and $`L(F \otimes \varphi, 1) = 0`$ at $`\varphi(w_1) = \omega^2`$. ∎

**$`G_1 = 0`$.** By the rotation, $`\sum_\lambda \varphi(u)\, G_1(\mathfrak{b}_\lambda)`$ is 0 unless $`\varphi(w_1) = \omega^2`$, the trivial $`\varphi`$ included. At $`\varphi(w_1) = \omega^2`$ it is $`6L(F \otimes \varphi, 1) = 0`$. A function on the $`p - 1`$ lines whose sum against every character is 0 vanishes, so $`G_1(\mathfrak{b}_\lambda) = 0`$ at every line. ∎

**The lines.** Let $`X_u = \sum_{k \bmod p} \theta_{r(uk)}\, \overline{\theta_{r(k)}}`$ and $`Y_u`$ the same for $`\vartheta`$, so that $`|\theta_\varphi|^2 = \sum_u \varphi(u)\, X_u`$ and $`|\vartheta_\varphi|^2 = \sum_u \varphi(u)\, Y_u`$. At every line, with $`\lambda' = \sqrt{-3}\,\lambda`$ the line of $`-u`$ and $`H = G_3 + 2G_5`$,

```math
X_u = \frac{3^{5/4}\, p}{4\pi}\, G_5(\mathfrak{b}_\lambda), \qquad Y_u = \frac{p}{4\pi \cdot 3^{1/4}} \bigl[H(\mathfrak{b}_\lambda) - H(\mathfrak{b}_{\lambda'})\bigr].
```

Take $`z`$ and $`\nu`$ as in (19), and $`z_9 = (x_9 + \omega)/p`$ with $`x_9 \equiv x \pmod p`$ and $`x_9 \equiv 5 \pmod 9`$, or $`z_9 = z + 6`$ for $`\lambda = 1`$. Both sides of each identity are one theta series of the line:

```math
X_u = 3^{-1/4}\, \frac{p}{\nu}\, \overline{B(z/3)}, \qquad \nu\, G_5(\mathfrak{b}_\lambda) = \frac{4\pi}{3\sqrt3}\, \overline{B(z/3)}, \qquad Y_u = 3^{-3/4}\, \frac{p}{\nu}\, \overline{\Theta_3(z_9/9)}, \qquad \nu \bigl[H(\mathfrak{b}_\lambda) - H(\mathfrak{b}_{\lambda'})\bigr] = \frac{4\pi}{\sqrt3}\, \overline{\Theta_3(z_9/9)}.
```

Here $`B(\tau) = \sum_\gamma \omega^{-(\gamma \bmod \sqrt{-3})}\, e^{2\pi i N(\gamma) \tau}`$ over $`\gamma \in \mathbb{Z}[\omega]`$, which is the Borweins' cubic theta function $`b = \eta(\tau)^3/\eta(3\tau)`$ (Matsuda, (1.1) and (1.8)). $`\Theta_3(\tau) = \sum e^{2\pi i N(\gamma) \tau}`$ over $`\gamma \in \mathbb{Z}[3\omega]`$, the order of discriminant $`-27`$.

**Thetas as characters.** Put $`m = 6pn + 6r - p`$ in $`\theta_r`$ and $`m = 2pn + 2r + p`$ in $`\vartheta_r`$. As $`r \equiv 1 \pmod 6`$ and $`r`$ is odd, $`(-1)^n`$ is $`(-1/p)(-1/m)`$ and $`-(-1/p)(-1/m)`$, so

```math
\theta_{r(k)} = \Bigl(\frac{-1}{p}\Bigr) \sum_{\substack{m \equiv 5 \ (6) \\ m \equiv 6k \ (p)}} \Bigl(\frac{-1}{m}\Bigr)\, e^{\pi i m^2 \tau_R/36p^2}, \qquad \vartheta_{r(k)} = -\Bigl(\frac{-1}{p}\Bigr) \sum_{\substack{m \text{ odd} \\ m \equiv 2k \ (p)}} \Bigl(\frac{-1}{m}\Bigr)\, e^{3\pi i m^2 \tau_R/4p^2}.
```

**Poisson.** For $`u \ne 1`$, put $`m_1 = m_2 + d`$ in $`X_u`$ and sum over $`m_2`$ by Poisson summation mod $`12p`$. The weights vanish unless $`d = 6d'`$ and $`t = 2t'`$. In $`Y_u`$, mod $`4p`$, they force $`d = 2d'`$ and $`t = 2t'`$. With $`h \equiv (u + 1)/(u - 1) \pmod p`$ odd,

```math
X_u = 3^{-1/4} \sum_{d', t'} (-1)^{d'}\, e^{-\pi i t'/3}\, e^{\pi i h t'd'/p}\, e^{-\pi |d'\tau_R - pt'|^2/\sqrt3\, p^2}, \qquad Y_u = 3^{-3/4} \sum_{d', t'} (-1)^{d' + t'}\, e^{\pi i h t'd'/p}\, e^{-\pi |3d'\tau_R - pt'|^2/3\sqrt3\, p^2}.
```

- $`\mathbb{Z}p + \mathbb{Z}\tau_R`$ has index $`p`$ in $`\mathbb{Z}[\omega]`$ and contains $`\tau_R \equiv 0 \pmod{\pi_1}`$, so it is $`\pi_1 \mathbb{Z}[\omega]`$. So $`d'\tau_R - pt' = \pi_1\gamma`$ with $`\gamma \in \mathbb{Z}[\omega]`$. Likewise $`3d'\tau_R - pt' = \pi_1\gamma`$ with $`\gamma \in \mathbb{Z} + 3\mathbb{Z}[\omega] = \mathbb{Z}[3\omega]`$, as $`\pi_1 \equiv 1 \pmod 3`$. The Gaussians are then $`|e^{2\pi i N(\gamma) z/3}|`$ and $`|e^{2\pi i N(\gamma) z_9/9}|`$.
- $`u \equiv (x + w_1)/(x + w_1^2)`$ and $`b' \equiv 2w_1 + 1 \pmod p`$, so $`hb' \equiv 2x - 1`$. Also $`N(\gamma) = Cd'^2 + b'd't' + pt'^2`$ for $`\theta`$ and $`9Cd'^2 + 3b'd't' + pt'^2`$ for $`\vartheta`$, with $`C = (b'^2 + 3)/4p`$ an odd multiple of $`3p`$. As $`b'^2 \equiv -3 \pmod p`$, $`ht'd'`$ is $`(1 - 2x)N(\gamma)/3`$ or $`(1 - 2x_9)N(\gamma)/9`$ mod $`p`$, and mod 2 the signs cancel. What is left is $`\omega^{t'}`$ times $`\overline{e^{2\pi i N(\gamma) z/3}}`$ for $`\theta`$, and exactly $`\overline{e^{2\pi i N(\gamma) z_9/9}}`$ for $`\vartheta`$.
- $`t' \equiv -\gamma \pmod{\sqrt{-3}}`$, since $`\tau_R \equiv 0`$ and $`\pi_1 \equiv p \equiv 1`$ there. So $`\omega^{t'} = \omega^{-(\gamma \bmod \sqrt{-3})}`$, which gives $`B`$.
- For $`\lambda = 1`$, $`u = 1`$ forces $`p \mid d`$ and $`p \mid t`$. The same steps give the factor $`p`$, at $`z = p(\omega - 1)`$ and $`z_9 = z + 6`$.

**Expansion of $`G_5`$.** Write $`\beta = \nu(j + kz)`$. Mod 3, $`\beta \equiv (j + 2k) + k\omega`$, as $`p \equiv 1`$ and $`x \equiv 2`$. So $`\nu G_5`$ is the conjugate of $`\sum \zeta_\beta/(j + kz)`$. By Hecke's expansion over $`j \bmod 3`$, its coefficient of $`e^{2\pi i n z/3}`$ is

```math
-\frac{4\pi i}{3} \sum_{km = n}\ \sum_{j \bmod 3} \zeta_{(j + 2k) + k\omega}\, \omega^{mj} = \frac{4\pi}{\sqrt3} \sum_{km = n} \chi(k + m), \qquad \chi = (\cdot/3).
```

- With $`r(n) = \sum_{d \mid n} \chi(d)`$, the sum over $`km = n`$ is $`-r(n)`$ if $`3 \nmid n`$: $`k \equiv m`$ and $`\chi(2k) = -\chi(k)`$ if $`\chi(n) = 1`$, and $`k \equiv -m`$ if $`\chi(n) = -1`$, where $`r(n) = 0`$. If $`3 \mid n`$, only the pairs with one of $`k, m`$ prime to 3 count, and they give $`2r(n/3)`$.
- Over the six associates of $`\gamma`$, $`\omega^{-(\gamma \bmod \sqrt{-3})}`$ sums to 6 if $`\sqrt{-3} \mid \gamma`$ and to $`-3`$ otherwise. So $`B`$ has coefficients $`-3r(n)`$ for $`3 \nmid n`$ and $`6r(n/3)`$ for $`3 \mid n`$.
- Constant terms: $`k = 0`$ gives $`2L(1, \chi) = 2\pi/3\sqrt3`$. The constant of the terms at $`\pm k`$ is $`(2\pi/\sqrt3)\, \chi(k)`$. Summed with Hecke's weight $`|k|^{-2s}`$, they give $`(2\pi/\sqrt3)\, L(0, \chi) = 2\pi/3\sqrt3`$.

**Expansion of $`H(\mathfrak{b}_\lambda) - H(\mathfrak{b}_{\lambda'})`$.** As $`\sqrt{-3}\,\mathfrak{b}_{\lambda'} = \mathfrak{b}_\lambda \cap \sqrt{-3}\,\mathbb{Z}[\omega]`$, the difference is $`\sum \kappa(\beta)/\bar\beta`$ over $`\beta \in \mathfrak{b}_\lambda`$. Here $`\kappa(\beta)`$ is $`\zeta^3 + 2\zeta^5`$ at $`\zeta = \zeta_\beta`$ if $`\sqrt{-3} \nmid \beta`$, $`\sqrt{-3}\,(\zeta^3 + 2\zeta^5)`$ at $`\zeta = \zeta_{\beta/\sqrt{-3}}`$ if $`\sqrt{-3} \parallel \beta`$, and 0 if $`3 \mid \beta`$.

- $`\kappa`$ depends on $`\beta \bmod 3\sqrt{-3}`$, is odd, is $`3\chi`$ on $`\mathbb{Z}`$, and is unchanged by integers $`\equiv 1 \pmod 3`$. With $`\beta = \nu(j + kz_9)`$, its Fourier coefficients over $`j \bmod 9`$ are $`3\sqrt3\, i\, f(k, m)`$, with $`f = \chi(k)\,(3[9 \mid m] + 2[m \equiv k \bmod 3])`$ for $`3 \nmid k`$ and $`f = 3\chi(m/3)\,[3 \parallel m]`$ for $`3 \mid k`$. This is a finite check over $`k`$, $`m`$ and $`p \bmod 9`$.
- $`\sum_{km = n} f(k, m)`$ is the number of $`\gamma \in \mathbb{Z}[3\omega]`$ of norm $`n`$: $`2r(n)`$ if $`3 \nmid n`$, 0 if $`3 \parallel n`$, and $`6r(n/9)`$ if $`9 \mid n`$. For $`3 \nmid n`$, $`k \equiv m`$ exactly when $`\chi(n) = 1`$. For $`3 \mid n`$, the pairs with $`9 \mid m`$ and $`3 \nmid k`$, or $`3 \parallel m`$ and $`3 \mid k`$, give $`3r`$ each.
- Constant terms: $`k = 0`$ gives $`6L(1, \chi) = 2\pi/\sqrt3`$, and the $`k \ne 0`$ give $`(2\pi/\sqrt3) \cdot 3L(0, \chi) = 2\pi/\sqrt3`$.

So the coefficients are $`(4\pi/\sqrt3)`$ times those of $`\Theta_3`$, and both identities hold at every line. ∎

**Summing against $`\varphi`$.** The left sides sum to $`|\theta_\varphi|^2`$ and $`|\vartheta_\varphi|^2`$. For odd $`\varphi`$ the $`\lambda'`$ term doubles $`H`$.

- If $`\varphi(w_1) = 1`$, only $`G_5`$ is left: $`6L = \sum \varphi(u)\, G_5`$, which gives the first line and $`c_\varphi = 2 \cdot 3^{3/4}`$.
- If $`\varphi(w_1) = \omega`$, only $`G_3`$ is left, which gives $`c_\varphi = 3^{3/4}`$.
- If $`\varphi(w_1) = \omega^2`$, $`H`$ has no part, so $`\vartheta_\varphi = 0`$. As in (19), $`\sum_r \varphi(r)\, (\vartheta_r + \omega^2 \vartheta_{w_1 r} + \omega\, \vartheta_{w_1^2 r})`$ is $`3\vartheta_\varphi`$ there and 0 otherwise, which gives the three-term relation.

With $`q = \bar\pi_1`$, $`\varphi(w) = \varphi(w_1)^2`$, so $`\varphi(w) = \omega^2`$ is $`\varphi(w_1) = \omega`$, where $`L(F \otimes \varphi, s) = L(\chi', s)`$. So at odd $`\varphi`$ with $`\varphi(w) = \omega^2`$, $`L(E \otimes \varphi, 1) = \frac32 L(F \otimes \varphi, 1) = 3^{1/4}\, \pi\, |\vartheta_\varphi|^2/(2p)`$, the last case of (19). ∎

## Law (13)

Rosu's Proposition 4.11 is $`S_p = L(E_p, 1)/(c_{3p}\, \Omega_p)`$ for $`E_p: x^3 + y^3 = p`$, with $`c_{3p} = 9`$. This is the analytic order of Ш. PARI's $`L(E_p, 1)/\mathrm{ellbsd}(E_p)`$ agrees at the 47 primes below 2,000.

- Rosu's Theorem 1.2 makes $`9 S_p`$ the square of an integer. RVZ note that $`S_p`$ is an integer, so $`S_p`$ is a square.
- If $`p = n^3 - (n-1)^3`$, then $`(n, 1-n)`$ lies on $`E_p`$. The torsion of $`E_p(\mathbb{Q})`$ is trivial, so the point has infinite order, and Coates–Wiles give $`L(E_p, 1) = 0`$. ∎

[Cubic1315.lean](../lean/ThetaLaws/Cubic1315.lean) proves the integrality and vanishing steps of (13) from Rosu's results, RVZ's integrality, the torsion and Coates–Wiles as hypotheses, with models; the row is on [lean.md](../docs/lean.md#laws-13-14-and-15).

## Law (14) and the first line of (21)

Let $`\chi = (\cdot/\bar\pi_1)_3`$ and $`g = \sum_k \chi(k)\, e^{2\pi i k/p}`$.

1. $`g^3 = pJ(\chi, \chi)`$. $`J`$ is divisible by $`\bar\pi_1`$ and has norm $`p`$. Its terms are constant on the orbits of $`x \mapsto 1 - x, 1/x`$, so $`J \equiv -1 \pmod 3`$. Hence $`J = -\bar\pi_1`$ and $`g^3 = -p\bar\pi_1`$.
2. It suffices to show $`\overline{R_p} = \bar\chi(3)\, (\bar g/\bar\pi_1)\, R_p`$. Then $`u = R_p\, p^{2/3}/g^2`$ has $`\bar u = -\bar\chi(3)\, u`$. The supplementary law of cubic reciprocity gives $`\bar\chi(3) = \omega^{(a+1)/3}`$ at $`p \equiv 1 \pmod 9`$. So $`u/(\sqrt{-3}\,\omega^{(a+1)/3})`$ is real with square $`9S_p`$, which is (14) by (13).
3. Poisson summation turns $`R_\psi(w)`$ into $`-\psi(2)\, g(\psi)\, \Phi_{\bar\psi}(-1/w)`$, with $`\Phi_\psi = \Theta_\psi/\Theta_1`$ and $`\Theta_\psi(z) = \sum_{(m,6)=1} \psi(m)\, (12/m)\, e^{\pi i m^2 z/4}`$. A Fricke involution relates $`\Phi_\psi`$ to $`\Phi_{\bar\psi}`$ through $`\eta(3z)/\eta(3p^2 z)`$.
4. Rosu's Lemma 6.4 gives that eta quotient at the CM point as $`(-1)^{(p-1)/6}\bar\pi_1`$. Her Lemma 5.4 and Proposition 5.6 move $`f_r`$ between the ideal classes $`A`$ and $`A'`$, multiplying $`R`$ by $`\bar\chi(n_A) = 1`$ and $`\bar\chi(n') = \bar\chi(3)`$, both by cubic reciprocity. Assembled, these give step 2. ∎

The same chain with $`\bar\chi`$ gives the phase in the first line of (21). For $`t'_p \in \mathbb{Z}`$:

- $`S'_p = L(E', 1)/(9\Omega_{p^2})`$ for $`E': x^3 + y^3 = p^2`$, with Rosu's $`\Omega_D = \sqrt3\, \Gamma(\tfrac13)^3/(6\pi D^{1/3})`$. Her §4.6 only sketches this; (20) proves it. Let $`\varphi = (\cdot/\pi_1)_3`$, so $`\varphi(w_1) = 1`$ and $`R'_p = \theta_\varphi/\theta_0`$ at $`\tau_R`$.
  - $`E'`$ is the cubic twist of $`F`$ by $`p^2`$, so its Hecke character is $`\lambda \mapsto (p^2/\lambda)_3^{\pm 1}\, \lambda`$ at primary $`\lambda`$, with one sign for every $`p`$. Cubic reciprocity gives $`(p/\lambda)_3 = \varphi(\lambda/\bar\lambda \bmod \pi_1)`$. Both L-series have Euler factor 1 at 3 and $`p`$, so $`L(E', s) = L(F \otimes \varphi^{\pm 1}, s)`$. One prime fixes the sign as $`+`$.
  - Here $`\theta_0`$ is the $`\theta_r`$ of (20) at $`r = 0`$, which is $`\eta(\tau_R/3)`$ by Euler's pentagonal theorem. $`\tau_R/3`$ has discriminant $`-3`$, so $`|\theta_0|^2 = \sqrt3\, |\eta(\omega)|^2 = 3^{3/4}\, \Gamma(\tfrac13)^3/(4\pi^2)`$ by Chowla–Selberg.
  - The first line of (20) then reads $`L(E', 1) = 9\, \Omega_{p^2}\, S'_p`$.
- If $`L(E', 1) \ne 0`$, Burungale–Flach (Cor. 2) prove the BSD formula for $`E'`$. Its torsion is trivial, as for every cube-free $`x^3 + y^3 = D`$ with $`D \gt 2`$. $`p^4`$ is a sixth power in $`\mathbb{Q}_2`$ and $`\mathbb{Q}_3`$, so $`c_2 = 1`$ and $`c_3 = 3`$ as for $`F`$. At $`p`$ the type is IV$`^*`$, and $`c_p = 3`$ as $`-432`$ is a square mod $`p`$. So $`S'_p`$ is the order of Ш, an integer.
- By Rosu's Proposition 5.6, $`R'^3_p \in \mathbb{Q}(\omega)`$. So the real number $`x' = R'_p\, p^{1/3}/(g\sqrt{-3}\,\omega^{-(a+1)/3})`$ has rational square $`9S'_p`$ and rational cube. It is rational, and $`t'_p = x'/3 \in \mathbb{Z}`$. ∎

- Rosu's text read with her $`\pi`$ as $`\bar\pi_1`$ fits every number. Her Lemma 4.13(ii) and (24) need $`\bar\chi(n_a)`$ for $`\chi(n_a)`$, as her Proposition 5.6 gives. Her Lemma 4.13(i) holds only after summing against $`\chi`$, and $`f_r`$ has period $`3p^2`$.
- Lemma 6.4 is checked at 47 primes, Proposition 5.6 at 517 samples, and each step of the chain with a failing control, by [proofs/rosu](rosu), output in [proofs_rosu.txt](../results/proofs_rosu.txt). $`S'_p = L(E', 1)/(9\Omega_{p^2})`$ matches PARI at 47 primes, with Tamagawa product 9. The $`\theta_0`$ value holds at all 47, and $`L(E', 1)`$ is the value of (20) at $`(\cdot/\pi_1)_3`$ at all 43 nonzero, and at $`(\cdot/\bar\pi_1)_3`$ at none.

[Cubic1315.lean](../lean/ThetaLaws/Cubic1315.lean) proves Step 1 of (14) at every prime and Step 2 from the output of Poisson summation, the Fricke involution and Rosu's lemmas as a hypothesis, with a model and mutants; the row is on [lean.md](../docs/lean.md#laws-13-14-and-15).

## Law (15) and the second line of (21)

Let $`p \equiv 1 \pmod 9`$, $`\ell = (p-1)/3`$, $`z_R = \tau_R/(3p^2)`$, and let $`\mathfrak P`$ be a prime over $`\pi_1`$. Let $`\sigma \in \mathbb{F}_p`$ be $`2\omega + 1 \bmod \bar\pi_1`$, so $`\sqrt{-3} = 2\omega + 1 \equiv -\sigma \pmod{\mathfrak P}`$. The right sides of (15) and of the second line of (21) are

```math
\xi = \sigma^{(p-10)/3}\, \ell!\, B_{(p-1)/9}, \qquad \xi' = -\sigma^{(p-19)/6}\, B_{(p-1)/18} \big/ \ell!.
```

Let $`\eta_\chi(z) = \sum_{m \equiv -1\ (6)} \chi(m)\, (-1)^{(m+1)/6}\, e^{\pi i m^2 z/12}`$, so that $`\eta_1 = \eta`$ by Euler's pentagonal theorem. Let $`\mathcal C: y^2 = 4x^3 - 1`$ with the differential $`dx/y`$. It is the twist of $`F`$ by 3.

1. **Rewriting.** Put $`m = 6pn + 6r - p`$ in $`\theta_r`$, with $`r \equiv 1 \pmod 6`$ and $`r \equiv k \pmod p`$. Then $`(k, n) \mapsto m`$ is a bijection onto the $`m \equiv -1 \pmod 6`$ prime to $`p`$, and term by term $`\sum_k \chi(k)\, \theta_{r(k)}(\tau_R) = -(-1)^{(p-1)/6}\, \chi(6)^{-1}\, \eta_\chi(z_R)`$. Rosu's Lemma 6.4 gives $`\theta_0(\tau_R) = (-1)^{(p-1)/6}\, \bar\pi_1^{-1}\, \eta(z_R)`$. With $`g^3 = -p\bar\pi_1`$ and $`\omega^{a+1} = 1`$, the cubes and the product of the first lines of (14) and (21) are, at $`z_R`$,

```math
81\sqrt{-3}\; t_p^3 = \bar\pi_1 \Bigl(\frac{\eta_\chi}{\eta}\Bigr)^3, \qquad -81\sqrt{-3}\; t'^3_p = \bar\pi_1^2 \Bigl(\frac{\eta_{\bar\chi}}{\eta}\Bigr)^3, \qquad 27\, t_p t'_p = \bar\pi_1\, \frac{\eta_\chi\, \eta_{\bar\chi}}{\eta^2}.
```

No root of $`p`$ is left in them.

2. **Level.** $`x + y\omega`$ kills $`1/p^2`$ on $`\mathbb{C}/(\mathbb{Z} + \mathbb{Z} z_R)`$ exactly when $`x \equiv y(1 - b')/2 \pmod{p^2}`$, so the annihilator is $`(p^2, \omega - w_2) = (\pi_1^2)`$. Hence $`1/p^2`$ generates the canonical subgroup at $`\mathfrak P`$. The lattice is $`\mu^{-1}\mathbb{Z}[\omega]`$ with $`\mu = \omega\sqrt{-3}\, \bar\pi_1^2`$, so $`z_R = M\omega`$ with $`M \in SL_2(\mathbb{Z})`$ and $`\partial^k\eta(z_R)/\eta(z_R) = \mu^{2k}\, \partial^k\eta(\omega)/\eta(\omega)`$. The multiplier of $`\eta`$ cancels in the ratio.
3. **Comparison.** Let $`f(\tau) = \eta(24\tau)`$ and $`f_\chi(\tau) = \eta_\chi(24\tau)`$, of weight $`\tfrac12`$ and levels 576 and $`576p^2`$. At $`\mathfrak P`$, $`\chi(k) \equiv k^{2\ell}`$ and $`\bar\chi(k) \equiv k^\ell`$, so $`f_\chi \equiv D^\ell f`$ and $`f_{\bar\chi} \equiv D^{\ell/2} f`$ coefficientwise. Then $`f f_\chi^3 E_{p-1}^2`$, $`f f_{\bar\chi}^3 E_{p-1}`$ and $`f^2 f_\chi f_{\bar\chi} E_{p-1}`$ are forms of level $`576p^2`$ with the multiplier of $`f^4`$, as $`\chi^3 = \chi\bar\chi = 1`$, congruent to $`f (D^\ell f)^3`$, $`f (D^{\ell/2} f)^3`$ and $`f^2 D^\ell f\, D^{\ell/2} f`$. As in step 3 of the proof of (5), Katz at the test object of step 2 and Guerzhoy–Mertens–Rolen Prop. 3.2 at level 576 replace $`D`$ by $`\partial`$ at $`z_R/24`$, whose curve is 24-isogenous to that of $`z_R`$. Divide by $`f^4`$ and move the values to $`(\mathcal C, dx/y)`$ with step 2. RVZ's Theorem 3 gives $`\partial^k\eta(\omega)/\eta(\omega) = a_k(0)\, \bigl(-\Gamma(\tfrac13)^6/32\pi^4\bigr)^k`$ with $`a_{3n}(0) = B_n`$, so $`[\partial^k f/f](\mathcal C, dx/y) = 12^k\, a_k(0)`$. With $`12^{p-1} \equiv 1`$ and $`12^{(p-1)/2} \equiv (3/p)`$, at $`z_R`$ and mod $`\mathfrak P`$:

```math
\Bigl(\frac{\eta_\chi}{\eta}\Bigr)^3 E_{p-1}(\mathcal C)^2 \equiv B_{(p-1)/9}^3, \qquad \Bigl(\frac{\eta_{\bar\chi}}{\eta}\Bigr)^3 E_{p-1}(\mathcal C) \equiv \Bigl(\frac3p\Bigr) B_{(p-1)/18}^3, \qquad \frac{\eta_\chi\, \eta_{\bar\chi}}{\eta^2}\, E_{p-1}(\mathcal C) \equiv \Bigl(\frac3p\Bigr) B_{(p-1)/9}\, B_{(p-1)/18}.
```

4. **Period.** $`E_{p-1}(\mathcal C)`$ is the Hasse invariant of $`\mathcal C`$ mod $`p`$, which is $`a_p(\mathcal C) = (3/p)(\pi_1 + \bar\pi_1) \equiv (3/p)\, \bar\pi_1 \pmod{\mathfrak P}`$. At $`\mathfrak P`$, $`\chi`$ is the $`(-\ell)`$-th power of the Teichmüller character, so Stickelberger gives $`g \equiv -(\zeta_p - 1)^\ell/\ell!`$. Cubed, with $`(\zeta_p - 1)^{p-1} \equiv -p`$ and $`g^3 = -p\bar\pi_1`$, this is $`\ell!^3\, \bar\pi_1 \equiv -1 \pmod{\mathfrak P}`$.
5. **Assembly.** At $`\mathfrak P`$, $`\sigma^2 = -3`$, $`\sigma^9 = 81\sigma`$ and $`\sigma^{p-1} = 1`$. Steps 1, 3 and 4 give

```math
t_p^3 \equiv \frac{\ell!^3\, B_{(p-1)/9}^3}{81\sigma} = \xi^3, \qquad t'^3_p \equiv \frac{\bar\pi_1\, B_{(p-1)/18}^3}{81\sigma} = \Bigl(\frac\sigma p\Bigr) \xi'^3, \qquad 27\, t_p t'_p \equiv B_{(p-1)/9}\, B_{(p-1)/18} = 27 \Bigl(\frac\sigma p\Bigr) \xi\, \xi'.
```

RVZ prove $`t_p^2 = S_p \equiv \xi^2`$. If $`\xi \not\equiv 0`$, then $`t_p = t_p^3/t_p^2 \equiv \xi`$, and if $`\xi \equiv 0`$, then $`t_p^3 \equiv 0`$. That is (15). If $`S_p \ne 0`$, then $`p \nmid t_p`$, as $`S_p \lt p/2`$, and the product gives $`t'_p \equiv (\sigma/p)\, \xi'`$. With $`\varepsilon = (\sigma/p)`$, below, that is the second line of (21). ∎

**The sign ε.** $`(\sigma/p) = ((2\omega + 1)/\bar\pi_1)_2`$. By the product formula, this is the Hilbert symbol $`(2\omega + 1, \bar\pi_1)`$ at 2 times that at $`\sqrt{-3}`$. At $`\sqrt{-3}`$ it is $`(\bar\pi_1 \bmod \sqrt{-3} \,/\, 3) = 1`$, as $`\bar\pi_1 \equiv 1 \pmod 3`$. At 2, $`\mathbb{Z}[\omega]`$ is unramified and both are units. A unit $`1 + 4c`$ has an unramified square root, so units are norms from it, and the symbol depends only on $`\bar\pi_1 \bmod 4`$. On each of the 12 classes of $`(\mathbb{Z}[\omega]/4)^\times`$ it equals the $`\varepsilon`$ of (21) at the conjugate class. ∎

Where $`S_p = 0`$, the cube leaves $`\varepsilon t'_p/\xi'`$ a cube root of unity, and RVZ do not state the square for (21). The square $`t'^2_p \equiv \xi'^2`$ would settle it. The Katz-measure route of (48) in [weights-p-adic.md](weights-p-adic.md#48-and-49-at-split-p), with the cubic character of conductor $`p`$ in place of $`(\cdot/p)`$, gives it up to $`\Omega_p^{2(p-1)/3}`$ mod $`p`$. Lemma H there fixes only $`\Omega_p^{p-1}`$, so the same cube root of unity remains.

**Mod $`p^2`$.** At $`\mathfrak P^2`$, $`\chi(k) \equiv k^{2p\ell}`$, as cube roots of unity are fixed by the $`p`$-th power. So the steps run with index $`p\ell`$ and weight repair $`E_{p(p-1)} \equiv E_{p-1}^p \equiv 1 \pmod{p^2}`$, whose value is $`E_{p-1}(\mathcal C)^p \equiv ((3/p)\rho)^p`$ with $`\rho = \pi_1(\tilde\omega)`$ as in (18). Gross–Koblitz, with $`g^3 = -p\bar\pi_1`$ and $`\Gamma_p(\tfrac13)\Gamma_p(\tfrac23) = -1`$, gives $`\Gamma_p(\tfrac23)^3\rho = 1`$, and the cubes of the (15) and (21) lines of (18) become those of step 5 mod $`p^2`$. Where $`p \nmid t_p`$, the ratio of $`t_p`$ to its line is a cube root of unity mod $`p^2`$ that is 1 mod $`p`$, so it is 1. Where $`t_p = 0`$ and $`p \nmid t'_p`$, the product forces $`p^2 \mid B_{p(p-1)/9}`$, which is the line. The same holds for $`t'_p`$ where $`S_p \ne 0`$. So the (15) line of (18) holds except where $`t_p = t'_p = 0`$, at $`p = 271`$ below 1,600, and the (21) line holds where $`S_p \ne 0`$.

The scripts in [proofs/cubic_theta](cubic_theta) check each step, output in [proofs_cubic_theta.txt](../results/proofs_cubic_theta.txt). The 39 primes below 1,600 have exact $`t_p`$ and $`t'_p`$ in [values.json](cubic_theta/values.json), from [values.py](cubic_theta/values.py).

| Step | Check | Cases | Holds | Control |
|---|---|---|---|---|
| 1 | bijection, sign and phase of each term | 81,702 terms at 17 primes | all | opposite sign: 0; no $`\chi(6)`$: 27,234 |
| 1 | the rewriting at $`\tau_R`$, and Lemma 6.4 | 8; 12 | 8; 12 | opposite sign: 0; $`\pi_1`$: 0 |
| 2 | annihilator $`(\pi_1^2)`$, and $`\mu`$ | 21; 21 | 21; 21 | $`\bar\pi_1^2`$: 0 |
| 2 | $`\partial^k\eta`$ ratio at $`z_R`$, $`k \le 6`$ | 24 | 24 | $`\bar\mu`$: 0 of 16 |
| 3 | $`f_\chi \equiv D^\ell f`$, $`f_{\bar\chi} \equiv D^{\ell/2} f`$, Eisenstein constants | 12 primes | 12 each | $`\bar\chi`$ for $`\chi`$: 0 |
| 3 | characters on $`\Gamma_0(576p^2)`$ and $`\Gamma_0(p)`$ at $`p = 19`$ | 5; 3 | 5; 3 | $`\bar\chi`$: 0; outside $`\Gamma_0(p)`$: 0 of 1 |
| 3 | RVZ's Theorem 3, $`k \le 60`$ | 21 | 21 | absolute value of the constant: 11 |
| 4 | $`E_{p-1}(\mathcal C) \equiv (3/p)\bar\pi_1`$, $`\ell!^3\bar\pi_1 \equiv -1`$ | 39 | 39; 39 | $`\bar\pi_1`$: 17; $`+1`$: 0 |
| 5 | the cubes and the product | 20; 35; 39 | all | $`\sigma \mapsto -\sigma`$: 0; sign: 0; $`-B B`$: 0 of 17 |
| 5 | (15) and (21) as stated; $`t_p^2 \equiv \xi^2`$ | 39; 20 | all | $`-\sigma`$ for $`\sigma`$: 0 of 20; no $`\varepsilon`$: 18 of 35 |
| ε | $`\varepsilon = (\sigma/p)`$; the 12 classes mod 4 | 127 primes < 6,000; 12 | 127; 12 | $`(-\sigma/p)`$: 57 |
| $`p^2`$ | $`\Gamma_p(\tfrac23)^3\rho = 1`$; the cubes; the lines of (18) | 10 primes ≤ 307 | all | $`\ell!`$ for $`-\Gamma_p(\tfrac23)`$: 0; exponents changed: 0 |

[Cubic1315.lean](../lean/ThetaLaws/Cubic1315.lean) proves Steps 1, 3, 4 and 5 of (15) in any reduced ring, the theta side with its sign, from the cube identity, Katz's comparison and RVZ as hypotheses, with models and mutants; the row is on [lean.md](../docs/lean.md#laws-13-14-and-15).

## The T congruence of (22)

Let $`p \equiv 1 \pmod{36}`$ and $`\varphi = (\cdot/\pi_1)_6`$, with the notation of the proof of (15). Step 1 of that proof holds for any character in place of $`\chi`$, as $`m \equiv 6k \pmod p`$. So $`R_\varphi = -\varphi(6)^{-1}\, \bar\pi_1\, \eta_\varphi/\eta`$ at $`z_R`$, the same holds for $`\bar\varphi`$, and

```math
9T = \bar\pi_1\, \frac{\eta_\varphi\, \eta_{\bar\varphi}}{\eta^2}(z_R).
```

At $`\mathfrak P`$, $`\varphi(k) \equiv k^{(p-1)/6}`$, so $`f_\varphi \equiv D^{(p-1)/12} f`$ and $`f_{\bar\varphi} \equiv D^{5(p-1)/12} f`$. The indices add to $`(p-1)/2`$, so $`f^2 f_\varphi f_{\bar\varphi} E_{p-1}`$ matches $`f^2\, D^{(p-1)/12} f\, D^{5(p-1)/12} f`$ as in step 3. The indices are $`3 \cdot \tfrac{p-1}{36}`$ and $`3 \cdot \tfrac{5(p-1)}{36}`$, so

```math
\frac{\eta_\varphi\, \eta_{\bar\varphi}}{\eta^2}\, E_{p-1}(\mathcal C) \equiv \Bigl(\frac3p\Bigr) B_{(p-1)/36}\, B_{5(p-1)/36} \pmod{\mathfrak P},
```

and step 4 gives $`9T \equiv B_{(p-1)/36}\, B_{5(p-1)/36}`$. ∎

Where $`T`$ is an integer, as at every prime checked, this holds mod $`p`$. At $`\mathfrak P^2`$, $`\varphi(k) \equiv k^{p(p-1)/6}`$, and the weight repair $`E_{p-1}^p`$ has value $`\equiv (3/p)\rho^p`$. The same steps give $`9T \equiv \rho^{-(p-1)}\, B_{p(p-1)/36}\, B_{5p(p-1)/36} \pmod{p^2}`$, the line of (18).

[sextic.py](cubic_theta/sextic.py) checks the rewriting of $`R_\varphi`$, $`R_{\bar\varphi}`$ and $`T`$ through $`\eta_\varphi`$ at all 17 primes $`p \equiv 1 \pmod{36}`$ below 1,600 (control without $`\varphi(6)`$: 2, both where $`\varphi(6) = 1`$), $`w_1 \equiv \omega \pmod{\pi_1}`$ (control $`\bar\pi_1`$: 0), and the congruence, at the 10 with $`T \ne 0`$ (control $`-B B`$: 0).

## Law (47)

Let $`a(\tau) = \sum_{m,n} q^{m^2 + mn + n^2}`$, $`b = \eta(\tau)^3/\eta(3\tau)`$ and $`c = 3\eta(3\tau)^3/\eta(\tau)`$ be the Borweins' cubic theta functions. They satisfy

```math
a^2 = \tfrac12\bigl(3E_2(3\tau) - E_2(\tau)\bigr), \qquad a^3 = b^3 + c^3, \qquad E_4 = a\,(a^3 + 8c^3), \qquad a(\tau) = b(\tau) + 3c(3\tau),
```

and $`a(-1/3\tau) = -i\sqrt3\, \tau\, a(\tau)`$ by Poisson summation. Put

```math
t = \frac{a}{2c}, \qquad G = \frac{c^2}{6}, \qquad \Psi = E_2 - a^2, \qquad F_b = \eta(3\tau)^3, \qquad F_c = t F_b = \tfrac16\, a\, \eta,
```

on $`\Gamma_0(3)`$. $`\Psi`$ transforms as $`E_2`$ does, and $`\Psi^* = E_2^* - a^2`$ has weight 2. On weight $`k`$ let $`\mathcal D = D - \tfrac{k}{12}\Psi`$. Define $`\mathcal D^{[n]}`$ as Zagier's $`\vartheta^{[n]}`$ with $`\Psi`$ for $`E_2`$: $`\mathcal D^{[0]} f = f`$, $`\mathcal D^{[1]} f = \mathcal D f`$ and

```math
\mathcal D^{[n+1]} f = \mathcal D\, \mathcal D^{[n]} f - n(k + n - 1)\, \frac{\Psi^2 - 12 D\Psi}{144}\, \mathcal D^{[n-1]} f.
```

Let $`\rho_3 = (\omega - 1)/3`$, so $`\tau_1 = 9\rho_3 + 4`$.

1. **Derivatives.** From $`24\, D\eta = E_2\, \eta`$ and the first identity, $`12\, Dc = c\,(E_2 + 3a^2)`$ and $`8\, DF_b = F_b\,(E_2 + 2a^2)`$. With $`a^3 = b^3 + c^3`$, $`12\, Da = a\Psi + 4c^3`$. With Ramanujan's $`12\, DE_2 = E_2^2 - E_4`$ and the third identity, $`\Psi^2 - 12D\Psi = 16ac^3`$. Hence

```math
Dt = (1 - 8t^3)\, G, \qquad \mathcal D G = 16t^2 G^2, \qquad \mathcal D F_b = 9t^2 G\, F_b, \qquad \frac{\Psi^2 - 12D\Psi}{144} = 8tG^2.
```

2. **Recursion.** For a polynomial $`x`$, $`\mathcal D\bigl(x(t)\, G^n F_b\bigr) = \bigl((1 - 8t^3)\, x' + (16n + 9)\, t^2 x\bigr)\, G^{n+1} F_b`$. As $`n(n + \tfrac12) \cdot 8t = 4n(2n + 1)\, t`$, RVZ's recursion gives

```math
\mathcal D^{[n]} F_b = b_n(t)\, G^n F_b, \qquad \mathcal D^{[n]} F_c = c_n(t)\, G^n F_b.
```

3. **Zagier's formula.** On weight $`k`$, $`\partial = \mathcal D + \tfrac{k}{12}\Psi^*`$, and $`\partial \Psi^* = \tfrac{1}{12}\Psi^{*2} - \tfrac{1}{12}(\Psi^2 - 12D\Psi)`$. By induction on $`n`$, as in Zagier §5.2 for $`E_2^*`$,

```math
\partial^n f = \sum_{r=0}^{n} \binom{n}{r} (k + r)_{n-r} \Bigl(\frac{\Psi^*}{12}\Bigr)^{n-r} \mathcal D^{[r]} f,
```

with $`(x)_m`$ the rising factorial. In the step from $`n`$ to $`n + 1`$, the terms in $`\Psi^2 - 12D\Psi`$ cancel, and the rest is Pascal's rule.
4. **At $`\rho_3`$.** $`\gamma = \bigl(\begin{smallmatrix} -1 & -1 \\ 3 & 2 \end{smallmatrix}\bigr) \in \Gamma_0(3)`$ fixes $`\rho_3`$, and $`a(\gamma\tau) = (2/3)(3\tau + 2)\, a(\tau)`$ with $`(2/3)(3\rho_3 + 2) = -e^{\pi i/3} \ne 1`$. So $`a(\rho_3) = 0`$. $`\rho_3 = -1/(\omega + 2)`$ is equivalent to $`\omega`$ under $`SL_2(\mathbb{Z})`$, so $`E_2^*(\rho_3) = 0`$. Hence $`t`$ and $`\Psi^*`$ vanish at $`\rho_3`$, and steps 2 and 3 give, for $`f = F_b - 2F_c`$,

```math
\frac{\partial^n f}{f}(\rho_3) = \bigl(b_n(0) - 2c_n(0)\bigr)\, G(\rho_3)^n.
```

5. **Fricke.** $`\eta(-1/\tau) = \sqrt{-i\tau}\, \eta(\tau)`$, the law of $`a`$ under $`\tau \mapsto -1/3\tau`$ and the fourth identity give $`f(-1/3\tau) = -9\, (-i\tau)^{3/2}\, \eta(9\tau)^3`$. $`\partial`$ commutes with the weight-$`k`$ action of $`GL_2^+(\mathbb{R})`$ (RVZ §4). Apply it to $`\tau \mapsto -1/3\tau`$, $`\tau \mapsto 9\tau`$ and $`\tau \mapsto \tau + 5`$. As $`-1/(3(\rho_3 + 1)) = \rho_3`$ and $`9(\rho_3 + 1) = \tau_1 + 5`$,

```math
\frac{\partial^n \eta^3}{\eta^3}(\tau_1) = \Bigl(\frac{G(\rho_3)}{27\, (\rho_3 + 1)^2}\Bigr)^{n} \bigl(b_n(0) - 2c_n(0)\bigr).
```

6. **Normalization.** $`\partial\eta^3/\eta^3 = E_2/8 - 3/(8\pi y) = E_2^*/8`$ everywhere, and $`b_1(0) - 2c_1(0) = -2`$. So $`G(\rho_3)/(27(\rho_3 + 1)^2) = -E_2^*(\tau_1)/16`$. By the recursion, $`b_n`$ has only powers $`t^j`$ with $`j \equiv -n \pmod 3`$ and $`c_n`$ only $`j \equiv 1 - n`$. So $`b_n(0) = 0`$ unless $`n \equiv 0 \pmod 3`$, and $`c_n(0) = 0`$ unless $`n \equiv 1`$. This is (47). ∎

The same steps for $`F_b`$ alone give $`\partial^n\eta^3/\eta^3(\omega) = (G(\rho_3)/3)^n\, b_n(0)`$, RVZ's second branch as their Theorem 4 has it.

[Eta27.lean](../lean/ThetaLaws/Eta27.lean) proves Steps 2, 3 and 6 in Lean at every $`n`$, and the law from Steps 1, 4 and 5 as hypotheses.

[branch.py](cubic_theta/branch.py) checks each step, each with a failing control. The four identities hold as $`q`$-series to $`q^{599}`$, past Sturm's bound, so they are proved. The law of $`a`$ and of $`f`$ under $`\tau \mapsto -1/3\tau`$ hold at 20 random points, and the derivatives of step 1 at 20 more. Step 2 is checked as polynomials to $`n = 24`$, and step 3 formally to $`n = 6`$, with $`k`$ a variable. $`a(\rho_3)`$, $`E_2^*(\rho_3)`$ and the constant of step 6 are checked to 40 digits. Steps 2 to 4 together are checked through RVZ's Proposition 1: the Taylor coefficients of $`(1 - w)^{-3/2} f\bigl((\rho_3 - \bar\rho_3 w)/(1 - w)\bigr)`$ give $`\partial^n f/f(\rho_3)`$ for $`n \le 24`$, for $`F_b`$ and $`F_b - 2F_c`$. [eta27.py](../laws/eta27.py) checks (47) exactly to $`n = 240`$.

## The T congruence of (23)

This proof uses (47). Let $`p \equiv 19 \pmod{36}`$, $`\varphi = (\cdot/\pi_1)_6`$ and $`e = (p-1)/6`$, which is odd, so $`\varphi(-1) = -1`$. Let $`\mathfrak P`$ be a prime over $`\pi_1`$ and $`s_3 = 1 + 2w_1`$, the image of $`\sqrt{-3}`$. With $`b' \equiv 9 \pmod{36}`$, put $`w_R = \tau_R/3`$ and $`z_V = 3\tau_R/p^2`$. Let

```math
g(\tau) = \eta(8\tau)^3 = \sum_{m \gt 0} \Bigl(\frac{-4}{m}\Bigr) m\, q^{m^2}, \qquad f_\varphi(\tau) = \sum_{m \gt 0} \varphi(m) \Bigl(\frac{-4}{m}\Bigr) q^{m^2},
```

of weights $`\tfrac32`$ and $`\tfrac12`$ and levels 64 and $`64p^2`$.

1. **Rewriting.** Put $`m = 2pj + 2r + p`$ in $`\vartheta_r`$, with $`r`$ odd. As $`p \equiv 3 \pmod 4`$, $`(-1)^j = (-4/m)`$, and $`(k, j) \mapsto m`$ is a bijection onto the odd $`m`$ prime to $`p`$, with $`m \equiv 2k`$. The terms of $`\pm m`$ agree, as $`\varphi`$ and $`(-4/\cdot)`$ are odd. So $`\sum_k \varphi(k)\, \vartheta_{r(k)} = 2\varphi(2)^{-1} f_\varphi(z_V/8)`$. By Euler's pentagonal theorem $`\theta_0 = \eta(w_R)`$, and $`\varphi\bar\varphi = 1`$, so

```math
T = \frac{V_\varphi V_{\bar\varphi}}{4\bar\pi_1} = \frac{f_\varphi f_{\bar\varphi}(z_V/8)}{\bar\pi_1\, \eta(w_R)^2}.
```

2. **Level.** Let $`\tau_1 = (-1 + 3\sqrt{-3})/2`$, so $`\mathbb{Z}[\tau_1] = \mathbb{Z}[3\omega]`$, which holds $`\pi_1`$ as $`\pi_1 \equiv 1 \pmod 3`$. Write $`\pi_1^2 = u + v\tau_1`$. With $`h = (1 - 3b')/2`$, $`z_V = (\tau_1 + h)/p^2`$, and the lattice $`p^2\mathbb{Z} + (\tau_1 + h)\mathbb{Z}`$ is $`\pi_1^2\, \mathbb{Z}[3\omega]`$. So $`\mathbb{Z} + \mathbb{Z} z_V = p^{-2}\pi_1^2\, \mathbb{Z}[3\omega]`$, the annihilator of $`1/p^2`$ is $`(\pi_1^2)`$, and $`1/p^2`$ generates the canonical subgroup at $`\mathfrak P`$. Dividing $`\bigl(\begin{smallmatrix} 1 & h \\ 0 & p^2 \end{smallmatrix}\bigr)`$ by the matrix of $`\pi_1^2`$, which fixes $`\tau_1`$, gives

```math
z_V = M_V\tau_1, \qquad M_V = \begin{pmatrix} (u - hv)/p^2 & (7v + h(u - v))/p^2 \\ -v & u - v \end{pmatrix} \in SL_2(\mathbb{Z}), \qquad -v\tau_1 + u - v = \bar\pi_1^2.
```

Also $`w_R = M_W\,\omega`$ with $`M_W = \bigl(\begin{smallmatrix} (3 - b')/6 & -b'/3 \\ 1 & 2 \end{smallmatrix}\bigr)`$.

3. **Multiplier.** Let $`\chi(M) = \eta(M\tau)^2/\bigl((c\tau + d)\,\eta(\tau)^2\bigr)`$. The weight is 1, so $`\chi`$ is a character of $`SL_2(\mathbb{Z})`$. As $`\eta(4\tau)^6`$ has character $`(-4/\cdot)`$ on $`\Gamma_0(16)`$ and $`\eta(3\tau)^8`$ is a form on $`\Gamma_0(9)`$, $`\chi^3`$ is trivial on $`\Gamma(4)`$ and $`\chi^4`$ on $`\Gamma(3)`$. As $`p^2 \equiv 1 \pmod 8`$, $`M_V \bmod 4`$ depends only on $`\pi_1 \bmod 4`$ and $`b' \bmod 8`$, and $`M_W \bmod 12`$ on $`b' \bmod 72`$, which is 9 or 45. On the 12 pairs of classes, Rademacher's formula gives $`\chi(M_V)^3/\chi(M_W) = e^{-\pi i/6}`$. With $`\omega + 2 = e^{-\pi i/3}\sqrt{-3}`$,

```math
\frac{\eta(z_V)^6}{\eta(w_R)^2} = e^{-\pi i/6}\, \frac{\bar\pi_1^6}{\omega + 2}\, \frac{\eta(\tau_1)^6}{\eta(\omega)^2} = \frac{\bar\pi_1^6\, \lambda^2}{\sqrt{-3}}, \qquad \lambda^2 = e^{\pi i/6}\, \frac{\eta(\tau_1)^6}{\eta(\omega)^2}.
```

4. **Model.** At $`\tau_1`$, $`E_4 = 1440\lambda^4`$, $`E_6 = 54648\lambda^6`$ and $`E_2^* = 24\lambda^2`$. Let $`\mathcal C_1: Y^2 = 4X^3 - 120X + 253`$, which is 27a4: $`(2y + 1)^2`$ for $`y^2 + y = x^3 - 30x + 63`$. Then $`E_4(\mathcal C_1, dX/Y) = 12 \cdot 120`$ and $`E_6(\mathcal C_1, dX/Y) = -216 \cdot (-253)`$, so the curve of $`z_V`$ with the differential $`(\bar\pi_1^2\lambda)^{-1}\, 2\pi i\, dz`$ is $`(\mathcal C_1, dX/Y)`$ by step 2. By (47), $`\partial^n\eta^3/\eta^3(\tau_1) = -2c_n\, (-3\lambda^2/2)^n`$ at $`n \equiv 1 \pmod 3`$. As $`\partial^n g/g\,(\tau) = 8^n\, \partial^n\eta^3/\eta^3\,(8\tau)`$, the values at $`z_V/8`$ moved to $`(\mathcal C_1, dX/Y)`$ are

```math
\Bigl[\frac{\partial^n g}{g}\Bigr] = \frac{8^n\, \bar\pi_1^{4n}}{(\bar\pi_1^2\lambda)^{2n}}\, (-2c_n) \Bigl(-\frac{3\lambda^2}{2}\Bigr)^n = -2c_n\, (-12)^n.
```

5. **Comparison.** At $`\mathfrak P`$, $`\varphi(m) \equiv m^e`$, so $`f_\varphi \equiv D^a g`$ and $`f_{\bar\varphi} \equiv D^b g`$ coefficientwise, with $`a = (e-1)/2 = (p-7)/12`$ and $`b = (5e-1)/2 = (5p-11)/12`$. Both are $`\equiv 1 \pmod 3`$, and $`a + b = (p-3)/2`$. Then $`g^2 f_\varphi f_{\bar\varphi} E_{p-1}`$ is a form of weight $`p + 3`$ and level $`64p^2`$ with the multiplier of $`g^4`$, as $`\varphi\bar\varphi = 1`$, congruent to $`g^2\, D^a g\, D^b g`$. As in step 3 of the proof of (15), Katz at the test object of step 2 and Guerzhoy–Mertens–Rolen Prop. 3.2 at level 64 replace $`D`$ by $`\partial`$ at $`z_V/8`$, whose curve is 8-isogenous to that of $`z_V`$. Divide by $`g^4`$. With $`(-12)^{(p-1)/2} \equiv (-3/p) = 1`$, step 4 gives, at $`(\mathcal C_1, dX/Y)`$ and mod $`\mathfrak P`$,

```math
\Bigl[\frac{f_\varphi f_{\bar\varphi}}{g^2}\Bigr] E_{p-1} \equiv 4c_a c_b\, (-12)^{(p-3)/2} \equiv -\frac{c_a c_b}{3}.
```

6. **Period.** $`E_{p-1}(\mathcal C_1, dX/Y)`$ is the Hasse invariant mod $`p`$. 27a4 is isogenous to $`x^3 + y^3 = 1`$, so its $`a_p`$ is $`\pi_1 + \bar\pi_1`$, with $`\pi_1 \equiv 1 \pmod 3`$ (RVZ §2), and $`E_{p-1}(\mathcal C_1, dX/Y) \equiv \bar\pi_1 \pmod{\mathfrak P}`$.
7. **Assembly.** The value of $`f_\varphi f_{\bar\varphi}/g^2`$ at $`z_V/8`$ is $`(\bar\pi_1^2\lambda)^{-2}`$ times its value at $`(\mathcal C_1, dX/Y)`$. So steps 1 and 3 give $`T = [f_\varphi f_{\bar\varphi}/g^2]\, \bar\pi_1/\sqrt{-3}`$, and steps 5 and 6 give

```math
T \equiv -\frac{c_a c_b}{3\sqrt{-3}} = s_3^{-3}\, c_a c_b \pmod{\mathfrak P}.
```

8. **Sign.** $`(-3)^{(p-7)/4} = s_3^{(p-7)/2} = (s_3/p)\, s_3^{-3}`$. By the product formula, $`(s_3/p) = ((1 + 2\omega)/\pi_1)_2`$ is the Hilbert symbol $`(1 + 2\omega, \pi_1)`$ at 2 times that at $`\sqrt{-3}`$. As in the proof of $`\varepsilon`$ in (21), the second is 1 and the first depends only on $`\pi_1 \bmod 4`$. On each class it is $`\sigma`$. So $`T \equiv \sigma\, (-3)^{(p-7)/4}\, c_a c_b \pmod{\mathfrak P}`$. ∎

Where $`T`$ is an integer, as at every prime checked, this holds mod $`p`$. At $`\mathfrak P^2`$, $`\varphi(m) \equiv m^{pe}`$, the indices become $`(p(p-1) - 6)/12`$ and $`(5p(p-1) - 6)/12`$, and the weight repair $`E_{p-1}^p`$ has value $`\equiv (\pi_1 + \bar\pi_1)^p \equiv \rho^p`$ with $`\rho = \bar\pi_1(\tilde w_1)`$, $`\tilde w_1 \equiv \omega \pmod{\pi_1^2}`$. The same steps give $`T \equiv \tilde s_3^{-3}\, \rho^{-(p-1)}\, c_{(p(p-1)-6)/12}\, c_{(5p(p-1)-6)/12} \pmod{p^2}`$, with $`\tilde s_3 = 1 + 2\tilde w_1`$. As $`\sigma(-3)^{(p(p-1)-6)/4} \equiv \tilde s_3^{-3} \pmod{p^2}`$, this is the line of (18).

[sextic23.py](cubic_theta/sextic23.py) checks each step at all 22 primes $`p \equiv 19 \pmod{36}`$ below 1,600, each with a failing control. The steps are the rewriting, the matrices and the annihilator, the multiplier at each $`p`$ and on all 12 pairs of classes, the constants at $`\tau_1`$ and 27a4, the Hasse invariant, $`\sigma`$ on all 6 classes of $`\pi_1 \bmod 4`$, and the congruence. The lift holds at the 6 primes below 560 where $`p \nmid T`$. $`\chi`$ matches $`\eta`$ at 100 random points and is trivial on 200 random elements of $`\Gamma(12)`$.
