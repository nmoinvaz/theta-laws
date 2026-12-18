# Proofs: Q(√−2)

The statements are on [sqrt-2.md](../docs/sqrt-2.md), and the notation is on [notation.md](../docs/notation.md).

## Law (157)

Let $`\lambda = x + y\sqrt{-2}`$ with $`x`$ odd, $`y \ne 0`$ and $`\gcd(x, y) = 1`$, so $`n = x^2 + 2y^2 > 1`$. Each $`p \mid n`$ is $`\pi\bar\pi`$, and $`\pi`$ and $`\bar\pi`$ cannot both divide $`b - \sqrt{-2}`$. As $`n^2 \mid b^2 + 2`$, $`\lambda^2 \mid b - \sqrt{-2}`$, so $`\nu = (b + \sqrt{-2})/\bar\lambda^2 \in \mathbb Z[\sqrt{-2}]`$. From $`\nu\bar\lambda^2 = b + \sqrt{-2}`$, $`\mathrm{Re}\,\nu \equiv b \pmod 2`$ and $`\mathrm{Im}\,\nu`$ is odd. Let $`Q = x^2 - 2y^2`$ at even $`b`$ and $`Q = x^2 - 2xy - 2y^2`$ at odd $`b`$, $`s = \mathrm{sign}\, Q`$ and $`d = |Q|`$. The matrices

```math
\gamma = s \begin{pmatrix} \mathrm{Im}\,\nu & \tfrac12 \mathrm{Re}\,\nu \\ 4xy & Q \end{pmatrix}, \quad z_0 = \tfrac{\sqrt{-2}}{2}; \qquad \gamma = s \begin{pmatrix} \mathrm{Im}\,\nu & \tfrac12 (\mathrm{Re}\,\nu - \mathrm{Im}\,\nu) \\ 4xy & Q \end{pmatrix}, \quad z_0 = \tfrac{1 + \sqrt{-2}}{2}
```

lie in $`\Gamma_0(4)`$, with $`\det\gamma = \mathrm{Im}(\nu\bar\lambda^2) = 1`$. They map $`z_0`$ to $`\tau`$, and $`cz_0 + d = s\lambda^2`$ in both. So $`\theta_0(\tau) = j(\gamma)\, \theta_0(z_0)`$ with Shimura's multiplier $`j(\gamma) = (c/d)\, \varepsilon_d^{-1} \sqrt{s\lambda^2}`$. Here $`\theta_0(\sqrt{-2}/2) = \theta_3(\sqrt{-2})`$ and $`\theta_0((1 + \sqrt{-2})/2) = \theta_4(\sqrt{-2})`$.

Write $`y = 2^e y'`$ with $`y'`$ odd. As $`Q \equiv -2y^2 \pmod x`$ and $`Q \equiv x^2 \pmod{y}`$, reciprocity gives

```math
\Bigl(\frac{4sxy}{d}\Bigr) = \Bigl(\frac sd\Bigr)\, (-1)^{\frac{x-1}{2} \frac{d-1}{2}} \Bigl(\frac{-2s}{|x|}\Bigr) \Bigl(\frac 2d\Bigr)^e (-1)^{\frac{y'-1}{2} \frac{d-1}{2}} \Bigl(\frac{s}{|y'|}\Bigr).
```

- At even $`b`$, $`Q \equiv 1`$ or $`7 \pmod 8`$ as $`y`$ is even or odd, so $`(2/d) = 1`$.
- At odd $`b`$, $`Q \equiv 1 \pmod 4`$, and $`Q \equiv 5 \pmod 8`$ exactly when $`y \equiv 2 \pmod 4`$, where $`(2/d)^e = -1`$.
- $`\sqrt{s\lambda^2} = u\lambda`$ with $`u = \mathrm{sign}\, x`$ at $`s = 1`$ and $`u = -i\, \mathrm{sign}\, y`$ at $`s = -1`$, as $`u\lambda`$ then has positive real part.

The signs of $`x`$ and $`y`$ cancel against $`u`$, and $`j(\gamma) = \zeta\lambda`$ with

```math
\zeta = \begin{cases} \chi_{-8}(x) & b \text{ even}, \ y \text{ even} \\ -i\chi_8(x)\chi_{-4}(y) & b \text{ even}, \ y \text{ odd} \\ (-1)^{y/2} \chi_{-8}(x) & b \text{ odd}, \ y \text{ even} \\ \chi_{-8}(x) & b \text{ odd}, \ y \text{ odd}. \end{cases}
```

At $`x \equiv 1, 3 \pmod 8`$, $`\chi_{-8}(x) = 1`$ and $`\chi_8(x) = \chi_{-4}(x)`$, and $`y`$ is even exactly when $`n \equiv 1 \pmod 8`$. These are the four $`\theta_0`$ lines of (157).

**The $`\theta_2`$ line.** Let $`b \equiv 0 \pmod 8`$ and $`\theta_{\mathrm{odd}}(z) = \theta_0(z) - \theta_0(4z) = \sum_{k \text{ odd}} e^{2\pi i k^2 z}`$, so $`\theta_2(w) = \theta_{\mathrm{odd}}(w/8)`$. For $`\gamma \in \Gamma_0(16)`$, $`\theta_0(4\gamma z) = \theta_0(\gamma'(4z))`$ with $`\gamma' = (a, 4b; c/4, d) \in \Gamma_0(4)`$, and $`(c/4 \mid d) = (c/d)`$. So $`\theta_{\mathrm{odd}}(\gamma z) = j(\gamma, z)\, \theta_{\mathrm{odd}}(z)`$ with the multiplier of $`\theta_0`$. From $`b \equiv 0 \pmod 8`$, $`\mathrm{Re}\,\nu \equiv 4xy \pmod 8`$. Let $`z_1 = \sqrt{-2}/8`$.

- At $`y`$ even, $`\gamma = s\,(\mathrm{Im}\,\nu, \tfrac18 \mathrm{Re}\,\nu; 16xy, x^2 - 2y^2)`$ maps $`z_1`$ to $`w/8`$, and $`\theta_{\mathrm{odd}}(z_1) = \theta_2(\sqrt{-2})`$.
- At $`y`$ odd, $`\gamma = s\,(\mathrm{Im}\,\nu, \tfrac18 (\mathrm{Re}\,\nu - 4\,\mathrm{Im}\,\nu); 16xy, x^2 - 8xy - 2y^2)`$ maps $`z_1 + \tfrac12`$ to $`w/8`$, and $`\theta_{\mathrm{odd}}(z_1 + \tfrac12) = -\theta_2(\sqrt{-2})`$, as $`k^2 \equiv 1 \pmod 8`$ for odd $`k`$.

Both have $`\det\gamma = 1`$ and $`cz + d = s\lambda^2`$, with $`s`$ the sign of the corner. That corner is $`\equiv -2y^2 \pmod x`$, $`\equiv x^2 \pmod y`$, and $`\equiv 1`$ or $`7 \pmod 8`$ as $`y`$ is even or odd, as at even $`b`$, and $`(16sxy/d) = (4sxy/d)`$. So $`j(\gamma)`$ is $`\zeta\lambda`$ of the even case, and $`\theta_2(w) = \chi_{-8}(x)\, \lambda\, \theta_2(\sqrt{-2})`$ at $`y`$ even and $`i\chi_8(x)\chi_{-4}(y)\, \lambda\, \theta_2(\sqrt{-2})`$ at $`y`$ odd. At $`x \equiv 1, 3 \pmod 8`$ this is the $`\theta_2`$ line. ∎

[Sqrt2/Law157.lean](../lean/ThetaLaws/Sqrt2/Law157.lean) proves the matrices, the symbols, the root and $`j(\gamma)`$ of all five lines at every $`x`$ odd, $`y \ne 0`$ with $`\gcd(x, y) = 1`$, with the laws of the Jacobi symbol as hypotheses. Parts 5 and 5b of [jacobi.py](multiplier/jacobi.py) check the same statements at 5,184 and 2,592 pairs $`(\lambda, b)`$.

## The phase of law (158) at n ≡ 1 (mod 8)

Let $`b`$ be odd, so $`y`$ is even, and let $`m = (b^2 + 2)/n^2`$, $`e = \mathrm{Im}\,\nu`$ and $`f = -xy`$. Then

```math
n^2 e^2 + 4bef + 4mf^2 = 1, \qquad M = \begin{pmatrix} n^2 e & -eb - fm \\ 4n^2 f & n^2 e \end{pmatrix}, \qquad \det M = n^2, \qquad M\tau = -\bar\tau.
```

The first identity times $`n^2`$ is $`C(x^2 - 2y^2)^2(C + 2) = 0`$ with $`C = \mathrm{Im}(\nu\bar\lambda^2) - 1 = 0`$. Also $`n^2 e + 2f(b + \sqrt{-2}) = \bar\lambda^2`$.

The Poisson step of the even line of law (3) in [congruent-hexagonal.md](congruent-hexagonal.md#law-3-up-to-sign-even) uses only the shape of $`M`$ and $`\gcd(f, n) = 1`$. So with $`\chi = (\cdot/n)`$, for all $`z`$,

```math
\frac{\theta(Mz)}{\theta_0(Mz)} = \frac{\chi(2f)}{\sqrt n} \cdot \frac{\theta(z)}{\theta_0(n^2 z)}.
```

At $`z = \tau`$, $`\theta(-\bar\tau) = \overline{\theta(\tau)}`$ and $`\theta_0(n^2\tau) = \theta_0(\tfrac{b + \sqrt{-2}}{2}) = \theta_4(\sqrt{-2})`$.

- $`\chi(2f) = (-2xy/n) = \chi_8(x)`$: $`(-2/n) = 1`$ as $`n \equiv 1 \pmod 8`$, $`(x/n) = (2y^2/|x|) = \chi_8(x)`$ and $`(y'/n) = (x^2/|y'|) = 1`$.
- $`\theta_0(\tau) = (-1)^{y/2}\, \lambda\, \theta_4(\sqrt{-2})`$ by (157) at odd $`b`$.

So $`\overline{\theta(\tau)}/\theta(\tau) = \chi_8(x)\, (-1)^{y/2}\, \bar\lambda/\sqrt n`$. As $`n = x^2 + 8(y/2)^2`$, $`(-1)^{(n-1)/8} = \chi_8(x)\, (-1)^{y/2}`$, and

```math
\theta(\tau)^2 = (-1)^{(n-1)/8}\, \frac{\lambda}{\sqrt n}\, |\theta(\tau)|^2, \qquad n \equiv 1 \pmod 8.
```

This is the phase of (158), whose second line is $`\theta(\tau)^2 = \sigma_n\, c_n\, Ш\, \theta_4(\sqrt{-2})^2\, \lambda`$ with $`c_n Ш > 0`$. It is also the sign-free form $`\theta(\tau)^2 = \chi_8(x)\, \theta_0(\tau)\, |\theta(\tau)|^2/(\sqrt n\, \theta_4(\sqrt{-2}))`$. ∎

The magnitude, the $`L`$ line, and (158) at $`n \equiv 3 \pmod 8`$ are checked, not proved. No $`D = -8`$ analogue of Guo–Ye–Yin's $`L(E_n, 1) = \pi |\theta|^2/(4\sqrt2\, n)`$ is known to us.

[phase158.py](sqrt-2/phase158.py) checks each step at all 186 pairs $`(n, b)`$ with $`n \equiv 1 \pmod 8`$ below 1,000, primes and composite: the Poisson identity at a point off the CM point, the matrix, $`\chi(2f) = \chi_8(x)`$, (157) and the phase. Each control fails.

[Sqrt2/Law158.lean](../lean/ThetaLaws/Sqrt2/Law158.lean) proves $`\det M = n^2`$, $`n^2 e + 2f(b + \sqrt{-2}) = \bar\lambda^2`$, $`\chi(2f) = \chi_8(x)`$ and $`\chi_8(x)\, \zeta = (-1)^{(n-1)/8}`$ at every $`x \equiv 1, 3 \pmod 8`$ and even $`y \ne 0`$ with $`\gcd(x, y) = 1`$, with the laws of the Jacobi symbol as hypotheses.
