# Proofs: Q(√−2)

The statements are on [sqrt-2.md](../docs/sqrt-2.md), and the notation is on [notation.md](../docs/notation.md). The congruences (166)–(175) are proved on [sqrt-2-congruences.md](sqrt-2-congruences.md).

## Law (157)

Let $`\lambda = x + y\sqrt{-2}`$ with $`x`$ odd, $`y \ne 0`$ and $`\gcd(x, y) = 1`$, so $`n = x^2 + 2y^2 \gt 1`$. Each $`p \mid n`$ is $`\pi\bar\pi`$, and $`\pi`$ and $`\bar\pi`$ cannot both divide $`b - \sqrt{-2}`$. As $`n^2 \mid b^2 + 2`$, $`\lambda^2 \mid b - \sqrt{-2}`$, so $`\nu = (b + \sqrt{-2})/\bar\lambda^2 \in \mathbb Z[\sqrt{-2}]`$. From $`\nu\bar\lambda^2 = b + \sqrt{-2}`$, $`\mathrm{Re}\,\nu \equiv b \pmod 2`$ and $`\mathrm{Im}\,\nu`$ is odd. Let $`Q = x^2 - 2y^2`$ at even $`b`$ and $`Q = x^2 - 2xy - 2y^2`$ at odd $`b`$, $`s = \mathrm{sign}\, Q`$ and $`d = |Q|`$. The matrices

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

This is the phase of (158), whose second line is $`\theta(\tau)^2 = \sigma_n\, c_n\, Ш\, \theta_4(\sqrt{-2})^2\, \lambda`$ with $`c_n Ш \gt 0`$. It is also the sign-free form $`\theta(\tau)^2 = \chi_8(x)\, \theta_0(\tau)\, |\theta(\tau)|^2/(\sqrt n\, \theta_4(\sqrt{-2}))`$. ∎

The magnitude and the $`L`$ line are checked, not proved. No $`D = -8`$ analogue of Guo–Ye–Yin's $`L(E_n, 1) = \pi |\theta|^2/(4\sqrt2\, n)`$ is known to us.

[phase158.py](sqrt-2/phase158.py) checks each step at all 186 pairs $`(n, b)`$ with $`n \equiv 1 \pmod 8`$ below 1,000, primes and composite: the Poisson identity at a point off the CM point, the matrix, $`\chi(2f) = \chi_8(x)`$, (157) and the phase. Each control fails.

[Sqrt2/Law158.lean](../lean/ThetaLaws/Sqrt2/Law158.lean) proves $`\det M = n^2`$, $`n^2 e + 2f(b + \sqrt{-2}) = \bar\lambda^2`$, $`\chi(2f) = \chi_8(x)`$ and $`\chi_8(x)\, \zeta = (-1)^{(n-1)/8}`$ at every $`x \equiv 1, 3 \pmod 8`$ and even $`y \ne 0`$ with $`\gcd(x, y) = 1`$, with the laws of the Jacobi symbol as hypotheses.

## The phase of law (158) at n ≡ 3 (mod 8)

Let $`b \equiv 0 \pmod 8`$, so $`y`$ is odd, and keep $`e`$, $`f`$, $`m`$ and $`M`$, as law158_matrix holds at any $`y`$. Let $`\chi = (\cdot/n)`$, which is odd, $`\mathbf e(t) = e^{2\pi i t}`$, and

```math
F(z) = \sum_k \chi(k)\, i^k\, \mathbf e(k^2 z/4), \qquad G(z) = \sum_k i^k\, \mathbf e(k^2 z/4) = \theta_0(z + \tfrac12).
```

The terms at even $`k`$ cancel in $`F`$, and at odd $`k`$, $`\chi(k)(i^k - i^{-k}) = 2i\chi(k)\chi_{-4}(k) = 2i\,(n/k)`$ by reciprocity. As $`w = 2\tau`$, $`F(\tau) = i\,\Theta_n(w)`$.

Write $`Mz = A/C - n^2/(C(Cz + A))`$ with $`A/(4C) = e/(16f)`$. The coefficient $`\chi(k)\, i^k\, \mathbf e(k^2 e/(16f))`$ has period $`8fn`$, and Poisson summation over $`k \bmod 8fn`$ turns $`F(Mz)`$ into a Gaussian factor in $`Cz + A`$ times $`\sum_\ell S(\ell)\, \mathbf e(\ell^2 z/4)`$, as $`\ell^2 (Cz + A)/(16fn^2) = \ell^2 z/4 + \ell^2 e/(16f)`$. With $`b'n \equiv 1 \pmod{8f}`$ and $`8fu \equiv 1 \pmod n`$, $`S(\ell)`$ splits into a sum mod $`n`$ and a sum mod $`8f`$.

- The sum mod $`n`$ is the Gauss sum of the odd $`\chi`$, $`\chi(u\ell)\, i\sqrt n = i\chi(2f)\chi(\ell)\sqrt n`$. For $`G`$ it is $`n`$ at $`n \mid \ell`$ and 0 otherwise.
- The sum mod $`8f`$ is $`S_8(\ell) = \sum_{r \bmod 8f} \mathbf e\bigl((r^2 e + 4fr + 2\ell b' r + \ell^2 e)/(16f)\bigr)`$. With $`\bar e e \equiv 1 \pmod{64f}`$, the shift $`r \mapsto r - \bar e(2f + \ell b')`$ completes the square, and $`S_8(\ell) = S_8(0)\, \mathbf e\bigl((\ell^2(e - \bar e b'^2) - 4f\ell \bar e b')/(16f)\bigr)`$.
- From $`1 = e(x^2 - 2y^2) - 2xy\, \mathrm{Re}\,\nu`$ with $`x^2 - 2y^2 \equiv 3 \pmod 4`$ and $`\mathrm{Re}\,\nu`$ even, $`e \equiv 3 \pmod 4`$, and $`m \equiv 2 \pmod 4`$. Then $`16f`$ divides $`e n^2 \bigl(\ell^2(e - \bar e b'^2) - 4f\ell(\bar e b' + 1)\bigr)`$, and $`e n^2`$ is prime to $`16f`$. So $`S_8(\ell) = S_8(0)\, \mathbf e(\ell/4)`$.

So the dual sum of $`F`$ is $`i\chi(2f)\sqrt n\, S_8(0)\, F(z)`$. That of $`G`$ is $`n\, S_8(0) \sum_{\ell'} \mathbf e(n\ell'/4)\, \mathbf e(\ell'^2 n^2 z/4) = n\, S_8(0)\, G(n^2 z)`$, as $`n \equiv -1 \pmod 4`$. For all $`z`$,

```math
\frac{F(Mz)}{G(Mz)} = \frac{i\chi(2f)}{\sqrt n} \cdot \frac{F(z)}{G(n^2 z)}.
```

At $`z = \tau`$:

- $`F(-\bar\tau) = -\overline{F(\tau)}`$ and $`G(-\bar\tau) = \overline{G(\tau)}`$.
- $`G(n^2\tau) = \theta_0(\tfrac b2 + \tfrac{1 + \sqrt{-2}}{2}) = \theta_4(\sqrt{-2})`$.
- $`G(\tau) = \theta_0\bigl((b + n^2 + \sqrt{-2})/(2n^2)\bigr) = \chi_{-8}(x)\, \lambda\, \theta_4(\sqrt{-2})`$ by (157) at the odd $`b + n^2`$.

So $`\overline{F}/F = -i\chi(2f)\chi_{-8}(x)\, \bar\lambda/\sqrt n`$. With $`\chi(2f) = \chi_{-8}(x)\chi_{-4}(y)`$ from the phase of (159), $`F(\tau)^2 = i\chi_{-4}(y)\, \lambda\, |F(\tau)|^2/\sqrt n`$, and

```math
\Theta_n(w)^2 = -i\chi_{-4}(y)\, \frac{\lambda}{\sqrt n}\, |\Theta_n(w)|^2, \qquad n \equiv 3 \pmod 8.
```

This is the phase of (158), whose third line has $`\sigma_n = -i\chi_{-4}(y)`$. It holds at composite $`n`$ too. ∎

Without the factor $`i^k`$, $`\Theta_n(w) = \sum_k \psi(k)\, \mathbf e(k^2 w/8)`$ with $`\psi = (\cdot/n)\,\chi_{-4}`$ of conductor $`4n`$, and the step would need $`n^2e^2 + 16bef + 64mf^2 = 1`$. That form has discriminant $`-512`$ and reduces to $`(9, \pm 8, 16)`$ at all 72 pairs $`(n, b)`$ below 400, so it does not represent 1.

[phase158n3.py](sqrt-2/phase158n3.py) checks each step at all 36 pairs $`(n, b)`$ with $`n \equiv 3 \pmod 8`$ below 200, 24 at primes: the identity at two points off $`\tau`$, $`e`$ and $`m \bmod 4`$ and the congruence at every $`\ell \bmod 16f`$, $`S_8(\ell) = S_8(0)\, \mathbf e(\ell/4)`$ summed exactly, $`F(\tau) = i\,\Theta_n(w)`$ with (157), and the phase at the 32 with $`\Theta_n(w) \ne 0`$. Its controls, $`-i\chi(2f)`$ and no $`i`$, fail at all 36 and 32. At odd $`b`$ the congruence and the sum hold at only 18 of 36.

[Sqrt2/Law158Three.lean](../lean/ThetaLaws/Sqrt2/Law158Three.lean) proves $`e \equiv 3`$ and $`m \equiv 2 \pmod 4`$, the congruence times $`e n^2`$, and that the unit is $`-i\chi_{-4}(y)`$, at every $`x`$, $`y`$ odd with $`\gcd(x, y) = 1`$, with the laws of the Jacobi symbol as hypotheses. Poisson summation and the sign of the Gauss sum are cited.

## The phase of law (159)

Let $`n \equiv 3 \pmod 8`$ be squarefree and $`b`$ odd, so $`y`$ is odd. Let $`T(z) = \sum_k k\, \chi(k)\, e^{2\pi i k^2 z}`$ with $`\chi = (\cdot/n)`$, which is odd. With $`e = \mathrm{Im}\,\nu`$ and $`f = -xy`$, the matrix $`M = (A, B; C, A)`$ of (158), $`A = n^2 e`$ and $`C = 4n^2 f`$, has determinant $`n^2`$ and maps $`\tau`$ to $`-\bar\tau`$; neither needs $`y`$ even.

The Poisson step of (158) runs the same way for $`T`$. The Gaussian $`t\, e^{2\pi i t^2 w}`$ has Fourier transform $`\tfrac{\xi}{2w}(-2iw)^{-1/2} e^{-\pi i \xi^2/(2w)}`$, which adds the factor $`(Cz + A)/n`$. The part mod $`n`$ is the Gauss sum of the odd $`\chi`$, $`\chi(-2f)\, i\sqrt n = -i\chi(2f)\sqrt n`$, where it was $`\chi(2f)\sqrt n`$. Let $`j = \theta_0(Mz)/\theta_0(n^2 z) = (c/d)\, \varepsilon_d^{-1} (Cz + A)^{1/2}`$ with $`c = 4f`$, $`d = n^2 e`$. From $`1 = e(x^2 - 2y^2) - 2xy\, \mathrm{Re}\,\nu`$, with $`x^2 - 2y^2 \equiv 3 \pmod 4`$ and $`\mathrm{Re}\,\nu`$ odd, $`e \equiv 1 \pmod 4`$. So $`\varepsilon_d = 1`$, $`j^3 = j\,(Cz + A)`$, and

```math
\frac{T(Mz)}{T(z)} = \frac{-i\chi(2f)}{n^{3/2}} \Bigl(\frac{\theta_0(Mz)}{\theta_0(n^2 z)}\Bigr)^3.
```

At $`z = \tau`$, $`T(-\bar\tau) = \overline{T(\tau)}`$, $`\theta_0(n^2\tau) = \theta_4(\sqrt{-2})`$, and $`\theta_0(\tau) = \chi_{-8}(x)\, \lambda\, \theta_4(\sqrt{-2})`$ by (157) at odd $`b`$ and odd $`y`$. As $`(2/n) = -1`$, law (160)'s $`(-xy/n) = -\chi_{-8}(x)\chi_{-4}(y)`$ gives $`\chi(2f) = \chi_{-8}(x)\chi_{-4}(y)`$. So $`\overline{T}/T = -i\chi_{-4}(y)\, \bar\lambda^3/n^{3/2}`$, and

```math
T(\tau)^2 = i\chi_{-4}(y)\, \frac{\lambda^3}{n^{3/2}}\, |T(\tau)|^2, \qquad n \equiv 3 \pmod 8.
```

This is the phase of (159), whose first line is $`T_n^2 = i\chi_{-4}(y)\, m_n^2\, \theta_4(\sqrt{-2})^6\, \lambda^3/4`$ with $`m_n^2 \gt 0`$, at primes and composite $`n`$. ∎

That $`m_n`$ is an integer, odd at primes, and the $`L`$ line were checked here; the $`L`$ line is proved on [sqrt-2-lines.md](sqrt-2-lines.md), and $`m_n`$ is an integer up to a power of $`\sqrt2`$ where $`L(E^{(-n)}, 1) \ne 0`$ by [sqrt-2-integrality.md](sqrt-2-integrality.md).

[phase159.py](sqrt-2/phase159.py) checks each step at all 36 pairs $`(n, b)`$ with $`n \equiv 3 \pmod 8`$ below 200, 24 at primes: the identity at two points off $`\tau`$, $`e \equiv 1 \pmod 4`$ and $`M`$, $`\chi(2f)`$, (157) and the phase. Its controls, $`+i\chi(2f)`$, the first power of $`j`$, and no $`i`$, fail at all 36.

[Sqrt2/Law159.lean](../lean/ThetaLaws/Sqrt2/Law159.lean) proves $`e \equiv 1 \pmod 4`$, $`\chi(2f) = \chi_{-8}(x)\chi_{-4}(y)`$ and that the unit is $`i\chi_{-4}(y)`$, at every $`x`$, $`y`$ odd with $`\gcd(x, y) = 1`$, with the laws of the Jacobi symbol as hypotheses. law158_matrix proves $`M`$ at any $`y`$.

## The phase of law (163)

Let $`n \equiv 1 \pmod 8`$ be squarefree and $`b \equiv 0 \pmod 8`$, so $`y`$ is even, and keep $`e`$, $`f = -xy`$, $`m`$ and $`M = (A, B; C, A)`$ of (158). Now $`\chi = (\cdot/n)`$ is even and $`f`$ is even. Let

```math
F_1(z) = \sum_k k\, \chi(k)\, i^k\, \mathbf e(k^2 z/4), \qquad G(z) = \sum_k i^k\, \mathbf e(k^2 z/4) = \theta_0(z + \tfrac12).
```

The terms at even $`k`$ cancel in $`F_1`$, and at odd $`k \gt 0`$, $`k\chi(k)(i^k - i^{-k}) = 2i\, k\, \chi_{-4}(k)\, (n/k)`$ by reciprocity. So $`F_1(\tau) = i\, T'_n(w)`$.

Poisson summation over $`k \bmod 8fn`$ runs as in (158) at $`n \equiv 3 \pmod 8`$, with the factor $`(Cz + A)/n`$ of (159) from the weight 3/2.

- The sum mod $`n`$ is the Gauss sum of the even $`\chi`$, $`\chi(2f)\sqrt n`$.
- The sum mod $`8f`$ is $`S_8(\ell) = S_8(0)\, \mathbf e\bigl((\ell^2(e - \bar e b'^2) - 4f\ell \bar e b')/(16f)\bigr)`$, as there.
- From $`1 = e(x^2 - 2y^2) - 2xy\, \mathrm{Re}\,\nu`$ with $`x^2 - 2y^2 \equiv 1 \pmod 8`$ and $`4 \mid 2xy`$, $`e \equiv 1 \pmod 4`$. With $`m \equiv 2 \pmod 4`$ and $`f`$ even, $`4 \mid be + mf`$, so $`n^2 e^2 = 1 - 4f(be + mf)`$ gives $`16f \mid e n^2 (e - \bar e b'^2)`$. And $`\bar e \equiv b' \equiv 1 \pmod 4`$, so $`4 \mid \bar e b' - 1`$. So $`S_8(\ell) = S_8(0)\, \mathbf e(-\ell/4)`$, where (158) at $`n \equiv 3`$ had $`\mathbf e(\ell/4)`$.
- $`S_8(0)^2 = 8if`$ by the quadratic Gauss sum. It enters squared, as $`F_1`$ and $`G^3`$ each carry one $`S_8(0)`$ per theta.

As $`n \equiv 1 \pmod 4`$, the dual sums are $`F_1(z)`$ and $`G(n^2 z)`$ after $`\ell \mapsto -\ell`$. With $`j = G(Mz)/G(n^2 z)`$, for all $`z`$,

```math
\frac{F_1(Mz)}{F_1(z)} = \frac{\chi(2f)}{n^{3/2}}\, j^3, \qquad j^2 = Cz + A.
```

At $`z = \tau`$:

- $`F_1(-\bar\tau) = -\overline{F_1(\tau)}`$ and $`G(-\bar\tau) = \overline{G(\tau)}`$.
- $`G(n^2\tau) = \theta_4(\sqrt{-2})`$ and $`C\tau + A = \bar\lambda^2`$.
- $`G(\tau) = \zeta\, \lambda\, \theta_4(\sqrt{-2})`$ by (157) at the odd $`b + n^2`$, with $`\zeta = \chi_{-8}(x)\, (-1)^{y/2}`$.

So $`j = \zeta\bar\lambda`$, $`j^3 = \zeta\bar\lambda^3`$, and $`\overline{F_1}/F_1 = -\chi(2f)\, \zeta\, \bar\lambda^3/n^{3/2}`$. Law158_symbol gives $`\chi(2f) = \chi_8(x)`$, and law158_sigma gives $`\chi_8(x)\, \zeta = (-1)^{(n-1)/8}`$. As $`F_1^2 = -T_n'^2`$,

```math
T'_n(w)^2 = (-1)^{(n-1)/8}\, \frac{\lambda^3}{n^{3/2}}\, |T'_n(w)|^2, \qquad n \equiv 1 \pmod 8.
```

This is the phase of (163), whose first line is $`T_n'^2 = \sigma_n\, 2m_n^2\, \theta_4(\sqrt{-2})^6\, \lambda^3`$ with $`m_n^2 \gt 0`$, at primes and composite $`n`$. ∎

That $`m_n`$ is an integer and the $`L`$ line were checked here; the $`L`$ line is proved on [sqrt-2-lines.md](sqrt-2-lines.md), and $`m_n`$ is an integer up to a power of $`\sqrt2`$ where $`L(E^{(-n)}, 1) \ne 0`$ by [sqrt-2-integrality.md](sqrt-2-integrality.md).

[phase163.py](sqrt-2/phase163.py) checks each step at all 32 pairs $`(n, b)`$ with $`n \equiv 1 \pmod 8`$ below 200, 16 at primes: the identity and $`j^2 = Cz + A`$ at two points off $`\tau`$, $`e`$ and $`m \bmod 4`$ and the congruences, $`S_8(\ell) = S_8(0)\, \mathbf e(-\ell/4)`$ at every $`\ell \bmod 16f`$ and $`S_8(0)^2 = 8if`$ summed exactly, $`F_1(\tau) = i\, T'_n(w)`$ and $`G(\tau)`$ with (157), the unit, and the phase. Its controls, $`-\chi(2f)`$, $`j^2 = -(Cz + A)`$ and $`\mathbf e(\ell/4)`$, fail at all 32, and $`\sigma = 1`$ at 12.

[Sqrt2/Law163.lean](../lean/ThetaLaws/Sqrt2/Law163.lean) proves $`e \equiv 1 \pmod 4`$, both congruences, and the unit, at every $`x \equiv 1, 3 \pmod 8`$ and even $`y \ne 0`$ with $`\gcd(x, y) = 1`$, with the laws of the Jacobi symbol as hypotheses. law158_three_m gives $`m \equiv 2 \pmod 4`$, and the unit is law158_phase. Poisson summation and the Gauss sums are cited.

## The phases of laws (164) and (165)

Let $`\vartheta`$ be $`\theta(z)`$ at $`n \equiv 1 \pmod 8`$, $`b`$ odd, or $`F(z)`$ of (158) at $`n \equiv 3 \pmod 8`$, $`b \equiv 0 \pmod 8`$, with $`F(z) = i\,\Theta_n(2z)`$. Let $`\partial_k = \frac{1}{2\pi i}\frac{d}{dz} - \frac{k}{4\pi\, \mathrm{Im}\, z}`$. As $`\partial`$ in $`w = 2z`$ is $`\partial_{1/2}/2`$, it suffices to work in $`z`$.

The proofs of (158) give, for all $`z`$, $`\vartheta(Mz) = \kappa\, n^{-1/2}\, j(z)\, \vartheta(z)`$, with $`j = \theta_0(Mz)/\theta_0(n^2 z)`$ and $`\kappa = \chi(2f)`$ at $`n \equiv 1`$, and $`j = G(Mz)/G(n^2 z)`$ and $`\kappa = i\chi(2f)`$ at $`n \equiv 3`$. The same Poisson step makes $`j^2 = u\,(Cz + A)`$ with $`u`$ a constant. At $`z = \tau`$, $`j(\tau) = \zeta\bar\lambda`$ with $`\zeta = \pm1`$ by (157), and $`C\tau + A = \bar\lambda^2`$, so $`u = 1`$.

So $`J = j/\sqrt n`$ satisfies $`J^2 = cz + d`$ for $`g = M/n = (a, b; c, d) \in \mathrm{SL}_2(\mathbb R)`$, and $`\vartheta|_{1/2}\, g = \kappa\vartheta`$ with $`(f|_k g)(z) = J(z)^{-2k} f(gz)`$. The Maass derivative is equivariant:

```math
\partial_k (f|_k g) = (\partial_k f)|_{k+2}\, g.
```

For $`h = J^{-2k} f(gz)`$, $`h' = -kc\,(cz + d)^{-1} h + J^{-2k} (cz + d)^{-2} f'(gz)`$. Also $`\frac{c}{2\pi i (cz + d)} + \frac{1}{4\pi y} = \frac{c\bar z + d}{4\pi y\, (cz + d)}`$ and $`\frac{1}{\mathrm{Im}\, gz} = \frac{(cz + d)(c\bar z + d)}{y}`$. So $`\partial_k h = J^{-2k-4} (\partial_k f)(gz)`$. With $`k = 1/2`$,

```math
(\partial\vartheta)(Mz) = \kappa\, n^{-5/2}\, j(z)^5\, (\partial\vartheta)(z).
```

At $`z = \tau`$, $`(\partial\vartheta)(-\bar\tau)`$ is $`\overline{(\partial\vartheta)(\tau)}`$ at $`n \equiv 1`$ and $`-\overline{(\partial\vartheta)(\tau)}`$ at $`n \equiv 3`$, as for $`\vartheta`$, since $`\mathrm{Im}`$ is the same at $`\tau`$ and $`-\bar\tau`$. And $`j(\tau)^5 = \zeta\bar\lambda^5`$ where (158) had $`j(\tau) = \zeta\bar\lambda`$. So the unit is that of (158), and

```math
(\partial\vartheta_n)^2 = \sigma_n\, \frac{\lambda^5}{n^{5/2}}\, |\partial\vartheta_n|^2,
```

with $`\sigma_n = (-1)^{(n-1)/8}`$ at $`n \equiv 1`$ and $`-i\chi_{-4}(y)`$ at $`n \equiv 3 \pmod 8`$. This is the phase of (164), whose first line is $`(\partial\vartheta_n)^2 = \sigma_n\, c_n\, m_n^2\, \theta_4(\sqrt{-2})^{10}\, \lambda^5/512`$ with $`c_n m_n^2 \gt 0`$. ∎

The same argument gives the phase of (165) at every $`j`$. The $`r`$-fold raising operator $`\partial^r = \partial_{\kappa + 2r - 2} \cdots \partial_\kappa`$ turns the factor $`J^{2\kappa}`$ into $`J^{2\kappa + 4r}`$. At even $`j = 2r`$ the base is $`\vartheta_n`$ with $`\kappa = 1/2`$ and the unit of (158). At odd $`j = 2r + 1`$ it is $`T_n`$ of (159) or $`T'_n`$ of (163), with $`\kappa = 3/2`$, $`T(Mz) = \kappa_T\, J^3\, T(z)`$ from their proofs, and their units. In both cases $`j(\tau) = \zeta\bar\lambda`$ with $`\zeta = \pm1`$, so $`j(\tau)^2 = C\tau + A`$ by law164_j at any $`y`$, and

```math
\bigl(\vartheta^{(j)}_n\bigr)^2 = u_{n,j}\, \frac{\lambda^{2j+1}}{n^{j + 1/2}}\, \bigl|\vartheta^{(j)}_n\bigr|^2,
```

with $`u_{n,j}`$ of (165). [sqrt2_weights.py](../laws/sqrt2_weights.py) checks this square line, with $`m_{n,j}`$ an integer, at every $`j \le 7`$. ∎

That $`m_n`$ is an integer and the $`L`$ line were checked here; the $`L`$ line is proved on [sqrt-2-lines.md](sqrt-2-lines.md), and $`m_n`$ is an integer up to a power of $`\sqrt2`$ where $`L(E^{(-n)}, 1) \ne 0`$ by [sqrt-2-integrality.md](sqrt-2-integrality.md).

[phase164.py](sqrt-2/phase164.py) checks each step at all 68 pairs $`(n, b)`$ with $`n \equiv 1`$ or $`3 \pmod 8`$ below 200, 40 at primes: the identities for $`\vartheta`$ and $`\partial\vartheta`$ and $`j^2 = Cz + A`$ at two points off $`\tau`$, $`j(\tau) = \zeta\bar\lambda`$, and the phase. Its controls, $`j^3`$ and $`j`$ for $`j^5`$ and $`-(Cz + A)`$ for $`j^2`$, fail at all 68, and $`\sigma = 1`$ fails wherever $`\sigma_n \ne 1`$.

[Sqrt2/Law164.lean](../lean/ThetaLaws/Sqrt2/Law164.lean) proves $`(\zeta\bar\lambda)^2 = n^2 e + 2f(b + \sqrt{-2})`$ at $`\zeta = \pm1`$ and any $`y`$, and restates the units of law158_phase and law158_three_phase. Poisson summation and the equivariance of $`\partial`$ are cited.

## Law (160)

Let $`f(X) = X^3 + 4X^2 + 2X`$, with roots $`0`$ and $`e_{1,2} = -2 \pm \sqrt2`$ and 2-torsion points $`T = (0, 0)`$, $`T_{1,2} = (e_{1,2}, 0)`$. Let $`\lambda`$ be primitive of odd norm $`n`$, $`m = (n-1)/2`$, $`H`$ a half of $`E[\lambda] \setminus 0`$ and $`B(X) = \prod_{P \in H} (X - x(P))`$, so $`R = \prod_P x(P) = (-1)^m B(0)`$.

**Step 1, the fourth power.** As a function of $`x(Q)`$, $`x(\lambda Q) = A/B^2`$ with $`\deg A = n`$, as the poles are at $`E[\lambda]`$, and $`A`$ has leading coefficient $`\lambda^{-2}`$, as $`x(\lambda Q) \sim x(Q)/\lambda^2`$ near $`O`$. Let $`e`$ be a root of $`f`$ and $`\lambda T_e = T_{e'}`$. Then $`x(\lambda Q) = e'`$ at $`Q \in T_e + E[\lambda]`$: simply at $`Q = T_e`$ and doubly at the $`m`$ pairs $`\pm(T_e + P)`$. So

```math
A - e' B^2 = \lambda^{-2}\, (X - e) \prod_{P \in H} \bigl(X - x(T_e + P)\bigr)^2.
```

Near $`T_e`$, $`x - e = f'(e)\, w^2 + O(w^4)`$ in the analytic parameter $`w`$, so $`x(\lambda Q) - e' = \lambda^2\, \frac{f'(e')}{f'(e)}\, (x(Q) - e)\,(1 + O(w^2))`$. Comparing the two at $`X = e`$, and with $`x(T_e + P) = e + f'(e)/(x(P) - e)`$, which gives $`\prod_H (e - x(T_e + P)) = f'(e)^m/B(e)`$:

```math
B(e)^4 = \frac{f'(e)^{2m+1}}{f'(e')\, \lambda^4}.
```

$`\sqrt{-2}`$ kills $`T`$, as $`x(\sqrt{-2}\,Q) = -(x^2 + 4x + 2)/(2x)`$, and $`\lambda \equiv 1 \pmod{\sqrt{-2}}`$, so $`\lambda T = T`$. With $`f'(0) = 2`$, $`(R\lambda)^4 = 4^m`$.

**Step 2, the field.** $`\mathrm{Gal}(\bar K/K)`$ permutes $`(E[\lambda] \setminus 0)/\pm`$, so $`R \in K`$. The fourth roots of unity in $`K`$ are $`\pm1`$, so $`R\lambda = \sigma (\sqrt{-2})^m`$ with $`\sigma = \pm 1`$.

**Step 3, a prime $`\lambda`$.** Let $`n = p`$ be prime. $`E`$ has good reduction at $`p`$, and by Deuring the Frobenius at $`(\lambda)`$ is $`\psi(\lambda) = \varepsilon(\lambda)\, \lambda`$, with $`\psi`$ the Grössencharakter of $`E`$. So in the parameter $`t = -x/y`$ over $`\mathbb Z_p`$, $`[\lambda](t) = \lambda t + \cdots \equiv \varepsilon(\lambda)\, t^p \pmod p`$, as $`[-1](t) = -t`$. The points of $`E[\lambda]`$ lie in the formal group, and its Newton polygon gives $`t(P_0)^{p-1} = -\varepsilon(\lambda)\, \lambda\, (1 + \delta)`$ with $`\delta`$ in the prime $`\mathfrak P`$ above $`\lambda`$. As $`t(kP_0) = k\, t(P_0)(1 + \delta_k)`$ and $`x = t^{-2}(1 + O(t^2))`$,

```math
R = \prod_{k=1}^m x(kP_0) \equiv \frac{1}{(m!)^2\, t(P_0)^{p-1}}, \qquad R\lambda \equiv -\frac{\varepsilon(\lambda)}{(m!)^2} \equiv (-1)^m\, \varepsilon(\lambda) \pmod{\lambda},
```

by Wilson's $`(m!)^2 \equiv (-1)^{m+1}`$, and both sides lie in $`\mathbb Z[\sqrt{-2}]`$. Let $`b \equiv \sqrt{-2} \pmod \lambda`$, so $`(\sqrt{-2})^m \equiv (b/p)`$ by Euler. Then $`\sigma = (-1)^m\, \varepsilon(\lambda)\, (b/p)`$.

**Step 4, composite $`n`$.** Let $`\lambda = \lambda_1 \lambda'`$ with $`\lambda_1`$ prime of norm $`p_1`$ and the two coprime, so $`E[\lambda] = E[\lambda_1] \oplus E[\lambda']`$. Modulo $`\mathfrak P_1`$ the points of $`E[\lambda_1]`$ reduce to $`O`$, so $`x(P_1 + P') \equiv x(P')`$. The classes of $`H`$ are those of $`E[\lambda_1]`$, those of $`E[\lambda']`$, and $`\pm(P_1 + P')`$, where each class of $`E[\lambda']`$ occurs with all $`p_1 - 1`$ points $`P_1 \ne O`$. So $`R\lambda \equiv (R_1\lambda_1)(R'\lambda')\, R'^{\,p_1 - 1} \equiv (-1)^{m_1}\varepsilon(\lambda_1)\, \sigma'(\sqrt{-2})^{m'} \pmod{\lambda_1}`$, as $`R' \in K`$ is a unit at $`\lambda_1`$. With $`m - m' = n' m_1`$ and Euler, $`\sigma(\lambda) = \sigma(\lambda_1)\, \sigma(\lambda')`$. As $`\varepsilon`$ is multiplicative,

```math
R\lambda = \chi_{-4}(n)\, \varepsilon(\lambda)\, \Bigl(\frac bn\Bigr) (\sqrt{-2})^m.
```

**Step 5, the closed form.** $`b \equiv -x/y \pmod n`$, so $`(b/n) = (-xy/n)`$. This is $`\chi_8(x)`$ at $`y`$ even, from $`(-2xy/n) = \chi_8(x)`$ in (158), and $`-\chi_{-8}(x)\, \chi_{-4}(y)`$ at $`y`$ odd, from $`(-1/n) = -1`$, $`(x/n) = \chi_{-4}(x)\, (2y^2/|x|)`$ and $`(y/n) = \chi_{-4}(y)`$. [Hashimoto, Long and Yang](https://arxiv.org/abs/1110.5815), Lemma 3, give $`\varepsilon(\lambda) = \chi_{-8}(x)\, (-1)^{y/2}`$ at $`y`$ even and $`-\chi_{-8}(x)`$ at $`y`$ odd. So

```math
\sigma = \chi_{-4}(x)\, (-1)^{y/2} \ \ (y \text{ even}), \qquad \sigma = -\chi_{-4}(y) \ \ (y \text{ odd}).
```

At $`x \equiv 1, 3 \pmod 8`$, $`\chi_{-4}(x) = \chi_8(x)`$ and $`\chi_8(x)(-1)^{y/2} = (-1)^{(n-1)/8}`$ as in (158). As $`(\sqrt{-2})^m = 2^{m/2}`$ at $`n \equiv 1`$ and $`i\, 2^{m/2}`$ at $`n \equiv 3 \pmod 8`$, $`R\lambda = \sigma_n\, 2^{(n-1)/4}`$. ∎

[division160.py](sqrt-2/division160.py) checks each step at all 138 pairs $`(n, b)`$ below 400, primes and composite: the factorization of $`x \circ \lambda`$ at $`T`$ and $`T_1`$ off the torsion, the fourth powers, the congruence at the 70 primes, the general form at $`\pm\lambda`$, and Hashimoto–Long–Yang's character against $`a_p`$ at the 1,127 primes $`p \equiv 1, 3 \pmod 8`$ below 20,000. Each control fails.

[Sqrt2/Law160.lean](../lean/ThetaLaws/Sqrt2/Law160.lean) proves $`(-xy/n)`$ in closed form and Step 5 at every $`x`$ odd, $`y \ne 0`$ with $`\gcd(x, y) = 1`$, with the laws of the Jacobi symbol as hypotheses. The formal group, Deuring's theorem and the character are cited.

## Law (161): the fourth power

Step 1 at $`e = e_1`$. $`\sqrt{-2}\, T_1 = T`$, as $`(\sqrt{-2})^2`$ kills $`E[2]`$ and $`T_1 \notin \ker \sqrt{-2}`$, so $`\lambda T_1 = T_1 + yT`$: $`T_1`$ at $`y`$ even and $`T_2`$ at $`y`$ odd. With $`f'(e_1) = -4/\varepsilon`$, $`f'(e_2) = 4\varepsilon`$ and $`R_1 = (-1)^m B(e_1)`$,

```math
(R_1\lambda)^4 = 16^m\, \varepsilon^{-2m} \ \ (y \text{ even}), \qquad (R_1\lambda)^4 = -16^m\, \varepsilon^{-2m-2} \ \ (y \text{ odd}).
```

This is (161) up to a fourth root of unity, as $`m/2 = (n-1)/4`$ and $`(m+1)/2 = (n+1)/4`$. The root $`\chi_8(x)\, \zeta_8^{-xy}`$ is proved [below](#the-roots-of-unity-in-laws-161-and-162). At a prime $`p \equiv 1 \pmod 8`$, $`R_1/R = \prod_P (1 - e_1/x(P)) \equiv 1`$ modulo every prime above $`\lambda`$, so (160) and (161) give the quartic character of $`\varepsilon`$ mod $`p`$: $`\chi_8(x)\, \zeta_8^{-xy}\, 2^m\, \varepsilon^{-(p-1)/4} \equiv \sigma_p\, b^m`$. [division160.py](sqrt-2/division160.py) checks this at both residues of $`i`$ at the 556 primes below 20,000.

## Law (162): the square

Let $`R_3 = \prod_P (x(P) + \sqrt2)`$. The kernel of $`\sqrt{-2}`$ is $`\{O, T\}`$, and by Vélu's formula $`\varphi = x \circ [\sqrt{-2}]`$ is $`\varphi(X) = -(X^2 + 4X + 2)/(2X)`$, so

```math
\varphi(X) - e_1 = -\frac{(X + \sqrt2)^2}{2X}.
```

As $`\lambda`$ is prime to 2, $`\sqrt{-2}`$ is an automorphism of $`E[\lambda]`$ that commutes with $`-1`$, so it permutes the $`m`$ classes $`P`$. Then $`R_1 = \prod_P (\varphi(x(P)) - e_1) = (-\tfrac12)^m R_3^2/R`$, and

```math
(R_3\lambda)^2 = (-2)^m\, (R\lambda)(R_1\lambda).
```

With (160) and (161), the right side is $`(-2)^m \sigma_n\, \chi_8(x)\, \zeta_8^{-xy}\, 2^{(n-1)/4 + 2m}\, \varepsilon^{-\lceil (n-1)/4 \rceil}`$. The square of the right side of (162) is $`\zeta_8^{xy}\, 2^{5(n-1)/4}\, \varepsilon^{-\lceil (n-1)/4 \rceil}`$, so the two agree when $`i^{xy} = \pm\sigma_n \chi_8(x)`$, with the sign of $`(-2)^m`$.

- At $`n \equiv 1 \pmod 8`$, $`y`$ is even, $`\sigma_n \chi_8(x) = (-1)^{y/2}`$, and $`i^{xy} = (-1)^{y/2}`$ as $`x`$ is odd.
- At $`n \equiv 3 \pmod 8`$, $`y`$ is odd, $`m`$ is odd, $`-\sigma_n\chi_8(x) = i\chi_{-4}(y)\chi_8(x)`$, and $`i^{xy} = i\chi_{-4}(xy) = i\chi_{-4}(y)\chi_8(x)`$ as $`\chi_{-4}(x) = \chi_8(x)`$ at $`x \equiv 1, 3 \pmod 8`$.

So (162) holds up to sign exactly where (161) holds, and as (161) is proved up to a fourth root of unity, (162) is proved up to an eighth. Its magnitude $`2^{5(n-1)/8}\, \varepsilon^{-\lceil (n-1)/4 \rceil/2}`$ is proved. Given (160), (162) implies (161), and its sign is the one bit it adds. The root $`s_n \zeta_{16}^{xy}`$ is proved [below](#the-roots-of-unity-in-laws-161-and-162).

At a prime $`p \equiv 1 \pmod 8`$, $`R_3/R = \prod_P (1 + \sqrt2/x(P)) \equiv 1`$ modulo every prime above $`\lambda`$, so (160) and (162) give the octic character $`(8/\varepsilon)^{(p-1)/8} \equiv \zeta_8^{-xy/2}`$. [sqrt2_division.py](../laws/sqrt2_division.py) checks it at both primes over both $`\lambda`$ at the 556 primes below 20,000.

Part (g) of [division160.py](sqrt-2/division160.py) checks Vélu's formula at a point off the torsion and $`R_3^2 = (-2)^m R R_1`$ at all 138 pairs $`(n, b)`$ below 400. Its controls, $`2^m`$ for $`(-2)^m`$ and $`R_2`$ for $`R_1`$, hold at 66 and 0.

[Sqrt2/Law162.lean](../lean/ThetaLaws/Sqrt2/Law162.lean) proves the two congruences of $`xy \bmod 4`$, at every odd $`x`$ and even $`y`$, and at every $`x \equiv 1, 3 \pmod 8`$ and odd $`y`$.

## The roots of unity in laws (161) and (162)

Let $`M = \mathbb Q(\zeta_8) = K(\sqrt2)`$, and $`\tau`$ the generator of $`\mathrm{Gal}(M/K)`$, $`\zeta_8 \mapsto \zeta_8^3`$. Let $`\gamma = 2/\varepsilon`$, $`\delta = 8/\varepsilon`$ and $`\kappa = \sqrt2\,(1 - \zeta_8)`$, and take $`x \equiv 1, 3 \pmod 8`$ as the laws do. The quotients $`w = R_1/R`$ and $`w_3 = R_3/R`$ do not depend on the sign of $`\lambda`$. By (160), (161) and (162) say $`w = W`$ and $`w_3 = W_3`$, with

```math
W = c\, \Omega(n), \qquad W_3 = c_3\, \Omega_3(n), \qquad
\Omega(n) = \begin{cases} \gamma^{(n-1)/4} \\ \gamma^{(n+1)/4}/\sqrt{-2} \end{cases} \qquad
\Omega_3(n) = \begin{cases} \delta^{(n-1)/8} & n \equiv 1 \\ \kappa\, \delta^{(n-3)/8} & n \equiv 3 \pmod 8. \end{cases}
```

Here $`c = \chi_8(x)\, \sigma\, \zeta_8^{-xy}`$, and $`c_3`$ is $`s_n \sigma\, \zeta_8^{xy/2}`$ at $`n \equiv 1`$ and $`\sigma\, \zeta_8^{(xy-1)/2}`$ at $`n \equiv 3 \pmod 8`$, with $`\sigma`$ of Step 5 of (160). Both are eighth roots of unity read from $`\lambda \bmod 16`$. The fourth power in (161) makes $`w/W`$ a fourth root of unity, and given (161) the square in (162) makes $`w_3/W_3 = \pm1`$. An eighth root of unity is fixed by its residue at any prime of $`M`$ above an odd prime.

**Two congruences.** At a prime $`\lambda`$, $`w = \prod_P (1 - e_1/x(P))`$ and $`w_3 = \prod_P (1 + \sqrt2/x(P))`$ are $`\equiv 1`$ modulo every prime of $`M`$ above $`\lambda`$, as $`E[\lambda]`$ lies in the formal group there (Step 3 of (160)). Let $`\lambda = \lambda_1 \lambda'`$ with $`\lambda_1`$ prime of norm $`p_1`$, $`\mathfrak P_1`$ a prime of $`M`$ above it, and $`F`$ its Frobenius on $`M`$: the identity at $`p_1 \equiv 1`$ and $`\tau`$ at $`p_1 \equiv 3 \pmod 8`$. As in Step 4 of (160), for each $`e \in \{0, e_1, -\sqrt2\}`$ the classes $`\pm(P_1 + P')`$ contribute $`\prod_{P'} (x(P') - e)^{p_1 - 1}`$ modulo $`\mathfrak P_1`$, a $`\mathfrak P_1`$-unit, and $`a^{p_1} \equiv F(a)`$ on $`M`$. With the prime case at $`\lambda_1`$,

```math
w(\lambda) \equiv F\bigl(w(\lambda')\bigr), \qquad w_3(\lambda) \equiv F\bigl(w_3(\lambda')\bigr) \pmod{\mathfrak P_1}.
```

**Primes.** Let $`L = M(\beta)`$ with $`\beta^4 = \gamma`$. As $`\tau(i) = i^3`$, Kummer theory makes $`L/K`$ abelian when $`\tau(\gamma)/\gamma^3`$ is a fourth power in $`M`$. It is $`((1 + i)/\gamma)^4`$, as $`\gamma\, \tau(\gamma) = -4 = (1 + i)^4`$. $`L/K`$ ramifies only above 2, and in $`\mathbb Q_2(\sqrt{-2})`$ squaring maps $`1 + (\sqrt{-2})^r \mathcal O`$ onto $`1 + (\sqrt{-2})^{r+2} \mathcal O`$ for $`r \ge 3`$. So $`1 + (\sqrt{-2})^7 \mathcal O`$ consists of fourth powers, and the conductor divides $`(\sqrt{-2})^7`$; PARI gives $`(8)`$. Let $`\mathfrak p = (\lambda)`$ be prime, with Frobenius $`\phi \in \mathrm{Gal}(L/K)`$. Modulo every prime above $`\mathfrak p`$, $`\phi(\beta) \equiv \beta^p`$, so

```math
\Omega(p) \equiv \phi(\beta)/\beta \ \ (p \equiv 1), \qquad \Omega(p) \equiv \beta\, \phi(\beta)/\sqrt{-2} \ \ (p \equiv 3 \pmod 8).
```

The first is a fourth root of unity, and the second an eighth, as $`(\beta\, \phi(\beta))^4 = \gamma\, \tau(\gamma) = -4`$. Neither changes under $`\beta \mapsto i\beta`$, as $`\phi`$ is the identity or $`\tau`$ on $`M`$ and $`i\, \tau(i) = 1`$. So $`W(\lambda)`$ is congruent to an eighth root of unity that depends only on $`\lambda \bmod 16`$ and $`\phi`$. By Artin reciprocity, and as $`K`$ has class number 1 and units $`\pm1`$, it depends only on the class of $`\lambda`$ in $`(\mathcal O_K/32)^\times/\pm1`$, and so does $`w/W`$. The same holds for $`W_3`$ with $`\beta^8 = \delta`$: $`\tau(\delta)/\delta^3 = ((1 + \zeta_8)/2)^8`$, $`1 + (\sqrt{-2})^9 \mathcal O`$ consists of eighth powers, PARI gives the conductor $`(16)`$, and $`\Omega_3(p)`$ is $`\phi(\beta)/\beta`$ at $`p \equiv 1`$ and $`\kappa\, \phi(\beta)/\beta^3`$ at $`p \equiv 3 \pmod 8`$, both unchanged under $`\beta \mapsto \zeta_8 \beta`$ as $`\tau(\zeta_8) = \zeta_8^3`$. Part (b) of [roots161.py](sqrt-2/roots161.py) finds $`W \equiv 1`$ and $`W_3 \equiv 1`$ at all 5104 prime $`\lambda`$ of norm below 50,000, which reach all 256 classes. So $`w = W`$ and $`w_3 = W_3`$ at every prime.

**Composite $`n`$.** Induct on the number of primes of $`n = p_1 n'`$, with $`w(\lambda') = W(\lambda')`$. By the two congruences, $`w(\lambda) = W(\lambda)`$ follows from $`W(\lambda) \equiv W(\lambda_1)\, F(W(\lambda')) \pmod{\mathfrak P_1}`$. In the quotient of the two sides, $`\gamma`$ has the exponent $`(p_1 - 1)(n' - 1)/4`$ at $`p_1 \equiv 1`$, and $`(p_1 + 1)(n' - 1)/4`$ with $`\tau(\gamma) = -4/\gamma`$ at $`p_1 \equiv 3 \pmod 8`$. It reduces by $`\gamma^{(p_1 - 1)/4} \equiv c(\lambda_1)^{-1}`$ or $`\gamma^{(p_1 + 1)/4} \equiv \sqrt{-2}/c(\lambda_1)`$, from $`W(\lambda_1) \equiv 1`$, and by $`\gamma^{p_1 + 1} \equiv \gamma\, \tau(\gamma) = -4`$. For $`W_3`$, $`\delta^{p_1 + 1} \equiv -64`$, $`\delta^{(p_1 + 1)/4} \equiv \delta/(c_3(\lambda_1)\, \kappa)^2`$ and $`\delta = \zeta_8\, \kappa^3\, \tau(\kappa)`$. Modulo $`\mathfrak P_1`$:

| $`p_1, n' \bmod 8`$ | $`\Omega(n)/(\Omega(p_1)\, F\Omega(n'))`$ | so $`c(\lambda)`$ is | $`\Omega_3(n)/(\Omega_3(p_1)\, F\Omega_3(n'))`$ | so $`c_3(\lambda)`$ is |
|---|---|---|---|---|
| 1, any | $`c(\lambda_1)^{1-n'}`$ | $`c(\lambda_1)^{n'}\, c(\lambda')`$ | $`c_3(\lambda_1)^{1-n'}`$ | $`c_3(\lambda_1)^{n'}\, c_3(\lambda')`$ |
| 3, 1 | 1 | $`c(\lambda_1)\, \tau c(\lambda')`$ | 1 | $`c_3(\lambda_1)\, \tau c_3(\lambda')`$ |
| 3, 3 | $`c(\lambda_1)^2`$ | $`c(\lambda_1)^{-1}\, \tau c(\lambda')`$ | $`\zeta_8\, c_3(\lambda_1)^{-2}`$ | $`c_3(\lambda_1)^3\, \tau c_3(\lambda')\, \zeta_8^{-1}`$ |

These are identities of functions of $`\lambda_1`$ and $`\lambda'`$ mod 16. Part (c) checks them at all 4096 pairs of classes up to sign, and part (d) checks the congruence itself at all 912 pairs $`(\lambda_1, \lambda')`$ with $`n`$ below 2,000. So $`w = W`$ and $`w_3 = W_3`$ at every $`n`$, and with (160) these are (161) and (162). ∎

[Sqrt2/Law161.lean](../lean/ThetaLaws/Sqrt2/Law161.lean) proves $`\gamma\, \tau(\gamma) = (1 + i)^4`$, $`\delta\, \tau(\delta) = -64`$, $`(1 + \zeta_8)^8 \delta^4 = -2^{14}`$ and $`\delta = \zeta_8\, \kappa^3\, \tau(\kappa)`$ in $`\mathbb Z[\zeta_8]`$, and the table at all 4096 pairs of classes. Kummer theory, Artin reciprocity, the conductor bound and the prime case at one prime per class are cited or checked. The table does not fix $`c`$: $`\zeta_8^{xy}`$ for $`\zeta_8^{-xy}`$ satisfies it too, and the prime case rules it out at 3852 of the 5104 primes.
