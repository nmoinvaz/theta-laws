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

This is the phase of (159), whose first line is $`T_n^2 = i\chi_{-4}(y)\, m_n^2\, \theta_4(\sqrt{-2})^6\, \lambda^3/4`$ with $`m_n^2 > 0`$, at primes and composite $`n`$. ∎

That $`m_n`$ is an integer, odd at primes, and the $`L`$ line are checked, not proved.

[phase159.py](sqrt-2/phase159.py) checks each step at all 36 pairs $`(n, b)`$ with $`n \equiv 3 \pmod 8`$ below 200, 24 at primes: the identity at two points off $`\tau`$, $`e \equiv 1 \pmod 4`$ and $`M`$, $`\chi(2f)`$, (157) and the phase. Its controls, $`+i\chi(2f)`$, the first power of $`j`$, and no $`i`$, fail at all 36.

[Sqrt2/Law159.lean](../lean/ThetaLaws/Sqrt2/Law159.lean) proves $`e \equiv 1 \pmod 4`$, $`\chi(2f) = \chi_{-8}(x)\chi_{-4}(y)`$ and that the unit is $`i\chi_{-4}(y)`$, at every $`x`$, $`y`$ odd with $`\gcd(x, y) = 1`$, with the laws of the Jacobi symbol as hypotheses. law158_matrix proves $`M`$ at any $`y`$.

## The phase of law (163)

Let $`n \equiv 1 \pmod 8`$ be squarefree and $`b \equiv 0 \pmod 8`$, so $`y`$ is even, and keep $`e`$, $`f = -xy`$, $`m`$ and $`M = (A, B; C, A)`$ of (158). Now $`\chi = (\cdot/n)`$ is even and $`f`$ is even. Let

```math
F_1(z) = \sum_k k\, \chi(k)\, i^k\, \mathbf e(k^2 z/4), \qquad G(z) = \sum_k i^k\, \mathbf e(k^2 z/4) = \theta_0(z + \tfrac12).
```

The terms at even $`k`$ cancel in $`F_1`$, and at odd $`k > 0`$, $`k\chi(k)(i^k - i^{-k}) = 2i\, k\, \chi_{-4}(k)\, (n/k)`$ by reciprocity. So $`F_1(\tau) = i\, T'_n(w)`$.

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

This is the phase of (163), whose first line is $`T_n'^2 = \sigma_n\, 2m_n^2\, \theta_4(\sqrt{-2})^6\, \lambda^3`$ with $`m_n^2 > 0`$, at primes and composite $`n`$. ∎

That $`m_n`$ is an integer and the $`L`$ line are checked, not proved.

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

with $`\sigma_n = (-1)^{(n-1)/8}`$ at $`n \equiv 1`$ and $`-i\chi_{-4}(y)`$ at $`n \equiv 3 \pmod 8`$. This is the phase of (164), whose first line is $`(\partial\vartheta_n)^2 = \sigma_n\, c_n\, m_n^2\, \theta_4(\sqrt{-2})^{10}\, \lambda^5/512`$ with $`c_n m_n^2 > 0`$. ∎

The same argument gives the phase of (165) at every $`j`$. The $`r`$-fold raising operator $`\partial^r = \partial_{\kappa + 2r - 2} \cdots \partial_\kappa`$ turns the factor $`J^{2\kappa}`$ into $`J^{2\kappa + 4r}`$. At even $`j = 2r`$ the base is $`\vartheta_n`$ with $`\kappa = 1/2`$ and the unit of (158). At odd $`j = 2r + 1`$ it is $`T_n`$ of (159) or $`T'_n`$ of (163), with $`\kappa = 3/2`$, $`T(Mz) = \kappa_T\, J^3\, T(z)`$ from their proofs, and their units. In both cases $`j(\tau) = \zeta\bar\lambda`$ with $`\zeta = \pm1`$, so $`j(\tau)^2 = C\tau + A`$ by law164_j at any $`y`$, and

```math
\bigl(\vartheta^{(j)}_n\bigr)^2 = u_{n,j}\, \frac{\lambda^{2j+1}}{n^{j + 1/2}}\, \bigl|\vartheta^{(j)}_n\bigr|^2,
```

with $`u_{n,j}`$ of (165). [sqrt2_weights.py](../laws/sqrt2_weights.py) checks this square line, with $`m_{n,j}`$ an integer, at every $`j \le 7`$. ∎

That $`m_n`$ is an integer and the $`L`$ line are checked, not proved.

[phase164.py](sqrt-2/phase164.py) checks each step at all 68 pairs $`(n, b)`$ with $`n \equiv 1`$ or $`3 \pmod 8`$ below 200, 40 at primes: the identities for $`\vartheta`$ and $`\partial\vartheta`$ and $`j^2 = Cz + A`$ at two points off $`\tau`$, $`j(\tau) = \zeta\bar\lambda`$, and the phase. Its controls, $`j^3`$ and $`j`$ for $`j^5`$ and $`-(Cz + A)`$ for $`j^2`$, fail at all 68, and $`\sigma = 1`$ fails wherever $`\sigma_n \ne 1`$.

[Sqrt2/Law164.lean](../lean/ThetaLaws/Sqrt2/Law164.lean) proves $`(\zeta\bar\lambda)^2 = n^2 e + 2f(b + \sqrt{-2})`$ at $`\zeta = \pm1`$ and any $`y`$, and restates the units of law158_phase and law158_three_phase. Poisson summation and the equivariance of $`\partial`$ are cited.

## Law (168)

Let $`D = q\, \frac{d}{dq}`$ with $`q = e^{2\pi i\tau}`$, $`\theta_i = \theta_i(\tau)`$ of nome $`e^{\pi i\tau}`$, $`B = \theta_4^4`$, $`a = \theta_2^4/\theta_4^4`$ and $`x = 2a + 1`$. Jacobi's and Ramanujan's equations are

```math
D \log \theta_2,\ D \log \theta_3,\ D \log \theta_4 = \frac{E_2 + \theta_2^4 + 2\theta_4^4}{24},\ \frac{E_2 + \theta_2^4 - \theta_4^4}{24},\ \frac{E_2 - 2\theta_2^4 - \theta_4^4}{24}, \qquad DE_2 = \frac{E_2^2 - E_4}{12}, \qquad E_4 = \theta_2^8 + \theta_2^4\theta_4^4 + \theta_4^8,
```

so $`Da = Ba(a + 1)/2`$.

*Lemma.* Let $`f`$ have weight $`k`$, $`g`$ be modular of weight 2, $`\varphi = E_2 - g`$, $`\Omega = E_4 + 12(Dg - E_2 g/6) + g^2`$, $`\vartheta_k = D - k\varphi/12`$, and $`f_{[0]} = f`$, $`f_{[r+1]} = \vartheta_{k+2r} f_{[r]} - r(k + r - 1)\, \frac{\Omega}{144}\, f_{[r-1]}`$. With $`\varphi^* = \varphi - 3/(\pi\, \mathrm{Im}\, \tau)`$ and $`\partial^n`$ the $`n`$-fold Maass derivative,

```math
\partial^n f = \sum_{r=0}^n \binom nr \prod_{i=r}^{n-1} (k + i)\, \Bigl(\frac{\varphi^*}{12}\Bigr)^{n-r} f_{[r]},
```

and the same holds with $`D`$ for $`\partial`$ and $`\varphi`$ for $`\varphi^*`$. *Proof.* $`\partial_{k+2r} f_{[r]} = f_{[r+1]} + r(k + r - 1)\frac{\Omega}{144} f_{[r-1]} + (k + 2r)\frac{\varphi^*}{12} f_{[r]}`$ and $`\partial_2 \frac{\varphi^*}{12} = \bigl(\frac{\varphi^*}{12}\bigr)^2 - \frac{\Omega}{144}`$, as $`DE_2 - E_2^2/12 = -E_4/12`$. Apply $`\partial_{k+2n}`$ to the sum and collect: induction on $`n`$, as in Zagier's case $`g = 0`$. The holomorphic case is the same computation with $`1/\mathrm{Im}\,\tau`$ set to 0. ∎

At $`\tau_0 = \sqrt{-2}`$, $`\theta_2^4/\theta_3^4 = (\sqrt2 - 1)^2`$, the singular modulus $`k_2 = \sqrt2 - 1`$ squared, so $`a = (\sqrt2 - 1)/2`$ and $`x = \sqrt2`$. $`\tau_0`$ is fixed by $`\tau \mapsto -2/\tau`$, and $`E_2^*(-1/\tau) = \tau^2 E_2^*(\tau)`$ at $`\tau = \tau_0/2`$ gives $`E_2^*(\tau_0) = -E_2^*(\tau_0/2)/2`$. The nonholomorphic parts cancel in $`2E_2^*(2\tau) - E_2^*(\tau) = \theta_2(2\tau)^4 + \theta_3(2\tau)^4`$, so $`E_2^*(\tau_0/2) = 2E_2^*(\tau_0) - (\theta_2^4 + \theta_3^4)(\tau_0)`$ and

```math
E_2^*(\sqrt{-2}) = \frac{(\theta_2^4 + \theta_3^4)(\sqrt{-2})}{4}.
```

Take $`g = (\theta_2^4 + \theta_3^4)/4 = Bx/4`$. Then $`\varphi^*(\tau_0) = 0`$, so $`\partial^n f(\tau_0) = f_{[n]}(\tau_0)`$, and $`\Omega = 9B^2x^2/16`$. For $`f = \theta_4`$, $`k = 1/2`$, $`\delta = 0`$, and $`f = \eta^3 = \theta_2\theta_3\theta_4/2`$, $`k = 3/2`$, $`\delta = 1`$, write $`f_{[r]} = f B^r p_r(a)`$. The equations above give

```math
p_{r+1} = \frac{a(a+1)}{2}\, p_r' - \frac{(4r + 1 - 2\delta)\, x}{32}\, p_r - \frac{r(2r - 1 + 2\delta)\, x^2}{512}\, p_{r-1},
```

and $`p_r(a) = 2^{-9r/2} q_r(x/\sqrt2)`$ turns this into the recursion of (168), with $`y = x/\sqrt2 = 1`$ at $`\tau_0`$. There $`\theta_2^4\theta_3^4 = B^2 a(a + 1) = B^2/4`$, so $`\eta^3(\tau_0) = 2^{-3/2}\theta_4(\tau_0)^3`$, and

```math
\partial^r f(\tau_0) = q_r(1)\, \theta_4(\sqrt{-2})^{2j+1}\, 2^{-(9j - 3\delta)/4}, \qquad j = 2r + \delta.
```

At $`n = 1`$, (165) has $`\lambda = 1`$, $`c_1 = 1`$ and $`u = 1`$, and its $`\vartheta^{(j)}`$ is this: $`\theta(w/2) = \sum e^{\pi i k^2 w}`$ at $`w = 1 + \sqrt{-2}`$ is $`\theta_4(\sqrt{-2})`$, and $`T'(w)/2`$ at $`w = \sqrt{-2}`$ is $`\eta^3`$ by Jacobi. So $`m_{1,j} = q_{\lfloor j/2 \rfloor}(1)`$, with the sign of (167). ∎ The $`L`$ line of (168) is that of (165) at $`n = 1`$, checked only.

## Law (169)

Let $`p \ge 5`$, $`h = (p - 1)/2`$, $`f = \eta^3`$ and $`k = 3/2`$. In the holomorphic form of the lemma at $`n = h`$, every term with $`r < h`$ has the factor $`k + h - 1 = p/2`$, and the rest is $`p`$-integral. So $`f_{[h]} \equiv D^h \eta^3 \pmod p`$ as series in $`q^{1/8}`$. By Fermat,

```math
D^h \eta^3 = \sum_{n \ge 0} (-1)^n (2n + 1) \Bigl(\frac{(2n+1)^2}{8}\Bigr)^h q^{(2n+1)^2/8} \equiv 8^{-h}\, \eta^3 \pmod p,
```

as the terms with $`p \mid 2n + 1`$ vanish on both sides. Dividing by $`\eta^3`$, $`B^h p_h(a) \equiv 8^{-h}`$.

Let $`F(\lambda) = {}_2F_1(\tfrac12, \tfrac12; 1; \lambda) = \sum_n \binom{2n}n^2 (\lambda/16)^n`$. Its coefficients are $`\equiv \binom hn^2`$ for $`n < p`$, as $`-1/2 \equiv h`$, and by Lucas they factor over the base $`p`$ digits, so $`F(\lambda) \equiv H_p(\lambda)\, F(\lambda)^p \pmod p`$. Jacobi's $`\theta_3^2 = F(\lambda)`$ with $`\lambda = \theta_2^4/\theta_3^4`$ then gives

```math
\theta_3^{4h}\, H_p(\lambda) = \sum_{i=0}^h \binom hi^2 \theta_2^{4i}\, \theta_3^{4(h-i)} \equiv 1 \pmod p,
```

the Hasse invariant of the Legendre family. So $`B^h p_h(a) \equiv 8^{-h}\theta_3^{4h} H_p(\lambda)`$ as series. Both sides are $`\sum_i c_i\, \theta_2^{4i}\theta_4^{4(h-i)}`$ with $`p`$-integral $`c_i`$, and $`\theta_2^{4i}\theta_4^{4(h-i)} = 16^i q^{i/2}(1 + O(q^{1/2}))`$, so the $`c_i`$ agree mod $`p`$. With $`\theta_2^4 = B(x - 1)/2`$ and $`\theta_3^4 = B(x + 1)/2`$, $`p_h(a) \equiv 16^{-h} \sum_i \binom hi^2 (x - 1)^i (x + 1)^{h-i}`$, and $`p_h = 2^{-9h/2} q_h(x/\sqrt2)`$ gives (169). At $`p = 3`$, $`q_1(y) = y`$, and $`x/2 \equiv 2x \pmod 3`$. ∎

[recursion168.py](sqrt-2/recursion168.py) checks the steps: the equations of Jacobi and Ramanujan and $`2E_2(2\tau) - E_2(\tau) = \theta_2(2\tau)^4 + \theta_3(2\tau)^4`$ at two points, $`a`$ and $`E_2^*`$ at $`\sqrt{-2}`$, the lemma symbolically for $`n \le 8`$, $`\Omega`$ and the step of $`p_r`$ symbolically, $`p_r = 2^{-9r/2} q_r`$ for $`r \le 12`$, and for $`p = 5, \ldots, 31`$ the three congruences of (169) past the Sturm bound. Its controls: $`g = 0`$, whose values at $`\sqrt{-2}`$ are not integers, and $`8^{-h+1}`$, which fails wherever $`8 \not\equiv 1`$.

[Law168.lean](../lean/ThetaLaws/Sqrt2/Law168.lean) proves in Lean, with the identities above as hypotheses, the step $`\mathcal D^{[r]} f = q_r(y)\, G^r f`$ with $`y = x/\sqrt2`$ and $`G = B/(16\sqrt2)`$, which makes every coefficient an integer, the value at $`\sqrt{-2}`$ through the lemma (proved for (47) in [Eta27.lean](../lean/ThetaLaws/Eta27.lean)), the table of $`q_r(1)`$, and the factor $`p`$ of the first step of (169).

## Laws (172) and (173)

Double the weights as in [Eta27.lean](../lean/ThetaLaws/Eta27.lean): on weight $`\kappa/2`$, $`\mathcal D = D - \kappa P`$ with $`P = \varphi/24`$, $`Q = 2P^2 - DP = \Omega/288`$, and

```math
f_{[0]} = f, \qquad f_{[n+1]} = D f_{[n]} - (\kappa + 4n)\, P f_{[n]} - n(\kappa + 2n - 2)\, Q f_{[n-1]},
```

the $`f_{[r]}`$ of the lemma of (168). Let $`p \ge 5`$, $`h = (p - 1)/2`$, and $`f`$ one of $`\theta_4`$ ($`\kappa = 1`$, $`\delta = 0`$) and $`\eta^3`$ ($`\kappa = 3`$, $`\delta = 1`$) with $`\varphi`$ of (168), or $`\theta_3`$ ($`\kappa = 1`$, $`\delta = 0`$) with $`\varphi = E_2`$. Every $`q`$-expansion below is a $`p`$-integral series in $`q^{1/8}`$, and $`\equiv`$ is mod $`p`$.

*Step 1, the base.* At $`\delta = 1`$, $`f_{[h]} \equiv 8^{-h}\eta^3`$ is the first step of (169). At $`\delta = 0`$, every term with $`r \le h`$ of the lemma at $`n = h + 1`$, $`k = 1/2`$ has the factor $`k + h = p/2`$, so $`f_{[h+1]} \equiv D^{h+1} f`$. As $`k^{p+1} \equiv k^2`$ for every integer $`k`$, $`D^{h+1} f \equiv 2^{-h} D f = 2^{-h}(f_{[1]} + P f)`$ for $`f = \sum (\pm1)^k q^{k^2/2}`$.

*Step 2, the induction.* With $`\varepsilon = 2^{-h}`$ for $`\theta_4`$ and $`\theta_3`$ and $`8^{-h}`$ for $`\eta^3`$,

```math
f_{[M+h]} \equiv \varepsilon\, \bigl(f_{[M]} + (2M + \delta - 1)\, P f_{[M-1]}\bigr), \qquad M \ge 1 - \delta.
```

Step 1 is the case $`M = 1 - \delta`$. Apply the recursion at $`n = M + h`$: as $`2h \equiv -1`$, its coefficients are $`\kappa + 4M - 2`$ and $`(M + h)(\kappa + 2M - 3)`$. Expand $`D`$ of the right side with $`D f_{[r]} = f_{[r+1]} + (\kappa + 4r) P f_{[r]} + r(\kappa + 2r - 2) Q f_{[r-1]}`$ and $`DP = 2P^2 - Q`$. The terms in $`P^2 f_{[M-1]}`$, $`Q f_{[M-1]}`$ and $`PQ f_{[M-2]}`$ cancel at $`\kappa = 1 + 2\delta`$, $`\delta = 0, 1`$, and $`P f_{[M]}`$ gets $`2M + \delta + 1`$. At $`M = 1 - \delta`$, $`\kappa + 2M - 3 = 0`$, so the first step needs no $`f_{[h - \delta]}`$.

*Step 3, the Hasse invariant.* By Kummer's congruence and von Staudt–Clausen, $`E_{p+1} \equiv E_2`$ and $`E_{p-1} \equiv 1`$ as $`q`$-series. Write $`P = (E_2 - g)/24`$, with $`g = (\theta_2^4 + \theta_3^4)/4`$ or 0, and $`\alpha = 2M + \delta - 1`$. Then

```math
U = f_{[M+h]} - \varepsilon\alpha\, \frac{E_{p+1}}{24}\, f_{[M-1]}, \qquad V = \varepsilon\Bigl(f_{[M]} - \alpha\, \frac{g}{24}\, f_{[M-1]}\Bigr)
```

have the same $`q`$-expansion. $`U/f`$ and $`V/f`$ are homogeneous polynomials in $`\theta_2^4`$, $`\theta_3^4`$ with $`p`$-integral coefficients, of degrees $`M + h`$ and $`M`$: $`E_{p+1}`$ is a $`p`$-integral polynomial in $`E_4`$ and $`E_6`$, which are such polynomials. Write them as $`B^{M+h} A(x)`$ and $`B^M A'(x)`$ with $`B = \theta_4^4`$ and $`x = (\theta_2^4 + \theta_3^4)/\theta_4^4`$, or as $`\theta_3^{4(M+h)} A(u)`$ and $`\theta_3^{4M} A'(u)`$ with $`u = (\theta_2^4 - \theta_4^4)/\theta_3^4`$. From the proof of (169), $`\theta_3^{4h} H_p(\lambda) \equiv 1`$, which is $`2^{-h} B^h (x + 1)^h H_p\bigl(\tfrac{x - 1}{x + 1}\bigr) \equiv 1`$ and $`\theta_3^{4h} H_p\bigl(\tfrac{1 + u}{2}\bigr) \equiv 1`$. So $`B^{M+h}`$ times $`A(x) - 2^{-h}(x + 1)^h H_p\bigl(\tfrac{x - 1}{x + 1}\bigr) A'(x)`$ is $`\equiv 0`$. $`B`$ is a unit series and $`x = 1 + 32q^{1/2} + \cdots`$ is transcendental over $`\mathbb F_p`$, so the Hasse polynomial divides $`A`$ in $`\mathbb F_p[x]`$, and in the same way in $`\mathbb F_p[u]`$.

Divide $`U`$ by $`f G^{M+h}`$ with $`G`$ of (168), or by $`\theta_3^{4(M+h)+1}/48^{M+h}`$. $`f_{[r]}/(f G^r) = q_r(y)`$, and $`P_r = 48^r f_{[r]}/\theta_3^{4r+1}`$ for $`f = \theta_3`$ by [hasse172.py](sqrt-2/hasse172.py) (d). So $`q_{M+h} \equiv \alpha\, c\, q_{M-1}`$ modulo $`p`$ and the Hasse polynomial, over $`\mathbb F_p(\sqrt2)`$ and hence over $`\mathbb F_p`$, with $`c = \varepsilon E_{p+1}/(24 G^{h+1})`$ one polynomial in $`y`$. Its case $`\delta = 0`$, $`M = 1`$ is $`q^{(0)}_{h+1} \equiv c`$, and $`\varepsilon`$ of $`\eta^3`$ is $`4^{-h} \equiv 1`$ times that of $`\theta_4`$. With $`r = M - 1`$, this is the first congruence of (172), and the same steps give that of (173). (169) says that $`q^{(1)}_h`$ is the Hasse polynomial in $`y`$.

*Step 4, at the CM point.* The Legendre curve of $`\lambda(\sqrt{-2}) = (\sqrt2 - 1)^2`$ has $`j = 8000`$ and that of $`\lambda(i) = 1/2`$ has $`j = 1728`$. By Deuring they are supersingular at the primes inert in $`\mathbb Q(\sqrt{-2})`$ and $`\mathbb Q(i)`$, where $`H_p`$ vanishes on them. At $`y = 1`$ and $`u = 0`$ the first congruences become $`m_{1,j+p+1} \equiv (j + 1)\, m_{1,p+1}\, m_{1,j}`$ and $`P_{n+h+1}(0) \equiv (2n + 1) P_{h+1}(0) P_n(0)`$.

*Consequences.* Write $`J = j + t(p + 1)`$ with $`0 \le j \le p`$. The factor at $`j + s(p + 1)`$ is $`\equiv j + s + 1`$, so $`m_{1,J} \equiv C^t (j + 1)(j + 2) \cdots (j + t)\, m_{1,j}`$ with $`C = m_{1,p+1}`$. It is $`\equiv 0`$ when $`j + t \ge p`$, and when $`j = p`$ by (169). For $`J < p^2`$ the bound of (166) is $`\lfloor (j + t)/p \rfloor`$, positive exactly then; every $`J \ge p^2`$ has $`j + t \ge p`$. So $`p`$ divides $`m_{1,J}`$ wherever the bound is positive. Where $`j + t < p`$, $`J!/(pt)! = (pt + 1) \cdots (pt + j + t) \equiv (j + t)!`$, and $`R_{1,J} \equiv C^t R_{1,j}`$, which is (170) at $`n = 1`$. At $`J = p^2 - 1`$, $`m_{1,J} \equiv C^{p-1} (p - 1)! \equiv -1`$ by Wilson's theorem, as $`p \nmid C`$: by Step 3, $`C \equiv c(1)`$, and $`c`$ is $`E_{p+1}`$ written in $`y`$, while $`y = 1`$ is a zero of $`E_{p-1}`$. By [Katz](https://web.math.princeton.edu/~nmk/zannier22.pdf), Theorem 3.1, $`E_{p-1}`$ and $`E_{p+1}`$ have no common zero mod $`p`$ for $`p \ge 5`$, so $`q^{(0)}_{h+1}`$ and $`q^{(1)}_h`$ are coprime in $`\mathbb F_p[y]`$, and $`P_{h+1}`$ and $`H_p\bigl((1 + u)/2\bigr)`$ in $`\mathbb F_p[u]`$. For Romik's sequence, $`d(n) = P_{2n}(0)/18^n`$, $`J = 4n`$ is even so $`j \le p - 1`$, and $`18^{(p^2-1)/4} \equiv (2/p)^{(p+1)/2} = 1`$ as $`(p + 1)/2`$ is even, which gives the rest of (173) for $`p \ge 7`$. At $`p = 3`$, Krattenthaler and Müller's Theorem 1(1) with $`e = 2`$ gives $`9 \mid d(n)`$ for $`n \ge 5`$, and $`d(2) = -1`$, $`d(3) = 51`$, $`d(4) = 849`$. ∎

[hasse172.py](sqrt-2/hasse172.py) checks the steps. It checks the induction step symbolically, and Steps 1 and 2 as $`q`$-series for $`\theta_4`$, $`\eta^3`$ and $`\theta_3`$ at $`p = 5, \ldots, 31`$. It also checks $`E_{p\pm1}`$ mod $`p`$, $`P_r = 48^r f_{[r]}/\theta_3^{4r+1}`$ against Krattenthaler and Müller's recursion, the zeros of $`H_p`$ at the CM points for $`p < 400`$, the factorial step, and the coprimality at $`5 \le p < 400`$. Its controls: $`2M + \delta`$ for $`2M + \delta - 1`$, and the split primes, which give no zeros.

[Law172.lean](../lean/ThetaLaws/Sqrt2/Law172.lean) formalizes Steps 1 and 2 in a ring with a derivation where $`2h + 1 = 0`$: the induction step for any $`P`$, and the bases from Fermat's $`D^{h+1} f = \varepsilon Df`$ and $`D^h f = \varepsilon f`$ through the factor $`\kappa + 2n - 2`$ of (169). Steps 3 and 4 are cited.

## Law (174)

The proof of (172) applies with these changes.

*Over $`\mathbb Q(\sqrt{-3})`$.* $`f = F_b = \eta(3\tau)^3`$ or $`F_c = a\eta/6`$, both of weight 3/2, so $`\delta = 1`$, with $`a, b, c`$ the cubic theta functions of [cubic.md](cubic.md#law-47). From the Borweins' $`b(q) = \bigl(3a(q^3) - a(q)\bigr)/2`$ and $`c(q) = \bigl(a(q^{1/3}) - a(q)\bigr)/2`$, with $`b = \eta(\tau)^3/\eta(3\tau)`$ and $`c = 3\eta(3\tau)^3/\eta(\tau)`$, $`a\eta = \eta(\tau/3)^3 + 3\eta(3\tau)^3`$. So both are $`\sum_m a_m\, m\, q^{m^2/24}`$, and Step 1 gives $`f_{[h]} \equiv 24^{-h} f`$ for both. Step 2 is that of (47): $`\mathcal D^{[n]} F_b = b_n(t)\, G^n F_b`$ and $`\mathcal D^{[n]} F_c = c_n(t)\, G^n F_b`$, with $`t = a/2c`$ and $`G = c^2/6`$. $`E_4 = a(a^3 + 8c^3)`$ and $`E_6 = a^6 - 20a^3c^3 - 8c^6`$, so in Step 3 every form is a homogeneous polynomial in $`a`$ and $`c`$ with $`p`$-integral coefficients, and the modulus is $`E_{p-1}/c^{p-1}`$ written in $`t`$. By Step 1, $`b_h \equiv 24^{-h} 6^h\, E_{p-1}/c^{p-1}`$, so $`b_h`$ is the modulus up to a constant. At $`\rho_3`$, $`t = 0`$ and $`j = 0`$, supersingular at $`p \equiv 2 \pmod 3`$.

*Over $`\mathbb Q(\sqrt{-7})`$.* $`f = B = \sum_{n \text{ odd} > 0} q^{n^2/8}`$, of weight 1/2, so $`\delta = 0`$ and Step 1 gives $`\varepsilon = 8^{-h}`$. Rodriguez Villegas and Zagier, §7, give Step 2: $`f_{[n]} = 2(A/21)^n B\, b_n(x)`$ with $`x = 441 B^8/A^2 + 7/64`$, and the modular forms on $`\Gamma_0(2)`$ are $`\mathbb C[A, B^8]`$. The modulus is $`E_{p-1}/A^h`$ written in $`x`$. At $`z_0 = (1 + \sqrt{-7})/2`$, $`x = 0`$, which fixes 441, and $`j = -3375`$, supersingular at the $`p`$ inert in $`\mathbb Q(\sqrt{-7})`$.

The rest is Steps 3 and 4 and Katz's theorem as for (172). [rvz_shift.py](../laws/rvz_shift.py) checks (174) in $`\mathbb F_p[x]`$ for $`p < 102`$, that $`b_h`$ is a multiple of the Hesse polynomial $`H_3`$, so that $`H_3`$ is the modulus up to a constant for those $`p`$, and the values at $`x = 0`$ for the inert $`p < 400`$.

## Law (175)

Stop Step 3 of (172) before the division: $`U \equiv V E_{p-1}`$ as modular forms mod $`p`$, both sides homogeneous of the same weight in $`\theta_2^4`$ and $`\theta_4^4`$. Divide by $`f G^{M+h}`$. With $`\hat H = E_{p-1}/G^h`$, $`\hat g = g/(24G)`$ and $`c`$ of Step 3, all polynomials in $`y`$,

```math
q_{M+h} \equiv \varepsilon \hat H\, q_M + (2M + \delta - 1)\bigl(c - \varepsilon \hat H \hat g\bigr)\, q_{M-1} \pmod p,
```

in $`\mathbb F_p(\sqrt2)[y]`$ and so in $`\mathbb F_p[y]`$, for $`M \ge 1 - \delta`$. $`\varepsilon`$ is the same for both $`\delta`$, as $`4^{-h} \equiv 1`$. At $`\delta = 1`$, $`M = 0`$, it gives $`\varepsilon \hat H \equiv q^{(1)}_h`$, and at $`\delta = 0`$, $`M = 1`$, $`c - \varepsilon \hat H \hat g \equiv q^{(0)}_{h+1} - q^{(1)}_h q^{(0)}_1`$. With $`r = M - 1`$ this is (175).

At split $`p`$, the CM point is ordinary. [Katz](https://web.math.princeton.edu/~nmk/old/padicinterp.pdf) shows that the unit-root splitting there is the CM splitting, so the $`p`$-adic $`E_2`$ takes the value $`E_2^*`$ at it. As $`E_{p-1} \equiv 1`$ and $`E_{p+1} \equiv E_2`$, $`E_{p+1}/E_{p-1}`$ is the $`p`$-adic $`E_2`$ mod $`p`$. So $`E_{p+1} \equiv E_2^*\, E_{p-1}`$ at $`\sqrt{-2}`$, as algebraic values over the period, and $`E_2^*(\sqrt{-2}) = g(\sqrt{-2})`$ by (168). Hence $`c(1) \equiv \varepsilon \hat H(1) \hat g(1)`$, and at $`y = 1`$, $`m_{1,j+p-1} \equiv m_{1,p}\, m_{1,j}`$ for $`j \ge 1`$.

For $`m_{1,p}`$: write $`t^2 + 4t + 2 = (t - \alpha)(t - \beta)`$ with $`-\alpha = \sqrt2(\sqrt2 - 1)`$ and $`-\beta = \sqrt2(\sqrt2 + 1)`$. Then $`[t^h](t^2 + 4t + 2)^h = \sum_i \binom hi^2 (-\alpha)^{h-i}(-\beta)^i`$, which is $`2^{h/2}`$ times the right side of (169) at $`x = \sqrt2`$. So $`m_{1,p} = q^{(1)}_h(1) \equiv [x^{p-1}](x^3 + 4x^2 + 2x)^h \equiv a_p`$, by $`\#E(\mathbb F_p) \equiv 1 - [x^{p-1}] f(x)^h`$ for $`E: y^2 = f(x)`$. This is (167) at $`n = 1`$ and $`p \ge 5`$. ∎

[sqrt2_recursion.py](../laws/sqrt2_recursion.py) checks (175) in $`\mathbb F_p[y]`$ for $`p < 102`$, $`e(1) \equiv 0`$ at the 34 split $`p < 400`$, and the congruence at $`y = 1`$. Its controls: $`2r + \delta + 2`$, which holds nowhere, and $`e(1)`$ at the inert $`p`$, where it is $`m_{1,p+1} \not\equiv 0`$.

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

## Law (161), up to a fourth root of unity

Step 1 at $`e = e_1`$. $`\sqrt{-2}\, T_1 = T`$, as $`(\sqrt{-2})^2`$ kills $`E[2]`$ and $`T_1 \notin \ker \sqrt{-2}`$, so $`\lambda T_1 = T_1 + yT`$: $`T_1`$ at $`y`$ even and $`T_2`$ at $`y`$ odd. With $`f'(e_1) = -4/\varepsilon`$, $`f'(e_2) = 4\varepsilon`$ and $`R_1 = (-1)^m B(e_1)`$,

```math
(R_1\lambda)^4 = 16^m\, \varepsilon^{-2m} \ \ (y \text{ even}), \qquad (R_1\lambda)^4 = -16^m\, \varepsilon^{-2m-2} \ \ (y \text{ odd}).
```

This is (161) up to a fourth root of unity, as $`m/2 = (n-1)/4`$ and $`(m+1)/2 = (n+1)/4`$. The root $`\chi_8(x)\, \zeta_8^{-xy}`$ is checked, not proved. At a prime $`p \equiv 1 \pmod 8`$, $`R_1/R = \prod_P (1 - e_1/x(P)) \equiv 1`$ modulo every prime above $`\lambda`$, so (160) and (161) give the quartic character of $`\varepsilon`$ mod $`p`$: $`\chi_8(x)\, \zeta_8^{-xy}\, 2^m\, \varepsilon^{-(p-1)/4} \equiv \sigma_p\, b^m`$. [division160.py](sqrt-2/division160.py) checks this at both residues of $`i`$ at the 556 primes below 20,000.

## Law (162), up to an eighth root of unity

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

So (162) holds up to sign exactly where (161) holds, and as (161) is proved up to a fourth root of unity, (162) is proved up to an eighth. Its magnitude $`2^{5(n-1)/8}\, \varepsilon^{-\lceil (n-1)/4 \rceil/2}`$ is proved. Given (160), (162) implies (161), and its sign is the one bit it adds. The root $`s_n \zeta_{16}^{xy}`$ is checked, not proved.

At a prime $`p \equiv 1 \pmod 8`$, $`R_3/R = \prod_P (1 + \sqrt2/x(P)) \equiv 1`$ modulo every prime above $`\lambda`$, so (160) and (162) give the octic character $`(8/\varepsilon)^{(p-1)/8} \equiv \zeta_8^{-xy/2}`$. [sqrt2_division.py](../laws/sqrt2_division.py) checks it at both primes over both $`\lambda`$ at the 556 primes below 20,000.

Part (g) of [division160.py](sqrt-2/division160.py) checks Vélu's formula at a point off the torsion and $`R_3^2 = (-2)^m R R_1`$ at all 138 pairs $`(n, b)`$ below 400. Its controls, $`2^m`$ for $`(-2)^m`$ and $`R_2`$ for $`R_1`$, hold at 66 and 0.

[Sqrt2/Law162.lean](../lean/ThetaLaws/Sqrt2/Law162.lean) proves the two congruences of $`xy \bmod 4`$, at every odd $`x`$ and even $`y`$, and at every $`x \equiv 1, 3 \pmod 8`$ and odd $`y`$.
