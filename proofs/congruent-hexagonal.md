# Proofs: the congruent number curves and y² = x³ + 1

The statements are on the pages listed in the [README](../README.md#1-laws), and the notation is on [notation.md](../docs/notation.md).

## Law (1)

Eisenstein's division formula: for primary $`\pi_n`$, $`\mathrm{sl}(\pi_n z) = \mathrm{sl}(z)\, F(\mathrm{sl}^4 z)/G(\mathrm{sl}^4 z)`$, where $`F`$ is monic of degree $`(n-1)/4`$ with $`F(0) = \pi_n`$. The zeros of $`F`$ are $`\mathrm{sl}(a\varpi/\pi_n)^4`$, with $`a`$ over a quarter system of the nonzero residues mod $`\pi_n`$. So

```math
\prod_a \bigl(-\mathrm{sl}(a\varpi/\pi_n)^4\bigr) = \pi_n.
```

Take every $`a \equiv 0 \pmod{1+i}`$. As $`\mathbb{Z}/n \cong \mathbb{Z}[i]/\pi_n`$, each $`k = 1, \ldots, n-1`$ is $`ua + \lambda\pi_n`$, with $`u`$ a unit and $`\lambda \equiv k \pmod{1+i}`$. Use $`\prod_u \mathrm{sl}(uz) = -\mathrm{sl}(z)^4`$ and $`\mathrm{sl}(z + \lambda\varpi) = (-1)^{\mathrm{Re}\lambda + \mathrm{Im}\lambda} \mathrm{sl}(z)`$:

```math
\prod_{k=1}^{n-1} \mathrm{sl}(k\varpi/\pi_n) = (-1)^{n(n-1)/2} \prod_a \bigl(-\mathrm{sl}(a\varpi/\pi_n)^4\bigr) = \pi_n.
```

Since $`\bar\pi_n \equiv 1 \pmod{1+i}`$, $`\mathrm{sl}((n-k)\varpi/\pi_n) = \mathrm{sl}(k\varpi/\pi_n)`$, so the left side is $`P_n^2`$. ∎

## Law (2)

Let $`\pi_n = x + yi`$, with $`x`$ odd and $`x + y \equiv 1 \pmod 4`$, and let $`s = \mathrm{sign}(x^2 - y^2)`$. Then $`\nu = (b+i)/\bar\pi_n^2`$ is a Gaussian integer with $`\nu \equiv i \pmod 2`$. The matrix

```math
\gamma = s \begin{pmatrix} \mathrm{Im}\nu & \tfrac12 \mathrm{Re}\nu \\ 2 \mathrm{Im}\pi_n^2 & \mathrm{Re}\pi_n^2 \end{pmatrix} \in \Gamma_0(4), \qquad c = 4sxy, \quad d = |x^2 - y^2|, \quad \det\gamma = \mathrm{Im}(\nu\, \bar\pi_n^2) = 1
```

maps $`i/2`$ to $`\tau_n`$, with $`c\tau + d = s\pi_n^2`$. So $`\theta_0(\tau_n) = j(\gamma)\, \theta_3(i)`$, with Shimura's multiplier $`j(\gamma) = (c/d)\, \varepsilon_d^{-1} \sqrt{s\pi_n^2}`$. By reciprocity:

- if $`|x| \gt |y|`$: $`d \equiv 1 \pmod 4`$, $`(c/d) = \mathrm{sign} x`$ and $`\sqrt{\pi_n^2} = \mathrm{sign}(x)\, \pi_n`$;
- if $`|x| \lt |y|`$: $`d \equiv 3 \pmod 4`$, $`\varepsilon_d = i`$, $`(c/d) = -\mathrm{sign} y`$ and $`\sqrt{-\pi_n^2} = -\mathrm{sign}(y)\, i\pi_n`$.

Both give $`j(\gamma) = \pi_n`$. ∎

[Congruent/Law2.lean](../lean/ThetaLaws/Congruent/Law2.lean) proves the matrix, the symbol, the root and $`j(\gamma) = \pi_n`$ at every primary $`\pi_n`$ with $`y \ne 0`$, with the laws of the Jacobi symbol as hypotheses.

## Law (3) vanishes at n ≡ 5 (mod 8)

$`\theta(\tau_n) = \sum_r (r/n)\, x_r`$ with $`x_r = \sum_{k \equiv r \ (n)} e^{\pi i k^2 (b+i)/n^2}`$. Jacobi's transformation at $`i`$ gives $`x_{br} = x_r`$. As $`(b/p) = (-1)^{(p-1)/4}`$, $`(b/n) = -1`$ exactly when $`n \equiv 5 \pmod 8`$, and then $`\theta(\tau_n) = -\theta(\tau_n) = 0`$. ∎

## Law (3) up to sign, odd

$`\theta`$ has real coefficients, so $`\theta(\tau_{-b})`$ is the complex conjugate of $`\theta(\tau_b)`$. Poisson summation and the Fricke relation for $`\theta_0`$ use

```math
\gamma = \begin{pmatrix} (X + bY)/m & Y/2 \\ -2n^2 Y & X - bY \end{pmatrix} \in \Gamma_0(4n^2), \qquad m = \frac{b^2+1}{n^2}, \quad X + iY = u\bar\nu, \quad Y \text{ even},
```

and give $`\theta(\tau_b)/\theta(\tau_{-b}) = \sqrt{n}\, (d/n)\, \theta_0(i/2)/\theta_0(\tau_{-b})`$. By (2), $`\theta_0(\tau_{-b}) = \bar\pi_n\, \theta_3(i)`$. As $`d \equiv \bar u \nu \pmod{\pi_n}`$ and $`\pi_n`$ is primary, $`u = \pm i`$. Since $`\nu \equiv 2i/\bar\pi_n^2 \pmod{\pi_n}`$, $`(d/n) = (i/\pi_n)_2\, (2i/\pi_n)_2`$. At each $`q \mid n`$, $`(2i/\pi_q)_2 = (2/q)(-1)^{(q-1)/4} = 1`$ and $`(i/\pi_q)_2 = (-1)^{(q-1)/4}`$. So $`(d/n) = (-1)^{(n-1)/4}`$, which is 1 for $`n \equiv 1 \pmod 8`$. Hence

```math
\theta(\tau_n)^2 = \frac{\pi_n}{\sqrt{n}}\, |\theta(\tau_n)|^2, \qquad n \equiv 1 \pmod 8.
```

Guo–Ye–Yin's $`L(E_n, 1) = \pi |\theta(\tau_n)|^2/(4\sqrt2\, n)`$ and Tunnell's formula give $`|\theta(\tau_n)| = \tfrac{\theta_3(i)}{2}\, |A - 2B|\, n^{1/4}`$. Both hold at every $`n`$. This was checked against PARI at the 21 primes below 200 and the 42 composite $`n`$ below 1,300. With (1):

```math
\theta(\tau_n)^2 = \Bigl(\tfrac{\theta_3(i)}{2}\, (A - 2B)\, P_n\Bigr)^2.
```

At $`n \equiv 5 \pmod 8`$ both sides of (3) vanish. ∎

[Congruent/Law3Sym.lean](../lean/ThetaLaws/Congruent/Law3Sym.lean) proves $`u = \pm i`$, that $`\gamma`$ is integral of determinant 1, and $`(d/n) = (-1)^{(n-1)/4}`$ at every primary $`\pi_n`$, with the laws of the Jacobi symbol and of the quadratic symbol mod $`\pi_n`$ as hypotheses.

## Law (3) up to sign, even

Let $`b' = b + n^2`$, which is odd, $`m' = (b'^2 + 1)/n^2`$, $`w = \tau_n + \tfrac12 = (b' + i)/(2n^2)`$ and $`\chi = (\cdot/n)`$. The form $`n^2e^2 + 4b'ef + 4m'f^2`$ is primitive of discriminant $`-16`$, so it represents 1. Then

```math
M = \begin{pmatrix} n^2 e & -m'f - b'e \\ 4n^2 f & n^2 e \end{pmatrix}, \qquad \det M = n^2,
```

maps $`w`$ to $`-\bar w`$. As $`\gcd(f, n) = 1`$, Poisson summation over $`k \bmod 4|f|n`$ splits by CRT. The part mod $`n`$ is the Gauss sum $`\chi(2f)\sqrt n`$. The part mod $`4f`$ is the same for $`\theta`$ and $`\theta_0`$, and the phase it puts on each term cancels, as $`n^2 e \equiv e^{-1} \pmod{4f}`$. So for all $`\tau`$:

```math
\frac{\theta(M\tau)}{\theta_0(M\tau)} = \frac{\chi(2f)}{\sqrt n} \cdot \frac{\theta(\tau)}{\theta_0(n^2\tau)}.
```

At $`\tau = w`$, $`\theta(-\bar w)`$ is the conjugate of $`\theta(w)`$, and $`\theta_0(n^2 w) = \theta_0(\tfrac{1+i}{2}) = \theta_4(i)`$.

- $`4n^2 f w + n^2 e = n^2 e + 2f(b' + i)`$ has norm $`n^2`$ and is divisible by $`\bar\pi_n^2`$, so it is $`u\bar\pi_n^2`$ for a unit $`u`$. Its imaginary part is even and $`\bar\pi_n^2`$ has odd real part, so $`u = \pm 1`$. Mod $`\pi_n`$ it is $`4fi`$, so $`(f/n) = (i/\pi_n)_2 = (2/n)`$.
- $`\theta_0(w) = (2/n)\, \pi_n\, \theta_4(i)`$. Conjugating the matrix $`\gamma`$ of (2) by $`\tau \mapsto \tau + \tfrac12`$ gives $`\gamma' \in \Gamma_0(4)`$ that maps $`\tfrac{1+i}{2}`$ to $`w`$, with $`d' = d - c/2`$ and the same $`c\tau + d`$. Shimura's $`(c/d')`$ is $`(c/d)`$ times $`-1`$ exactly when $`d' \equiv d + 4 \pmod 8`$, that is, when $`n \equiv 5 \pmod 8`$. Reciprocity gives the same when $`d' \lt 0`$, where $`c \gt 0`$.

With $`\chi(2) = (2/n)`$:

```math
\frac{\bar\theta(w)}{\theta(w)} = \frac{\chi(2f)}{\sqrt n} \cdot \frac{\bar\theta_0(w)}{\theta_4(i)} = (2/n)\, \frac{\bar\pi_n}{\sqrt n}, \qquad \theta(w)^2 = (2/n)\, \frac{\pi_n}{\sqrt n}\, |\theta(w)|^2.
```

Guo–Ye–Yin's $`L(E_{2n}, 1) = \pi |\theta(w)|^2/(2\sqrt2\, n)`$ and Tunnell's formula give $`|\theta(w)| = \tfrac{\theta_4(i)}{2}\, |C - 2D|\, n^{1/4}`$, which PARI confirms at the same 21 primes and 42 composite $`n`$. With (1) and $`(-2/\pi_n)_4^2 = (2/n)`$:

```math
\theta(\tau_n + \tfrac12)^2 = \Bigl((-2/\pi_n)_4\, \tfrac{\theta_4(i)}{2}\, (C - 2D)\, P_n\Bigr)^2.
```

So the even law of (3) holds up to sign. ∎

[phase.py](../laws/phase.py) checks each step at all 77 pairs $`(n, b)`$ with $`n \lt 400`$.

[Congruent/Law3Sym.lean](../lean/ThetaLaws/Congruent/Law3Sym.lean) proves the first bullet with $`\det M = n^2`$, $`Mw = -\bar w`$ and $`\chi(2f) = 1`$, and [Congruent/Law3.lean](../lean/ThetaLaws/Congruent/Law3.lean) proves the second bullet at every primary $`\pi_n`$ with $`y \ne 0`$: $`\gamma'`$, $`(c/d') = (c/d)\,(2/n)`$ and $`j(\gamma') = (2/n)\, \pi_n`$. Both take the laws of the Jacobi symbol, and Law3Sym those of the quadratic symbol mod $`\pi_n`$, as hypotheses.

## Laws (3) and (4) are equivalent at primes

Matthews proved

```math
G_4(\pi) = -\beta\, (2i/\pi)_4\, \zeta_8^{(p-1)/2}\, p^{1/4} \prod_{r=1}^{(p-1)/2} \mathrm{sl}\bigl((1-i) r\varpi/\pi\bigr).
```

Gauss's lemma, with $`(1-i)r \equiv c_r \pmod \pi`$ and $`|c_r| \lt p/2`$, turns his product into $`((1-i)/\pi)_2\, (2/p)\, P_p`$. With $`\beta^2 = -1`$, (4) $`\Leftrightarrow`$ (3) becomes

```math
\begin{aligned}
\text{odd:}\quad & (i/\pi)_4 = (2i/\pi)_4\, \zeta_8^{(p-1)/2}\, ((1-i)/\pi)_2\, (2/p), \\
\text{even:}\quad & (-2/\pi)_4 = (2i/\pi)_2\, \zeta_8^{(p-1)/2}\, ((1-i)/\pi)_2\, (2/p).
\end{aligned}
```

Both follow from these identities:

- $`2i = -(1-i)^2`$ and $`-2 = i^3 (1-i)^2`$;
- $`\zeta_8^{(p-1)/2} = (i/\pi)_4 = i^{(p-1)/4}`$;
- $`(2i/\pi)_2 = (2/p)\, (-1)^{(p-1)/4}`$;
- $`(-1)^{(p-1)/4}\, (2/p) = 1`$. ∎

[Congruent/Law34.lean](../lean/ThetaLaws/Congruent/Law34.lean) proves both identities from these four, with the laws of the quartic symbol as hypotheses.

## Law (7) at primes

This is Matthews's appendix method, carried to $`E_3: Y^2 = 4X^3 - 1`$. Let $`X = \wp/\lambda^2`$ and $`Y = \wp'/\lambda^3`$ with $`\lambda^6 = g_3(\mathbb{Z} + \mathbb{Z}\omega)`$, so $`\kappa' f = (\kappa'/\lambda)(-2X/Y)`$. Let $`\varpi_1 = -\pi_1`$ and $`f_1 = \rho/\varpi_1`$, with $`\rho`$ a generator of the period lattice. Eisenstein's $`\prod_{r=1}^{p-1} X(rf_1) = \varpi_1^{-2}`$ (Matthews I, (3.6)) reduces (7) to

```math
\prod_{r=1}^{p-1} Y(rf_1) = (-1)^{(p-1)/6}\, (\sqrt{-3}/\varpi_1)_2\, (\sqrt{-3})^{3(p-1)/2}\, \varpi_1^{-3}.
```

1. $`Y`$ has no zeros or poles over a coset of the 2-torsion, so its product there is constant: $`-27`$, from $`4e^3 = 1`$.
2. $`Y(\varpi_1 u) = c \prod_r Y(u + rf_1)`$ gives $`\varpi_1^{-3} = c \prod_r Y(rf_1)`$. With step 1, $`c^4 = 27^{-(p-1)}`$, so $`c = (\sqrt{-3})^{-3(p-1)/2}\, \eta`$ with $`\eta^4 = 1`$.
3. By Lubin–Tate theory, $`\prod_r Y(rf_1) = \varpi_0^{-3}`$ times a factor $`\equiv 1 \pmod{\varpi_1}`$. Here $`\varpi_0 = (-1)^{(p-1)/6}\, \varpi_1`$ is the Frobenius of $`y^2 = x^3 - 16 \cong E_3`$.
4. By Euler's criterion, $`(\sqrt{-3})^{(p-1)/2} \equiv (\sqrt{-3}/\varpi_1)_2 \pmod{\varpi_1}`$, so $`\eta = (-1)^{(p-1)/6}\, (\sqrt{-3}/\varpi_1)_2`$.

Then $`\kappa'^6/\lambda^6 = -(\sqrt{-3})^9/2^6`$ gives $`Q_p^2 = (-\sqrt{-3}/\pi_1)_2\, \pi_1`$. ∎

## Law (7) at composite n

For $`\alpha \in \mathbb{Z}[\omega]`$ prime to 6, let $`\Pi_\alpha = \prod_t \kappa' f(t/\alpha)`$ over the nonzero residues $`t \bmod \alpha`$. Both $`Y(\alpha u)`$ and $`\prod_{t \bmod \alpha} Y(u + t/\alpha)`$ have simple zeros at $`\alpha^{-1}`$ of the nonzero 2-torsion and triple poles at $`\alpha^{-1}(0)`$. So $`Y(\alpha u) = c_\alpha \prod_t Y(u + t/\alpha)`$ for a constant $`c_\alpha`$. The same holds for $`X`$ with a constant $`c'_\alpha`$, as $`\alpha`$ permutes the two zeros of $`\wp`$, the nonzero $`(1-\omega)`$-torsion.

- Letting $`u \to 0`$ gives $`\alpha^{-3} = c_\alpha \prod_{t \ne 0} Y(t/\alpha)`$ and $`\alpha^{-2} = c'_\alpha \prod_{t \ne 0} X(t/\alpha)`$.
- Apply the formula for $`\alpha`$ at $`\beta u`$, then the one for $`\beta`$ at each $`u + r/(\alpha\beta)`$. As $`r + s\alpha`$ runs over the residues mod $`\alpha\beta`$, $`c_{\alpha\beta} = c_\alpha\, c_\beta^{N(\alpha)}`$, and the same holds for $`c'`$.

As $`\kappa' f = (\kappa'/\lambda)(-2X/Y)`$, the powers of $`\kappa'/\lambda`$ cancel and

```math
\frac{\Pi_{\alpha\beta}}{\alpha\beta} = \frac{\Pi_\alpha}{\alpha} \Bigl(\frac{\Pi_\beta}{\beta}\Bigr)^{N(\alpha)}.
```

Since $`f`$ is odd, $`\Pi_{\pi_n} = (-1)^{(n-1)/2}\, Q_n^2`$. At primes, (7) gives $`\Pi_{\pi_p} = (\sqrt{-3}/\pi_p)_2\, \pi_p`$, and $`N(\alpha)`$ is odd, so $`\Pi_{\pi_n} = (\sqrt{-3}/\pi_n)_2\, \pi_n`$. That is (7) at $`n`$. ∎

[Congruent/Law7.lean](../lean/ThetaLaws/Congruent/Law7.lean) proves the product formula from $`c_{\alpha\beta} = c_\alpha c_\beta^{N(\alpha)}`$, that the signs multiply as $`N(\alpha)`$ is odd, and $`\Pi_{\pi_n} = (-1)^{(n-1)/2}\, Q_n^2`$ for an odd $`f`$, with the elliptic-function identities as hypotheses.

## The sign of Q_n

Let $`g = -2X/Y`$ and $`c = \kappa'/\lambda`$, so $`\kappa' f = c\, g`$, and let $`s_m = (-\sqrt{-3}/\pi_m)_2`$. For $`e \mid n`$ with $`e \gt 1`$, let $`V_e = \prod c\, g(k/\pi_e)`$ over $`1 \le k \le (e-1)/2`$ prime to $`e`$. So $`V_p = Q_p`$.

- **Split.** Group the $`k`$ in $`Q_n`$ by $`d = \gcd(k, n)`$ and let $`e = n/d`$. Then $`d k'/\pi_n = \bar\pi_d\, k'/\pi_e`$, and $`\bar\pi_d \bmod \pi_e`$ is an integer mod $`e`$. By Gauss's lemma it moves the half system of $`(\mathbb{Z}/e)^\times`$ to itself up to the sign $`a^{\varphi(e)/2}`$. That sign is $`(\bar\pi_d/\pi_e)_2`$ at a prime and 1 otherwise. So $`Q_n = \prod_p (\bar\pi_{n/p}/\pi_p)_2 \prod_{e \mid n,\, e \gt 1} V_e`$.
- **$`V_e = \pm 1`$ when $`e`$ has two or more primes.** The product of $`c\, g(t/\pi_d)`$ over all nonzero $`t \bmod \pi_d`$ is $`(\sqrt{-3}/\pi_d)_2\, \pi_d`$ by the proof above, multiplicative in $`d`$. Möbius inversion over $`d \mid e`$ makes the product over $`t`$ prime to $`e`$ equal 1. As $`g`$ is odd and $`\varphi(e)/2`$ is even, $`V_e^2 = 1`$.
- **Reduction.** Let $`p \mid e`$, $`m = e/p`$, and $`\mathfrak{P}`$ a prime over $`\pi_p`$. The Frobenius at $`\pi_p`$ is a unit times $`\pi_p`$, so $`E[\pi_p]`$ reduces to 0 mod $`\mathfrak{P}`$. Take $`y \in \mathbb{Z}`$ with $`y \pi_p \equiv 1 \pmod{\pi_m}`$. Then $`k/\pi_e - yk/\pi_m`$ lies in $`E[\pi_p]`$. The point $`yk/\pi_m`$ has order prime to $`6p`$, so $`Y`$ is a $`\mathfrak{P}`$-unit there and $`g(k/\pi_e) \equiv g(yk/\pi_m) \pmod{\mathfrak{P}}`$. $`c`$ is a $`\mathfrak{P}`$-unit, as $`c^6 = -(\sqrt{-3})^9/2^6`$.
- **Count.** Each $`u \in (\mathbb{Z}/m)^\times`$ is $`k \bmod m`$ for $`N(u)`$ of the $`k`$, with $`N(u) + N(-u) = p - 1`$. As $`g`$ is odd and $`\varphi(e) = (p-1)\varphi(m)`$, $`V_e \equiv (-1)^N\, V_m^{p-1} \pmod{\mathfrak{P}}`$: the sign by which $`y`$ moves the half system goes in the even power. Here $`N`$ counts the $`k`$ with $`k \bmod m \gt m/2`$. The $`k \le (e-1)/2`$ fill $`(p-1)/2`$ blocks of length $`m`$, then half a block below $`m/2`$. So $`N = (p-1)\varphi(m)/4 - \mu`$, where $`\mu`$ counts the $`j \le (m-1)/2`$ prime to $`m`$ with $`pj \bmod m \gt m/2`$. By Gauss's lemma, $`(-1)^\mu = p^{\varphi(m)/2} \bmod m`$.
- **Three or more primes.** Then $`4 \mid \varphi(m)`$, $`(-1)^\mu = 1`$ and $`V_m = \pm 1`$, so $`V_e \equiv 1`$. Both sides are $`\pm 1`$ and $`\mathfrak{P} \nmid 2`$, so $`V_e = 1`$.
- **Two primes.** At $`m = q`$, $`Q_q^{p-1} = (s_q \pi_q)^{(p-1)/2} \equiv (s_q \pi_q/\pi_p)_2`$ by Euler's criterion, and $`(-1)^\mu = (p/q)`$. So $`V_{pq} = (-1)^{(p-1)(q-1)/4}\, (p/q)\, (s_q \pi_q/\pi_p)_2`$.

As $`(\pi_q/\pi_p)_2\, (\bar\pi_q/\pi_p)_2 = (q/p)`$, quadratic reciprocity gives $`(\bar\pi_q/\pi_p)_2\, V_{pq} = s_q^{(p-1)/2}`$. Each pair $`\{p, q\}`$ of primes of $`n`$ meets $`(\bar\pi_q/\pi_p)_2\, (\bar\pi_p/\pi_q)_2`$ in the split, so

```math
Q_n = \prod_{p \mid n} Q_p \prod_{\{p, q\}} (\bar\pi_p/\pi_q)_2\, s_q^{(p-1)/2}.
```

Reducing at $`\pi_q`$ instead swaps $`p`$ and $`q`$ in each factor, so either order holds. ∎

[Congruent/Law7.lean](../lean/ThetaLaws/Congruent/Law7.lean) proves $`(\bar\pi_q/\pi_p)_2\, V_{pq} = s_q^{(p-1)/2}`$ from the formula for $`V_{pq}`$, with the laws of the Jacobi symbol as hypotheses.

## Law (8)

Let $`q^* = s + t\omega`$, with $`s`$ odd, $`t`$ even and $`s + t \equiv 1 \pmod 3`$. Let $`\tau_0 = (1 + \sqrt{-3})/2`$, so $`\theta_0(\tau_0) = \theta_4(\sqrt{-3})`$.

- $`\nu = (b + \sqrt{-3})/(2\bar q^{*2}) \in \mathbb{Z}[\omega]`$. Write $`\nu = \alpha\tau_0 + \delta`$ and $`q^{*2} = c\tau_0 + d`$. Then $`\alpha d - \delta c = 1`$, and $`\gamma = \left(\begin{smallmatrix} \alpha & \delta \\ c & d \end{smallmatrix}\right)`$ maps $`\tau_0`$ to $`\tau`$.
- $`c = t(2s - t) \equiv 0`$ and $`d = s(s - 2t) \equiv 1 \pmod 4`$, so $`\gamma \in \Gamma_0(4)`$ and $`\varepsilon_d = 1`$.
- Reciprocity gives $`(c/|d|) = \mathrm{sign}(s)`$. It uses $`2s - t \equiv -t \pmod s`$, $`2s - t \equiv 3t \pmod{s - 2t}`$ and $`s - 2t \equiv 1 \pmod 3`$.
- Let $`r = t/s`$. Shimura's sign applies exactly when $`r \gt 2`$, and $`\sqrt{q^{*2}} = \mathrm{sign}(2s - t)\, q^*`$. As $`\mathrm{sign}(s)\mathrm{sign}(2s - t) = \mathrm{sign}(2 - r)`$, the multiplier is $`q^*`$.

For $`\tau + \tfrac12`$, let $`q^* = a + t_1\sqrt{-3}`$ and $`z_1 = \sqrt{-3}/2`$, so $`\theta_0(z_1) = \theta_3(\sqrt{-3})`$. The matrix

```math
\gamma' = \begin{pmatrix} \alpha + c/2 & (\alpha + d)/2 + c/4 + \delta \\ c & d + c/2 \end{pmatrix} \in \Gamma_0(4)
```

maps $`z_1`$ to $`\tau + \tfrac12`$, with $`c = 4at_1`$ and $`d' = a^2 - 3t_1^2 \equiv 1 \pmod 4`$. Reciprocity gives $`(c/d') = \mathrm{sign}(a)\, (-2/p)`$, so the multiplier is $`(-2/p)\, q^*`$. ∎

[Congruent/Law8.lean](../lean/ThetaLaws/Congruent/Law8.lean) proves both matrices, both symbols, the root and both multipliers at every primary $`q^*`$ with $`t \ne 0`$, with the laws of the Jacobi symbol as hypotheses.

## The phases in (9) and (10)

Let $`w = (B + \sqrt{-3})/(2p^2)`$, with $`B = b`$ for $`\tau`$ and $`B = b + p^2`$ for $`\tau + \tfrac12`$, and let $`m = (B^2 + 3)/p^2`$. The form $`p^2e^2 + 4Bef + 4mf^2`$ is primitive of discriminant $`-48`$ and properly represents $`p^2`$. So its class is that of $`\mathfrak{p}^2`$ for a prime $`\mathfrak{p}`$ over $`p`$. That class is a square in a class group of order 2, so the form represents 1. Then

```math
M = \begin{pmatrix} p^2 e & -mf - Be \\ 4p^2 f & p^2 e \end{pmatrix}, \qquad \det M = p^2,
```

maps $`w`$ to $`-\bar w`$. The identity in the proof of the even law of (3), with $`n = p`$, gives

```math
\frac{\bar\theta(w)}{\theta(w)} = \frac{(2f/p)}{\sqrt p} \cdot \frac{\bar\theta_0(w)}{\theta_0(p^2 w)}.
```

- $`\theta_0(p^2 w)`$ is $`\theta_4(\sqrt{-3})`$ for $`B`$ odd and $`\theta_3(\sqrt{-3})`$ for $`B`$ even. By (8), $`\theta_0(w)`$ is $`q^*\, \theta_4(\sqrt{-3})`$ or $`(-2/p)\, q^*\, \theta_3(\sqrt{-3})`$.
- $`4p^2 f w + p^2 e`$ has norm $`p^2`$ and is divisible by $`\bar q^2`$, so it is a unit times $`\bar q^2`$. Mod $`q`$ it is $`4f\sqrt{-3}`$. As $`p \equiv 1 \pmod{12}`$, every unit of $`\mathbb{Z}[\omega]`$ is a square mod $`q`$. So $`(f/p) = (\sqrt{-3}/q)_2 \equiv (-3)^{(p-1)/4}`$, and $`(2f/p) = (-12/p)_4`$.

Hence

```math
\theta(\tau)^2 = (-12/p)_4\, \frac{q^*}{\sqrt p}\, |\theta(\tau)|^2, \qquad \theta(\tau + \tfrac12)^2 = (-12/p)_4\, (-2/p)\, \frac{q^*}{\sqrt p}\, |\theta(\tau + \tfrac12)|^2.
```

These are the phases of the second lines of (9) and (10). Their moduli are the first lines, with Ш the analytic order and $`6\, \theta_4(\sqrt{-3})^2/\Omega = \sqrt{9 + 6\sqrt3}/\pi`$ for the real period $`\Omega`$ of $`y^2 = x^3 + 1`$. ∎

[Congruent/Law910.lean](../lean/ThetaLaws/Congruent/Law910.lean) proves that $`\bar q`$ is prime to $`q`$, $`\det M = p^2`$, $`Mw = -\bar w`$, that $`4p^2fw + p^2e`$ is a unit times $`\bar q^2`$, and $`(2f/p) \equiv (-12)^{(p-1)/4} \pmod p`$, with the laws of the quadratic symbol mod $`q`$ as hypotheses and $`e, f`$ given.

## The third lines of (9) and (10)

Two identities of roots of unity:

- $`(2/q)_3 = q/q^*`$. Both are cube roots of unity: $`q/q^*`$ is a unit $`\equiv 1 \pmod{\sqrt{-3}}`$. Cube roots of unity differ mod 2, and both are $`\equiv q \pmod 2`$: the first by cubic reciprocity, $`(2/q)_3 = (q/2)_3 \equiv q^{(4-1)/3}`$, and the second as $`q^* \equiv 1 \pmod 2`$.
- $`e = (2/\mathfrak{P})_{12}^2`$ is a sixth root of unity $`\equiv 2^{(p-1)/6} \pmod q`$. So $`e^3 = (2/p)`$ and $`e^2 = (2/q)_3`$, which give $`e = e^3 e^{-2} = (2/p)\, q^*/q`$. Also $`(-\sqrt{-3}/q)_2 \equiv (-3)^{(p-1)/4}`$. So $`e\, (-\sqrt{-3}/q)_2\, q/q^* = (-12/p)_4`$.

Let $`M_p = \theta(\tau)/\bigl(2\sqrt3\, \theta_4(\sqrt{-3})\, (2/\mathfrak{P})_{12}\, Q_q\bigr)`$ and $`M'_p = \theta(\tau + \frac12)/\bigl(2\, \theta_3(\sqrt{-3})\, (2/q)_3\, Q_q\bigr)`$. By (7), the phases above and the two identities,

```math
M_p^2 = \frac{|\theta(\tau)|^2}{12\sqrt p\, \theta_4(\sqrt{-3})^2}, \qquad (M'_p)^2 = \frac{|\theta(\tau + \frac12)|^2}{4\sqrt p\, \theta_3(\sqrt{-3})^2}.
```

For $`M'_p`$ it uses $`(2/q)_3^2\, q/q^* = 1`$ and $`(-2/p)(2/p) = 1`$. So $`M_p`$ and $`M'_p`$ are real. With the first lines, $`M_p^2 = c_2 Ш`$ and $`(M'_p)^2 = Ш`$.

Both curves have CM by $`\mathbb{Z}[\omega]`$. When $`L(1) \ne 0`$, Burungale and Flach (Corollary 2) prove the Birch and Swinnerton-Dyer formula for them, at every prime including 2 and 3. So Ш is the order of the Tate–Shafarevich group. The Cassels–Tate pairing makes that order a square. Hence $`M_p/\sqrt{c_2} = \pm\sqrt{Ш}`$ and $`M'_p = \pm\sqrt{Ш}`$ are integers. When $`L(1) = 0`$, both are 0. ∎

[Congruent/Law910.lean](../lean/ThetaLaws/Congruent/Law910.lean) proves both identities and the two brackets from cubic reciprocity for 2 and the Euler criteria, taken as congruences.

## Laws (5), (6), (11) and (12) on the theta side

Let $`p \equiv 1 \pmod 4`$, $`m = (p-1)/4`$, $`k = 2m`$, $`\chi = (\cdot/p)`$, $`\Theta = \theta_0`$, and let $`\mathfrak P`$ be a prime over $`\bar\pi_p`$, where $`i \equiv -b`$. Put $`a_p = \theta(\tau_p) \big/ \bigl(-(i/\pi_p)_4\, \tfrac{\theta_3(i)}{2}\, P_p\bigr)`$, so $`a_p = \pm(A - 2B)`$ by (3).

1. **The level structure is canonical.** On $`E = \mathbb{C}/(\mathbb{Z} + \mathbb{Z}\tau_p)`$, $`\alpha = x + yi`$ kills $`1/p^2`$ exactly when $`x \equiv by \pmod{p^2}`$. So the annihilator is $`(b + i, p^2) = (\bar\pi_p^2)`$, and $`1/p^2`$ generates $`E[\bar\pi_p^2]`$. That is the canonical subgroup at $`\mathfrak P`$, and étale at the primes over $`\pi_p`$.
2. **Equal weights.** $`\theta \equiv D^m\Theta \pmod p`$ coefficientwise, as $`(n/p) \equiv n^{2m}`$. The weights differ by $`k`$. $`\tilde E = E_{k,\chi}`$ with constant term 1 has $`\tilde E \equiv 1 \pmod p`$, because the $`j = 0`$ term of $`B_{k,\chi} = \sum_j \binom kj B_j\, p^{j-1} S_{k-j}`$ gives $`v_p(B_{k,\chi}) = -1`$. So $`\theta\tilde E`$ and $`D^m\Theta`$ have equal weight and congruent $`q`$-expansions.
3. **Comparison.** Katz's $`q`$-expansion principle at level $`4p^2`$ (2.2.6, 2.5), evaluated at the test object of step 1, and Guerzhoy–Mertens–Rolen Prop. 3.2 at level 4 give $`\theta(\tau_p)\, \tilde E(\tau_p) \equiv \partial^m\Theta(\tau_p) \pmod{\mathfrak P}`$, both divided by $`\theta_3(i)^p`$.
4. **Automorphy.** The $`\gamma \in \Gamma_0(4)`$ of (2) gives $`\partial^m\Theta(\tau_p) = 2^m\, \pi_p^p\, \theta_3(i)^p\, T_{\theta_3}(i)`$.
5. **Period.** At a canonical $`\iota: \mu_p \to E`$ with $`\iota^*\omega = c\, dT/T`$, $`\tilde E = c^{-k}`$. Stickelberger, $`(\zeta_p - 1)^k \equiv -k!\sqrt p`$, and the 2-isogeny to the curve of $`\mathrm{sl}`$ give $`\tilde E(\tau_p) \equiv (-i)^m\, \pi_p^{p-1}\, \theta_3(i)^{p-1}\, P_p/\delta_p`$, with $`\delta_p = (-1)^m\bigl(\tfrac{1+r}{p}\bigr)`$.
6. With $`P_p^2 = \pi_p`$, $`a_p \equiv -2 \cdot 2^m \delta_p\, T_{\theta_3}(i)`$. At $`p \equiv 1 \pmod 8`$, $`\delta_p \equiv 2^m (-1)^{m/2}`$, so $`a_p \equiv -2\, (-1)^{(p-1)/8}\, T_{\theta_3}(i) \pmod p`$. ∎

The same steps at $`\tau_p + \frac12`$ give (6) for $`C - 2D`$ in place of $`A - 2B`$, at every $`p \equiv 1 \pmod 4`$. Over $`\mathbb{Z}[\omega]`$, with (8) for (2), they give (11) and (12), where $`M_p`$ and $`M'_p`$ are defined by the third lines of (9) and (10). There the proof forces $`i \equiv \bigl(\tfrac{p-1}{2}\bigr)!`$ in (11), and reduces the constants to $`(w/p) = (b/p)`$, which follows from $`4p = w^2 + 3t^2`$ and Jacobi reciprocity. The scripts in [proofs/katz](katz) check each step, output in [proofs_katz.txt](../results/proofs_katz.txt). Each identity there has a control that fails. The matrix $`\gamma`$ and the Chowla–Selberg constant $`R^6 = -27i/1024`$ of the hexagonal case are computed directly. $`Q_p = \tilde E(\tau_p)\, (2\pi i)^k \prod_{a \le k} t(a/p)/\sqrt p`$ is a Gaussian rational with $`Q_p \equiv 1 \pmod{\mathfrak P}`$ at nine primes to 73, and $`\not\equiv 1`$ at the other prime.

So (5) holds as stated if and only if the sign in (3) is $`+`$ at $`p`$, and likewise for (6).

[Congruent/Law1112.lean](../lean/ThetaLaws/Congruent/Law1112.lean) proves the arithmetic after the chain of steps 3 to 5 over $`\mathbb{Z}[\omega]`$, with the two congruences $`2\sqrt3\, M_p \equiv C_p\, T_{\theta_4}(\sqrt{-3})`$ and $`2 M'_p \equiv C'_p\, T_{\theta_3}(\sqrt{-3})`$ at $`\mathfrak P \mid \bar q`$ as hypotheses: $`C_p \equiv (3/i)^m`$ and $`C'_p \equiv (2/p)(-96/i)^m`$, so (11) and (12) in their stated forms. It uses Euler's criterion for the symbols, Wilson's theorem, $`R^6 = -27i/1024`$ and cubic reciprocity for 2 as hypotheses, proves $`(w/p) = (b/p)`$ from $`4p = w^2 + 3t^2`$ with the laws of the Jacobi symbol, and shows that $`i \equiv \bigl(\tfrac{p-1}{2}\bigr)!`$ is forced exactly at $`p \equiv 13 \pmod{24}`$. The hypotheses hold at $`p = 13`$ and at $`p = 73`$ for both roots of $`i^2 = -1`$.

## Law (16) on the theta side

Let $`p \equiv 1 \pmod 4`$ be prime with $`p \nmid n`$, $`N = np`$ and $`m = (p-1)/4`$. Take $`b`$ even with $`b^2 \equiv -1 \pmod{N^2}`$, so that $`\tau_N = \tau_n/p^2`$ and $`\pi_N = \pi_n\pi_p`$. Write $`\pi_p = x + yi`$ with $`y`$ even, and let $`\mathfrak P`$ be a prime over $`\bar\pi_p`$, where $`i \equiv r \equiv -b`$. Let $`\theta_M = \sum_k (k/M)\, e^{2\pi i k^2 \tau}`$ and $`a_N = \theta_N(\tau_N) \big/ \bigl(-(i/\pi_N)_4\, \tfrac{\theta_3(i)}{2}\, P_N\bigr)`$, so $`a_N = \pm(A-2B)_N`$ by (3). The steps of the proof of (5) carry over, with one new lemma.

For $`e = \pm 1`$ let

```math
\gamma = \begin{pmatrix} e\,(x^2 - y^2 + 2bxy)/p^2 & -e\,xy\,(b^2 + 1)/(n^2p^2) \\ 4e\,n^2xy & e\,(x^2 - y^2 - 2bxy) \end{pmatrix}.
```

1. **Level.** On $`\mathbb{C}/(\mathbb{Z} + \mathbb{Z}\tau_N)`$ the annihilator of $`1/p^2`$ is $`(b + i, p^2) = (\bar\pi_p^2)`$, so $`1/p^2`$ generates $`E[\bar\pi_p^2]`$, canonical at $`\mathfrak P`$. The $`4n^2`$ part is étale, so $`1/(4N^2)`$ gives a $`\Gamma_\infty(4N^2)^{\rm arith}`$ structure.
2. **Comparison.** $`\theta_N \equiv D^m\theta_n \pmod p`$ coefficientwise. Put $`\nabla_w f = E_{p-1}\bigl(Df - \tfrac{w}{12} E_2 f\bigr) + \tfrac{w}{12} E_{p+1} f`$, which raises the weight by $`p + 1`$ and is $`\equiv Df \pmod p`$. Then $`\Theta\,\theta_N\,\tilde E\,E_{p-1}^m`$ and $`\Theta\,\nabla^m\theta_n`$ have equal weight and congruent $`q`$-expansions. Katz 2.2.6, 2.2.8 and 2.5 at level $`4N^2`$, and Guerzhoy–Mertens–Rolen Prop. 3.2 at level $`4n^2`$ with their Lemma 3.3 and Cor. 2.4, give $`\theta_N(\tau_N)\,\tilde E(\tau_N) \equiv \partial^m\theta_n(\tau_N) \pmod{\mathfrak P}`$, both divided by $`\theta_3(i)^p`$. $`E_{p-1}/\theta_0^{2(p-1)}`$ is invariant under $`\Gamma_0(4)`$, so at $`\tau_N`$ it takes its value at $`i/2`$, a rational $`p`$-adic unit.
3. **Automorphy.** $`\gamma \in \Gamma_0(4n^2)`$ maps $`\tau_n`$ to $`\tau_N`$ with $`c\tau_n + d = e\pi_p^2`$. The entries are integers since $`p \mid x + by`$, and $`(d/n) = 1`$ since $`d \equiv e\bar\pi_p^2 \pmod{\pi_n}`$. By (2) at $`N`$ and at $`n`$, the multiplier of $`\theta_0`$ is $`\theta_0(\tau_N)/\theta_0(\tau_n) = \pi_p`$, branch included. So $`\partial^m\theta_n(\tau_N) = \pi_p^{4m+1}\, \partial^m\theta_n(\tau_n) = -\tfrac12\, \pi_p^p\, 2^m\, (i/\pi_n)_4\, \theta_3(i)^p\, P_n\, E^+_m(n)`$.
4. **Period.** The period step of (5) with $`\pi_N`$ for $`\pi_p`$ gives $`\tilde E(\tau_N) \equiv (-i)^m\, \pi_N^{p-1}\, \theta_3(i)^{p-1}\, P_p/\delta_p`$, with the same $`\delta_p`$. The point of order $`p`$ maps to $`\varpi u/\bar\pi_p`$ with $`u = 2s(1+i)\,\pi_n^2\,\pi_p`$ and $`s = \mathrm{sign}\, \mathrm{Re}\, \pi_N^2`$. $`\pi_n^2`$ adds only the square $`\pi_n(r)^2`$ to the residue symbol.
5. **The sign of $`P_N`$.** $`P_N = \varepsilon\, P_n P_p`$ with $`\varepsilon = \bigl(\pi_n(r)/p\bigr)`$, by the lemma below.
6. **Assembly.** With $`(i/\pi_N)_4 = (i/\pi_n)_4\, i^m`$ and $`P_p^2 = \pi_p`$, the $`\mathfrak P`$-units cancel and $`a_N \equiv \varepsilon\, \delta_p\, 2^m\, \pi_n^{-(p-1)}\, E^+_m(n) \equiv \varepsilon\, \delta_p\, 2^m\, E^+_m(n)`$. As $`(1+r)^2 = 2r`$ and $`(2/p) = (-1)^m`$, $`2^m\delta_p \equiv r^m`$. Euler's criterion gives $`\varepsilon \equiv \pi_n(r)^{2m}`$. So $`a_N \equiv r^m\, \pi_n(r)^{2m}\, E^+_m(n)(r) \pmod p`$. ∎

At $`\tau_N + \frac12`$ the same steps run with $`\theta_4(i)`$, $`(-2/\pi_N)_4`$ and the factor $`(2/p)`$ that $`\theta_0(\tau_M + \frac12) = (2/M)\, \pi_M\, \theta_4(i)`$ adds to the multiplier. $`(-2/\pi_p)_4 = i^j`$ reduces to $`(-1)^{j+m}\, 2^m = 2^m`$ at $`\mathfrak P`$, as $`j \equiv m \pmod 2`$. That gives the second line of (16). So (16) holds as stated if and only if the sign in (3) is $`+`$ at $`np`$.

**Lemma.** $`P_{np} = \bigl(\pi_n(r)/p\bigr)\, P_n P_p`$.

*Proof.* $`\mathrm{sl}(z + \varpi\lambda) = (-1)^{\mathrm{Re}\lambda + \mathrm{Im}\lambda}\, \mathrm{sl}(z)`$, and $`\mathrm{sl}`$ is odd.

- *Gauss's lemma for* $`\mathrm{sl}`$. For $`t`$ odd and prime to $`M`$, $`\prod_{a \le (M-1)/2} \mathrm{sl}(at\varpi/\pi_M) = (t/M)\, P_M`$. Write $`at = \pm a' + Mt_a`$ with $`a' \le (M-1)/2`$. The signs multiply to $`(t/M)`$ by Gauss's lemma for the Jacobi symbol, and $`\sum t_a`$ is even.
- Split the $`a \le (N-1)/2`$ into the multiples of $`n`$, $`S_2`$, and the rest, $`S_1`$. On $`S_2`$, $`a\varpi/\pi_N = a''\bar\pi_n\varpi/\pi_p`$, and $`\bar\pi_n = t + \pi_p\lambda`$ with $`t`$ odd and $`\lambda \in (1 + i)`$, so the product is $`(\bar\pi_n/\pi_p)_2\, P_p`$ by Gauss's lemma for $`\mathrm{sl}`$ with $`M = p`$.
- On $`S_1`$, reduce at a prime $`\mathfrak Q`$ over $`\pi_p`$. With $`y`$ odd and $`y\pi_p \equiv 1 \pmod{\pi_n}`$, $`a\varpi/\pi_N = ya\varpi/\pi_n + T_a`$ with $`T_a \in E_{\mathrm{sl}}[\pi_p]`$. $`[\pi_p]`$ is inseparable at $`\mathfrak Q`$ (Katz 8.0.1), so $`T_a`$ reduces to 0 and $`\mathrm{sl}(a\varpi/\pi_N) \equiv \mathrm{sl}(ya\varpi/\pi_n)`$. The $`2m`$ full blocks of $`n`$ consecutive $`a`$ give $`\pi_n`$ each, and the half block gives $`(y/n)\, P_n`$. So the product is $`\equiv \pi_n^{2m}(y/n)\, P_n \pmod{\mathfrak Q}`$.
- $`P_N^2 = \pi_N = P_n^2 P_p^2`$, so the product over $`S_1`$ is exactly $`\pm P_n`$, with the sign $`\pi_n^{(p-1)/2}(y/n) = (\pi_n/\pi_p)_2\, (\pi_p/\pi_n)_2`$.
- Multiplying, $`\varepsilon = (n/p)\, (\pi_p/\pi_n)_2 = (n/p)(p/n)\, (\bar\pi_p/\pi_n)_2 = (\bar\pi_p/\pi_n)_2`$. $`P_{np}`$ is symmetric in $`n`$ and $`p`$, so for $`n`$ prime $`(\bar\pi_p/\pi_n)_2 = (\bar\pi_n/\pi_p)_2`$, and this multiplies over the primes of $`n`$. Conjugating, $`\varepsilon = (\pi_n/\bar\pi_p)_2 = \bigl(\pi_n(r)/p\bigr)`$. ∎

The scripts in [proofs/np](np) check each step, output in [proofs_np.txt](../results/proofs_np.txt):

| Step | Cases | Holds | Control |
|---|---|---|---|
| 1, level | 600, $`n \le 145`$, $`p \le 61`$, every $`b`$ | 600 | $`\pi_p^2`$ for $`\bar\pi_p^2`$: 0 |
| 3, $`\gamma`$ and the multiplier | 80; nonzero values 76 and 152 | all | $`\bar\pi_p`$, $`-\pi_p`$, $`\pi_p^{4m}`$: 0 |
| 4, period | 176, $`n \le 85`$, $`p \lt 90`$ | 176 | $`-\delta_p`$: 0 |
| 4, $`Q_{np} \equiv 1 \pmod{\mathfrak P}`$ | $`(n, p) = (13, 5), (17, 5), (5, 13)`$, every $`b`$ | 12 | the other prime: 0 |
| 5, lemma | 1,132, $`n \le 221`$, $`p \lt 130`$ | 1,132 | $`(\pi_n/\pi_p)_2`$: 560 |
| 6, (16) from theta values | 196 and 148 per line | all | without the symbol, where it is $`-1`$: 0 |

$`a_N = +(A-2B)_N`$ and $`a'_N = +(C-2D)_N`$ at all 344 cases.

[Congruent/Law16.lean](../lean/ThetaLaws/Congruent/Law16.lean) proves the matrix of Step 3, with $`(d/n) = 1`$, and the constants of Step 6, with the laws of the Jacobi symbol, Euler's criterion and the second supplement as hypotheses.

## The U and W congruences of (24) and (25)

Let $`p \equiv 1 \pmod 8`$, $`m = (p-1)/8`$, $`\varphi = (\cdot/\pi_p)_4`$, and notation as in the proof of (5), with $`\mathfrak P`$ over $`\bar\pi_p`$. $`U`$ and $`W`$ are the theta quotients of (24) and (25).

1. **Characters.** $`(k/\pi_p)_4 \equiv k^{2m} \pmod{\pi_p}`$, and for rational $`k`$ the symbol mod $`\bar\pi_p`$ is its conjugate, so $`\varphi(k) \equiv k^{6m}`$ and $`\bar\varphi(k) \equiv k^{2m} \pmod{\mathfrak P}`$. Hence $`\vartheta_\varphi \vartheta_{\bar\varphi} \equiv D^{3m}\Theta \cdot D^m\Theta`$ coefficientwise. The product has integer coefficients, as conjugation swaps its two factors.
2. **Comparison.** $`\vartheta_\varphi\vartheta_{\bar\varphi}\, E_{p-1}^{4m+1}`$ on $`\Gamma_1(4p^2)`$ and $`\nabla^{3m}\Theta \cdot \nabla^m\Theta`$ at level 4 both have weight $`1 + 4m(p+1)`$ and congruent $`q`$-expansions. As in step 2 of the proof of (16), Katz at level $`4p^2`$ and Guerzhoy–Mertens–Rolen Prop. 3.2 give $`\vartheta_\varphi\vartheta_{\bar\varphi}(\tau_p)\, E_{p-1}(\tau_p) \equiv \partial^{3m}\Theta(\tau_p)\, \partial^m\Theta(\tau_p) \pmod{\mathfrak P}`$, both divided by $`\theta_3(i)^{2p}`$. The weight repair is the level 1 form $`E_{p-1}`$, so no character and no Gauss sum enters.
3. **Automorphy.** Step 4 of the proof of (5) at index $`j`$: $`\partial^j\Theta(\tau_p) = 2^j\, \pi_p^{1+4j}\, \theta_3(i)^{1+4j}\, T^{(j)}_{\theta_3}(i)`$.
4. **Period.** $`E_{p-1}`$ and $`\tilde E^2`$ are $`\equiv 1 \pmod p`$ of weight $`p - 1`$, so at the test object both are $`c^{-(p-1)}`$ mod $`\mathfrak P`$ (Katz 5.10.1). By step 5 of the proof of (5), with $`P_p^2 = \pi_p`$ and $`(-i)^{4m} = 1`$, $`E_{p-1}(\tau_p) \equiv \pi_p^{2(p-1)}\, \theta_3(i)^{2(p-1)}\, \pi_p`$.
5. **Assembly.** $`8U = \vartheta_\varphi\vartheta_{\bar\varphi}(\tau_p) / (\theta_3(i)^2\pi_p) \equiv 2^{4m}\, T^{(m)}_{\theta_3}(i)\, T^{(3m)}_{\theta_3}(i)`$, and $`2^{4m} \equiv (2/p) = 1`$. ∎

At $`\tau_p + \frac12`$ the steps run as for (6): $`\partial^j\Theta(\tau_p + \frac12) = 2^j\, \pi_p^{1+4j}\, \theta_4(i)\, \theta_3(i)^{4j}\, T^{(j)}_{\theta_4}(i)`$, and $`E_{p-1}`$ has the same value mod $`\mathfrak P`$ there. That gives $`2W \equiv T^{(m)}_{\theta_4}(i)\, T^{(3m)}_{\theta_4}(i)`$. Both congruences hold mod $`\mathfrak P`$. Where $`U`$ and $`W`$ are integers, as at every prime checked, they hold mod $`p`$.

[comparison.py](quartic/comparison.py) checks each step at the 6 primes $`p \equiv 1 \pmod 8`$ from 17 to 113, at $`\tau_p`$ and $`\tau_p + \frac12`$, output in [proofs_quartic.txt](../results/proofs_quartic.txt):

| Step | Cases | Holds | Control |
|---|---|---|---|
| 1, $`\varphi \equiv k^{6m}`$ | 6 primes | 6 | the other prime: 0 |
| 3, $`\partial^j\Theta`$ over its factors is $`T^{(j)}`$, computed at $`i`$ | 12 | 12 | $`\theta_3 \leftrightarrow \theta_4`$: 0 |
| 4, $`E_{p-1}(z) / (\theta_3(i)\pi_p)^{2(p-1)}`$ rational and $`\equiv \pi_p`$ | 12 | 12 | the other prime: 0 |
| 2, the comparison | 12 | 12 | the other prime: 8, all where $`U`$ or $`W`$ is 0 |

## The theta lines of (18)

The proof of (5) runs mod $`\mathfrak P^2`$ once Katz's comparison holds mod $`p^2`$ at level $`4p^2`$. Two lemmas give that. Numbers are from Katz, *p-adic properties of modular schemes and modular forms*. He states 2.4 and 5.10 for $`\Gamma(N)^{\rm arith}`$; they are used here for $`\Gamma_\infty(N)^{\rm arith}`$, whose moduli space $`\Gamma(N)^{\rm arith}`$ covers.

**Lemma 1.** Let $`p \nmid N_0`$ and let $`B`$ be a $`p`$-adic ring. Then $`V(B, \Gamma_\infty(p^rN_0)^{\rm arith}) = V(B, \Gamma_\infty(N_0)^{\rm arith})`$, compatibly with $`q`$-expansions, and the $`q`$-expansion map of the latter is injective with $`B`$-flat cokernel.

*Proof.* A trivialized curve has exactly one $`\Gamma_\infty(p^r)^{\rm arith}`$ structure compatible with its trivialization (5.0). So restricting the level structure to $`\mu_{N_0}`$ is a bijection of the functors that both spaces represent (5.1.0, 5.1.2), and it keeps $`q`$-expansions at the Tate curve (5.2.0, 5.2.3). The second part is 5.2.1 with 5.2.3. ∎

So a true form of level $`4p^2`$ and a $`p`$-adic form of level 4 with $`q`$-expansions congruent mod $`p^2`$ have congruent values mod $`p^2`$ at every trivialized test object with compatible level structure (5.4.12, 5.10.1).

**Lemma 2.** Let $`E`$ have CM over a number field and good ordinary reduction at $`\mathfrak P`$, with $`E(\mathbb C) = \mathbb C/(\mathbb Z + \mathbb Z\tau)`$ and $`\omega = \xi \cdot 2\pi i\, dz`$. Then Katz's $`P`$ has $`P(E, \omega) = \xi^{-2} E_2^*(\tau)`$, with $`E_2^* = E_2 - 3/(\pi\, \mathrm{Im}\,\tau)`$.

*Proof.* Katz's 8.0.9 at level 1 and $`F = 1`$, with $`P`$ as in 5.9.3, says that $`P(E, \omega)`$ is the value of his real-analytic Eisenstein series of weight 2. Behind it, $`P`$ is a ratio of de Rham pairings with a vector of the unit-root subspace (5.10.6), the real-analytic series is the same ratio with $`H^{0,1}`$ in its place, and on CM curves the two subspaces agree (8.0.13). The series is $`E_2`$ plus a constant over $`\mathrm{Im}\,\tau`$ (1.3.2, 1.2.13), and invariance under $`SL_2(\mathbb Z)`$ forces the constant to be $`-3/\pi`$. ∎

The text of 5.10.6 and 1.3.7 in the scan is illegible at the sign. The sign above is the one the numbers give: the lemma holds mod $`\mathfrak P^2`$ at 64 of 64 cases, computed from $`q`$-expansions alone, at CM points of discriminant $`-7`$ to $`-19`$.

**Corollary.** Let $`G`$ have weight $`w`$ and level $`N_0`$ prime to $`p`$. The polynomial in $`P`$, $`E_4`$, $`E_6`$ and the Serre derivatives of $`G`$ that gives $`\vartheta^\ell G`$ has $`q`$-expansion $`(q\,d/dq)^\ell G`$. At an ordinary CM test object with $`\omega_0 = \xi \cdot 2\pi i\, dz`$ its value is $`\xi^{-(w+2\ell)}\, \partial^\ell G(\tau)`$, since the same polynomial with $`E_2^*`$ for $`P`$ gives $`\partial^\ell G`$.

**The first line of (18).** Notation as in the proof of (5), with $`\Theta = \theta_3(2\tau)`$ and $`E^{(2)} = E_{pk,\chi}`$.

1. **Test object.** $`(E,\ \omega_0 = \theta_3(i)^2 \cdot 2\pi i\, dz,\ 1/(4p^2))`$ is defined over $`\mathcal O_{\mathfrak P}`$ for a field unramified over $`\mathbb Q(i)`$ at $`\mathfrak P`$, as the canonical subgroup is $`\mu_{p^2}`$ over $`\mathcal O^{\rm ur}_{\mathfrak P}`$. So $`\mathcal O/\mathfrak P^2 = \mathbb Z/p^2`$ with $`i \mapsto \tilde r`$. $`\Theta^2 = \pi_p^2`$ there, a unit, as $`\Theta^{24} = \Delta(2\tau)^5/(\Delta(\tau)^2\Delta(4\tau)^2)`$ and the isogenies have degree prime to $`p`$.
2. **True form.** $`H_1 = \Theta^{2pm-1}\, \theta\, E^{(2)}`$ has weight $`3pm`$ on $`\Gamma_1(4p^2)`$ and $`p`$-integral coefficients. $`E^{(2)} \equiv 1 \pmod{p^2}`$, since its Eisenstein constant has $`v_p = 2`$.
3. **$`p`$-adic form.** By Faà di Bruno, $`\Theta^{2pm-1} D^{pm}\Theta`$ is a polynomial in $`\Theta^2`$ and its derivatives with coefficients in $`\mathbb Z[\tfrac12]`$, so the corollary makes it a $`p`$-adic form $`H_2`$ of level 4. As $`(n/p) \equiv n^{2pm} \pmod{p^2}`$, $`\theta \equiv D^{pm}\Theta`$ and $`H_1 \equiv H_2 \pmod{p^2}`$.
4. **Comparison.** Lemma 1 and the corollary give $`\theta(\tau_p)\, E^{(2)}(\tau_p) \equiv \partial^{pm}\Theta(\tau_p) \pmod{\mathfrak P^2}`$, both divided by $`\theta_3(i)^{1 + p(p-1)}`$.
5. **Period.** $`E^{(2)}(\tau_p) \equiv \tilde E(\tau_p)^p \pmod{\mathfrak P^2}`$: both are powers of the same constant of the trivialization (5.10.1), and $`x \equiv y \pmod{\mathfrak P}`$ gives $`x^p \equiv y^p \pmod{\mathfrak P^2}`$.
6. **Assembly.** With the automorphy step at $`pm`$ and the $`p`$-th power of the period of (5), $`a_p \equiv -2 \cdot 2^{pm} \delta_p\, \pi_p^{-2m}\, T^{(pm)}_{\theta_3}(i)`$. $`2^{pm}\delta_p`$ is the $`p`$-th power of $`2^m\delta_p \equiv (-1)^{m/2} \pmod p`$, so it is $`(-1)^{m/2}`$ mod $`p^2`$. At $`\mathfrak P^2`$, $`\pi_p^{-2m} = \rho^{-(p-1)/2}`$. ∎

The only $`p`$-adic quantity that mod $`p`$ does not see is $`P_p^{1-p} = \pi_p^{-(p-1)/2}`$. That is why the factor is $`\rho^{-(p-1)/2}`$, tied to the weight $`k`$ of $`E^{(2)}`$.

The same proof gives the lines of (6) at $`\tau_p + \frac12`$, and of (11) and (12) over $`\mathbb Z[\omega]`$. In each, the constant mod $`p^2`$ is exactly the $`p`$-th power of the constant of the mod $`p`$ proof: the period enters through $`\tilde E^p`$, and the other factors are $`\pm 1`$, roots of unity with $`\zeta^p = \zeta`$ ($`p \equiv 1 \pmod 4`$, and mod 12 over $`\mathbb Z[\omega]`$), or the $`p`$-th powers of fixed numbers such as $`2^m`$. So its residue mod $`p^2`$ is the $`p`$-th power of its residue mod $`p`$, which is what (18) lists.


**(24) and (25).** The proof of their $`U`$ and $`W`$ congruences runs mod $`\mathfrak P^2`$ with index $`pm`$, as $`\varphi(k) = \varphi(k)^p \equiv k^{6pm} \pmod{\mathfrak P^2}`$, and with $`E_{p-1}^p \equiv 1 \pmod{p^2}`$ as the weight repair. Its value is $`E_{p-1}(\tau_p)^p`$, and step 4 gives $`E_{p-1}(\tau_p)^p \equiv \bigl(\pi_p^{2(p-1)}\theta_3(i)^{2(p-1)}\bigr)^p \pi_p^p \pmod{\mathfrak P^2}`$. The assembly leaves $`8U \equiv 2^{4pm}\, \pi_p^{-(p-1)}\, T^{(pm)}_{\theta_3}(i)\, T^{(3pm)}_{\theta_3}(i)`$ with $`2^{4pm} \equiv 1 \pmod{p^2}`$, and $`\pi_p^{-(p-1)} = \rho^{-(p-1)}`$ at $`\mathfrak P^2`$: the line of (18). $`W`$ is the same.

**(16).** With the proof of (16) above, the lines of (16) follow at tame level $`4n^2`$. Take $`G = \Theta\,\theta_n`$ of weight 1 in the corollary, with $`\Theta^2`$ as the unit. By Leibniz and Faà di Bruno, $`\Theta^{2M+1} D^{pm}\theta_n`$ is a polynomial in the derivatives of $`G`$ and $`\Theta^2`$ once $`M \ge pm`$, and $`\partial`$ obeys the same rules. ($`\theta_n^2`$ is no unit in general: $`\theta_n(\tau_N) = 0`$ when $`(A - 2B)_n = 0`$.) The assembly gives $`a_N \equiv \varepsilon\, \delta_p\, 2^{pm}\, \pi_p^{-(p-1)/2}\, \pi_n^{-p(p-1)}\, E^+_{pm}(n) \pmod{\mathfrak P^2}`$. Here $`\pi_n^{p(p-1)} \equiv 1`$, $`\pi_p^{-(p-1)/2} = \rho^{-(p-1)/2}`$, and $`\varepsilon\delta_p 2^{pm}`$ is the $`p`$-th power of $`\varepsilon\delta_p 2^m \equiv r^m \pi_n(r)^{2m}`$, which is $`\tilde r^{pm}\pi_n(\tilde r)^{2pm}`$ mod $`p^2`$.

The scripts in [proofs/lift](lift) check the inputs, output in [proofs_lift.txt](../results/proofs_lift.txt):

| Check | Cases | Holds | Control |
|---|---|---|---|
| Lemma 2 mod $`\mathfrak P^2`$, from $`q`$-expansions | 64, discriminants $`-7`$ to $`-19`$, $`p \le 43`$ | 64 | all five wrong variants fail at 54; at the other 10 one coincides with the model mod $`p^2`$ |
| corollary, $`\vartheta^\ell`$ against $`\xi^{-(w+2\ell)}\partial^\ell`$, $`\ell \le 5`$ | 232, at $`(1+i)/4`$ and $`i/2`$ | 232 | without the Frobenius term: passes only where $`\partial/\partial P`$ of the polynomial vanishes mod $`p`$ |
| $`q`$-expansion congruences of the model, $`p \le 19`$ | 24 | 24 | 0 |
| $`2^{pm}\delta_p \equiv (-1)^{m/2}`$ and the constant of (6) mod $`p^2`$, $`p \lt 700`$ | 28 and 59 | all | 0 |
| $`\Theta^{24} = \Delta(2\tau)^5/(\Delta(\tau)^2\Delta(4\tau)^2)`$ | | holds | $`\Delta(2\tau)^4`$ for the right side fails |
| $`\Gamma_p(\tfrac23)^3\rho`$ a root of unity mod $`p^2`$, $`7 \le p \lt 460`$ | 42 | 42 | $`\rho^{-1}`$, no $`\rho`$, $`\Gamma_p^2`$: 2 each, where $`\rho^{p-1} \equiv 1 \pmod{p^2}`$ |

[lift.txt](../results/lift.txt) checks each line of (18) end to end.
