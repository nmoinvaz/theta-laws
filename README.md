# Theta values at CM points as square roots of L-values

Guo, Ye and Yin write the central L-value of the congruent number curves as $`|\theta|^2`$, for a theta sum $`\theta`$ at a CM point over $`\mathbb{Q}(i)`$. Rosu does the same for $`x^3+y^3=p`$ over $`\mathbb{Q}(\omega)`$. The laws below give $`\theta`$ itself, sign included, and add the twists of $`y^2=x^3+1`$. Each $`\theta`$ is:

- a theta constant at $`i`$ or $`\sqrt{-3}`$,
- times an integer: Tunnell's count, or $`\sqrt{Ш}`$,
- times a product of an elliptic function whose square is the prime.

Mod $`p`$, the integer is a Taylor coefficient of the same theta constant at the same CM point. For (5), (6), (11) and (12) this is proved on the theta side, through Katz's comparison at a canonical level structure of level $`p^2`$. At $`np`$ it is, mod $`p`$, a Taylor coefficient of the theta twisted by $`(\cdot/n)`$ at $`\tau_n`$. So Tunnell's counts at every $`n`$ follow by CRT. Mod $`p^2`$, it is the Taylor coefficient of index $`p(p-1)/4`$, scaled by a power of the unit root of Frobenius.

Over $`\mathbb{Q}(\sqrt{-7})`$, Rodriguez Villegas's square roots of the twisted L-values are, mod $`p`$, Rodriguez Villegas and Zagier's untwisted square roots. These are Taylor coefficients of the same theta at the same CM point.

Over $`\mathbb{Q}(\omega)`$, (19) writes $`L(1)`$ of $`y^2 = x^3 + 1`$ and $`y^2 = x^3 - 8`$, twisted by a ring class character of prime conductor, as $`|\theta|^2`$. Its proof matches each theta product to one lattice sum. (20) does the same for $`x^3 + y^3 = 1`$, with Rosu's theta for the characters trivial on the cube roots of unity and an odd theta for the odd ones. It covers the last case of (19). Both proofs match each theta product to one lattice sum, through a single theta series of the line.

With a sextic character, (20) gives the sextic twists $`y^2 = x^3 \mp 432p`$ and $`y^2 = x^3 \mp 432p^5`$. In (22) and (23), their Ш are squares of theta sums. Mod $`p`$, the square roots are RVZ's sequences: the first branch for even characters and the third for odd ones. The product of the two square roots needs no choice of root.

Over $`\mathbb{Q}(i)`$, (24) and (25) do the same with a quartic character in the theta of (3). The sums give $`Ш`$ of $`y^2 = x^3 \mp px`$ and $`y^2 = x^3 \mp p^3x`$, and mod $`p`$ their square roots are Taylor coefficients of $`\theta_3`$ and $`\theta_4`$ at $`i`$ of index $`(p-1)/8`$ and $`3(p-1)/8`$.

## 1. Laws

### Notation

| Symbol | Meaning |
|---|---|
| $`\varpi`$ | $`\Gamma(1/4)^2/(2\sqrt{2\pi}) = 2.62205\ldots`$ |
| $`\mathrm{sl}`$ | the lemniscatic sine: $`(\mathrm{sl}')^2 = 1-\mathrm{sl}^4`$, $`\mathrm{sl}(\varpi/2) = 1`$ |
| $`\theta_3,\ \theta_4`$ | $`\theta_3(z) = \sum_k e^{\pi i k^2 z}`$ and $`\theta_4(z) = \sum_k (-1)^k e^{\pi i k^2 z}`$, at $`z = i`$ or $`\sqrt{-3}`$ |
| $`\theta,\ \theta_0`$ | $`\theta(\tau) = \sum_k (k/n)\, e^{2\pi i k^2 \tau}`$ and $`\theta_0(\tau) = \sum_k e^{2\pi i k^2\tau}`$; all sums over $`k \in \mathbb{Z}`$ |

The congruent number curves, $`E_n: y^2 = x^3 - n^2x`$:

| Symbol | Meaning |
|---|---|
| $`n`$ | odd and squarefree, every prime $`\equiv 1 \pmod 4`$ |
| $`b,\ \tau_n`$ | $`b`$ even with $`b^2 \equiv -1 \pmod{n^2}`$; $`\tau_n = (b+i)/(2n^2)`$ |
| $`\pi_n`$ | the divisor of $`b-i`$ of norm $`n`$ with $`\pi_n \equiv 1 \pmod{2+2i}`$ |
| $`(z/\pi_n)_4`$ | the quartic residue symbol, multiplied over the primes of $`\pi_n`$ |
| $`A,\ B`$ | the numbers of solutions of $`n = 2x^2+y^2+8z^2`$ and $`n = 2x^2+y^2+32z^2`$; by Tunnell, $`L(E_n,1) \propto (A-2B)^2/\sqrt{n}`$ |
| $`C,\ D`$ | the same for $`4x^2+y^2+8z^2`$ and $`4x^2+y^2+32z^2`$; $`L(E_{2n},1) \propto (C-2D)^2/\sqrt{n}`$ |
| $`G_4(\pi_n)`$ | $`\sum_{r \bmod n} (r/\pi_n)_4\, e^{2\pi i r/n}`$ |
| $`\beta_n`$ | $`\prod_p \beta_p \prod_{p<q} (p/q)`$, with $`\beta_p \equiv \bigl(\tfrac{p-1}{2}\bigr)! \pmod{\pi_p}`$ and $`\beta_p = \pm i`$ |

The twists of $`y^2 = x^3+1`$:

| Symbol | Meaning |
|---|---|
| $`\omega,\ f,\ \kappa'`$ | $`\omega = e^{2\pi i/3}`$; $`f = -2\wp/\wp'`$ on $`\mathbb{Z}+\mathbb{Z}\omega`$; $`\kappa'^6 = -i\, 3^{9/2}\,\Gamma(1/3)^{18}/(2^{12}\pi^6)`$ |
| $`p,\ b,\ \tau`$ | $`p \equiv 1 \pmod{12}`$ prime; $`b`$ odd with $`b^2 \equiv -3 \pmod{4p^2}`$; $`\tau = (b+\sqrt{-3})/(2p^2)`$ |
| $`q,\ q^*`$ | the prime of $`\mathbb{Z}[\omega]`$ of norm $`p`$ with $`q \equiv 1 \pmod 3`$ and $`q^2 \mid (b-\sqrt{-3})/2`$; $`q^*`$ its associate $`\equiv 1 \pmod{2\sqrt{-3}}`$ |
| $`Q_q`$ | $`\prod_{k=1}^{(p-1)/2} \kappa' f(k/q)`$ |
| $`E^{(p)},\ E^{(-2p)}`$ | $`y^2 = x^3+p^3`$ and $`y^2 = x^3-8p^3`$ |
| $`c_2,\ Ш`$ | the Tamagawa number at 2 of $`E^{(p)}`$, which is 3 if $`p \equiv 1 \pmod 8`$ and 1 otherwise; the analytic order of Sha, which is its order by Burungale and Flach |
| $`(-12/p)_4`$ | $`(-12)^{(p-1)/4} \bmod p`$, which is $`\pm 1`$ |
| $`(2/q)_3`$ | $`\equiv 2^{(p-1)/3} \pmod q`$ |
| $`(2/\mathfrak{P})_{12}`$ | $`\equiv 2^{(p-1)/12}`$ at the prime $`\mathfrak{P} \mid q`$ of $`\mathbb{Z}[\zeta_{12}]`$ with $`\zeta_{12} \equiv -\beta\omega`$, where $`\beta \equiv \bigl(\tfrac{p-1}{2}\bigr)! \pmod p`$ |

Taylor coefficients:

| Symbol | Meaning |
|---|---|
| $`\partial f`$ | $`\frac{1}{2\pi i} f' - \frac{k f}{4\pi \mathrm{Im}\tau}`$ on weight $`k`$; each step of $`\partial^m`$ raises the weight by 2 |
| $`T_f`$ | $`\partial^m f(z_0) / \bigl(f(z_0)\,\theta_3(z_0)^{4m}\bigr)`$, with $`m = (p-1)/4`$ and $`z_0 = i`$ or $`\sqrt{-3}`$ |
| $`d(n)`$ | $`2^{7n}\, T_{\theta_3}(i)`$ at $`m = 2n`$: $`1, 1, -1, 51, 849, -26199, \ldots`$ (Romik, OEIS A317651) |
| $`e(m)`$ | $`16^m\, T_{\theta_4}(i)`$: $`1, -1, -1, -3, 17, -9, 111, \ldots`$ |
| $`s(m)`$ | $`(32\sqrt{3})^m\, T_{\theta_3}(\sqrt{-3})`$: $`1, -1, 9, 39, 753, -5265, \ldots`$ |
| $`w(k)`$ | $`(16\sqrt{3})^{3k}\, T_{\theta_4}(\sqrt{-3})`$ at $`m = 3k`$: $`1, -12, 1728, 767232, \ldots`$ |
| $`E^+_m(n)`$ | $`-2\, \partial^m\theta(\tau_n) \big/ \bigl((i/\pi_n)_4\, \theta_3(i)\, P_n\, (2\theta_3(i)^4)^m\bigr)`$; by (3), $`E^+_0(n) = A-2B`$, and $`E^+_m(1) = -2\, T_{\theta_3}(i)`$ |
| $`E^-_m(n)`$ | the same for $`\theta(\tau_n + \frac12)`$, with $`(-2/\pi_n)_4`$ and $`\theta_4(i)`$; $`E^-_0(n) = C-2D`$ |
| $`r,\ \alpha(r)`$ | $`r^2 \equiv -1 \pmod p`$, either root; $`\alpha(r)`$ is $`\alpha \in \mathbb{Q}(i)`$ with $`i`$ replaced by $`r`$ |
| $`T^{(k)}_f`$ | $`T_f`$ with $`k`$ in place of $`m`$ |
| $`\tilde r,\ \rho`$ | $`\tilde r^2 \equiv -1 \pmod{p^2}`$, either root; $`\rho = \pi(\tilde r)`$ for the primary prime $`\pi`$ of norm $`p`$ with $`\pi(\tilde r) \not\equiv 0 \pmod p`$, the unit root of Frobenius mod $`p^2`$ |
| $`H`$ | $`E_{p-1}(i)/\theta_3(i)^{2(p-1)} \in \mathbb{Q}`$, with $`E_{p-1}`$ of constant term 1: $`\tfrac34`$ at $`p = 5`$, $`\tfrac{11907}{44224}`$ at 13. $`H \equiv (2/p)\, \rho \pmod p`$ |

$`16^m E^\pm_m(n)`$ is a Gaussian integer. For $`n = 17`$, $`16^m E^+_m = 8,\ 0,\ 43792 - 65280i,\ 0,\ 174297351136 + 425193323520i, \ldots`$

Zagier's recursion makes $`T_f`$ a rational polynomial in $`\theta_2^4/\theta_3^4`$ and $`E_2^*/\theta_3^4`$ at $`z_0`$. These are $`(\tfrac12, 0)`$ at $`i`$ and $`(\tfrac12 - \tfrac{\sqrt3}{4}, \tfrac{\sqrt3}{4})`$ at $`\sqrt{-3}`$.

### The congruent number curves

```math
\begin{aligned}
\text{(1)}\quad & P_n = \prod_{a=1}^{(n-1)/2} \mathrm{sl}(a\varpi/\pi_n), \qquad P_n^2 = \pi_n \\[6pt]
\text{(2)}\quad & \theta_0(\tau_n) = \pi_n\, \theta_3(i) \\[6pt]
\text{(3)}\quad & \theta(\tau_n) = -(i/\pi_n)_4 \cdot \tfrac{\theta_3(i)}{2} \cdot (A-2B) \cdot P_n \\
& \theta(\tau_n + \tfrac12) = -(-2/\pi_n)_4 \cdot \tfrac{\theta_4(i)}{2} \cdot (C-2D) \cdot P_n \\[6pt]
\text{(4)}\quad & n^{1/4}\, \theta(\tau_n) = -\beta_n \cdot \tfrac{\theta_3(i)}{2} \cdot (A-2B) \cdot G_4(\pi_n) \\
& n^{1/4}\, \theta(\tau_n + \tfrac12) = -\beta_n\, (2i/\pi_n)_4 \cdot \tfrac{\theta_4(i)}{2} \cdot (C-2D) \cdot G_4(\pi_n) \\[6pt]
\text{(5)}\quad & A - 2B \equiv -2\,(-2)^{(p-1)/8}\, d\bigl(\tfrac{p-1}{8}\bigr) \equiv -2\,(-1)^{(p-1)/8}\, T_{\theta_3}(i) \pmod p, \qquad p \equiv 1 \pmod 8 \\[6pt]
\text{(6)}\quad & C - 2D \equiv -2 \cdot 2^{-(p-1)/4}\, e\bigl(\tfrac{p-1}{4}\bigr) \pmod p, \qquad p \equiv 1 \pmod 4 \\[6pt]
\text{(16)}\quad & (A - 2B)_{np} \equiv r^{m}\, \pi_n(r)^{2m}\, E^+_m(n)(r) \pmod p \\
& (C - 2D)_{np} \equiv 2^{-m}\, \pi_n(r)^{2m}\, E^-_m(n)(r) \pmod p, \qquad m = \tfrac{p-1}{4},\ p \nmid n
\end{aligned}
```

$`|A-2B|`$ and $`|C-2D|`$ are far below $`p/2`$, so (5) and (6) fix the sign. Example: at $`p = 17`$, $`d(2) = -1`$ and $`-2\,(-2)^2\,(-1) = 8 = A-2B`$.

- In (16), $`n`$ may be 1, a prime or composite, and both roots $`r`$ work. $`r^m`$, $`\pi_n(r)^{2m}`$ and $`2^{-m}`$ are the quartic symbol of $`i`$, the quadratic symbol of $`\pi_n`$ and the inverse quartic symbol of 2 at the prime $`(p, i - r)`$. At $`n = 1`$, (16) is (5) and (6).
- When $`A - 2B \ne 0`$ at $`n`$, (16) reads $`(A-2B)_{np} \equiv r^m\, \pi_n(r)^{2m}\, (A-2B)_n\, T_m(r)`$, with $`T_m`$ the Taylor coefficient of the twisted theta, normalized as $`T_f`$.
- Applied at each $`q \mid n`$ with base $`n/q`$, (16) gives $`A-2B`$ and $`C-2D`$ mod every prime of $`n`$, so CRT gives them exactly. Example: $`(A-2B)_{697} = -16`$ follows from $`E^+_{10}(17) \bmod 41`$ and $`E^+_4(41) \bmod 17`$.

### The twists of y² = x³ + 1

```math
\begin{aligned}
\text{(7)}\quad & Q_n = \prod_{k=1}^{(n-1)/2} \kappa' f(k/\pi_n), \qquad Q_n^2 = (-\sqrt{-3}/\pi_n)_2\, \pi_n \\
& Q_n = \prod_{p \mid n} Q_p \prod_{\{p, q\}} (\bar\pi_p/\pi_q)_2\, (-\sqrt{-3}/\pi_q)_2^{(p-1)/2} \\[6pt]
\text{(8)}\quad & \theta_0(\tau) = q^*\, \theta_4(\sqrt{-3}), \qquad \theta_0(\tau + \tfrac12) = (-2/p)\, q^*\, \theta_3(\sqrt{-3}) \\[6pt]
\text{(9)}\quad & L(E^{(p)}, 1) = \frac{\pi\, |\theta(\tau)|^2}{\sqrt{9 + 6\sqrt3}\; p} \\
& \theta(\tau)^2 = (-12/p)_4 \cdot 12\, c_2\, Ш \cdot \theta_4(\sqrt{-3})\, \theta_0(\tau) \\
& \theta(\tau) = 2\sqrt3\, \theta_4(\sqrt{-3}) \cdot (2/\mathfrak{P})_{12} \cdot M_p\, Q_q, \qquad M_p^2 = c_2\, Ш \\[6pt]
\text{(10)}\quad & L(E^{(-2p)}, 1) = \frac{\pi\, |\theta(\tau + \frac12)|^2}{12^{1/4}\, p} \\
& \theta(\tau + \tfrac12)^2 = (-12/p)_4 \cdot 4\, Ш \cdot \theta_3(\sqrt{-3})\, \theta_0(\tau + \tfrac12) \\
& \theta(\tau + \tfrac12) = 2\, \theta_3(\sqrt{-3}) \cdot (2/q)_3 \cdot M'_p\, Q_q, \qquad (M'_p)^2 = Ш \\[6pt]
\text{(11)}\quad & 6 M_p/\sqrt3 \equiv (-3)^{(p-1)/8}\, w\bigl(\tfrac{p-1}{12}\bigr) \pmod p, \qquad p \equiv 1 \pmod{24} \\
& 2i\, M_p \equiv (-3)^{(p-5)/8}\, w\bigl(\tfrac{p-1}{12}\bigr) \pmod p, \qquad p \equiv 13 \pmod{24}, \quad i \equiv \bigl(\tfrac{p-1}{2}\bigr)! \\[6pt]
\text{(12)}\quad & 2 M'_p \equiv (2/p)\, \bigl(-(2\omega + 1)\bigr)^{(p-1)/4}\, s\bigl(\tfrac{p-1}{4}\bigr) \pmod q \\[6pt]
\text{(19)}\quad & L(E \otimes \varphi, 1) = \frac{\pi\, |\theta_\varphi(\tau)|^2}{c_\varphi\, p}, \qquad c_\varphi = \sqrt{9 + 6\sqrt3} \ \text{ if } \varphi(w) = 1, \qquad c_\varphi = \sqrt{6\sqrt3 - 9} \ \text{ if } \varphi(w) = \omega \\
& \theta_r(\tau) + \omega^2\, \theta_{wr}(\tau) + \omega\, \theta_{w^2 r}(\tau) = 0, \qquad L(E \otimes \varphi, 1) = 0 \ \text{ if } \varphi(w) = \omega^2 \text{ and } \varphi(-1) = 1 \\
& L(E^{(-2)} \otimes \varphi, 1) = \frac{\pi\, |\theta_\varphi(\tau + \frac12)|^2}{12^{1/4}\, p}
\end{aligned}
```

- In (7), $`n`$ is squarefree with primes $`\equiv 1 \pmod 3`$, and $`\pi_n \equiv 1 \pmod 3`$ is a product of one prime over each. At a prime, $`\pi_p = -(a + b\omega)`$ with $`a \equiv 2`$ and $`b \equiv 0 \pmod 3`$. The second line takes each pair of primes of $`n`$ once, in either order.
- $`M_p/\sqrt{c_2}`$ and $`M'_p`$ are integers, the analogs of $`A-2B`$ and $`C-2D`$.
- In (19), $`p \equiv 1 \pmod 3`$ suffices. $`\varphi`$ is any nontrivial character of $`(\mathbb{Z}/p)^\times`$, and $`w \equiv \omega \pmod q`$. $`\theta_r(\tau) = \sum_{k \equiv r\ (p)} e^{2\pi i k^2 \tau}`$ and $`\theta_\varphi = \sum_r \varphi(r)\, \theta_r`$. $`E`$ is $`y^2 = x^3 + 1`$ and $`E^{(-2)}`$ is $`y^2 = x^3 - 8`$. $`L(E \otimes \varphi, s) = \sum_\beta \beta\, \varphi(\bar\beta/\beta \bmod q)\, N\beta^{-s}`$, over $`\beta \equiv 1 \pmod{2\sqrt{-3}}`$ prime to $`p`$. $`E^{(-2)} \otimes \varphi`$ multiplies each term by $`(-2/N\beta)`$.
- The second line makes $`\theta_\varphi(\tau) = 0`$ when $`\varphi(w) = \omega^2`$, and then $`L(E \otimes \varphi, 1)`$ vanishes too for even $`\varphi`$, but not for odd ones. (20) gives those. For odd $`\varphi`$ both sides of the first and third lines vanish. For $`\varphi = (\cdot/p)`$ and $`p \equiv 1 \pmod{12}`$, they are the first lines of (9) and (10).
- In terms of $`T`$, (11) reads $`2\sqrt3\, M_p \equiv (3/i)^{(p-1)/4}\, T_{\theta_4}(\sqrt{-3})`$ at either $`\sqrt3`$. (12) reads $`2 M'_p \equiv (3/2i)^{(p-1)/4}\, T_{\theta_3}(\sqrt{-3})`$ with $`\sqrt3 \equiv -i(2\omega+1) \pmod q`$.

### Sums of two cubes

Let $`p \equiv 1 \pmod 9`$ be prime and $`\pi_1 = -(a + b\omega)`$ primary of norm $`p`$. Rosu's sum $`R_p = \sum_r (r/\bar\pi_1)_3\, \theta_r/\theta_0`$ gives $`L(1)`$ of $`x^3 + y^3 = p`$. $`g = \sum_k (k/\bar\pi_1)_3\, e^{2\pi i k/p}`$ is the cubic Gauss sum. $`B_k`$ is Rodriguez Villegas and Zagier's sequence (OEIS A206309).

```math
\begin{aligned}
\text{(13)}\quad & S_p = |R_p|^2 / (27\, p^{2/3}) \text{ is a square, and } S_p = 0 \text{ when } p = n^3 - (n-1)^3 \\[6pt]
\text{(14)}\quad & R_p\, p^{2/3} / g^2 = 3\sqrt{-3}\; \omega^{(a+1)/3}\, t_p, \qquad t_p \in \mathbb{Z}, \quad t_p^2 = S_p \\[6pt]
\text{(15)}\quad & t_p \equiv (2\omega + 1)^{(p-10)/3}\, \bigl(\tfrac{p-1}{3}\bigr)!\; B_{(p-1)/9} \pmod{\bar\pi_1} \\[6pt]
\text{(21)}\quad & S'_p = |R'_p|^2 / (27\, p^{1/3}), \qquad R'_p\, p^{1/3} / g = 3\sqrt{-3}\; \omega^{-(a+1)/3}\, t'_p, \qquad t'_p \in \mathbb{Z}, \quad t'^2_p = S'_p \\
& \varepsilon\, t'_p \equiv -(2\omega + 1)^{(p-19)/6}\, B_{(p-1)/18} \big/ \bigl(\tfrac{p-1}{3}\bigr)! \pmod{\bar\pi_1}
\end{aligned}
```

$`g^2`$ replaces Rosu's $`\pi^{2/3}`$, and $`\omega^{(a+1)/3}`$ replaces her chosen cube root of unity. $`S_p < p/2`$, so (15) fixes the sign of $`t_p`$.

- In (21), $`R'_p = \sum_r (r/\pi_1)_3\, \theta_r/\theta_0`$ takes the conjugate character, and $`S'_p`$ is the analytic order of Ш of $`x^3 + y^3 = p^2`$. $`t'_p`$ is RVZ's integer $`R_{\mathcal{A}}`$ at an ideal of norm $`p^2`$ (their Remark 2).
- $`\varepsilon = \pm 1`$ with $`\varepsilon\, \pi_1 \equiv \omega^k`$ or $`\omega^k (1 + 2\omega) \pmod 4`$ for some $`k`$.
- (15) uses $`L_{(2p+1)/3} = B_{(p-1)/9}^2`$ and (21) uses $`L_{(p+2)/3} = B_{(p-1)/18}^2`$, in RVZ's notation $`L_k`$ for $`L(\psi^{2k-1}, k)`$.

### Ring class twists of x³ + y³ = 1

Let $`p \equiv 1 \pmod 3`$ be prime, with $`\pi_1`$ as above and $`w_1 \equiv \omega \pmod{\pi_1}`$. Let $`b'`$ be odd with $`b' \equiv 0 \pmod 3`$ and $`b' \equiv 2w_2 + 1 \pmod{p^2}`$, where $`w_2 \equiv \omega \pmod{\pi_1^2}`$, and $`\tau_R = (-b' + \sqrt{-3})/2`$. These are Rosu's CM point and theta:

```math
\theta_r = \sum_n (-1)^n\, e^{\pi i (n + r/p - 1/6)^2 \tau_R} \ \ (r \equiv 1 \bmod 6), \qquad \vartheta_r = \sum_n (-1)^n\, e^{\pi i (n + r/p + 1/2)^2\, 3\tau_R} \ \ (r \text{ odd}).
```

```math
\begin{aligned}
\text{(20)}\quad & L(F \otimes \varphi, 1) = \frac{2\pi\, |\theta_\varphi|^2}{9 \cdot 3^{1/4}\, p} \ \text{ if } \varphi(w_1) = 1 \\
& L(F \otimes \varphi, 1) = \frac{\pi\, |\vartheta_\varphi|^2}{c_\varphi\, p} \ \text{ for odd } \varphi, \qquad c_\varphi = 2 \cdot 3^{3/4} \ \text{ if } \varphi(w_1) = 1, \qquad c_\varphi = 3^{3/4} \ \text{ if } \varphi(w_1) = \omega \\
& \vartheta_r + \omega^2\, \vartheta_{w_1 r} + \omega\, \vartheta_{w_1^2 r} = 0, \qquad L(F \otimes \varphi, 1) = 0 \ \text{ if } \varphi(w_1) = \omega^2
\end{aligned}
```

- $`F`$ is $`x^3 + y^3 = 1`$, of conductor 27. $`\varphi`$ is any nontrivial character of $`(\mathbb{Z}/p)^\times`$, and $`L(F \otimes \varphi, s) = \sum_\beta \beta\, \varphi(\beta/\bar\beta \bmod \pi_1)\, N\beta^{-s}`$, over $`\beta \equiv 1 \pmod 3`$ prime to $`p`$. $`\theta_\varphi = \sum_{k \bmod p} \varphi(k)\, \theta_{r(k)}`$ with $`r(k) \equiv k \pmod p`$, and $`\vartheta_\varphi`$ the same.
- For the two cubic $`\varphi`$, the coefficients prime to $`3p`$ are those of $`x^3 + y^3 = p`$ and $`x^3 + y^3 = p^2`$. At $`p \equiv 1 \pmod 9`$ both have $`\varphi(w_1) = 1`$, and the first line is Rosu's formula behind (13). At $`p \equiv 4, 7 \pmod 9`$ they have $`\varphi(w_1) = \omega`$ and $`\omega^2`$ and are even, so both L-values are 0.
- $`\vartheta_{-r} = -\vartheta_r`$, so $`\vartheta_\varphi = 0`$ for even $`\varphi`$. For even $`\varphi`$ with $`\varphi(w_1) = \omega`$, $`L(F \otimes \varphi, 1) = 0`$ as well.
- With $`q = \bar\pi_1`$ in (19), $`\varphi(w) = \varphi(w_1)^2`$ and $`L(E \otimes \varphi, s) = (1 + 2 \cdot 4^{-s})\, L(F \otimes \varphi, s)`$ at $`\varphi(w) = \omega^2`$. So the odd $`\varphi`$ there have $`L(E \otimes \varphi, 1) = 3^{1/4}\, \pi\, |\vartheta_\varphi|^2/(2p)`$.

### Sextic twists of x³ + y³ = 1

Let $`p \equiv 1 \pmod{18}`$ be prime, with $`\pi_1`$, $`w_1`$, $`\theta_r`$, $`\vartheta_r`$ and $`r(k)`$ as in (20), and $`\theta_0`$ as in (13). Let $`\varphi = (\cdot/\pi_1)_6`$ be the sextic residue symbol, and

```math
R_\varphi = \sum_{k \bmod p} \varphi(k)\, \frac{\theta_{r(k)}}{\theta_0}, \qquad V_\varphi = \sum_{k \bmod p} \varphi(k)\, \frac{\vartheta_{r(k)}}{\theta_0}.
```

```math
\begin{aligned}
\text{(22)}\quad & S = \frac{|R_\varphi|^2}{9\, p^{1/6}}, \quad S' = \frac{|R_{\bar\varphi}|^2}{9\, p^{5/6}}, \qquad R_\varphi^6 = \varepsilon\, 3^6 S^3\, \bar\pi_1, \quad R_{\bar\varphi}^6 = \varepsilon\, 3^6 S'^3\, \bar\pi_1^5 \\
& T = \frac{R_\varphi R_{\bar\varphi}}{9\, \bar\pi_1} \in \mathbb{Z}, \qquad T^2 = S S', \qquad 9T \equiv B_{(p-1)/36}\, B_{5(p-1)/36} \pmod p \\
& S \equiv (-3)^{(p-25)/12}\, \Bigl(\tfrac{((p-1)/3)!}{((p-1)/6)!}\Bigr)^4 B_{(p-1)/36}^2, \qquad S' \equiv (-3)^{(5p-29)/12}\, \Bigl(\tfrac{((p-1)/6)!}{((p-1)/3)!}\Bigr)^4 B_{5(p-1)/36}^2 \pmod p \\[6pt]
\text{(23)}\quad & S = \frac{|V_\varphi|^2}{4\, p^{1/6}}, \quad S' = \frac{|V_{\bar\varphi}|^2}{4\, p^{5/6}}, \qquad V_\varphi^6 = \sigma\, 4^3 S^3\, \bar\pi_1, \quad V_{\bar\varphi}^6 = \sigma\, 4^3 S'^3\, \bar\pi_1^5 \\
& T = \frac{V_\varphi V_{\bar\varphi}}{4\, \bar\pi_1} \in \mathbb{Z}, \qquad T^2 = S S', \qquad T \equiv \sigma\, (-3)^{(p-7)/4}\, c_{(p-7)/12}\, c_{(5p-11)/12} \pmod p \\
& S \equiv (-3)^{(p-19)/12}\, \Bigl(\tfrac{((p-1)/3)!}{((p-1)/6)!}\Bigr)^4 c_{(p-7)/12}^2, \qquad S' \equiv (-3)^{(5p-23)/12}\, \Bigl(\tfrac{((p-1)/6)!}{((p-1)/3)!}\Bigr)^4 c_{(5p-11)/12}^2 \pmod p
\end{aligned}
```

- (22) holds at $`p \equiv 1 \pmod{36}`$, where $`\varphi`$ is even, and (23) at $`p \equiv 19 \pmod{36}`$, where it is odd. In both, $`\varphi(w_1) = 1`$, so (20) gives the L-values.
- $`S`$ and $`S'`$ are squares and the analytic orders of Ш of $`y^2 = x^3 - 432p^5`$ and $`y^2 = x^3 - 432p`$ in (22), and of $`y^2 = x^3 + 432p^5`$ and $`y^2 = x^3 + 432p`$ in (23). These are the quadratic twists of $`x^3 + y^3 = p`$ and $`p^2`$ by $`p^* = \pm p \equiv 1 \pmod 4`$.
- In (22), $`\varepsilon \equiv (-3)^{(p-1)/4} \pmod p`$. In (23), $`b' \equiv 9 \pmod{36}`$, and $`\sigma = \pm 1`$ with $`-\sigma\pi_1 \equiv \omega^k`$ or $`\omega^k (1 + 2\omega) \pmod 4`$, the $`-\varepsilon`$ of (21). $`R_\varphi`$ alone is $`3\sqrt S`$ times a sixth root of $`\pm\bar\pi_1`$, so its sign needs a choice of root. $`T`$ needs none, and the second lines give it mod $`p`$, sign included.
- $`b'`$ is fixed mod $`6p^2`$. Moving it by $`6p^2`$ moves $`\tau_R`$ by $`-3p^2`$. In the expansions in the proof of (20), $`m^2 \equiv 1 \pmod{24}`$ for $`\theta_r`$ and $`m^2 \equiv 1 \pmod 8`$ for $`\vartheta_r`$, so each $`\theta_r`$ turns by $`e^{-\pi i/12}`$ and each $`\vartheta_r`$ by $`e^{-9\pi i/4}`$. $`R_\varphi`$ is unchanged, but $`V_\varphi`$ turns by $`e^{-\pi i/6}`$: the sign of $`V_\varphi^6`$ flips and $`T`$ in (23) turns by $`e^{-\pi i/3}`$. $`b' \equiv 9 \pmod{36}`$ picks one of the six choices.
- $`c_n`$ is $`c_n(0)`$ of RVZ's third branch: $`c_0 = t`$, $`c_1 = 1 + t^3`$ and $`c_{n+1} = (1 - 8t^3)\, c_n' + (16n + 9)\, t^2 c_n - 4n(2n+1)\, t\, c_{n-1}`$ (their Theorem 3, with $`c_{3n+1}(0)^2 = L_{6n+4}`$). This reading of their recursion reproduces their table. The Taylor indices are $`(p-1)/12`$ and $`5(p-1)/12`$ in (22), and $`(p-7)/12`$ and $`(5p-11)/12`$ in (23).
- Rosu treats $`y^2 = x^3 + 16D^2\alpha^3`$ over $`\mathbb{Q}(\omega)`$ with $`(D, 6\alpha) = 1`$. Over $`\mathbb{Q}(\omega)`$ these curves are $`y^2 = x^3 \pm 16p`$, which needs $`p \mid D`$ and $`p \mid \alpha`$.

### Quartic twists of y² = x³ − x

Let $`p \equiv 1 \pmod 8`$ be prime, with $`b`$, $`\tau_p`$ and $`\pi = \pi_p`$ as for the congruent number curves, $`\varphi = (\cdot/\pi)_4`$ and $`m = (p-1)/8`$. Let

```math
\vartheta_\varphi(\tau) = \sum_{k \in \mathbb{Z}} \varphi(k)\, e^{2\pi i k^2 \tau}, \qquad (2/p)_4 \equiv 2^{(p-1)/4} \pmod p.
```

```math
\begin{aligned}
\text{(24)}\quad & S = \frac{|\vartheta_\varphi(\tau_p)|^2}{8\, \theta_3(i)^2\, p^{3/4}}, \quad S' = \frac{|\vartheta_{\bar\varphi}(\tau_p)|^2}{8\, \theta_3(i)^2\, p^{1/4}}, \qquad \vartheta_\varphi(\tau_p)^4 = -2^6\, \theta_3(i)^4\, S^2\, \pi^3, \quad \vartheta_{\bar\varphi}(\tau_p)^4 = -2^6\, \theta_3(i)^4\, S'^2\, \pi \\
& U = \frac{\vartheta_\varphi(\tau_p)\, \vartheta_{\bar\varphi}(\tau_p)}{8\, \theta_3(i)^2\, \pi} \in \mathbb{Z}, \qquad U^2 = S S', \qquad 8U \equiv T^{(m)}_{\theta_3}(i)\, T^{(3m)}_{\theta_3}(i) \pmod p \\
& 8S \equiv (2/p)_4 \Bigl(\tfrac{m!}{(3m)!}\Bigr)^2 T^{(3m)}_{\theta_3}(i)^2, \qquad 8S' \equiv (2/p)_4 \Bigl(\tfrac{(3m)!}{m!}\Bigr)^2 T^{(m)}_{\theta_3}(i)^2 \pmod p \\[6pt]
\text{(25)}\quad & S^+ = \frac{|\vartheta_\varphi(\tau_p + \frac12)|^2}{2\, \theta_4(i)^2\, p^{3/4}}, \quad S'^+ = \frac{|\vartheta_{\bar\varphi}(\tau_p + \frac12)|^2}{2\, \theta_4(i)^2\, p^{1/4}}, \qquad \vartheta_\varphi(\tau_p + \tfrac12)^4 = -2^2\, \theta_4(i)^4\, S^{+2}\, \pi^3, \quad \vartheta_{\bar\varphi}(\tau_p + \tfrac12)^4 = -2^2\, \theta_4(i)^4\, S'^{+2}\, \pi \\
& W = \frac{\vartheta_\varphi(\tau_p + \frac12)\, \vartheta_{\bar\varphi}(\tau_p + \frac12)}{2\, \theta_4(i)^2\, \pi} \in \mathbb{Z}, \qquad W^2 = S^+ S'^+, \qquad 2W \equiv T^{(m)}_{\theta_4}(i)\, T^{(3m)}_{\theta_4}(i) \pmod p \\
& 2S^+ \equiv (2/p)_4 \Bigl(\tfrac{m!}{(3m)!}\Bigr)^2 T^{(3m)}_{\theta_4}(i)^2, \qquad 2S'^+ \equiv (2/p)_4 \Bigl(\tfrac{(3m)!}{m!}\Bigr)^2 T^{(m)}_{\theta_4}(i)^2 \pmod p
\end{aligned}
```

- $`S`$, $`S'`$, $`S^+`$ and $`S'^+`$ are squares and the analytic orders of Ш of $`y^2 = x^3 - px`$, $`y^2 = x^3 - p^3x`$, $`y^2 = x^3 + px`$ and $`y^2 = x^3 + p^3x`$.
- With $`\varphi^2 = (\cdot/p)`$ in its place, $`\vartheta`$ is the $`\theta`$ of (3) at $`n = p`$, and the index $`2m = (p-1)/4`$ of (5) and (6) sits between $`m`$ and $`3m`$.
- In Romik's $`d`$ and in $`e`$: $`8U \equiv (2/p)_4\, d\bigl(\tfrac{p-1}{16}\bigr)\, d\bigl(\tfrac{3(p-1)}{16}\bigr)`$ and $`2W \equiv e\bigl(\tfrac{p-1}{8}\bigr)\, e\bigl(\tfrac{3(p-1)}{8}\bigr) \pmod p`$. Example: at $`p = 17`$, $`e(2)\, e(6) = -111 \equiv 8`$, and $`W = 4`$ with $`S^+ = S'^+ = 4`$.
- At $`p \equiv 9 \pmod{16}`$, every term of (24) is 0: $`m`$ is odd, and the Taylor coefficients of $`\theta_3`$ at $`i`$ of odd index vanish.
- $`U`$ and $`W`$ need no choice of fourth root, so their congruences fix their signs.
- Ônishi proves, under BSD, that the order of Ш of $`y^2 = x^3 + \lambda x`$ over $`\mathbb{Q}(i)`$, for a Gaussian prime $`\lambda`$ of norm $`\ell \equiv 13 \pmod{16}`$, is the square of a Hurwitz-type number mod $`\ell`$. (24) and (25) are over $`\mathbb{Q}`$, at $`p \equiv 1 \pmod 8`$, and give the square root with its sign through theta Taylor coefficients.

### Q(√−7)

$`\psi`$ is the grössencharacter of $`\mathbb{Q}(\sqrt{-7})`$ with $`\psi((\alpha)) = (a/7)\, \alpha`$ for $`\alpha = (a + b\sqrt{-7})/2`$. $`L(\psi, s)`$ is the L-function of $`y^2 + xy = x^3 - x^2 - 2x - 1`$. Rodriguez Villegas and Zagier (RVZ) proved

```math
L(\psi^{2k-1}, k) = \frac{2\, (2\pi/\sqrt7)^k\, \Omega^{2k-1}}{(k-1)!}\, B(k)^2, \qquad \Omega = \frac{\Gamma(\tfrac17)\, \Gamma(\tfrac27)\, \Gamma(\tfrac47)}{4\pi^2},
```

with $`B(2m+1) = \tfrac12, 1, -1, -3, 7, -315, -609, \ldots`$ from their recursion. For $`p \equiv 1 \pmod 4`$ and each quartic character $`\chi`$ mod $`p`$, Rodriguez Villegas's formula gives an integer $`B(1, p)`$:

```math
B(1, p) = \frac{\sum_n \chi(n^2+7)\, \theta_{1/2}\bigl(\tfrac{n + \sqrt{-7}}{2p}\bigr) + \sqrt p\, \theta_{1/2}(p z_7)}{S(\chi)\, G(\chi)\, \theta_{1/2}(z_7)}, \qquad n \equiv 1 \ (\mathrm{mod}\ 16), \quad 0 < n < 16p.
```

Here $`\theta_{1/2}(z) = \sum_{n \ge 1 \text{ odd}} e^{\pi i n^2 z/4}`$, $`z_7 = (1 + \sqrt{-7})/2`$, $`G(\chi)`$ is the Gauss sum, and $`S(\chi) = 2,\ 1-i,\ 2i,\ 1+i`$ as $`\chi(7) = 1,\ i,\ -1,\ -i`$. RVZ found no weight 3/2 form with these coefficients. Let $`\chi(k) \equiv k^m \pmod p`$ once $`i \mapsto r`$. Then:

```math
\text{(17)}\quad (-2)^m\, S(\chi)(r)\, B(1, p) \equiv 2\, B(2m+1) \pmod p, \qquad m = \tfrac{p-1}{4}
```

- $`B(1, p)`$ is the square root of the twist: $`L(\psi \otimes (\cdot/p), 1) = \tfrac{3 + (p/7)}{2} \cdot \tfrac{2\pi}{\sqrt7} \cdot \tfrac{\Omega}{\sqrt p} \cdot B(1, p)^2`$, checked with PARI.
- RVZ (§7) get $`B(2m+1)`$ from $`\partial^m \theta_{1/2}(z_7)`$: $`B(2m+1) = 2^{m-1}\, 7^m\, T^{(7)}_m`$, where $`T^{(7)}_m = \partial^m\theta_{1/2}(z_7) / \bigl(\theta_{1/2}(z_7)\, \Omega^{2m}\bigr)`$. So (17) reads $`S(\chi)(r)\, B(1, p) \equiv (-7)^m\, T^{(7)}_m`$, the analog of (5).
- (17) holds at split and inert $`p`$ alike, for both $`\chi`$. $`|B(1, p)| \le 7`$ below 1,000, so (17) fixes $`B(1, p)`$.

### Lifts to p²

Let $`\rho`$ be the unit root of Frobenius at $`p`$, mod $`p^2`$:

- over $`\mathbb{Z}[i]`$, $`\rho = \pi(\tilde r)`$ as in the notation;
- over $`\mathbb{Z}[\omega]`$, $`\rho = a + b\tilde\omega`$ for $`a + b\omega`$ of norm $`p`$, with $`\tilde\omega = (-1 + \tilde s\, \tilde i)/2`$ from the lifts $`\tilde s`$ of $`\sqrt3`$ and $`\tilde i`$ of $`i`$ in use, and $`a + b\tilde\omega \not\equiv 0 \pmod p`$; every associate gives the same $`\rho^{(p-1)/2}`$;
- over $`\mathbb{Q}(\sqrt{-7})`$, $`\rho_7 = (a/7)(a + b\tilde s)/2`$ with $`a^2 + 7b^2 = 4p`$ and $`\tilde s^2 \equiv -7 \pmod{p^2}`$, signed so that $`\rho_7 \not\equiv 0 \pmod p`$. This is $`\psi`$ of the prime of norm $`p`$.

In (5), (6), (11), (12), (16) and (17), replace $`m`$ by $`pm`$ in every exponent and index, lift every root mod $`p`$ to a root mod $`p^2`$, and multiply the Taylor side by $`\rho^{-(p-1)/2}`$. Each law then holds mod $`p^2`$. (15) and (21) lift with two more changes, in their lines below:

```math
\begin{aligned}
\text{(18)}\quad & A - 2B \equiv -2\, (-1)^{(p-1)/8}\, \rho^{-(p-1)/2}\, T^{(pm)}_{\theta_3}(i), \qquad C - 2D \equiv -2 \cdot 8^{pm}\, \rho^{-(p-1)/2}\, T^{(pm)}_{\theta_4}(i) \\
& 2\sqrt3\, M_p \equiv (3/i)^{pm}\, \rho^{-(p-1)/2}\, T^{(pm)}_{\theta_4}(\sqrt{-3}), \qquad 2 M'_p \equiv (3/2i)^{pm}\, \rho^{-(p-1)/2}\, T^{(pm)}_{\theta_3}(\sqrt{-3}) \\
& (A - 2B)_{np} \equiv \tilde r^{pm}\, \pi_n(\tilde r)^{2pm}\, E^+_{pm}(n)(\tilde r)\, \rho^{-(p-1)/2}, \qquad (C - 2D)_{np} \equiv 2^{-pm}\, \pi_n(\tilde r)^{2pm}\, E^-_{pm}(n)(\tilde r)\, \rho^{-(p-1)/2} \\
& (-2)^{pm}\, S(\chi)(\tilde r)\, B(1, p) \equiv 2\, \rho_7^{-(p-1)/2}\, B(2pm+1), \qquad (-7/p) = 1 \\
& t_p \equiv -\Gamma_p(\tfrac23)\, (2\tilde\omega + 1)^{(p(p-1)-9)/3}\, B_{p(p-1)/9}\, \rho^{2(p-1)^2/3} \pmod{\bar\pi_1^2} \\
& \varepsilon\, t'_p \equiv -(2\tilde\omega + 1)^{(p(p-1)-18)/6}\, B_{p(p-1)/18}\, \rho^{(p-1)^2/3} \big/ \bigl(-\Gamma_p(\tfrac23)\bigr) \pmod{\bar\pi_1^2} \\
& 9T \equiv \rho^{-(p-1)}\, B_{p(p-1)/36}\, B_{5p(p-1)/36} \\
& 8U \equiv \rho^{-(p-1)}\, T^{(pm)}_{\theta_3}(i)\, T^{(3pm)}_{\theta_3}(i), \qquad 2W \equiv \rho^{-(p-1)}\, T^{(pm)}_{\theta_4}(i)\, T^{(3pm)}_{\theta_4}(i), \qquad m = \tfrac{p-1}{8}
\end{aligned}
```

- As $`(k/p) \equiv k^{p(p-1)/2} \pmod{p^2}`$, each twisted theta is $`D^{pm}`$ of the untwisted one mod $`p^2`$, hence the index $`pm`$.
- Powers such as $`8^{pm}`$ and $`(3/i)^{pm}`$ are the roots of unity mod $`p^2`$ that reduce to $`8^m`$ and $`(3/i)^m`$. $`\rho^{(p-1)/2} \equiv \pm 1 \pmod p`$, so mod $`p^2`$ only its $`p`$-adic part is new.
- Katz's $`E_{p-1}(i)`$ agrees with $`\rho`$ only mod $`p`$: with $`(2/p)\, H`$ for $`\rho`$, the first line fails.
- At inert $`p`$ below 200, $`p`$ divides $`B(2pm+1)`$, and the $`B(1, p)`$ line has no analog.
- In the (15) and (21) lines, $`m = (p-1)/9`$ and $`(p-1)/18`$, $`\tilde\omega`$ lifts $`\omega \bmod \bar\pi_1`$, and $`\rho = \pi_1(\tilde\omega)`$. The factorial $`\bigl(\tfrac{p-1}{3}\bigr)!`$ becomes $`-\Gamma_p(\tfrac23)`$, Morita's $`p`$-adic Gamma function. Mod $`p^2`$ that is $`-(-1)^N \prod j`$ over $`0 < j < N`$ prime to $`p`$, where $`3N \equiv 2 \pmod{p^2}`$ and $`0 < N < p^2`$.
- Mod $`p^2`$, $`\rho^{2(p-1)^2/3}`$ is $`(\rho^{p-1})^{-2/3}`$ and $`\rho^{(p-1)^2/3}`$ is $`(\rho^{p-1})^{-1/3}`$. The theta laws carry $`(\rho^{p-1})^{-1/2}`$, times a sign.
- Each line carries $`(\rho^{p-1})^{-2k/(p-1)}`$, where $`k`$ is the index of its Taylor coefficient. That index is $`(p-1)/4`$ in the theta laws. $`B_n = a_{3n}(0)`$ is the $`3n`$-th Taylor coefficient of $`\eta`$ at $`\omega`$ (RVZ, Theorems 3 and 4), so the index is $`(p-1)/3`$ in (15) and $`(p-1)/6`$ in (21). The rule gave $`-\tfrac13`$ for (21) before it was checked.
- The products of (22), (24) and (25) have two Taylor indices, $`\tfrac{p-1}{12}`$ and $`\tfrac{5(p-1)}{12}`$, or $`\tfrac{p-1}{8}`$ and $`\tfrac{3(p-1)}{8}`$. Their exponents add to $`-1`$, and the rule gave $`\rho^{-(p-1)}`$ for all three before they were checked. The factorials of their factors cancel, so no $`\Gamma_p`$ enters. In (22), $`\rho = \pi_1(\tilde\omega)`$; in (24) and (25), $`\rho = \pi(\tilde r)`$ as for the theta laws.
- $`\Gamma_p(\tfrac23)`$ carries $`(\rho^{p-1})^{1/3}`$: its $`p`$-adic logarithm is $`-\tfrac13`$ that of $`\rho`$ at all 19 primes $`p \equiv 1 \pmod{18}`$ below 640. With the Teichmüller lift $`\bigl(\tfrac{p-1}{3}\bigr)!^{\,p}`$ in place of $`-\Gamma_p(\tfrac23)`$, the exponents become $`-\tfrac13`$ in (15) and $`-\tfrac23`$ in (21).

### Status

Each script checks its laws against a control, a nearby variant that must fail. `./run.sh` reruns all of them into `results/`; it needs only [uv](https://docs.astral.sh/uv/). Claude (Anthropic) wrote the code, the derivations and this text as an agent on the author's machine. No expert has reviewed them.

| Law | Status | Holds at, all of | Control holds at |
|---|---|---|---|
| (1) | proved | 211 primes < 3,000; 172 composite $`(n, b)`$ < 1,300 | $`\bar\pi_n`$ for $`\pi_n`$: 0 |
| (2) | proved | same | $`\bar\pi_n`$ for $`\pi_n`$: 0 |
| (3) | proved up to sign, odd and even; $`\theta = 0`$ at $`n \equiv 5 \pmod 8`$ proved | odd: 85 primes, 36 composite; $`\theta = 0`$ at 126, 136; even: 184, 160 | $`\sqrt{\pi_n}`$, no symbol: 44/85, 24/36; even: 39/184 |
| (4) | $`\Leftrightarrow`$ (3) at primes | odd: 85, 36; even: 184, 160 | no $`\prod (p/q)`$: 16/36 |
| (5) | theta side proved | 155 primes < 6,000; zero 31; via $`\theta`$ 85 | no $`(-2)^{(p-1)/8}`$: 35/155 |
| (6) | theta side proved | 340 primes 13–6,000; zero 42; via $`\theta`$ 183 | $`(2/p)`$ for $`2^{-(p-1)/4}`$: 69/340 |
| (7) | proved | 384 primes < 6,000; 319 products | $`Q_n^2 = \pi_n`$: 186/384, 155/319; sign without $`(-\sqrt{-3}/\pi_q)_2`$: 224/319 |
| (8) | proved | 198 $`(p, b)`$ < 3,000; the multiplier at 1,150 $`q^*`$ | $`\bar q^*`$ for $`q^*`$: 0 |
| (9) | proved | $`L`$ at 198; square and root at 164 | no $`(-12/p)_4`$: 74/164; no $`(2/\mathfrak{P})_{12}`$: 22 |
| (10) | proved | $`L`$ at 198; square and root at 172 | no $`(-12/p)_4`$: 66/172 |
| (11) | proved | 82 primes < 3,000; zero 17 | no power of $`-3`$: 7/82 |
| (12) | proved | 172 $`(p, b)`$; zero 26 | $`\omega \bmod \bar q`$: 80/172 |
| (13) | proved, from Rosu, RVZ and Coates–Wiles | 127 primes < 6,000; $`S_p = 0`$ at all 15 $`n^3 - (n-1)^3`$; Ш by PARI at 47 < 2,000 | $`(r/\pi_1)_3`$: 12 |
| (14) | proved, citing Rosu | 78 | no $`\omega^{(a+1)/3}`$: 25/78 |
| (15) | up to sign by RVZ; sign checked | 78; zero 49 | $`\omega \bmod \pi_1`$: 0 |
| (21) | first line proved, citing Rosu | 127 primes < 6,000; Ш by PARI at 47 < 2,000; $`t'_p`$ and its sign at 115; zero 12 | $`(r/\bar\pi_1)_3`$ against PARI: 1/47; $`\omega^{(a+1)/3}`$: 35/115; no $`\varepsilon`$: 57/115 |
| (22) | checked | 57 primes < 6,000; Ш by PARI at 22 < 2,000; sixth powers 90; $`T`$ at 57, its congruence at 33; $`S, S'`$ mod $`p`$ at 90; zero 24 | curves swapped: 2/22; $`\pi_1`$ for $`\bar\pi_1`$: 0/90, 0/57; $`-B\,B`$: 0/33; ratio inverted: 0/90 |
| (23) | checked | 70 primes < 6,000; Ш by PARI at 25 < 2,000; sixth powers at 64; $`T`$ at 70, its congruence at 51; $`S, S'`$ mod $`p`$ at 115; zero 25 | curves swapped: 7/25; $`-\sigma`$: 0/64, 0/51; $`b' + 6p^2`$: 0/64, $`T`$ an integer 0/51; ratio inverted: 0/115 |
| (24) | checked | 186 primes < 6,000; Ш by PARI at 68 < 2,000; fourth powers at 120; $`U`$ at 186, its congruence at 30; $`S, S'`$ mod $`p`$ at 120; zero 252 | curves swapped: 0/30 where their Ш differ; $`\bar\pi`$ for $`\pi`$: 0/120, 0/186; $`-T\,T`$: 0/30; ratio inverted: 0/120 |
| (25) | checked | 186 primes < 6,000; Ш by PARI at 68 < 2,000; fourth powers at 300; $`W`$ at 186, its congruence at 123; $`S^+, S'^+`$ mod $`p`$ at 300; zero 72 | curves swapped: 0/49 where their Ш differ; $`\bar\pi`$ for $`\pi`$: 0/300, 0/186; $`-T\,T`$: 0/123; ratio inverted: 0/300 |
| (16) | checked | $`(p, r)`$ at 9 bases $`n \le 85`$, $`p \le 241`$: 128 for $`A-2B`$, 348 for $`C-2D`$; zero 284, 64. By CRT, both counts at all 210 $`n < 3{,}000`$ with two or more primes | no $`\pi_n(r)^{2m}`$: 61/128, 182/348; by CRT, 36 of the 126 nonzero |
| (17) | checked | both $`\chi`$ at the 80 primes $`p \equiv 1 \pmod 4`$ below 1,000: 60 split, 88 inert; zero 12. RVZ's table at 21; $`L`$ by PARI at 21 | $`B(2m-1)`$ for $`B(2m+1)`$: 0/148 |
| (18) | first line proved, given Katz at level $`4p^2`$ | each line at both lifts of its root: (5) 18 and (6) 48 at $`p < 300`$; (11) 14 and (12) 28 at $`p \equiv 1 \pmod{12}`$, $`p < 200`$; (16) 2 and 14 at bases 5, 13, 17 with $`p \le 29`$; (17) 32 at split $`p < 300`$; (15) 9 and (21) 16 at $`p \equiv 1 \pmod 9`$, $`p < 640`$; (22) 3 at $`p \equiv 1 \pmod{36}`$, $`p < 440`$; (24) 2 and (25) 10 at $`p \equiv 1 \pmod 8`$, $`p < 420`$. Zero, with $`p^2`$ dividing: 6, 10, 4, 8, 16, 4, 16, 10, 3, 3, 15, 7 | residue $`\pm 1`$ for $`\rho^{(p-1)/2}`$: 0, but 4/14 for (11), at $`p = 13, 181`$ where $`\rho^{p-1} \equiv 1 \pmod{p^2}`$; $`(2/p)\, H`$ for $`\rho`$: 0. No $`\rho`$ in (15): 1/9, at $`p = 181`$; $`\pm\bigl(\tfrac{p-1}{3}\bigr)!`$ for $`-\Gamma_p(\tfrac23)`$: 0. In (21), no $`\rho`$, and the exponents $`-\tfrac23`$ and $`-\tfrac12`$ for $`-\tfrac13`$: 0/16 each. In (22), (24) and (25), no $`\rho`$, and the exponents $`-\tfrac12`$ and $`+1`$ for $`-1`$: 0 each |
| (19) | proved; at odd $`\varphi`$ with $`\varphi(w) = \omega^2`$ through (20) | $`L`$ by PARI at all 197 characters of the primes < 62, the 68 with $`\varphi(w) = \omega^2`$ through $`\chi'`$, and at all 97 for $`E^{(-2)}`$ at those < 38; Hecke's sign $`i\,\tau(\varepsilon)/\sqrt{N\mathfrak{f}}`$ at all 197; each step of the proof at all 420 lines of the primes < 80 | $`\theta_{\bar\varphi}`$ for $`\theta_\varphi`$: 1/58, 0/44; $`-\eta`$ for $`\eta`$: 7/420; $`1/u`$ for $`u`$: 28/420; $`\omega \leftrightarrow \omega^2`$: 0/420; sign $`+\varphi(-1)`$ at $`\varphi(w) = \omega^2`$: 0/68 |
| (20) | proved | $`L`$ by PARI at all 197 characters of the primes < 62; Hecke's sign at all 197; the odd $`\varphi`$ of (19) with $`\varphi(w) = \omega^2`$: 34; the cubic $`\varphi`$ as $`x^3 + y^3 = p, p^2`$: 14; both identities, their closed forms, $`G_1 = 0`$ and the three-term relation at all 420 lines of the primes < 80; the Poisson phases at all 69,290 (line, $`\gamma`$); Hecke's tables, and the divisor sums to 2,000 | $`\bar\varphi`$ for $`\varphi`$: 0/54, 0/34, 0/34; opposite sign: 0/197; $`-u`$ for $`u`$: 0/420, 0/420; $`z + 1`$: 8/420, all at $`\lambda = 1`$; $`x_9 \equiv 2 \pmod 9`$: 15/420; other phase signs: 23,370/69,290, 36,326/69,290; $`\omega \leftrightarrow \omega^2`$: 0/420 |

"zero k": at all k cases where the integer is 0, $`p`$ divides the right side.

| Script | Laws | Output |
|---|---|---|
| [lemniscatic.py](laws/lemniscatic.py) | (1)–(4) | [lemniscatic.txt](results/lemniscatic.txt) |
| [phase.py](laws/phase.py) | the proof of (3) up to sign, with PARI | [phase.txt](results/phase.txt) |
| [lemniscatic_sign.py](laws/lemniscatic_sign.py) | (5), (6) | [lemniscatic_sign.txt](results/lemniscatic_sign.txt) |
| [hexagonal.py](laws/hexagonal.py) | (7)–(10), with PARI; the sign of $`Q_n`$ and the phases in (9), (10) | [hexagonal.txt](results/hexagonal.txt) |
| [hexagonal_sign.py](laws/hexagonal_sign.py) | (11), (12) | [hexagonal_sign.txt](results/hexagonal_sign.txt) |
| [cubic.py](laws/cubic.py) | (13)–(15) and (21), with PARI | [cubic.txt](results/cubic.txt) |
| [sextic.py](laws/sextic.py) | (22) and (23), with PARI | [sextic.txt](results/sextic.txt) |
| [quartic.py](laws/quartic.py) | (24) and (25), with PARI | [quartic.txt](results/quartic.txt) |
| [proofs/rosu](proofs/rosu) | each step of the proofs of (14) and of the first line of (21) | [proofs_rosu.txt](results/proofs_rosu.txt) |
| [proofs/katz](proofs/katz) | each step of the proofs of (5), (6), (11) and (12) on the theta side, and of the first line of (18) | [proofs_katz.txt](results/proofs_katz.txt) |
| [composite.py](laws/composite.py) | (16) | [composite.txt](results/composite.txt) |
| [lift.py](laws/lift.py) | (18) but its (17) line | [lift.txt](results/lift.txt) |
| [rvz7.py](laws/rvz7.py) | (17) and the last line of (18), with PARI | [rvz7.txt](results/rvz7.txt) |
| [ringclass.py](laws/ringclass.py) | (19), with PARI, and each step of its proof | [ringclass.txt](results/ringclass.txt) |
| [fermat.py](laws/fermat.py) | (20) and the last case of (19), with PARI, and each step of the proof of (20) | [fermat.txt](results/fermat.txt) |

Shared code: [common.py](laws/common.py), [square.py](laws/square.py) for $`\mathbb{Z}[i]`$, [hexagon.py](laws/hexagon.py) for $`\mathbb{Z}[\omega]`$, [taylor.py](laws/taylor.py) for $`T_f`$, mod $`p`$ and exactly, and [twisted.py](laws/twisted.py) for $`E^\pm_m(n)`$.

[lean/](lean) proves the finite arithmetic of the proof of (19) in core Lean 4, without Mathlib: the norms and parities of the Poisson step, its phase, the $`(-2/N\beta)`$ weights, the constants $`c_\varphi`$, the orbit sums, and Hecke's Fourier coefficients term by term up to $`M = 200`$. Hecke's limit and expansion and Poisson summation stay hypotheses. [ThetaLaws.lean](lean/ThetaLaws.lean) maps each theorem to its step. `cd lean && lake build` checks it, with no `sorry`.

## 2. Proofs

### Law (1)

Eisenstein's division formula: for primary $`\pi_n`$, $`\mathrm{sl}(\pi_n z) = \mathrm{sl}(z)\, F(\mathrm{sl}^4 z)/G(\mathrm{sl}^4 z)`$, where $`F`$ is monic of degree $`(n-1)/4`$ with $`F(0) = \pi_n`$. The zeros of $`F`$ are $`\mathrm{sl}(a\varpi/\pi_n)^4`$, with $`a`$ over a quarter system of the nonzero residues mod $`\pi_n`$. So

```math
\prod_a \bigl(-\mathrm{sl}(a\varpi/\pi_n)^4\bigr) = \pi_n.
```

Take every $`a \equiv 0 \pmod{1+i}`$. As $`\mathbb{Z}/n \cong \mathbb{Z}[i]/\pi_n`$, each $`k = 1, \ldots, n-1`$ is $`ua + \lambda\pi_n`$, with $`u`$ a unit and $`\lambda \equiv k \pmod{1+i}`$. Use $`\prod_u \mathrm{sl}(uz) = -\mathrm{sl}(z)^4`$ and $`\mathrm{sl}(z + \lambda\varpi) = (-1)^{\mathrm{Re}\lambda + \mathrm{Im}\lambda} \mathrm{sl}(z)`$:

```math
\prod_{k=1}^{n-1} \mathrm{sl}(k\varpi/\pi_n) = (-1)^{n(n-1)/2} \prod_a \bigl(-\mathrm{sl}(a\varpi/\pi_n)^4\bigr) = \pi_n.
```

Since $`\bar\pi_n \equiv 1 \pmod{1+i}`$, $`\mathrm{sl}((n-k)\varpi/\pi_n) = \mathrm{sl}(k\varpi/\pi_n)`$, so the left side is $`P_n^2`$. ∎

### Law (2)

Let $`\pi_n = x + yi`$, with $`x`$ odd and $`x + y \equiv 1 \pmod 4`$, and let $`s = \mathrm{sign}(x^2 - y^2)`$. Then $`\nu = (b+i)/\bar\pi_n^2`$ is a Gaussian integer with $`\nu \equiv i \pmod 2`$. The matrix

```math
\gamma = s \begin{pmatrix} \mathrm{Im}\nu & \tfrac12 \mathrm{Re}\nu \\ 2 \mathrm{Im}\pi_n^2 & \mathrm{Re}\pi_n^2 \end{pmatrix} \in \Gamma_0(4), \qquad c = 4sxy, \quad d = |x^2 - y^2|, \quad \det\gamma = \mathrm{Im}(\nu\, \bar\pi_n^2) = 1
```

maps $`i/2`$ to $`\tau_n`$, with $`c\tau + d = s\pi_n^2`$. So $`\theta_0(\tau_n) = j(\gamma)\, \theta_3(i)`$, with Shimura's multiplier $`j(\gamma) = (c/d)\, \varepsilon_d^{-1} \sqrt{s\pi_n^2}`$. By reciprocity:

- if $`|x| > |y|`$: $`d \equiv 1 \pmod 4`$, $`(c/d) = \mathrm{sign} x`$ and $`\sqrt{\pi_n^2} = \mathrm{sign}(x)\, \pi_n`$;
- if $`|x| < |y|`$: $`d \equiv 3 \pmod 4`$, $`\varepsilon_d = i`$, $`(c/d) = -\mathrm{sign} y`$ and $`\sqrt{-\pi_n^2} = -\mathrm{sign}(y)\, i\pi_n`$.

Both give $`j(\gamma) = \pi_n`$. ∎

### Law (3) vanishes at n ≡ 5 (mod 8)

$`\theta(\tau_n) = \sum_r (r/n)\, x_r`$ with $`x_r = \sum_{k \equiv r \ (n)} e^{\pi i k^2 (b+i)/n^2}`$. Jacobi's transformation at $`i`$ gives $`x_{br} = x_r`$. As $`(b/p) = (-1)^{(p-1)/4}`$, $`(b/n) = -1`$ exactly when $`n \equiv 5 \pmod 8`$, and then $`\theta(\tau_n) = -\theta(\tau_n) = 0`$. ∎

### Law (3) up to sign, odd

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

### Law (3) up to sign, even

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
- $`\theta_0(w) = (2/n)\, \pi_n\, \theta_4(i)`$. Conjugating the matrix $`\gamma`$ of (2) by $`\tau \mapsto \tau + \tfrac12`$ gives $`\gamma' \in \Gamma_0(4)`$ that maps $`\tfrac{1+i}{2}`$ to $`w`$, with $`d' = d - c/2`$ and the same $`c\tau + d`$. Shimura's $`(c/d')`$ is $`(c/d)`$ times $`-1`$ exactly when $`d' \equiv d + 4 \pmod 8`$, that is, when $`n \equiv 5 \pmod 8`$. Reciprocity gives the same when $`d' < 0`$, where $`c > 0`$.

With $`\chi(2) = (2/n)`$:

```math
\frac{\bar\theta(w)}{\theta(w)} = \frac{\chi(2f)}{\sqrt n} \cdot \frac{\bar\theta_0(w)}{\theta_4(i)} = (2/n)\, \frac{\bar\pi_n}{\sqrt n}, \qquad \theta(w)^2 = (2/n)\, \frac{\pi_n}{\sqrt n}\, |\theta(w)|^2.
```

Guo–Ye–Yin's $`L(E_{2n}, 1) = \pi |\theta(w)|^2/(2\sqrt2\, n)`$ and Tunnell's formula give $`|\theta(w)| = \tfrac{\theta_4(i)}{2}\, |C - 2D|\, n^{1/4}`$, which PARI confirms at the same 21 primes and 42 composite $`n`$. With (1) and $`(-2/\pi_n)_4^2 = (2/n)`$:

```math
\theta(\tau_n + \tfrac12)^2 = \Bigl((-2/\pi_n)_4\, \tfrac{\theta_4(i)}{2}\, (C - 2D)\, P_n\Bigr)^2.
```

So the even law of (3) holds up to sign. ∎

[phase.py](laws/phase.py) checks each step at all 77 pairs $`(n, b)`$ with $`n < 400`$.

### Laws (3) and (4) are equivalent at primes

Matthews proved

```math
G_4(\pi) = -\beta\, (2i/\pi)_4\, \zeta_8^{(p-1)/2}\, p^{1/4} \prod_{r=1}^{(p-1)/2} \mathrm{sl}\bigl((1-i) r\varpi/\pi\bigr).
```

Gauss's lemma, with $`(1-i)r \equiv c_r \pmod \pi`$ and $`|c_r| < p/2`$, turns his product into $`((1-i)/\pi)_2\, (2/p)\, P_p`$. With $`\beta^2 = -1`$, (4) $`\Leftrightarrow`$ (3) becomes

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

### Law (7) at primes

This is Matthews's appendix method, carried to $`E_3: Y^2 = 4X^3 - 1`$. Let $`X = \wp/\lambda^2`$ and $`Y = \wp'/\lambda^3`$ with $`\lambda^6 = g_3(\mathbb{Z} + \mathbb{Z}\omega)`$, so $`\kappa' f = (\kappa'/\lambda)(-2X/Y)`$. Let $`\varpi_1 = -\pi_1`$ and $`f_1 = \rho/\varpi_1`$, with $`\rho`$ a generator of the period lattice. Eisenstein's $`\prod_{r=1}^{p-1} X(rf_1) = \varpi_1^{-2}`$ (Matthews I, (3.6)) reduces (7) to

```math
\prod_{r=1}^{p-1} Y(rf_1) = (-1)^{(p-1)/6}\, (\sqrt{-3}/\varpi_1)_2\, (\sqrt{-3})^{3(p-1)/2}\, \varpi_1^{-3}.
```

1. $`Y`$ has no zeros or poles over a coset of the 2-torsion, so its product there is constant: $`-27`$, from $`4e^3 = 1`$.
2. $`Y(\varpi_1 u) = c \prod_r Y(u + rf_1)`$ gives $`\varpi_1^{-3} = c \prod_r Y(rf_1)`$. With step 1, $`c^4 = 27^{-(p-1)}`$, so $`c = (\sqrt{-3})^{-3(p-1)/2}\, \eta`$ with $`\eta^4 = 1`$.
3. By Lubin–Tate theory, $`\prod_r Y(rf_1) = \varpi_0^{-3}`$ times a factor $`\equiv 1 \pmod{\varpi_1}`$. Here $`\varpi_0 = (-1)^{(p-1)/6}\, \varpi_1`$ is the Frobenius of $`y^2 = x^3 - 16 \cong E_3`$.
4. By Euler's criterion, $`(\sqrt{-3})^{(p-1)/2} \equiv (\sqrt{-3}/\varpi_1)_2 \pmod{\varpi_1}`$, so $`\eta = (-1)^{(p-1)/6}\, (\sqrt{-3}/\varpi_1)_2`$.

Then $`\kappa'^6/\lambda^6 = -(\sqrt{-3})^9/2^6`$ gives $`Q_p^2 = (-\sqrt{-3}/\pi_1)_2\, \pi_1`$. ∎

### Law (7) at composite n

For $`\alpha \in \mathbb{Z}[\omega]`$ prime to 6, let $`\Pi_\alpha = \prod_t \kappa' f(t/\alpha)`$ over the nonzero residues $`t \bmod \alpha`$. Both $`Y(\alpha u)`$ and $`\prod_{t \bmod \alpha} Y(u + t/\alpha)`$ have simple zeros at $`\alpha^{-1}`$ of the nonzero 2-torsion and triple poles at $`\alpha^{-1}(0)`$. So $`Y(\alpha u) = c_\alpha \prod_t Y(u + t/\alpha)`$ for a constant $`c_\alpha`$. The same holds for $`X`$ with a constant $`c'_\alpha`$, as $`\alpha`$ permutes the two zeros of $`\wp`$, the nonzero $`(1-\omega)`$-torsion.

- Letting $`u \to 0`$ gives $`\alpha^{-3} = c_\alpha \prod_{t \ne 0} Y(t/\alpha)`$ and $`\alpha^{-2} = c'_\alpha \prod_{t \ne 0} X(t/\alpha)`$.
- Apply the formula for $`\alpha`$ at $`\beta u`$, then the one for $`\beta`$ at each $`u + r/(\alpha\beta)`$. As $`r + s\alpha`$ runs over the residues mod $`\alpha\beta`$, $`c_{\alpha\beta} = c_\alpha\, c_\beta^{N(\alpha)}`$, and the same holds for $`c'`$.

As $`\kappa' f = (\kappa'/\lambda)(-2X/Y)`$, the powers of $`\kappa'/\lambda`$ cancel and

```math
\frac{\Pi_{\alpha\beta}}{\alpha\beta} = \frac{\Pi_\alpha}{\alpha} \Bigl(\frac{\Pi_\beta}{\beta}\Bigr)^{N(\alpha)}.
```

Since $`f`$ is odd, $`\Pi_{\pi_n} = (-1)^{(n-1)/2}\, Q_n^2`$. At primes, (7) gives $`\Pi_{\pi_p} = (\sqrt{-3}/\pi_p)_2\, \pi_p`$, and $`N(\alpha)`$ is odd, so $`\Pi_{\pi_n} = (\sqrt{-3}/\pi_n)_2\, \pi_n`$. That is (7) at $`n`$. ∎

### The sign of Q_n

Let $`g = -2X/Y`$ and $`c = \kappa'/\lambda`$, so $`\kappa' f = c\, g`$, and let $`s_m = (-\sqrt{-3}/\pi_m)_2`$. For $`e \mid n`$ with $`e > 1`$, let $`V_e = \prod c\, g(k/\pi_e)`$ over $`1 \le k \le (e-1)/2`$ prime to $`e`$. So $`V_p = Q_p`$.

- **Split.** Group the $`k`$ in $`Q_n`$ by $`d = \gcd(k, n)`$ and let $`e = n/d`$. Then $`d k'/\pi_n = \bar\pi_d\, k'/\pi_e`$, and $`\bar\pi_d \bmod \pi_e`$ is an integer mod $`e`$. By Gauss's lemma it moves the half system of $`(\mathbb{Z}/e)^\times`$ to itself up to the sign $`a^{\varphi(e)/2}`$. That sign is $`(\bar\pi_d/\pi_e)_2`$ at a prime and 1 otherwise. So $`Q_n = \prod_p (\bar\pi_{n/p}/\pi_p)_2 \prod_{e \mid n,\, e > 1} V_e`$.
- **$`V_e = \pm 1`$ when $`e`$ has two or more primes.** The product of $`c\, g(t/\pi_d)`$ over all nonzero $`t \bmod \pi_d`$ is $`(\sqrt{-3}/\pi_d)_2\, \pi_d`$ by the proof above, multiplicative in $`d`$. Möbius inversion over $`d \mid e`$ makes the product over $`t`$ prime to $`e`$ equal 1. As $`g`$ is odd and $`\varphi(e)/2`$ is even, $`V_e^2 = 1`$.
- **Reduction.** Let $`p \mid e`$, $`m = e/p`$, and $`\mathfrak{P}`$ a prime over $`\pi_p`$. The Frobenius at $`\pi_p`$ is a unit times $`\pi_p`$, so $`E[\pi_p]`$ reduces to 0 mod $`\mathfrak{P}`$. Take $`y \in \mathbb{Z}`$ with $`y \pi_p \equiv 1 \pmod{\pi_m}`$. Then $`k/\pi_e - yk/\pi_m`$ lies in $`E[\pi_p]`$. The point $`yk/\pi_m`$ has order prime to $`6p`$, so $`Y`$ is a $`\mathfrak{P}`$-unit there and $`g(k/\pi_e) \equiv g(yk/\pi_m) \pmod{\mathfrak{P}}`$. $`c`$ is a $`\mathfrak{P}`$-unit, as $`c^6 = -(\sqrt{-3})^9/2^6`$.
- **Count.** Each $`u \in (\mathbb{Z}/m)^\times`$ is $`k \bmod m`$ for $`N(u)`$ of the $`k`$, with $`N(u) + N(-u) = p - 1`$. As $`g`$ is odd and $`\varphi(e) = (p-1)\varphi(m)`$, $`V_e \equiv (-1)^N\, V_m^{p-1} \pmod{\mathfrak{P}}`$: the sign by which $`y`$ moves the half system goes in the even power. Here $`N`$ counts the $`k`$ with $`k \bmod m > m/2`$. The $`k \le (e-1)/2`$ fill $`(p-1)/2`$ blocks of length $`m`$, then half a block below $`m/2`$. So $`N = (p-1)\varphi(m)/4 - \mu`$, where $`\mu`$ counts the $`j \le (m-1)/2`$ prime to $`m`$ with $`pj \bmod m > m/2`$. By Gauss's lemma, $`(-1)^\mu = p^{\varphi(m)/2} \bmod m`$.
- **Three or more primes.** Then $`4 \mid \varphi(m)`$, $`(-1)^\mu = 1`$ and $`V_m = \pm 1`$, so $`V_e \equiv 1`$. Both sides are $`\pm 1`$ and $`\mathfrak{P} \nmid 2`$, so $`V_e = 1`$.
- **Two primes.** At $`m = q`$, $`Q_q^{p-1} = (s_q \pi_q)^{(p-1)/2} \equiv (s_q \pi_q/\pi_p)_2`$ by Euler's criterion, and $`(-1)^\mu = (p/q)`$. So $`V_{pq} = (-1)^{(p-1)(q-1)/4}\, (p/q)\, (s_q \pi_q/\pi_p)_2`$.

As $`(\pi_q/\pi_p)_2\, (\bar\pi_q/\pi_p)_2 = (q/p)`$, quadratic reciprocity gives $`(\bar\pi_q/\pi_p)_2\, V_{pq} = s_q^{(p-1)/2}`$. Each pair $`\{p, q\}`$ of primes of $`n`$ meets $`(\bar\pi_q/\pi_p)_2\, (\bar\pi_p/\pi_q)_2`$ in the split, so

```math
Q_n = \prod_{p \mid n} Q_p \prod_{\{p, q\}} (\bar\pi_p/\pi_q)_2\, s_q^{(p-1)/2}.
```

Reducing at $`\pi_q`$ instead swaps $`p`$ and $`q`$ in each factor, so either order holds. ∎

### Law (8)

Let $`q^* = s + t\omega`$, with $`s`$ odd, $`t`$ even and $`s + t \equiv 1 \pmod 3`$. Let $`\tau_0 = (1 + \sqrt{-3})/2`$, so $`\theta_0(\tau_0) = \theta_4(\sqrt{-3})`$.

- $`\nu = (b + \sqrt{-3})/(2\bar q^{*2}) \in \mathbb{Z}[\omega]`$. Write $`\nu = \alpha\tau_0 + \delta`$ and $`q^{*2} = c\tau_0 + d`$. Then $`\alpha d - \delta c = 1`$, and $`\gamma = \left(\begin{smallmatrix} \alpha & \delta \\ c & d \end{smallmatrix}\right)`$ maps $`\tau_0`$ to $`\tau`$.
- $`c = t(2s - t) \equiv 0`$ and $`d = s(s - 2t) \equiv 1 \pmod 4`$, so $`\gamma \in \Gamma_0(4)`$ and $`\varepsilon_d = 1`$.
- Reciprocity gives $`(c/|d|) = \mathrm{sign}(s)`$. It uses $`2s - t \equiv -t \pmod s`$, $`2s - t \equiv 3t \pmod{s - 2t}`$ and $`s - 2t \equiv 1 \pmod 3`$.
- Let $`r = t/s`$. Shimura's sign applies exactly when $`r > 2`$, and $`\sqrt{q^{*2}} = \mathrm{sign}(2s - t)\, q^*`$. As $`\mathrm{sign}(s)\mathrm{sign}(2s - t) = \mathrm{sign}(2 - r)`$, the multiplier is $`q^*`$.

For $`\tau + \tfrac12`$, let $`q^* = a + t_1\sqrt{-3}`$ and $`z_1 = \sqrt{-3}/2`$, so $`\theta_0(z_1) = \theta_3(\sqrt{-3})`$. The matrix

```math
\gamma' = \begin{pmatrix} \alpha + c/2 & (\alpha + d)/2 + c/4 + \delta \\ c & d + c/2 \end{pmatrix} \in \Gamma_0(4)
```

maps $`z_1`$ to $`\tau + \tfrac12`$, with $`c = 4at_1`$ and $`d' = a^2 - 3t_1^2 \equiv 1 \pmod 4`$. Reciprocity gives $`(c/d') = \mathrm{sign}(a)\, (-2/p)`$, so the multiplier is $`(-2/p)\, q^*`$. ∎

### The phases in (9) and (10)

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

### The third lines of (9) and (10)

Two identities of roots of unity:

- $`(2/q)_3 = q/q^*`$. Both are cube roots of unity: $`q/q^*`$ is a unit $`\equiv 1 \pmod{\sqrt{-3}}`$. Cube roots of unity differ mod 2, and both are $`\equiv q \pmod 2`$: the first by cubic reciprocity, $`(2/q)_3 = (q/2)_3 \equiv q^{(4-1)/3}`$, and the second as $`q^* \equiv 1 \pmod 2`$.
- $`e = (2/\mathfrak{P})_{12}^2`$ is a sixth root of unity $`\equiv 2^{(p-1)/6} \pmod q`$. So $`e^3 = (2/p)`$ and $`e^2 = (2/q)_3`$, which give $`e = e^3 e^{-2} = (2/p)\, q^*/q`$. Also $`(-\sqrt{-3}/q)_2 \equiv (-3)^{(p-1)/4}`$. So $`e\, (-\sqrt{-3}/q)_2\, q/q^* = (-12/p)_4`$.

Let $`M_p = \theta(\tau)/\bigl(2\sqrt3\, \theta_4(\sqrt{-3})\, (2/\mathfrak{P})_{12}\, Q_q\bigr)`$ and $`M'_p = \theta(\tau + \frac12)/\bigl(2\, \theta_3(\sqrt{-3})\, (2/q)_3\, Q_q\bigr)`$. By (7), the phases above and the two identities,

```math
M_p^2 = \frac{|\theta(\tau)|^2}{12\sqrt p\, \theta_4(\sqrt{-3})^2}, \qquad (M'_p)^2 = \frac{|\theta(\tau + \frac12)|^2}{4\sqrt p\, \theta_3(\sqrt{-3})^2}.
```

For $`M'_p`$ it uses $`(2/q)_3^2\, q/q^* = 1`$ and $`(-2/p)(2/p) = 1`$. So $`M_p`$ and $`M'_p`$ are real. With the first lines, $`M_p^2 = c_2 Ш`$ and $`(M'_p)^2 = Ш`$.

Both curves have CM by $`\mathbb{Z}[\omega]`$. When $`L(1) \ne 0`$, Burungale and Flach (Corollary 2) prove the Birch and Swinnerton-Dyer formula for them, at every prime including 2 and 3. So Ш is the order of the Tate–Shafarevich group. The Cassels–Tate pairing makes that order a square. Hence $`M_p/\sqrt{c_2} = \pm\sqrt{Ш}`$ and $`M'_p = \pm\sqrt{Ш}`$ are integers. When $`L(1) = 0`$, both are 0. ∎

### Law (19)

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

### Law (20)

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

### Law (13)

Rosu's Proposition 4.11 is $`S_p = L(E_p, 1)/(c_{3p}\, \Omega_p)`$ for $`E_p: x^3 + y^3 = p`$, with $`c_{3p} = 9`$. This is the analytic order of Ш. PARI's $`L(E_p, 1)/\mathrm{ellbsd}(E_p)`$ agrees at the 47 primes below 2,000.

- Rosu's Theorem 1.2 makes $`9 S_p`$ the square of an integer. RVZ note that $`S_p`$ is an integer, so $`S_p`$ is a square.
- If $`p = n^3 - (n-1)^3`$, then $`(n, 1-n)`$ lies on $`E_p`$. The torsion of $`E_p(\mathbb{Q})`$ is trivial, so the point has infinite order, and Coates–Wiles give $`L(E_p, 1) = 0`$. ∎

### Laws (5), (6), (11) and (12) on the theta side

Let $`p \equiv 1 \pmod 4`$, $`m = (p-1)/4`$, $`k = 2m`$, $`\chi = (\cdot/p)`$, $`\Theta = \theta_0`$, and let $`\mathfrak P`$ be a prime over $`\bar\pi_p`$, where $`i \equiv -b`$. Put $`a_p = \theta(\tau_p) \big/ \bigl(-(i/\pi_p)_4\, \tfrac{\theta_3(i)}{2}\, P_p\bigr)`$, so $`a_p = \pm(A - 2B)`$ by (3).

1. **The level structure is canonical.** On $`E = \mathbb{C}/(\mathbb{Z} + \mathbb{Z}\tau_p)`$, $`\alpha = x + yi`$ kills $`1/p^2`$ exactly when $`x \equiv by \pmod{p^2}`$. So the annihilator is $`(b + i, p^2) = (\bar\pi_p^2)`$, and $`1/p^2`$ generates $`E[\bar\pi_p^2]`$. That is the canonical subgroup at $`\mathfrak P`$, and étale at the primes over $`\pi_p`$.
2. **Equal weights.** $`\theta \equiv D^m\Theta \pmod p`$ coefficientwise, as $`(n/p) \equiv n^{2m}`$. The weights differ by $`k`$. $`\tilde E = E_{k,\chi}`$ with constant term 1 has $`\tilde E \equiv 1 \pmod p`$, because the $`j = 0`$ term of $`B_{k,\chi} = \sum_j \binom kj B_j\, p^{j-1} S_{k-j}`$ gives $`v_p(B_{k,\chi}) = -1`$. So $`\theta\tilde E`$ and $`D^m\Theta`$ have equal weight and congruent $`q`$-expansions.
3. **Comparison.** Katz's $`q`$-expansion principle at level $`4p^2`$ (2.2.6, 2.5), evaluated at the test object of step 1, and Guerzhoy–Mertens–Rolen Prop. 3.2 at level 4 give $`\theta(\tau_p)\, \tilde E(\tau_p) \equiv \partial^m\Theta(\tau_p) \pmod{\mathfrak P}`$, both divided by $`\theta_3(i)^p`$.
4. **Automorphy.** The $`\gamma \in \Gamma_0(4)`$ of (2) gives $`\partial^m\Theta(\tau_p) = 2^m\, \pi_p^p\, \theta_3(i)^p\, T_{\theta_3}(i)`$.
5. **Period.** At a canonical $`\iota: \mu_p \to E`$ with $`\iota^*\omega = c\, dT/T`$, $`\tilde E = c^{-k}`$. Stickelberger, $`(\zeta_p - 1)^k \equiv -k!\sqrt p`$, and the 2-isogeny to the curve of $`\mathrm{sl}`$ give $`\tilde E(\tau_p) \equiv (-i)^m\, \pi_p^{p-1}\, \theta_3(i)^{p-1}\, P_p/\delta_p`$, with $`\delta_p = (-1)^m\bigl(\tfrac{1+r}{p}\bigr)`$.
6. With $`P_p^2 = \pi_p`$, $`a_p \equiv -2 \cdot 2^m \delta_p\, T_{\theta_3}(i)`$. At $`p \equiv 1 \pmod 8`$, $`\delta_p \equiv 2^m (-1)^{m/2}`$, so $`a_p \equiv -2\, (-1)^{(p-1)/8}\, T_{\theta_3}(i) \pmod p`$. ∎

The same steps at $`\tau_p + \frac12`$ give (6) for $`C - 2D`$ in place of $`A - 2B`$, at every $`p \equiv 1 \pmod 4`$. Over $`\mathbb{Z}[\omega]`$, with (8) for (2), they give (11) and (12), where $`M_p`$ and $`M'_p`$ are defined by the third lines of (9) and (10). There the proof forces $`i \equiv \bigl(\tfrac{p-1}{2}\bigr)!`$ in (11), and reduces the constants to $`(w/p) = (b/p)`$, which follows from $`4p = w^2 + 3t^2`$ and Jacobi reciprocity. The scripts in [proofs/katz](proofs/katz) check each step, output in [proofs_katz.txt](results/proofs_katz.txt). Each identity there has a control that fails. The matrix $`\gamma`$ and the Chowla–Selberg constant $`R^6 = -27i/1024`$ of the hexagonal case are computed directly. $`Q_p = \tilde E(\tau_p)\, (2\pi i)^k \prod_{a \le k} t(a/p)/\sqrt p`$ is a Gaussian rational with $`Q_p \equiv 1 \pmod{\mathfrak P}`$ at nine primes to 73, and $`\not\equiv 1`$ at the other prime.

So (5) holds as stated if and only if the sign in (3) is $`+`$ at $`p`$, and likewise for (6).

### The first line of (18), given Katz's comparison

The same argument with $`E_{pk,\chi} \equiv 1 \pmod{p^2}`$ and $`\theta \equiv D^{pm}\Theta \pmod{p^2}`$ gives the first line of (18), assuming Katz's comparison theorem 8.0.9 and the $`q`$-expansion principle mod $`p^2`$ for $`\Gamma_\infty(4p^2)^{\rm arith}`$ test objects. The period enters only as $`E_{pk,\chi}(\tau_p) \equiv \tilde E(\tau_p)^p \pmod{\mathfrak P^2}`$. Its $`p`$-th power keeps only the Teichmüller signs and $`P_p^{-(p-1)} = \pi_p^{-(p-1)/2}`$, and $`\pi_p`$ acts as $`\rho`$ at $`\mathfrak P^2`$. So the factor is $`\rho^{-(p-1)/2}`$, tied to the weight $`k`$ of the Eisenstein series that matches the weights. The other theta lines of (18) follow the same way.

### Law (14) and the first line of (21)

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
- If $`L(E', 1) \ne 0`$, Burungale–Flach (Cor. 2) prove the BSD formula for $`E'`$. Its torsion is trivial, as for every cube-free $`x^3 + y^3 = D`$ with $`D > 2`$. $`p^4`$ is a sixth power in $`\mathbb{Q}_2`$ and $`\mathbb{Q}_3`$, so $`c_2 = 1`$ and $`c_3 = 3`$ as for $`F`$. At $`p`$ the type is IV$`^*`$, and $`c_p = 3`$ as $`-432`$ is a square mod $`p`$. So $`S'_p`$ is the order of Ш, an integer.
- By Rosu's Proposition 5.6, $`R'^3_p \in \mathbb{Q}(\omega)`$. So the real number $`x' = R'_p\, p^{1/3}/(g\sqrt{-3}\,\omega^{-(a+1)/3})`$ has rational square $`9S'_p`$ and rational cube. It is rational, and $`t'_p = x'/3 \in \mathbb{Z}`$. ∎

- Rosu's text read with her $`\pi`$ as $`\bar\pi_1`$ fits every number. Her Lemma 4.13(ii) and (24) need $`\bar\chi(n_a)`$ for $`\chi(n_a)`$, as her Proposition 5.6 gives. Her Lemma 4.13(i) holds only after summing against $`\chi`$, and $`f_r`$ has period $`3p^2`$.
- Lemma 6.4 is checked at 47 primes, Proposition 5.6 at 517 samples, and each step of the chain with a failing control, by [proofs/rosu](proofs/rosu), output in [proofs_rosu.txt](results/proofs_rosu.txt). $`S'_p = L(E', 1)/(9\Omega_{p^2})`$ matches PARI at 47 primes, with Tamagawa product 9. The $`\theta_0`$ value holds at all 47, and $`L(E', 1)`$ is the value of (20) at $`(\cdot/\pi_1)_3`$ at all 43 nonzero, and at $`(\cdot/\bar\pi_1)_3`$ at none.

### Not proved

- (14) and the first line of (21) rest on Rosu's Lemma 6.4, Lemma 5.4 and Proposition 5.6. The first line of (18) rests on Katz's 8.0.9 at level $`4p^2`$.
- (5) and (6) need the sign in (3). (16), (17), the second line of (21), the rest of (18) and (22)–(25) are checked only.
- (15) holds up to sign by Rodriguez Villegas and Zagier (RVZ). They prove $`\sqrt{S_p} \equiv \pm(\sqrt{-3})^{(p-10)/3}\, \bigl(\tfrac{p-1}{3}\bigr)!\, B_{(p-1)/9} \pmod p`$ and $`S_p < p/2`$.

## 3. Open questions

**The sign in (3).** The theta side of (5) is proved, so at primes the sign in (3) is $`+`$ exactly when (5) holds for Tunnell's $`A - 2B`$. A proof needs the sign of the theta value against Tunnell's ternary forms directly.

- At $`np`$, the twisted theta equals $`D^m`$ of the theta twisted by $`(\cdot/n)`$ mod $`p`$, which is how (16) arises. The proof above has not been run there: its base point is $`\tau_n`$ in place of $`i`$, with $`E^\pm_m(n)`$ in place of $`T`$. $`\tau_{np}`$ and $`\tau_n`$ are Heegner points of discriminant $`-16`$ on $`\Gamma_0(4n^2)`$, and some $`\gamma \in \Gamma_0(4n^2)`$ maps one to the other with $`c\tau_n + d`$ a unit times $`\pi_p^2`$, checked at 18 pairs with $`n = 17`$.

The rest:
- **The sign of $`M_p`$.** No classical rule gives it. Factorial symbols, characters of 2 and 3, 1,594 ternary forms, and weight 3/2 forms of level 36 to 576 all fail. (11) gives the sign only mod $`p`$.
- **Mod p².** Every lift in (18) carries $`(\rho^{p-1})^{-2k/(p-1)}`$ for its Taylor index $`k`$. For the theta lines, the proof above derives it from the weight of the Eisenstein series that matches the weights, given Katz's 8.0.9 at level $`4p^2`$. Writing that theorem out for $`\Gamma_\infty(4p^2)^{\rm arith}`$ test objects would make the first line of (18) unconditional. The cubic lines, with $`\Gamma_p`$, are not covered.

## 4. Sources

- Guo, Ye, Yin. [arXiv:2505.13133](https://arxiv.org/abs/2505.13133), Theorems 1.1 and 6.3.
- Tunnell. [A classical Diophantine problem and modular forms of weight 3/2](https://geodesic.mathdoc.fr/item/IM_1983__72_143024). Invent. Math. 72 (1983) 323–334.
- Matthews. [Gauss sums and elliptic functions I](https://geodesic.mathdoc.fr/item/IM_1979__52_142647), Invent. Math. 52 (1979) 163–185; [II](https://geodesic.mathdoc.fr/item/IM_1979__54_142671), Invent. Math. 54 (1979) 23–52.
- Asai. [Elliptic Gauss sums and Hecke L-values at s = 1](https://arxiv.org/abs/0707.3711), (II.26).
- Shimura. On modular forms of half integral weight. Ann. of Math. 97 (1973) 440–481, [doi:10.2307/1970831](https://doi.org/10.2307/1970831).
- Zagier. [The 1-2-3 of modular forms](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-74119-0_1/fulltext.pdf), §5.2.
- Romik. [The Taylor coefficients of the Jacobi theta constant θ₃](https://arxiv.org/abs/1807.06130); [OEIS A317651](https://oeis.org/A317651).
- On $`d(n) \bmod p`$: Scherer, [arXiv:1904.04509](https://arxiv.org/abs/1904.04509); Guerzhoy, Mertens, Rolen, [arXiv:1904.09040](https://arxiv.org/abs/1904.09040); Krattenthaler, Müller, [arXiv:2304.11471](https://arxiv.org/abs/2304.11471). None ties it to Tunnell.
- Rosu. [arXiv:1711.03200](https://arxiv.org/abs/1711.03200), Proposition 4.11 and Theorem 1.2.
- Rosu. [L-series values of sextic twists for elliptic curves over Q(√−3)](https://arxiv.org/abs/2006.13097), Theorems 1.4 and 1.6.
- Ônishi. [Congruence relations connecting Tate-Shafarevich groups with Hurwitz numbers](https://www.jstage.jst.go.jp/article/iis/16/1/16_1_71/_article/-char/en), Interdiscip. Inform. Sci. 16 (2010), Corollary 2.16 and Proposition 3.9.
- [Cubic reciprocity](https://en.wikipedia.org/wiki/Cubic_reciprocity) (Wikipedia): $`(\alpha/\beta)_3 = (\beta/\alpha)_3`$ for primary $`\alpha, \beta`$.
- Coates, Wiles. [On the conjecture of Birch and Swinnerton-Dyer](https://geodesic.mathdoc.fr/item/IM_1977__39_142468). Invent. Math. 39 (1977) 223–251.
- Rodriguez Villegas, Zagier. [Which primes are sums of two cubes?](https://people.mpim-bonn.mpg.de/zagier/files/mpim/95-61/fulltext.pdf); [OEIS A206309](https://oeis.org/A206309).
- Rodriguez Villegas, Zagier. [Square roots of central values of Hecke L-series](https://people.mpim-bonn.mpg.de/zagier/files/mpim/92-68/fulltext.pdf), §§1, 7, 8.
- Datskovsky, Guerzhoy. p-adic interpolation of Taylor coefficients of modular forms. Math. Ann. 340 (2008) 465–476, Lemma 1.
- Peng. [Weber–Hecke L-functions for imaginary quadratic fields](https://math.mit.edu/~hao_peng/Hecke_L_Imaginary_Quadratic.pdf), Definition 0.1.3.1 and Theorem 0.1.3.4.
- Matsuda. [Differential equations involving cubic theta functions and Eisenstein series](https://arxiv.org/abs/1609.07481), (1.1) and (1.8), after Borwein, Borwein and Garvan.
- Burungale, Flach. [The conjecture of Birch and Swinnerton-Dyer for certain elliptic curves with complex multiplication](https://arxiv.org/abs/2206.09874), Corollary 2. Camb. J. Math. 12 (2024) 357–415.
- Katz. [p-adic interpolation of real analytic Eisenstein series](https://web.math.princeton.edu/~nmk/old/padicinterp.pdf). Ann. of Math. 104 (1976) 459–571.
