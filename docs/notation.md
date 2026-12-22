# Notation

The laws are listed in the [README](../README.md#1-laws).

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
| $`\beta_n`$ | $`\prod_p \beta_p \prod_{p\lt q} (p/q)`$, with $`\beta_p \equiv \bigl(\tfrac{p-1}{2}\bigr)! \pmod{\pi_p}`$ and $`\beta_p = \pm i`$ |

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
| $`I(m),\ J(m),\ K(m)`$ | the numbers of solutions of $`m = x^2+y^2+36z^2`$, $`m = x^2+4y^2+9z^2`$ and $`m = x^2+9y^2+16z^2`$; $`J = J(p)`$ and $`K = K(p)`$ |
| $`J'(m),\ K'(m)`$ | the numbers of solutions of $`m = x^2+3y^2+6z^2`$ and $`m = x^2+2y^2+9z^2`$; $`J' = J'(p)`$ and $`K' = K'(p)`$ |
| $`E^{(d)}`$ | $`y^2 = x^3+d^3`$, for squarefree $`d`$ |

Taylor coefficients:

| Symbol | Meaning |
|---|---|
| $`\partial f`$ | $`\frac{1}{2\pi i} f' - \frac{k f}{4\pi \mathrm{Im}\tau}`$ on weight $`k`$; each step of $`\partial^m`$ raises the weight by 2 |
| $`T_f`$ | $`\partial^m f(z_0) / \bigl(f(z_0)\,\theta_3(z_0)^{4m}\bigr)`$, with $`m = (p-1)/4`$ unless stated, and $`z_0 = i`$, $`\sqrt{-3}`$ or $`\sqrt{-7}`$ |
| $`d(n)`$ | $`2^{7n}\, T_{\theta_3}(i)`$ at $`m = 2n`$: $`1, 1, -1, 51, 849, -26199, \ldots`$ (Romik, OEIS A317651) |
| $`d'(n)`$ | $`2^{7n}\, T_{\eta^3}(i)`$ at $`m = 2n`$, with $`\eta^3`$ as in $`u(m)`$: $`1, -1, -9, 69, 321, 160839, \ldots`$ |
| $`e(m)`$ | $`16^m\, T_{\theta_4}(i)`$: $`1, -1, -1, -3, 17, -9, 111, \ldots`$ |
| $`s(m)`$ | $`(32\sqrt{3})^m\, T_{\theta_3}(\sqrt{-3})`$: $`1, -1, 9, 39, 753, -5265, \ldots`$ |
| $`u(m)`$ | $`(32\sqrt{3})^m\, T_{\eta^3}(\sqrt{-3})`$, $`\eta^3 = \theta_2\theta_3\theta_4/2`$ of weight 3/2: $`1, 3, -15, 3, 513, -25245, \ldots`$ |
| $`v(m)`$ | $`(8\sqrt{-3})^m\, T_{\theta_3}(z_3)`$, $`z_3 = (1 + \sqrt{-3})/2`$: $`1, -1, -3, 3, -39, 135, 2133, \ldots`$ |
| $`g(m)`$ | $`(16\sqrt3)^m\, T_{\theta_2}(\sqrt{-3})`$: $`1, 1 + \sqrt3, 0, -12, 24 + 24\sqrt3, 0, 1728, \ldots`$; its conjugate $`\bar g(m)`$ is $`(16\sqrt3)^m\, T_{\theta_4}(\sqrt{-3})`$, and $`g(3k) = w(k)`$ |
| $`w(k)`$ | $`(16\sqrt{3})^{3k}\, T_{\theta_4}(\sqrt{-3})`$ at $`m = 3k`$: $`1, -12, 1728, 767232, \ldots`$ |
| $`E^+_m(n)`$ | $`-2\, \partial^m\theta(\tau_n) \big/ \bigl((i/\pi_n)_4\, \theta_3(i)\, P_n\, (2\theta_3(i)^4)^m\bigr)`$; by (3), $`E^+_0(n) = A-2B`$, and $`E^+_m(1) = -2\, T_{\theta_3}(i)`$ |
| $`E^-_m(n)`$ | the same for $`\theta(\tau_n + \frac12)`$, with $`(-2/\pi_n)_4`$ and $`\theta_4(i)`$; $`E^-_0(n) = C-2D`$ |
| $`r,\ \alpha(r)`$ | $`r^2 \equiv -1 \pmod p`$, either root; $`\alpha(r)`$ is $`\alpha \in \mathbb{Q}(i)`$ with $`i`$ replaced by $`r`$ |
| $`T^{(k)}_f`$ | $`T_f`$ with $`k`$ in place of $`m`$ |
| $`\tilde r,\ \rho`$ | $`\tilde r^2 \equiv -1 \pmod{p^2}`$, either root; $`\rho = \pi(\tilde r)`$ for the primary prime $`\pi`$ of norm $`p`$ with $`\pi(\tilde r) \not\equiv 0 \pmod p`$, the unit root of Frobenius mod $`p^2`$ |
| $`H`$ | $`E_{p-1}(i)/\theta_3(i)^{2(p-1)} \in \mathbb{Q}`$, with $`E_{p-1}`$ of constant term 1: $`\tfrac34`$ at $`p = 5`$, $`\tfrac{11907}{44224}`$ at 13. $`H \equiv (2/p)\, \rho \pmod p`$ |

$`16^m E^\pm_m(n)`$ is a Gaussian integer. For $`n = 17`$, $`16^m E^+_m = 8,\ 0,\ 43792 - 65280i,\ 0,\ 174297351136 + 425193323520i, \ldots`$

Zagier's recursion makes $`T_f`$ a rational polynomial in $`\theta_2^4/\theta_3^4`$ and $`E_2^*/\theta_3^4`$ at $`z_0`$. These are $`(\tfrac12, 0)`$ at $`i`$ and $`(\tfrac12 - \tfrac{\sqrt3}{4}, \tfrac{\sqrt3}{4})`$ at $`\sqrt{-3}`$.
