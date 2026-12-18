# Q(√−2)

Notation is on [notation.md](notation.md). What is proved, what is checked, the controls and the scripts are on [status2.md](status2.md).

Let $`n`$ be odd and squarefree with every prime $`p \mid n`$ split in $`\mathbb Q(\sqrt{-2})`$, so $`p \equiv 1`$ or $`3 \pmod 8`$, and let $`k_1`$ and $`k_3`$ count them. Let $`b^2 \equiv -2 \pmod{n^2}`$ and $`\lambda = x + y\sqrt{-2}`$ the divisor of $`b - \sqrt{-2}`$ of norm $`n`$, with the sign that makes $`x \equiv 1`$ or $`3 \pmod 8`$. Let $`\tau = (b + \sqrt{-2})/(2n^2)`$ and $`w = (b + \sqrt{-2})/n^2`$. With sums over $`k \in \mathbb Z`$,

```math
\theta(\tau) = \sum_k \Bigl(\frac kn\Bigr) e^{2\pi i k^2\tau}, \qquad \theta_2(w) = \sum_{k \text{ odd}} e^{\pi i k^2 w/4}, \qquad \Theta_n(w) = \sum_{k \text{ odd}} \Bigl(\frac{n}{|k|}\Bigr) e^{\pi i k^2 w/4}.
```

$`E`$ is $`y^2 = x^3 + 4x^2 + 2x`$, of conductor 256 with complex multiplication by $`\mathbb Z[\sqrt{-2}]`$, and $`E^{(d)}`$ is $`y^2 = x^3 + 4dx^2 + 2d^2x`$. $`Ш`$ is the analytic order of Ш of $`E^{(-n)}`$, and $`c_n = 4^{k_1} 2^{k_3}`$.

```math
\begin{aligned}
\text{(157)}\quad & \theta_0(\tau) = \lambda\, \theta_3(\sqrt{-2}), \quad \theta_0(\tau) = -i\chi_{-4}(xy)\, \lambda\, \theta_3(\sqrt{-2}) && b \text{ even}, \ n \equiv 1, 3 \pmod 8 \\
& \theta_0(\tau) = (-1)^{y/2}\, \lambda\, \theta_4(\sqrt{-2}), \quad \theta_0(\tau) = \lambda\, \theta_4(\sqrt{-2}) && b \text{ odd}, \ n \equiv 1, 3 \pmod 8 \\
& \theta_2(w) = \lambda\, \theta_2(\sqrt{-2}), \quad \theta_2(w) = i\chi_{-4}(xy)\, \lambda\, \theta_2(\sqrt{-2}) && b \equiv 0 \ (\mathrm{mod}\ 8), \ n \equiv 1, 3 \pmod 8 \\[6pt]
\text{(158)}\quad & L(E^{(-n)}, 1) = \frac{\pi\, |\vartheta_n|^2}{2^{3/4}\, n}, \qquad \vartheta_n^2 = \sigma_n\, c_n\, Ш\, \theta_4(\sqrt{-2})^2\, \lambda \\
& \vartheta_n = \theta(\tau), \ b \text{ odd}, \ \sigma_n = (-1)^{(n-1)/8} && n \equiv 1 \pmod 8 \\
& \vartheta_n = \Theta_n(w), \ b \equiv 0 \ (\mathrm{mod}\ 8), \ \sigma_n = -i\chi_{-4}(y) && n \equiv 3 \pmod 8 \\[6pt]
\text{(159)}\quad & T_n^2 = i\chi_{-4}(y)\, m_n^2\, \theta_4(\sqrt{-2})^6\, \lambda^3/4, \qquad |L(\varphi_n, 2)| = \frac{2^{7/4}\, \pi^2\, |T_n|^2}{n^3} && n \equiv 3 \pmod 8, \ b \text{ odd} \\
\text{(163)}\quad & T_n'^2 = \sigma_n\, 2 m_n^2\, \theta_4(\sqrt{-2})^6\, \lambda^3, \qquad |L(\varphi'_n, 2)| = \frac{\pi^2\, |T'_n|^2}{2^{1/4}\, n^3} && n \equiv 1 \pmod 8, \ b \equiv 0 \ (\mathrm{mod}\ 8) \\
\text{(164)}\quad & (\partial\vartheta_n)^2 = \sigma_n\, c_n\, m_n^2\, \theta_4(\sqrt{-2})^{10}\, \lambda^5/512, \qquad |L(\varphi''_n, 3)| = \frac{2^{21/4}\, \pi^3\, |\partial\vartheta_n|^2}{n^5} && \vartheta_n, \ b \text{ and } \sigma_n \text{ of (158)}
\end{aligned}
```

- (157) is the analogue of (2) and (8). The point $`\tau`$ has discriminant $`-8`$ at even $`b`$ and $`-32`$ at odd $`b`$.
- In (158), $`c_n`$ is the product of the Tamagawa numbers of $`E^{(-n)}`$ at the $`p \mid n`$: 4 at $`p \equiv 1`$ and 2 at $`p \equiv 3 \pmod 8`$. $`\theta_4(\sqrt{-2})^2 = 2\,|\eta(\sqrt{-2})|^2`$. So $`c_n\, Ш`$ is a square at $`n \equiv 1`$ and twice a square at $`n \equiv 3 \pmod 8`$, and $`\vartheta_n = 0`$ exactly where $`L(E^{(-n)}, 1) = 0`$.
- Without the choice of sign of $`\lambda`$, with $`\chi_8(x) = (2/|x|)`$: $`\theta(\tau)^2 = \chi_8(x)\, c_n\, Ш\, \theta_4(\sqrt{-2})\, \theta_0(\tau)`$ at $`n \equiv 1 \pmod 8`$, as in the second line of (9), and $`\Theta_n(w)^2 = -\chi_8(x)\, c_n\, Ш\, \theta_4(\sqrt{-2})^2\, \theta_2(w)/\theta_2(\sqrt{-2})`$ at $`n \equiv 3 \pmod 8`$.
- At primes $`p \equiv 1 \pmod 8`$, $`\sigma_p = (2/p)_4\, (-4/p)_8`$, the form in which it was found.
- $`E^{(d)}`$ and $`E^{(-2d)}`$ are 2-isogenous, and $`E^{(n)}`$ has root number $`-1`$ at all 362 $`n`$ below 3,000. So (158) gives every nonzero $`L(1)`$ among the twists of $`E`$ by $`\pm n`$ and $`\pm 2n`$.
- At $`n \equiv 3 \pmod 8`$, $`\theta = 0`$ as $`(\cdot/n)`$ is odd, and $`\vartheta_n`$ is Rodriguez Villegas's shape $`\sum_{k \text{ odd}} e^{\pi i k^2 w/4}`$ twisted by $`(n/\cdot)`$. At $`n \equiv 1 \pmod 8`$, $`\Theta_n(w)`$ and $`\theta(\tau)`$ at even $`b`$ are not square roots of $`L`$: there $`|\theta(\tau)|^2/(4\, \theta_3(\sqrt{-2})^2 \sqrt n)`$ lies in $`\mathbb Q(\sqrt2)`$ at the primes below 360, for example $`3 - 2\sqrt2`$ at $`n = 17`$, where $`L = 0`$.
- In (159), $`T_n = \sum_k k\, (k/n)\, e^{2\pi i k^2 \tau}`$ at odd $`b`$, of weight 3/2, and $`\varphi_n((\beta)) = \varepsilon_E \varepsilon_{-1}(\beta)\, (N\beta/n)\, \beta^3`$ with the characters of (77)–(80), of conductor $`(\sqrt{-2})^5 (n)`$ and weight 4. $`\varepsilon_E \varepsilon_{-1}`$ is the character of $`E^{(-1)}`$, so $`L(\varphi_n, s)`$ is the cube of its Hecke character twisted by $`(\cdot/n)`$. $`m_n`$ is an integer, odd at primes: $`1, 1, 11, 19, 3, 21, 1, 1, 11, 29, 35, \ldots`$ at $`p = 3, 11, 19, \ldots`$, and even at composite $`n`$. It is not $`\sqrt{Ш}`$. At $`n \equiv 1 \pmod 8`$, $`T_n = 0`$ and $`L(\varphi_n, 2) = 0`$ by its sign.
- (163) is (159) at $`n \equiv 1 \pmod 8`$. Its character $`\varphi'_n((\beta)) = \varepsilon_E \varepsilon_1(\beta)\, (N\beta/n)\, \beta^3`$, of conductor $`(\sqrt{-2})^5 (n)`$, is the only one of the eight $`\varepsilon(\beta)\, (N\beta/n)\, \beta^3`$ with root number $`+1`$ there. Its theta, $`T'_n(w) = \sum_{k \text{ odd}} k\, \chi_{-4}(k)\, (n/|k|)\, e^{\pi i k^2 w/4}`$, is the shape of $`\eta^3`$ twisted by $`(n/\cdot)`$, as $`\Theta_n`$ in (158) twists $`\theta_2`$. $`\sigma_n`$ is that of (158), and $`m_n`$ is an integer of either parity: $`2, 3, 13, 7, 12, 2, 15, 8, \ldots`$ at $`p = 17, 41, 73, \ldots`$, and 0 at $`p = 401`$, where $`L(\varphi'_p, 2) = 0`$.
- In (164), $`\partial = \frac{1}{2\pi i} \frac{d}{dw} - \frac{1}{8\pi\, \mathrm{Im}\, w}`$ is the Maass derivative of weight 1/2, with $`\theta(\tau)`$ read as a function of $`w = 2\tau`$. $`\varphi''_n((\beta)) = \varepsilon_E \varepsilon(\beta)\, (N\beta/n)\, \beta^5`$, of conductor $`(\sqrt{-2})^5 (n)`$, with $`\varepsilon = \varepsilon_{-1}`$ at $`n \equiv 1`$ and $`\varepsilon_1`$ at $`n \equiv 3 \pmod 8`$: the characters of $`E^{(-n)}`$ in (158), raised to the fifth power. At the primes below 140 it is the only one of the eight $`\varepsilon(\beta)\, (N\beta/p)\, \beta^5`$ with root number $`+1`$. $`m_n`$ is an integer: $`1, 9, 31, 89, 105, 17, 303, 87, \ldots`$ at $`p = 3, 11, 19, \ldots`$, odd at every $`p \equiv 3 \pmod 8`$ below 600, and $`24, 9, 95, 33, 74, 66, 39, 314, \ldots`$ at $`p = 17, 41, 73, \ldots`$.
- So the central values of weights 2, 4 and 6 come from $`\vartheta_n`$, from $`T_n`$ and $`T'_n`$ with the characters swapped, and from $`\partial\vartheta_n`$ with the characters of (158) again. Where $`L(E^{(-n)}, 1) = 0`$, $`\vartheta_n = 0`$ and $`\partial\vartheta_n`$ is the plain derivative.
- (157)–(159) came from asking for (2) and (3) at $`D = -8`$, which no published square-root formula covers. Rodriguez Villegas treats odd discriminants $`-d`$ with $`d \equiv 3 \pmod 4`$, Rodriguez Villegas and Yang need 2 split, and Guo, Ye and Yin call $`D = -4`$ the last case. The point of (158) was found among $`(b + \sqrt{-2})/(Mn^2)`$, $`M = 1, 2, 4, 8`$, with the characters $`(\cdot/n)\chi`$, $`\chi = 1, \chi_{-4}, \chi_8, \chi_{-8}`$, and $`\sigma_n`$ from the classes of $`\lambda`$ mod 8 and of $`n`$ mod 16.

## Division values

Let $`m = (n-1)/2`$ and let $`P`$ run over the $`m`$ classes of $`(E[\lambda] \setminus 0)/\pm`$, with $`E[\lambda]`$ cyclic of order $`n`$. The 2-torsion of $`E`$ is $`(0, 0)`$ and $`(e_{1,2}, 0)`$ with $`e_{1,2} = -2 \pm \sqrt2`$. With $`\varepsilon = 1 + \sqrt2`$, $`\zeta_{2^k} = e^{2\pi i/2^k}`$, $`\sigma_n`$ of (158), and positive real roots of 2 and $`\varepsilon`$,

```math
\begin{aligned}
\text{(160)}\quad & \lambda \prod_P x(P) = \sigma_n\, 2^{(n-1)/4} \\
\text{(161)}\quad & \lambda \prod_P \bigl(x(P) - e_1\bigr) = \chi_8(x)\, \zeta_8^{-xy}\, 2^m\, \varepsilon^{-\lceil (n-1)/4 \rceil} \\
\text{(162)}\quad & \lambda \prod_P \bigl(x(P) + \sqrt2\bigr) = s_n\, \zeta_{16}^{xy}\, 2^{5(n-1)/8}\, \varepsilon^{-\lceil (n-1)/4 \rceil/2}, \qquad s_n = (-1)^{(n-1)/8} \text{ at } n \equiv 1, \ s_n = 1 \text{ at } n \equiv 3 \pmod 8
\end{aligned}
```

- (160) is $`\lambda \prod_P x(P) = \pm(\sqrt{-2})^m`$, with sign $`(-1)^{(n-1)/8}`$ at $`n \equiv 1`$ and $`(b/n) = -\chi_{-4}(y)`$ at $`n \equiv 3 \pmod 8`$. So the phase of the theta square root in (158) is the sign of the product of the $`\lambda`$-division values: $`\vartheta_n^2 = c_n\, Ш\, \theta_4(\sqrt{-2})^2\, 2^{-(n-1)/4}\, \lambda^2 \prod_P x(P)`$.
- For either sign of $`\lambda`$, $`\lambda \prod_P x(P) = \chi_{-4}(n)\, \varepsilon(\lambda)\, (b/n)\, (\sqrt{-2})^m`$, where $`\psi(\lambda) = \varepsilon(\lambda)\lambda`$ is the Grössencharakter of $`E`$: $`\varepsilon(\lambda) = \chi_{-8}(x)\, (-1)^{y/2}`$ at $`y`$ even and $`-\chi_{-8}(x)`$ at $`y`$ odd.
- In (161), $`\prod_P (x(P) - e_2)`$ is the conjugate under $`\sqrt2 \mapsto -\sqrt2`$, which fixes $`\sqrt{-2}`$. The magnitudes in (160) and (161) come from $`x \circ \lambda`$ at the 2-torsion points; the sign and the eighth root of unity carry the content. At primes $`p \equiv 1 \pmod 8`$ the two give the quartic character of $`\varepsilon`$ mod $`p`$.
- The points with $`x = -\sqrt2`$ are the $`Q`$ with $`\sqrt{-2}\, Q = (e_1, 0)`$, so $`2Q = (0, 0)`$, and $`\prod_P (x(P) - \sqrt2)`$ is the conjugate of (162). At $`n \equiv 3 \pmod 8`$ the right side of (162) is $`\zeta_{16}^{xy}\, 2^{(5n-7)/8}\, \varepsilon^{-(n-3)/8} \sqrt{2 - \sqrt2}`$, in $`\mathbb Q(\zeta_8)`$ as $`xy`$ is odd.
- At primes $`p \equiv 1 \pmod 8`$, (160) and (162) give the octic character of $`8/\varepsilon`$: $`(8/\varepsilon)^{(p-1)/8} \equiv \zeta_8^{-xy/2}`$ modulo every prime $`\mathfrak P`$ of $`\mathbb Z[\zeta_8]`$ above $`\lambda`$, with $`\zeta_8 \equiv (\sqrt2 + \sqrt{-2})/2`$ and $`\sqrt{-2} \equiv -x/y`$. This needs no sign of $`\lambda`$, and its square is the quartic character of (161).
- The next level, $`Q`$ with $`\sqrt{-2}\, Q`$ of (162), has $`x(Q)`$ a root of $`x^4 + 8x^3 + 12x^2 + 16x + 4`$. There the products lie in a field of degree 8 with units of rank 3, and their arguments at $`n \equiv 3 \pmod 8`$ are not rational multiples of $`\pi`$.
- (160) and (161) came from asking whether the phase of (158) has an algebraic source, as Cassels and Matthews found for the cubic and quartic Gauss sums. (162) is the next step up the 2-power torsion.

## Sources

[Guo, Ye and Yin](https://arxiv.org/abs/2505.13133) write $`L(E_n, 1)`$ of the congruent number curves as $`|\theta|^2`$ at one CM point of $`\mathbb Q(i)`$, and note that the earlier formulas assume discriminants below $`-4`$ with the Heegner hypothesis at 2. [Rodriguez Villegas](https://frvillegas.github.io/pdf/frv-duke-square-root-2.pdf) covers $`\mathbb Q(\sqrt{-d})`$ with $`d \equiv 3 \pmod 4`$, and the characters $`\varepsilon(\alpha)\alpha^{2k-1}`$ of conductor $`(\sqrt{-d})`$ through the $`(k-1)`$st nonholomorphic derivative of a theta series, [Rodriguez Villegas and Yang](https://people.math.wisc.edu/~tonghaiyang/center.pdf) need every prime over $`2\mathfrak f`$ split, and [Pacetti](https://arxiv.org/abs/math/0309023) prime discriminants $`\equiv 1 \pmod 4`$. At $`D = -8`$, 2 ramifies. No source found gives (157)–(159), (163) or (164). [Matthews](https://geodesic.mathdoc.fr/item/IM_1979__52_142647) proved Cassels's product of division values for the cubic Gauss sum over $`\mathbb Q(\sqrt{-3})`$, and [Asai](https://arxiv.org/abs/0707.3711) restates it with the quartic case over $`\mathbb Q(i)`$; no source found gives (160) or (161) over $`\mathbb Q(\sqrt{-2})`$. [Hashimoto, Long and Yang](https://arxiv.org/abs/1110.5815) give the Grössencharakter of $`E`$.
