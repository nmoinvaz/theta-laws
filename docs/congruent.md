# y² = x³ − x and its twists

Notation is on [notation.md](notation.md). What is proved, what is checked, the controls and the scripts are on [status.md](status.md).

Mod $`p`$, the integer in each $`\theta`$, Tunnell's count or $`\sqrt{Ш}`$, is a Taylor coefficient of the same theta constant at the same CM point. For (5), (6), (11) and (12) this is proved on the theta side, through Katz's comparison at a canonical level structure of level $`p^2`$. At $`np`$ it is, mod $`p`$, a Taylor coefficient of the theta twisted by $`(\cdot/n)`$ at $`\tau_n`$. So Tunnell's counts at every $`n`$ follow by CRT. Mod $`p^2`$, it is the Taylor coefficient of index $`p(p-1)/4`$, scaled by a power of the unit root of Frobenius. That is proved on the theta side too. (43) and (42) hold at every weight, exactly. The Taylor coefficients at $`i`$ and $`\sqrt{-3}`$ are square roots of the central values of $`\psi^{2k-1}`$ and its twists, as Rodriguez Villegas and Zagier found over $`\mathbb{Q}(\sqrt{-7})`$.

Over $`\mathbb{Q}(i)`$, (24) and (25) put a quartic character in the theta of (3), as (22) and (23) put a sextic one on [cubes.md](cubes.md). The sums give $`Ш`$ of $`y^2 = x^3 \mp px`$ and $`y^2 = x^3 \mp p^3x`$, and mod $`p`$ their square roots are Taylor coefficients of $`\theta_3`$ and $`\theta_4`$ at $`i`$ of index $`(p-1)/8`$ and $`3(p-1)/8`$.

## The congruent number curves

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
& (C - 2D)_{np} \equiv 2^{-m}\, \pi_n(r)^{2m}\, E^-_m(n)(r) \pmod p, \qquad m = \tfrac{p-1}{4},\ p \nmid n \\[6pt]
\text{(33)}\quad & \sum_j \chi(j^2+1)\, \theta_{1/2}\bigl(\tfrac{j + i}{2p}\bigr) + \sqrt p\, \theta_{1/2}(p z_4) = -\tfrac{1}{\sqrt2}\, e^{\pi i/8}\, \theta_{1/2}(i)\, G(\chi)\, (A - 2B), \qquad p \equiv 1 \pmod 4, \quad j \equiv 1 \ (\mathrm{mod}\ 16) \\[6pt]
\text{(34)}\quad & \sum_j i^{-j}\, \chi(j^2+1)\, \theta_4\bigl(\tfrac{j + i}{2p}\bigr) - 8\sqrt p\, \theta_{1/2}(2pi) = 4\, i^{-(p-1)/4}\, \theta_{1/2}(2i)\, G(\chi)\, (C - 2D), \qquad p \equiv 1 \pmod 4, \quad j \bmod 4p \\[6pt]
\text{(43)}\quad & Y_1(4n+1) = 4^{n-1}\, d(n)^2, \qquad Y_1(4n+2) = 4^{n-1}\, d'(n)^2, \qquad Y_8(2m+1) = \frac{e(m)^2}{2\sqrt2} \\
& Y_\chi(k) = \frac{(k-1)!\, \pi^{k-1}}{\Omega^{2k-1}}\, L(\psi^{2k-1} \otimes \chi, k), \qquad \chi = 1,\ (8/\cdot)
\end{aligned}
```

$`|A-2B|`$ and $`|C-2D|`$ are far below $`p/2`$, so (5) and (6) fix the sign. Example: at $`p = 17`$, $`d(2) = -1`$ and $`-2\,(-2)^2\,(-1) = 8 = A-2B`$.

- In (16), $`n`$ may be 1, a prime or composite, and both roots $`r`$ work. $`r^m`$, $`\pi_n(r)^{2m}`$ and $`2^{-m}`$ are the quartic symbol of $`i`$, the quadratic symbol of $`\pi_n`$ and the inverse quartic symbol of 2 at the prime $`(p, i - r)`$. At $`n = 1`$, (16) is (5) and (6).
- When $`A - 2B \ne 0`$ at $`n`$, (16) reads $`(A-2B)_{np} \equiv r^m\, \pi_n(r)^{2m}\, (A-2B)_n\, T_m(r)`$, with $`T_m`$ the Taylor coefficient of the twisted theta, normalized as $`T_f`$.
- Applied at each $`q \mid n`$ with base $`n/q`$, (16) gives $`A-2B`$ and $`C-2D`$ mod every prime of $`n`$, so CRT gives them exactly. Example: $`(A-2B)_{697} = -16`$ follows from $`E^+_{10}(17) \bmod 41`$ and $`E^+_4(41) \bmod 17`$.
- In (33), $`p \equiv 1 \pmod 4`$ is prime, $`\chi`$ is either quartic character mod $`p`$, $`j`$ runs over $`j \equiv 1 \pmod{16}`$ mod $`16p`$, $`z_4 = (1 + i)/2`$, and $`A`$, $`B`$ are at $`p`$. $`\theta_{1/2}`$ and $`G(\chi)`$ are as in (17). So the left side of (33) is the sum in RVZ's $`B(1, p)`$ with $`i`$ for $`\sqrt{-7}`$ and $`z_4`$ for $`z_7`$, and the right side gives $`A - 2B`$, so $`L(E_p, 1)`$ by Tunnell. Unlike (32), it needs no sign rule: the constant is the same at every $`p`$ and both $`\chi`$. At $`p \equiv 5 \pmod 8`$ both sides vanish. The term $`\sqrt p\, \theta_{1/2}(p z_4)`$ is below $`10^{-8}\sqrt p`$ from $`p = 53`$ on. $`e^{\pi i/8}\, \theta_{1/2}(i)`$ is not $`\theta_{1/2}(i + \tfrac12)`$, which is 0.4% smaller, as $`k^2 \equiv 9 \pmod{16}`$ at $`k \equiv \pm 3 \pmod 8`$.
- (34) takes $`\theta_4`$ at the same points, over all $`j \bmod 4p`$ with weight $`i^{-j}`$. Its sign is $`i^{-(p-1)/4}`$ and its constant $`\theta_{1/2}(2i) = e^{-\pi/2}(1 + e^{-4\pi} + \cdots)`$, the same at both $`\chi`$. The sum over one class $`j \equiv r \pmod 4`$ is $`X + i^r Y`$, and $`X`$ does not vanish where $`C = 2D`$; the weight $`i^{-j}`$ keeps $`4Y`$. $`C = 2D`$ only at $`p \equiv 1 \pmod{16}`$: at 298 of the 1,188 such $`p`$ below 100,000. The term $`8\sqrt p\, \theta_{1/2}(2pi)`$ is below $`10^{-8}\sqrt p`$ from $`p = 17`$ on.
- Guo, Ye and Yin write $`L(E_p, 1)`$ and $`L(E_{2p}, 1)`$ as $`|\theta|^2`$ at one CM point, and (3) gives those $`\theta`$ with their signs. They note that the earlier square-root formulas, Rodriguez Villegas's among them, take discriminants below $`-4`$. No source found gives (33) or (34).
- In (43), $`\psi`$ is the Hecke character of $`y^2 = x^3 - x`$ over $`\mathbb Q(i)`$, $`\psi((\alpha)) = \alpha`$ for $`\alpha \equiv 1 \pmod{2 + 2i}`$, and $`\Omega = 2.62205\ldots`$ is the real period of that curve. $`\psi^{2k-1}`$ has level 32, and $`\psi^{2k-1} \otimes (8/\cdot)`$ level 64. At the other $`k`$ the root number is $`-1`$. So (43) gives every central value of both, from $`\theta_3`$, $`\eta^3`$ and $`\theta_4`$ at $`i`$.
- With (5), the first line gives $`Y_1(\tfrac{p+1}{2}) \equiv (A - 2B)^2/16 \pmod p`$ at $`p \equiv 1 \pmod 8`$: mod $`p`$, the central value of weight $`p + 1`$ is that of $`E_p`$ by Tunnell.
- (43) came from (42): the sequences of (5) and (6) were compared with $`Y_\chi(k)`$ at every $`k`$, and $`\eta^3`$ was tried at the $`k`$ that $`\theta_3`$ misses. Romik, Wakhare, Scherer and Guerzhoy–Mertens–Rolen study $`d(n)`$ mod primes, and none relates it to L-values. No source found gives (43).

## Quartic twists of y² = x³ − x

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
