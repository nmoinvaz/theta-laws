# y² = x³ − x and its twists

Notation is on [notation.md](notation.md). What is proved, what is checked, the controls and the scripts are on [status.md](status.md).

Mod $`p`$, the integer in each $`\theta`$, Tunnell's count or $`\sqrt{Ш}`$, is a Taylor coefficient of the same theta constant at the same CM point. For (5), (6), (11) and (12) this is proved on the theta side, through Katz's comparison at a canonical level structure of level $`p^2`$. At $`np`$ it is, mod $`p`$, a Taylor coefficient of the theta twisted by $`(\cdot/n)`$ at $`\tau_n`$. So Tunnell's counts at every $`n`$ follow by CRT. Mod $`p^2`$, it is the Taylor coefficient of index $`p(p-1)/4`$, scaled by a power of the unit root of Frobenius. That is proved on the theta side too. (43) and (42) hold at every weight, exactly. The Taylor coefficients at $`i`$ and $`\sqrt{-3}`$ are square roots of the central values of $`\psi^{2k-1}`$ and its twists, as Rodriguez Villegas and Zagier found over $`\mathbb{Q}(\sqrt{-7})`$.

Over $`\mathbb{Q}(i)`$, (24) and (25) put a quartic character in the theta of (3), as (22) and (23) put a sextic one on [cubes.md](cubes.md). The sums give $`Ш`$ of $`y^2 = x^3 \mp px`$ and $`y^2 = x^3 \mp p^3x`$, and mod $`p`$ their square roots are Taylor coefficients of $`\theta_3`$ and $`\theta_4`$ at $`i`$ of index $`(p-1)/8`$ and $`3(p-1)/8`$. (178) gives $`L(1)`$ at every ring class character of odd conductor, and with it the $`L`$-values of (3), (24) and (25).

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

At squarefree $`n`$ with $`\omega`$ primes, all $`\equiv 1 \pmod 4`$, let $`b`$ be even with $`b^2 \equiv -1 \pmod{n^2}`$, $`\pi_p \mid b - i`$ primary, $`\tau_n = (b + i)/(2n^2)`$, $`\varphi = \prod_p (\cdot/\pi_p)_4^{a_p}`$ with $`1 \le a_p \le 3`$, even, and $`\bar\varphi = \prod_p (\cdot/\pi_p)_4^{4 - a_p}`$. $`\varphi`$ is even when the $`a_p`$ at the primes $`\equiv 5 \pmod 8`$ have an even sum; at odd $`\varphi`$, $`\vartheta_\varphi = 0`$. Let $`n_1`$ be the product of the primes with $`a_p`$ odd, where $`\varphi`$ is quartic, $`n_2 = n/n_1`$, where it is quadratic, and $`\varepsilon_\varphi = (-1)^{\omega(n_1)} (n_2/n_1)`$ with the Jacobi symbol. Then

```math
\begin{aligned}
\text{(185)}\quad & S = \frac{|\vartheta_\varphi(\tau_n)|^2}{2^{\omega+2}\, \theta_3(i)^2 \prod_p p^{(4 - a_p)/4}} \in \mathbb{Z}, \qquad \vartheta_\varphi(\tau_n)^4 = \varepsilon_\varphi\, 2^{2\omega+4}\, \theta_3(i)^4\, S^2 \prod_p \pi_p^{4 - a_p}, \qquad U = \frac{\vartheta_\varphi(\tau_n)\, \vartheta_{\bar\varphi}(\tau_n)}{2^{\omega+2}\, \theta_3(i)^2 \prod_p \pi_p} \in \mathbb{Z} \\
& S^+ = \frac{|\vartheta_\varphi(\tau_n + \frac12)|^2}{2^{\omega}\, \theta_4(i)^2 \prod_p p^{(4 - a_p)/4}} \in \mathbb{Z}, \qquad \vartheta_\varphi(\tau_n + \tfrac12)^4 = \varepsilon_\varphi\, 2^{2\omega}\, \theta_4(i)^4\, S^{+2} \prod_p \pi_p^{4 - a_p}, \qquad W = \frac{\vartheta_\varphi(\tau_n + \frac12)\, \vartheta_{\bar\varphi}(\tau_n + \frac12)}{2^{\omega}\, \theta_4(i)^2 \prod_p \pi_p} \in \mathbb{Z}
\end{aligned}
```

- $`U^2`$ and $`W^2`$ are the products of the values at $`\varphi`$ and $`\bar\varphi`$. At $`n = p \equiv 1 \pmod 8`$ and $`a_p`$ odd it is (24) and (25).
- With the Tamagawa numbers $`c_\ell`$, $`2^{\omega-1} S = Ш \prod c_\ell/\lvert E_{\mathrm{tors}} \rvert^2`$ for $`E: y^2 = x^3 - \prod_p p^{a_p} x`$, and $`2^{\omega-2} S^+`$ is the same for $`y^2 = x^3 + \prod_p p^{a_p} x`$. At every $`a_p`$ odd, $`S`$ and $`S^+`$ are squares and the analytic orders of Ш.
- At every $`a_p`$ odd, $`\varepsilon_\varphi = (-1)^\omega`$: each further prime doubles the constant of $`S`$ and multiplies the fourth power by $`-4`$. A prime where $`\varphi`$ is quadratic gives no $`-1`$, but $`(p/q)`$ at each prime $`q`$ of $`n_1`$, as in (184). (178) gives the $`L`$-values.
- [quarticcomposite.py](../laws/quarticcomposite.py) checks it at every even $`\varphi`$ of 147 primes, 820 $`n`$ with two primes and six with three, up to 110,449: 8,394 values over both points, with Ш and the Tamagawa numbers by PARI at 3,770.

## Every character

(178) gives $`L(1)`$ of $`y^2 = x^3 - x`$, $`y^2 = x^3 + x`$ and $`y^2 = x^3 \pm 2x`$, twisted by any ring class character of conductor $`n`$ built from primes $`\equiv 1 \pmod 4`$, as $`|S|^2`$ or $`|\theta|^2`$ at one CM point. At $`\varphi = (\cdot/n)`$ it gives the $`L(E_n, 1)`$ and $`L(E_{2n}, 1)`$ of (3), and at a quartic $`\varphi`$ mod $`p`$ the curves of (24) and (25).

Let $`n`$ be squarefree with every prime $`\equiv 1 \pmod 4`$, $`b^2 \equiv -1 \pmod{n^2}`$, $`w = (b + i)/(16n^2)`$ and $`q = \prod_{p \mid n} q_p`$ with $`i \equiv b \pmod{q_p}`$. At primary $`\beta = a + ci`$, with $`a`$ odd, $`c`$ even and $`a + c \equiv 1 \pmod 4`$, $`\psi_\kappa(\beta) = i^{\kappa c/2}\, \beta`$ is the Hecke character of $`E_\kappa`$:

| $`\kappa`$ | $`E_\kappa`$ | conductor |
|---|---|---|
| 0 | $`y^2 = x^3 - x`$ | 32 |
| 1 | $`y^2 = x^3 - 2x`$ | 256 |
| 2 | $`y^2 = x^3 + x`$ | 64 |
| 3 | $`y^2 = x^3 + 2x`$ | 256 |

For a character $`\varphi`$ of $`(\mathbb Z/n)^\times`$ nontrivial at each prime of $`n`$, let $`L(E_\kappa \otimes \varphi, s) = \sum_\beta \varphi(\bar\beta/\beta \bmod q)\, \psi_\kappa(\beta)\, N\beta^{-s}`$ over primary $`\beta`$ prime to $`n`$. Then:

```math
\begin{aligned}
\text{(178)}\quad & L(E_0 \otimes \varphi, 1) = \frac{\pi\, |S_\varphi(w)|^2}{2n} \ \ (b \text{ odd}), \qquad L(E_3 \otimes \varphi, 1) = \frac{\pi\, |S_\varphi(w)|^2}{n} \ \ (b \text{ even}), \qquad S_\varphi(w) = \sum_{k \equiv 1 \ (4)} \varphi(k)\, e^{2\pi i k^2 w} \\
& L(E_2 \otimes \varphi, 1) = \frac{\pi\, |\theta_\varphi(8w)|^2}{2\sqrt2\, n} \ \ (b \text{ odd}), \qquad L(E_1 \otimes \varphi, 1) = 0, \qquad \theta_\varphi(\tau) = \sum_{k \in \mathbb Z} \varphi(k)\, e^{2\pi i k^2 \tau}
\end{aligned}
```

- $`S_\varphi`$ serves both parities. It is $`\tfrac12 \sum_{k \text{ odd}} \varphi(k)\, e^{2\pi i k^2 w}`$ at even $`\varphi`$ and $`\tfrac12 \sum_k (-4/k)\, \varphi(k)\, e^{2\pi i k^2 w}`$ at odd $`\varphi`$. Moving $`b`$ by $`n^2`$ moves $`w`$ by $`1/16`$ and turns $`E_0`$ into $`E_3`$.
- By (180) on [families.md](families.md#1-l1-as-one-theta-square), the three lines of (178) hold at every odd conductor $`N`$ built from split primes, prime powers included, for $`\Phi`$ primitive mod $`N`$.
- With $`b`$ odd, $`8w = (b + i)/(2n^2)`$ is the $`\tau_n + \tfrac12`$ of (3). At odd $`\varphi`$ both sides of the $`E_2`$ line are 0.
- At $`\varphi = (\cdot/n)`$, $`E_0 \otimes \varphi = E_n`$, and $`E_2 \otimes \varphi`$ is $`y^2 = x^3 + n^2x`$, isogenous to $`E_{2n}`$. At even $`\varphi`$, $`L(E_0 \otimes \varphi, 1) = \pi\, |\theta_\varphi(\tau_n)|^2/(4\sqrt2\, n)`$ too, with the $`\theta(\tau_n)`$ of (3) at $`\varphi = (\cdot/n)`$. That form is proved on [gaussian-lines.md](../proofs/gaussian-lines.md#the-θτ_n-form-at-even-φ), at every conductor of (180): $`E_0(\mathfrak b_u) + E_0(\mathfrak b_{-u})`$ is one line, as $`i\mathfrak b_u = \mathfrak b_{-u}`$.
- At the two quartic $`\varphi`$ mod a prime $`p`$, (178) gives $`L(1)`$ of $`y^2 = x^3 - px`$ and $`y^2 = x^3 - p^3x`$ at $`\kappa = 0`$, and of $`y^2 = x^3 + px`$ and $`y^2 = x^3 + p^3x`$ at $`\kappa = 2`$. Those are the $`S`$, $`S'`$, $`S^+`$ and $`S'^+`$ of (24) and (25). (178) also covers $`p \equiv 5 \pmod 8`$, where the quartic $`\varphi`$ are odd.
- $`y^2 = x^3 - 2x`$ has rank 1, and each of its lines vanishes.
- The proof is that of (177), line by line ([gaussian-lines.md](../proofs/gaussian-lines.md)). Over $`k \equiv l \equiv 1 \pmod 4`$ the odd frequencies of the Poisson sum cancel in pairs, and the rest run over the ideal of norm $`n`$ over $`b + i`$. The parity of $`b`$ decides whether the phase carries $`(-1)^t`$. The line sums expand by Lipschitz as $`\Theta(z/2)`$, 0, $`\Theta(z/2 + \tfrac12)`$ and $`\Theta(z + \tfrac12)`$ at $`\kappa = 0, 1, 2, 3`$.
- [Guo, Ye and Yin](https://arxiv.org/abs/2505.13133) give $`\varphi = (\cdot/n)`$ for $`E_n`$ and $`E_{2n}`$. No source found gives (178).

## Fourth powers at every character

(185) gives the fourth power of $`\vartheta_\varphi`$ at even $`\varphi`$ only, as $`\vartheta_\varphi = 0`$ at odd $`\varphi`$. The $`S_\varphi(w)`$ of (178) has a fourth power at every $`\varphi`$, on both lines with a nonzero $`L`$-value. With $`n`$, $`b`$, $`\pi_p`$, $`\varphi`$ and $`\varepsilon_\varphi`$ as in (185), $`b`$ of either parity, $`w = (b + i)/(16n^2)`$ and $`D = \prod_p p^{a_p}`$:

```math
\begin{aligned}
\text{(188)}\quad & B = \frac{|S_\varphi(w)|^2}{2\sqrt2\, \theta_3(i)^2 \prod_p p^{(4 - a_p)/4}} \in \mathbb Z, \qquad S_\varphi(w)^4 = 8\, i^b\, \varepsilon_\varphi\, \theta_3(i)^4\, B^2 \prod_p \pi_p^{4 - a_p} \qquad (b \text{ odd}) \\
& B = \frac{2^{1/4}\, |S_\varphi(w)|^2}{\theta_3(i)^2 \prod_p p^{(4 - a_p)/4}} \in \mathbb Z, \qquad \sqrt2\, S_\varphi(w)^4 = (-1)^{b/2} \Bigl(\frac{2}{n}\Bigr) \varepsilon_\varphi\, \theta_3(i)^4\, B^2 \prod_p \pi_p^{4 - a_p} \qquad (b \text{ even})
\end{aligned}
```

- $`B = Ш \prod c_\ell/\lvert E_{\mathrm{tors}} \rvert^2`$ for $`y^2 = x^3 - Dx`$ at $`b`$ odd and for $`y^2 = x^3 + 2Dx`$ at $`b`$ even. At even $`\varphi`$ and $`b`$ odd, $`B = 2^{\omega-1} S`$ with the $`S`$ of (185), but (188) is a second fourth power, at another point.
- The sign is that of (185) times $`i^b`$, or times $`(-1)^{b/2}(2/n)`$. Moving $`b`$ by $`2n^2`$ multiplies $`S_\varphi(w)^4`$ by $`-1`$, and both factors flip with it.
- At odd $`\varphi`$ and $`b`$ odd, at most one of $`\varphi`$ and $`\bar\varphi`$ has $`B \ne 0`$, so the $`U`$ of (185) is 0. At $`b`$ even both can be nonzero, and the phase of $`S_\varphi(w)\, S_{\bar\varphi}(w)`$ is not fixed by $`b \bmod 32`$, $`n \bmod 16`$ and the $`a_p`$.
- Example: at $`n = 37`$ and $`a_p = 3`$, $`\varphi`$ is odd, $`B = Ш = 9`$ for $`y^2 = x^3 - 37^3x`$, and $`S_\varphi(w)^4 = -8\, i^b\, \theta_3(i)^4 \cdot 81\, \pi_{37}`$.
- [quarticlines.py](../laws/quarticlines.py) checks it at the 973 $`n`$ of (185), at every $`\varphi`$ and both parities of $`b`$: 10,282 nonzero values, with Ш and the Tamagawa numbers by PARI at 7,398.
- The $`L`$-values are those of (178). The signs are checked only. No source found gives them; [Rodriguez Villegas](https://frvillegas.github.io/pdf/frv-duke-square-root-2.pdf) gives square roots at characters $`\varepsilon(\alpha)\alpha^{2k-1}`$, not at quartic twists.

## Characters of order 8

At a prime $`p \equiv 1 \pmod 8`$ the quartic $`\varphi_p`$ of (185) has two square roots, characters of order 8 whose values lie in $`\mathbb Q(\zeta_8)`$. The product of their $`S_\psi(w)`$ has a fourth power in $`\mathbb Q(i)`$, with its sign.

Let $`n`$, $`b`$, $`\pi_p`$, $`\varphi_p`$ and $`w`$ be as in (188). At $`p \equiv 1 \pmod 8`$ let $`\chi_p`$ have order 8 and $`\chi_p^2 = \varphi_p`$, and at $`p \equiv 5 \pmod 8`$ read $`\chi_p^a`$ as $`\varphi_p^{a/2}`$, $`a`$ even. Let $`\psi = \prod_p \chi_p^{a_p}`$ with some $`a_p`$ odd, $`\psi^5 = \prod_p \chi_p^{5a_p}`$, $`n_o`$ the product of the primes with $`a_p`$ odd and $`n_q = n/n_o`$. With $`S_\psi(w)`$ as in (188):

```math
\text{(193)}\quad \bigl(S_\psi(w)\, S_{\psi^5}(w)\bigr)^4 = \begin{cases} \varepsilon_\psi\, 2^{2\omega - 1}\, B^2\, \theta_3(i)^8 \prod_p \pi_p^{e_p} & b \text{ even} \\ -\varepsilon_\psi\, 2^{2\omega + 6}\, B^2\, \theta_3(i)^8 \prod_p \pi_p^{e_p} & b \text{ odd} \end{cases}, \qquad \varepsilon_\psi = (-1)^{\omega(n_o)} \Bigl(\frac{n_q}{n_o}\Bigr), \quad e_p = \frac{16 - a_p - (5a_p \bmod 8)}{2}
```

with $`B`$ an integer, a square when every $`a_p`$ is odd.

- $`\psi^5 = \psi \cdot (\cdot/n_o)`$ is the conjugate of $`\psi`$ over $`\mathbb Q(i)`$, so the left side is a norm to $`\mathbb Q(i)`$. $`e_p`$ is 5 at $`a_p \equiv 1 \pmod 4`$, 3 at $`a_p \equiv 3 \pmod 4`$, and $`2(4 - a_p/2)`$ at $`a_p`$ even, twice the exponent of (185).
- $`\varepsilon_\psi`$ is the sign of (185) with the primes where $`\psi`$ has order 8 in place of those where $`\varphi`$ is quartic. The odd line flips it.
- At $`p \equiv 1 \pmod{16}`$ and even $`\psi`$, the $`\vartheta`$ of (185) give $`(\vartheta_\psi(\tau_p)\, \vartheta_{\psi^5}(\tau_p))^4 = -2^{14}\, T^4\, \theta_3(i)^8\, \pi^{e}`$. At $`\tau_p + \frac12`$ the same holds with $`-2^6`$ and $`\theta_4(i)`$. At $`\tau_p`$ both vanish at every $`p \equiv 17 \pmod{32}`$. $`\vartheta_\psi(\tau_p)\, \vartheta_{\bar\psi}(\tau_p)/(\theta_3(i)^2 \pi)`$ is $`x + y\sqrt2`$ with $`x`$ and $`y`$ integers, and $`x - y\sqrt2`$ at $`\psi^3`$.
- [octic.py](../laws/octic.py) checks it at every prime $`\equiv 1 \pmod 8`$ below 10,000, 527 $`n`$ with two primes below 30,000 and four with three: 5,544 nonzero values at $`b`$ even and 2,722 at $`b`$ odd. With $`(-1)^\omega`$ for $`\varepsilon_\psi`$, without the Jacobi symbol, or with $`\bar\pi_p`$ for $`\pi_p`$ it holds at none.
- The $`L`$-values are those of (178) at $`\psi`$ and $`\psi^5`$. The signs are checked only. No source found gives them; [Rosu](https://arxiv.org/abs/1711.03200) and [the sextic twists over $`\mathbb Q(\sqrt{-3})`$](https://arxiv.org/abs/2006.13097) give central values at cubic and sextic characters, not at order 8.

## Every order

(193) is one case of a law at every order. Let $`n`$, $`b`$, $`\pi_p`$, $`w`$ and $`S_\psi(w)`$ be as in (188). At each $`p \mid n`$ let $`g_p`$ be a primitive root with $`g_p^{(p-1)/4} \equiv b \pmod p`$ and $`\chi_p(g_p) = e^{2\pi i/(p-1)}`$, so that $`\chi_p^{(p-1)/4}`$ is the $`\varphi_p`$ of (185). Let $`\psi = \prod_p \psi_p`$ with $`\psi_p = \chi_p^{(p-1)a_p/m_p}`$ of order $`m_p \gt 1`$, and $`m = \mathrm{lcm}(m_p) \nmid 4`$. Let $`G`$ be the $`c \bmod m`$ prime to $`m`$, with $`c \equiv 1 \pmod 4`$ when $`4 \mid m`$. The $`\psi^c`$, $`c \in G`$, are the conjugates of $`\psi`$ over $`\mathbb Q(i)`$, and:

```math
\text{(195)}\quad \prod_{c \in G} S_{\psi^c}(w)^4 = s_\psi\, (i^b)^{\lvert G \rvert}\, 2^k\, B^2\, \theta_3(i)^{4\lvert G \rvert} \prod_{p \mid n} \pi_p^{e_p}, \qquad e_p = 4 \sum_{c \in G} \Bigl(1 - \Bigl\langle \frac{a_p c}{m_p} \Bigr\rangle\Bigr)
```

with $`B`$ an integer, $`k = -\lvert G \rvert/2`$ at $`b`$ even and $`3\lvert G \rvert`$ at $`b`$ odd, and $`\langle \cdot \rangle`$ the fractional part. The sign is $`s_\psi = 1`$ unless $`m`$ is a power of 2. There $`s_\psi = (-1)^{\omega(n_o)} (n_q/n_o)`$, with $`n_o`$ the product of the $`p`$ where $`\psi_p`$ has order $`m`$ and $`n_q = n/n_o`$, as in (193).

- At $`m = 8`$ it contains (193). At $`m \mid 4`$ the orbit is one character, and (188) holds instead.
- The odd part of $`B`$ is a square, and $`B`$ is a square when $`m`$ is not a power of 2.
- $`e_p`$ is a Stickelberger sum over the orbit, and $`\bar\pi_p`$ never enters.
- $`2^k`$ and $`(i^b)^{\lvert G \rvert}`$ are the constant and the $`i^b`$ of (188) once per factor. $`s_\psi`$ is the one new sign. At a prime it is $`-1`$ at $`m = 8, 16, 32, \ldots`$, and 1 at every other order, $`24`$, $`40`$ and $`48`$ included.
- [orbits.py](../laws/orbits.py) checks it at every prime $`\equiv 1 \pmod 4`$ below 3000 at all 747 orders that occur, up to 2968; at the 656 $`n \lt 20{,}000`$ with two primes and four with three, at every $`m \le 48`$; and at both parities of $`b`$. That is 62,978 nonzero products, with $`B`$ an integer at the 51,964 where $`B \lt 10^9`$.
- It holds at none with $`s_\psi = 1`$ at 2-power $`m`$, with no Jacobi symbol, with $`n_o`$ every $`p`$ where $`\psi_p`$ has 2-power order at least 8, with $`s_\psi = -1`$ at $`8 \mid m`$, with $`\bar\pi_p`$ for $`\pi_p`$, or with the $`e_p`$ of $`\bar\chi_p`$.
- The $`L`$-values are those of (178) at each $`\psi^c`$. (195) is checked only. No source found gives it.

The product over all of $`(\mathbb Z/m)^\times`$ is fixed itself, not only its fourth power. At $`4 \nmid m`$ that is the orbit $`G`$, and at $`4 \mid m`$ the two orbits over $`\mathbb Q(i)`$ together. Let $`\Pi = \prod_p \pi_p`$, $`Y = \sum y_p`$ over $`\pi_p = x_p + y_p i`$ at the $`p`$ with $`4 \nmid m_p`$, and $`\zeta_8 = e^{\pi i/4}`$. At every $`m \gt 2`$, $`m = 4`$ included:

```math
\text{(197)}\quad \prod_{c \in (\mathbb Z/m)^\times} S_{\psi^c}(w) = T\, Q^{\varphi(m)/2}, \qquad Q = \begin{cases} 2^{-1/4}\, \zeta_8^{\,b+Y}\, \theta_3(i)^2\, \Pi & b \text{ even} \\ 2^{3/2}\, \zeta_8^{\,b}\, \theta_3(i)^2\, \Pi & b \text{ odd} \end{cases}
```

with $`T`$ an integer.

- $`Q`$ depends on $`\psi`$ only through $`Y`$ at even $`b`$, so every orbit gives an integer multiple of a power of one number. At $`4 \nmid m`$, every $`e_p = 2\lvert G \rvert`$ and $`T^2`$ is the $`B`$ of (195). At $`4 \mid m`$ the product over one orbit has other phases.
- The sign of $`T`$ is $`+`$ at about half the values. It is not fixed by $`p \bmod 32`$, $`b \bmod 64`$, the coordinates of $`\pi_p`$ mod 16, or the quartic characters of small primes.
- [orbits.py](../laws/orbits.py) checks it on the range of (195), at $`m = 4`$ too: 34,737 products, 23,125 of them at $`4 \mid m`$, with $`T`$ an integer at the 28,075 where $`\lvert T \rvert \lt 10^7`$. With $`\bar\Pi`$ for $`\Pi`$ the quotient is never real. With the $`\zeta_8`$ power of the other parity of $`b`$ it is real at none of the 3,635 where the two differ, and with $`Y`$ over every $`p`$ at none of the 1,334.
- (197) is checked only, and no source found gives it. (201) on [pairs.md](pairs.md) puts each pair $`S_\psi S_{\bar\psi}/Q`$ in $`\mathbb Z[\zeta_m]^+`$, with $`T`$ its norm.
