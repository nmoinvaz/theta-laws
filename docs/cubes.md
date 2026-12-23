# x³ + y³ and its twists

Notation is on [notation.md](notation.md). What is proved, what is checked, the controls and the scripts are on [status.md](status.md).

With a sextic character, (20) gives the sextic twists $`y^2 = x^3 \mp 432p`$ and $`y^2 = x^3 \mp 432p^5`$. In (22) and (23), their Ш are squares of theta sums. Mod $`p`$, the square roots are RVZ's sequences: the first branch for even characters and the third for odd ones. The product of the two square roots needs no choice of root. By (47), the third branch is the Taylor expansion of $`\eta^3`$ at a point of discriminant $`-27`$.

## Sums of two cubes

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

$`g^2`$ replaces Rosu's $`\pi^{2/3}`$, and $`\omega^{(a+1)/3}`$ replaces her chosen cube root of unity. $`S_p \lt p/2`$, so (15) fixes the sign of $`t_p`$.

- In (21), $`R'_p = \sum_r (r/\pi_1)_3\, \theta_r/\theta_0`$ takes the conjugate character, and $`S'_p`$ is the analytic order of Ш of $`x^3 + y^3 = p^2`$. $`t'_p`$ is RVZ's integer $`R_{\mathcal{A}}`$ at an ideal of norm $`p^2`$ (their Remark 2).
- $`\varepsilon = \pm 1`$ with $`\varepsilon\, \pi_1 \equiv \omega^k`$ or $`\omega^k (1 + 2\omega) \pmod 4`$ for some $`k`$.
- (15) uses $`L_{(2p+1)/3} = B_{(p-1)/9}^2`$ and (21) uses $`L_{(p+2)/3} = B_{(p-1)/18}^2`$, in RVZ's notation $`L_k`$ for $`L(\psi^{2k-1}, k)`$.

## Ring class twists of x³ + y³ = 1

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

At squarefree $`n`$, (183) is (20) with $`n`$ for $`p`$:

```math
\begin{aligned}
\text{(183)}\quad & L(F \otimes \varphi, 1) = \frac{2\pi\, |\theta_\varphi|^2}{9 \cdot 3^{1/4}\, n} \ \text{ if } \varphi(w_1) = 1, \qquad L(F \otimes \varphi, 1) = \frac{\pi\, |\vartheta_\varphi|^2}{c_\varphi\, n} \ \text{ for odd } \varphi \\
& \vartheta_r + \omega^2\, \vartheta_{w_1 r} + \omega\, \vartheta_{w_1^2 r} = 0, \qquad L(F \otimes \varphi, 1) = 0 \ \text{ if } \varphi(w_1) = \omega^2
\end{aligned}
```

- $`n`$ is squarefree with every prime $`\equiv 1 \pmod 3`$, $`\pi_1 = \prod \pi_p`$ with each $`\pi_p`$ primary of norm $`p`$, $`w_1 \equiv \omega \pmod{\pi_1}`$ and $`w_2 \equiv \omega \pmod{\pi_1^2}`$. $`b'`$, $`\tau_R`$, $`\theta_r`$, $`\vartheta_r`$, $`c_\varphi`$ and $`L(F \otimes \varphi, s)`$ are as in (20) with $`n`$ for $`p`$, and $`\varphi`$ is a character of $`(\mathbb{Z}/n)^\times`$ nontrivial at each prime of $`n`$.
- At $`\varphi(w_1) = \omega^k`$, the coefficients of $`F \otimes \varphi`$ prime to $`6n`$ are those of $`y^2 = x^3 + 16`$, $`x^3 + 1`$, $`x^3 + 4`$ twisted by $`\varphi`$ as in (19), at $`k = 0, 1, 2`$. $`y^2 = x^3 + 16`$ is good at 2, so the first line is its $`L(1)`$ at $`\varphi(w) = 1`$. At $`\varphi(w) = \omega^2`$, odd $`\varphi`$ have $`L(E \otimes \varphi, 1) = 3^{1/4}\, \pi\, |\vartheta_\varphi|^2/(2n)`$, and even ones 0: the case of (19) at composite $`n`$ that its own line leaves out.
- The cubic $`\varphi`$ have the coefficients prime to $`3n`$ of $`x^3 + y^3 = D`$ for one $`D = \prod p^{e_p}`$, $`e_p = 1`$ or 2. At those with $`\varphi(w_1) = 1`$ the first line is a case of Rosu's formulas for $`L(1)`$ of $`x^3 + y^3 = D`$.
- (183) holds at every $`N`$ built from primes $`\equiv 1 \pmod 3`$, prime powers included, at primitive $`\Phi`$, by (180) on [power-lines.md](../proofs/power-lines.md), with $`b'`$ odd, $`3 \mid b'`$, $`b'^2 \equiv -3 \pmod{4N^2}`$ and $`w_1 = (b' - 1)/2`$.

## Sextic twists of x³ + y³ = 1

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
- $`b'`$ is fixed mod $`6p^2`$. Moving it by $`6p^2`$ moves $`\tau_R`$ by $`-3p^2`$. In the expansions in the [proof of (20)](../proofs/cubic.md#law-20), $`m^2 \equiv 1 \pmod{24}`$ for $`\theta_r`$ and $`m^2 \equiv 1 \pmod 8`$ for $`\vartheta_r`$, so each $`\theta_r`$ turns by $`e^{-\pi i/12}`$ and each $`\vartheta_r`$ by $`e^{-9\pi i/4}`$. $`R_\varphi`$ is unchanged, but $`V_\varphi`$ turns by $`e^{-\pi i/6}`$: the sign of $`V_\varphi^6`$ flips and $`T`$ in (23) turns by $`e^{-\pi i/3}`$. $`b' \equiv 9 \pmod{36}`$ picks one of the six choices.
- $`c_n`$ is $`c_n(0)`$ of RVZ's third branch: $`c_0 = t`$, $`c_1 = 1 + t^3`$ and $`c_{n+1} = (1 - 8t^3)\, c_n' + (16n + 9)\, t^2 c_n - 4n(2n+1)\, t\, c_{n-1}`$ (their Theorem 3, with $`c_{3n+1}(0)^2 = L_{6n+4}`$). This reading of their recursion reproduces their table. The Taylor indices are $`(p-1)/12`$ and $`5(p-1)/12`$ in (22), and $`(p-7)/12`$ and $`(5p-11)/12`$ in (23).

The third branch is itself a Taylor expansion, of $`\eta^3`$ at $`\tau_1 = (-1 + 3\sqrt{-3})/2`$, of discriminant $`-27`$:

```math
\text{(47)}\quad \Bigl(-\frac{16}{E_2^*(\tau_1)}\Bigr)^{n}\, \frac{\partial^n \eta^3}{\eta^3}(\tau_1) = -2c_n \quad (n \equiv 1 \bmod 3), \qquad 0 \quad (n \equiv 2 \bmod 3)
```

- At $`n \equiv 0 \pmod 3`$ the left side is RVZ's second branch, which their Theorem 4 makes the expansion of $`\eta^3`$ at $`\omega`$. They say each branch is a derivative of a fixed form at a fixed CM point, but name only $`\eta`$ at $`\omega`$.
- [Proof](../proofs/cubic.md#law-47): with the cubic theta functions on $`\Gamma_0(3)`$, RVZ's recursion is Zagier's for $`\vartheta^{[n]}`$. Both $`a`$ and $`E_2^*`$ vanish at $`(\omega - 1)/3`$, where $`\partial^n`$ becomes $`\vartheta^{[n]}`$. The Fricke involution of level 3 takes $`\eta(3\tau)^3 - a\eta/3`$ there to $`\eta(9\tau)^3`$ at the same point, and so to $`\eta^3`$ at $`\tau_1`$.
- At $`\tau_1`$, $`E_2^* = 24\, e^{\pi i/6}\, \eta(\tau_1)^6/\eta(\omega)^2`$, $`E_4 = \tfrac52 E_2^{*2}`$ and $`E_6 = \tfrac{253}{64} E_2^{*3}`$. These are the invariants of 27a4, $`(2y + 1)^2 = 4x^3 - 120x + 253`$. $`\theta_2^4/\theta_3^4`$ and $`E_2^*/\theta_3^4`$ lie in $`\mathbb{Q}(\omega, \sqrt[3]{2})`$ there, so (47) is also checked exactly.
- With (47), the [proof](../proofs/cubic.md#the-t-congruence-of-23) of the $`T`$ congruence of (23) follows that of (22). $`\eta^3`$ at $`z_V = 3\tau_R/p^2`$, of discriminant $`-27`$, takes the place of $`\eta`$ at a point of discriminant $`-3`$. $`\sigma`$ comes from the multiplier of $`\eta`$ and the Hasse invariant of 27a4.

- Rosu treats $`y^2 = x^3 + 16D^2\alpha^3`$ over $`\mathbb{Q}(\omega)`$ with $`(D, 6\alpha) = 1`$. Over $`\mathbb{Q}(\omega)`$ these curves are $`y^2 = x^3 \pm 16p`$, which needs $`p \mid D`$ and $`p \mid \alpha`$.

At squarefree $`n`$, (22) and (23) are one law, which holds at every prime $`\equiv 1 \pmod 6`$ and every character of order dividing 6 at each prime. Let every prime of $`n`$ be $`\equiv 1 \pmod 6`$, $`\pi_p`$ primary of norm $`p`$, $`\bar\pi_1 = \prod_p \bar\pi_p`$, and $`b'`$ as in (183) with $`b' \equiv 9 \pmod{36}`$. Let $`\varphi = \prod_p (\cdot/\pi_p)_6^{a_p}`$ with $`1 \le a_p \le 5`$ and $`\bar\varphi = \prod_p (\cdot/\pi_p)_6^{6 - a_p}`$. Let $`U_\varphi`$ be $`R_\varphi`$ with $`c = 9`$ at even $`\varphi`$ and $`V_\varphi`$ with $`c = 4`$ at odd $`\varphi`$, summed over $`k \bmod n`$. Let $`n_1`$ be the product of the primes with $`a_p`$ odd, so that $`\varphi^3 = (\cdot/n_1)`$, and $`n_2 = n/n_1`$. Then

```math
\begin{aligned}
\text{(184)}\quad & S_\varphi = \frac{|U_\varphi|^2}{c \prod_p p^{a_p/6}} = Ш \prod_{p \mid n} c_p, \qquad U_\varphi^6 = \varepsilon_\varphi\, c^3 S_\varphi^3 \prod_p \bar\pi_p^{a_p}, \qquad \varepsilon_\varphi = (-1)^{\omega(n_2)} \Bigl(\frac{n_2}{n_1}\Bigr) \prod_{p \mid n_1} \lambda_p \\
& T_\varphi = \frac{U_\varphi U_{\bar\varphi}}{c\, \bar\pi_1} \in \mathbb{Z}, \qquad T_\varphi^2 = S_\varphi S_{\bar\varphi}
\end{aligned}
```

- Ш and the Tamagawa numbers $`c_p`$ are those of $`E: y^2 = x^3 - 432 \prod_p p^{6 - a_p}`$ at even $`\varphi`$ and $`y^2 = x^3 + 432 \prod_p p^{6 - a_p}`$ at odd $`\varphi`$. At every $`a_p \in \{1, 5\}`$, $`c_p = 1`$, so $`S_\varphi`$ is Ш and a square. $`E`$ has no torsion and $`c_2 = 1`$, so the quotient of BSD is $`c_3 S_\varphi`$.
- $`\lambda_p`$ is the $`\varepsilon \equiv (-3)^{(p-1)/4} \pmod p`$ of (22) at $`p \equiv 1 \pmod 4`$ and the $`\sigma`$ of (23) at $`p \equiv 3 \pmod 4`$. $`\omega(n_2)`$ counts the primes of $`n_2`$, and $`(n_2/n_1)`$ is the Jacobi symbol. $`\varphi`$ is odd exactly when the $`a_p`$ at the primes $`\equiv 3 \pmod 4`$ have an odd sum.
- $`U_\varphi = 0`$ where (183) gives $`L(1) = 0`$: at $`\varphi(w_1) = \omega^2`$, and at even $`\varphi`$ with $`\varphi(w_1) = \omega`$. When every prime is $`\equiv 1 \pmod{18}`$, $`\varphi(w_1) = 1`$. At $`n = p \equiv 1 \pmod{18}`$ and $`a_p \in \{1, 5\}`$ it is (22) and (23).
- At every $`a_p \in \{1, 5\}`$, $`\varepsilon_\varphi = \prod_p \lambda_p`$, the product of the signs of (22) and (23). A prime where $`\varphi`$ is quadratic, $`a_p = 3`$, gives the same $`\lambda_p`$. A prime where $`\varphi`$ is cubic, $`a_p = 2`$ or 4, gives $`-1`$ and $`(p/q)`$ at each prime $`q`$ of $`n_1`$. With the symbol turned, $`(n_1/n_2)`$, the sign fails wherever the two differ.
- At a quadratic $`\varphi`$, every $`a_p = 3`$, $`\bar\varphi = \varphi`$ and the second line gives the square itself: $`U_\varphi^2 = \varepsilon_\varphi\, c\, S_\varphi\, \bar\pi_1`$.
- As $`\varphi(w_1) = 1`$ or $`\omega`$, (183) gives these $`L`$-values. Rosu's condition $`(D, 6\alpha) = 1`$ excludes these curves, as at a prime.
- [sexticcomposite.py](../laws/sexticcomposite.py) checks it at every $`\varphi`$ of 148 primes, 794 $`n`$ with two primes and six with three, up to 151,183: 21,340 $`\varphi`$, with Ш and the Tamagawa numbers by PARI at 4,341.

## Characters of order 4 and 12

(184) covers the characters of order dividing 6. At $`p \equiv 1 \pmod{12}`$ the sextic $`\varphi_p = (\cdot/\pi_p)_6`$ has two square roots of order 12, and their cubes have order 4. Their values leave $`\mathbb Q(\omega)`$, and products of conjugates return to it.

Let $`n`$, $`\bar\pi_p`$ and $`b'`$ be as in (184), with $`U_\psi`$ and $`c`$ as there: $`c = 9`$ at even $`\psi`$ and 4 at odd $`\psi`$. At $`p \equiv 1 \pmod{12}`$ let $`\chi_p`$ have order 12 and $`\chi_p^2 = (\cdot/\pi_p)_6`$, and at $`p \equiv 7 \pmod{12}`$ read $`\chi_p^a`$ as $`(\cdot/\pi_p)_6^{a/2}`$, $`a`$ even. Let $`\psi = \prod_p \chi_p^{a_p}`$ with some $`a_p`$ odd, and write $`\psi^k`$ for $`\prod_p \chi_p^{k a_p}`$. Then $`\psi^7`$ is the conjugate of $`\psi`$ over $`\mathbb Q(\omega)`$, and:

```math
\text{(194)}\quad (U_\psi U_{\psi^7})^3 = c^3 B^3 \prod_p \bar\pi_p^{f_p}, \quad f_p = \frac{a_p + (7a_p \bmod 12)}{4}, \quad B \in \mathbb Z, \qquad T_\psi = \frac{U_\psi U_{\bar\psi}}{c \prod_p \bar\pi_p} = x + y\sqrt3, \quad x, y \in \mathbb Z
```

and $`T_{\psi^5} = x - y\sqrt3`$.

- $`f_p`$ is 2, 3 and 4 at $`a_p \in \{1, 7\}`$, $`\{3, 9\}`$ and $`\{5, 11\}`$, and $`a_p/2`$ at $`a_p`$ even, the exponent of (184). $`T_\psi`$ is the $`T_\varphi`$ of (184), which leaves $`\mathbb Z`$ for $`\mathbb Z[\sqrt3]`$ at order 12. At order 4, $`y = 0`$.
- Unlike the fourth powers of (193), the cube keeps the sign of $`B`$. It is $`+`$ at half the values, and not set by $`p \bmod 72`$, by $`\lambda_p`$ or by the quartic characters of $`-1`$, 2, 3 and 6. (263) below fixes it, through the class of $`B`$ mod 4.
- [duodecic.py](../laws/duodecic.py) checks it at every prime $`\equiv 1 \pmod{12}`$ below 2000, 537 $`n`$ with two primes below 30,000 and four with three: 7,559 nonzero products and 3,747 values of $`T_\psi`$. With $`\pi_p`$ for $`\bar\pi_p`$ neither is real, and with $`\bar\psi`$ for $`\psi^7`$ no cube is that of an integer.
- The $`L`$-values are those of (183). (194) is checked only, and no source found gives it.

## Every order

(184) and (194) are cases of one law at every order. Let $`n`$, $`\bar\pi_p`$, $`b'`$, $`U_\psi`$ and $`c`$ be as there. At each $`p \mid n`$ let $`g_p`$ be a primitive root with $`g_p^{(p-1)/6} \equiv -w_1^2 \pmod p`$ and $`\chi_p(g_p) = e^{2\pi i/(p-1)}`$, so that $`\chi_p^{(p-1)/6} = (\cdot/\pi_p)_6`$. Let $`\psi = \prod_p \psi_p`$ with $`\psi_p = \chi_p^{(p-1)a_p/m_p}`$ of order $`m_p \gt 1`$, and $`m = \mathrm{lcm}(m_p) \nmid 6`$. Let $`G`$ be the $`h \bmod m`$ prime to $`m`$, with $`h \equiv 1 \pmod 3`$ when $`3 \mid m`$. The $`\psi^h`$, $`h \in G`$, are the conjugates of $`\psi`$ over $`\mathbb Q(\omega)`$, and:

```math
\text{(196)}\quad \prod_{h \in G} U_{\psi^h}^6 = \varepsilon_\psi\, c^{3\lvert G \rvert} S^3 \prod_{p \mid n} \bar\pi_p^{f_p}, \qquad f_p = 6 \sum_{h \in G} \Bigl\langle \frac{a_p h}{m_p} \Bigr\rangle, \qquad S \in \mathbb Z_{\gt 0}
```

with $`\langle \cdot \rangle`$ the fractional part.

- When $`\lvert G \rvert`$ is even, $`\varepsilon_\psi = 1`$ and $`S = B^2`$, so the product of the $`U_{\psi^h}^3`$ is $`\pm c^{3\lvert G \rvert/2} B^3 \prod_p \bar\pi_p^{f_p/2}`$. At $`m = 4`$ and 12, (263) fixes the sign. At the other orders with $`\lvert G \rvert`$ even, nothing found fixes it.
- $`\lvert G \rvert`$ is odd exactly when $`m`$ is $`3^k`$ or $`2 \cdot 3^k`$. There $`\varepsilon_\psi`$ is that of (184), with $`n_1`$ the product of the $`p`$ where $`\psi_p`$ has even order, and $`n_2 = n/n_1`$. At a prime it is $`-1`$ at order $`9, 27, 81, \ldots`$, and $`\lambda_p`$ at order $`18, 54, 162, \ldots`$.
- At $`m \mid 6`$, $`\lvert G \rvert = 1`$ and this is (184). At $`m = 4`$ and 12 it is (194).
- $`f_p`$ is a Stickelberger sum, and $`\pi_p`$ never enters.
- [hexorbits.py](../laws/hexorbits.py) checks it at every prime $`\equiv 1 \pmod 6`$ below 1500 at all 321 orders that occur, up to 1488, and at the 359 $`n \lt 12{,}000`$ with two primes and four with three at every $`m \le 54`$. That is 16,167 nonzero products, with $`S`$ an integer wherever it is below $`10^9`$ at odd $`\lvert G \rvert`$, and $`B`$ wherever it is below $`10^7`$ at even $`\lvert G \rvert`$: 15,380 in all.
- It holds at none with $`\pi_p`$ for $`\bar\pi_p`$, or with the $`f_p`$ of $`\bar\chi_p`$. At odd $`\lvert G \rvert`$ it holds at none with $`\varepsilon_\psi = 1`$, with the symbol turned, or with $`n_1`$ the primes where $`\psi_p`$ has order $`m`$.
- The $`L`$-values are those of (183) at each $`\psi^h`$. (196) is checked only, and no source found gives it.

The product over all of $`(\mathbb Z/m)^\times`$ is fixed itself, up to sign. At $`3 \nmid m`$ that is the orbit $`G`$, and at $`3 \mid m`$ the two orbits over $`\mathbb Q(\omega)`$ together. With $`\bar\Pi = \prod_p \bar\pi_p`$, at every $`m \gt 2`$, $`m = 3`$ and 6 included:

```math
\text{(198)}\quad \prod_{h \in (\mathbb Z/m)^\times} U_{\psi^h} = T\, (c\, \bar\Pi)^{\varphi(m)/2}, \qquad T \in \mathbb Z
```

- At $`3 \nmid m`$, every $`f_p = 3\lvert G \rvert`$ and $`T^2`$ is the $`S`$ of (196). At $`m = 4`$, $`T`$ is the $`T_\psi`$ of (194). The sign of $`T`$ is $`+`$ at about half the values.
- At $`3 \mid m`$ the product over one orbit is a real number times a cube root of unity. No cubic residue symbol of a small element, of $`w_1`$, or of the coordinates of $`\pi_p`$ fixes which root.
- [hexorbits.py](../laws/hexorbits.py) checks it on the range of (196), at $`m = 3`$ and 6 too: 8,007 products, 5,395 of them at $`3 \mid m`$, with $`T`$ an integer at the 7,142 where $`\lvert T \rvert \lt 10^7`$. With $`\Pi`$ for $`\bar\Pi`$ the quotient is never real.
- (198) is checked only, and no source found gives it. It is the analog of (197) over $`\mathbb Q(\sqrt{-3})`$, with no root of unity. (201) on [pairs.md](pairs.md) puts each pair $`U_\psi U_{\bar\psi}/(c \bar\Pi)`$ in $`\mathbb Z[\zeta_m]^+`$, with $`T`$ its norm.

## The sign at order 12

(194) leaves the sign of $`B`$ open. It is fixed by the class of $`B`$ mod 4, which is one Legendre symbol at each prime of $`n`$ where $`\psi_p`$ has order 4 or 12. Let $`n`$, $`\bar\pi_p`$, $`\psi`$, $`c`$ and $`f_p`$ be as in (194), and $`B`$ the integer with $`(U_\psi U_{\psi^7})^3 = c^3 B^3 \prod_p \bar\pi_p^{f_p}`$, a real cube root, so that $`B`$ has a sign. Let $`n_o`$ be the primes with $`a_p`$ odd, where $`\psi_p`$ has order 4 or 12 and $`p \equiv 1 \pmod{12}`$, $`n_s`$ the primes with $`a_p = 2, 6, 10`$, where $`\psi_p`$ has order 2 or 6, and $`n_e`$ the product of the primes of $`n`$ outside $`n_o`$. At $`p \in n_o`$ let $`w_1 \equiv \omega \pmod{\pi_p}`$ and $`i^2 \equiv -1 \pmod p`$. For an integer $`m \ne 0`$ let $`\eta(m) = \pm 1`$ be the class of $`m/(-2)^v`$ mod 4, $`v = v_2(m)`$, and let $`\lambda_p`$ be that of (184). Then:

```math
\text{(263)}\quad \eta(B) = (-1)^{\lvert n_o \rvert} \Bigl(\frac{n_e}{n_o}\Bigr) \prod_{p \in n_o} \delta_p \prod_{p \in n_s} \lambda_p, \qquad \delta_p = \Bigl(\frac{w_1 + i}{p}\Bigr)
```

- $`\delta_p`$ is the Legendre symbol, the same at $`i`$ and $`-i`$, as $`(w_1 + i)(w_1 - i) = -w_1`$ is a square. At a prime, $`n_o = \{p\}`$ and $`n_s`$ and $`n_e`$ are empty, so $`\eta(B) = -\delta_p`$: $`B \equiv -\delta_p\, (-2)^v \pmod{2^{v+2}}`$, and $`B \equiv -\delta_p \pmod 4`$ at odd $`B`$. At $`n`$ each prime of $`n_s`$ adds the factor $`\lambda_p`$ and the primes outside $`n_o`$ the Jacobi symbol mod $`n_o`$, as in the sign of (184).
- With $`s`$ of order 12 mod $`p`$ and $`s^4 \equiv w_1`$, $`\delta_p = (-1)^{(p-1)/12} \bigl(\frac{1 + s}{p}\bigr)`$: the quadratic symbol of the unit $`1 + \zeta_{12}`$ at the prime of $`\mathbb Z[\zeta_{12}]`$ over $`\pi_p`$ with $`\zeta_{12} \mapsto s`$, times $`\psi_p(-1)`$. As $`(1 + \zeta_{12})^2 = \zeta_{12}(2 + \sqrt3)`$, it is a quartic symbol of $`2 + \sqrt 3`$. It mixes the cubic datum $`w_1`$ and the quartic datum $`i`$ of $`p`$.
- Proved from (194). $`(U_\psi U_{\psi^7})(U_{\psi^5} U_{\psi^{11}}) = (U_\psi U_{\bar\psi})(U_{\psi^5} U_{\bar\psi^5}) = c^2\, \bar\Pi^2\, T_\psi T_{\psi^5}`$, and $`f_p`$ at $`\psi`$ and $`\psi^5`$ add to 6, as the residues of $`a`$, $`7a`$, $`5a`$ and $`11a`$ mod 12 add to 24 at every $`a \not\equiv 0`$. So $`(B(\psi) B(\psi^5))^3 = (T_\psi T_{\psi^5})^3`$ and $`B(\psi)\, B(\psi^5) = x^2 - 3y^2`$ as integers, the $`T`$ of (198) at $`m = 12`$.
- Every $`x^2 - 3y^2 \ne 0`$ has $`\eta = 1`$: write $`(x, y) = 2^k (x', y')`$ with $`x'`$ or $`y'`$ odd. One odd and one even gives $`x'^2 - 3y'^2 \equiv 1 \pmod 4`$, and both odd gives 6 mod 8, which is $`-2`$ times a number $`\equiv 1 \pmod 4`$. So $`\eta(B(\psi)) = \eta(B(\psi^5))`$: the sign of $`B`$ is one bit for the pair $`\{\psi, \psi^5\}`$. Their product has the sign of $`N(T_\psi)`$, which (202) and (212) give at a prime, as $`T_\psi = \beta_\psi`$.
- $`B/(-3)^{v_3}`$ is also $`\equiv \eta(B) \pmod 3`$, and $`\lvert B \rvert`$ has no prime $`\equiv 5, 7 \pmod{12}`$ to an odd power. $`\mathbb Z[\sqrt3]`$ has class number 1, and the sign of the norm of a generator of an ideal is fixed by the class of the norm mod 4, so every integer $`m`$ with these properties and $`m/(-2)^v \equiv 1 \pmod 4`$ is a norm $`x^2 - 3y^2`$. Hence $`B = \eta\, N(\gamma)`$ with $`\gamma \in \mathbb Z[\sqrt3]`$. As $`-1`$ is no norm, $`\eta`$ is the part of the sign that $`\lvert B \rvert`$ does not give. The two classes agree by the product formula for the Hilbert symbol $`(\cdot, 3)`$.
- At order 4, $`\psi^7 = \bar\psi`$, $`B`$ is $`\beta_\psi`$ of (201), and (263) holds there. At a prime $`\psi^3`$ has order 4 and $`\eta(B(\psi)) = \eta(B(\psi^3))`$: the order 12 bit is the class mod 4 of the integer that (212) reads from $`\mathcal O/3\mathcal O`$.
- [duodecic_sign.py](../laws/duodecic_sign.py) checks (263) at 662 values of $`B`$ at the primes $`\equiv 1 \pmod{12}`$ below 12,000, where the law was fit, and at 1,788 more at the 919 primes from 12,000 to 50,000, held out. The form at $`n`$ was read off the values at the $`n`$ below 40,000 with two primes $`\equiv 1 \pmod{12}`$. It holds at all 2,765 values at the 240 $`n`$ below 12,000 with two primes, at 7,333 at the 599 from 12,000 to 40,000, and at 8,517 at the 126 $`n`$ with three primes up to 45,000, which were not used to read it, as were the values at the $`n`$ with a prime $`\equiv 7 \pmod{12}`$. That is 21,065 values, with $`B \gt 0`$ at 10,498. $`\delta_p`$ is also the symbol of $`1 + s`$ at all 1,264 primes of those ranges, and at the primes, $`\eta(B(\psi)) = \eta(B(\psi^3))`$ at 1,182 of 1,182.
- Search at the primes below 36,000, fit below 12,000 and held out above, on 893 values of $`B`$: 180 bits, the 12th power residue symbols modulo a prime over $`\pi_p`$ of 24 elements of $`\mathbb Z[\zeta_{12}]`$ (among them $`1 + i`$, $`\sqrt3`$, $`2 + \sqrt3`$, $`1 + \sqrt3`$, $`\omega`$ and the primes up to 13), the signs and residues of $`x`$ and $`y`$, the coordinates of $`\pi_p`$ mod 2, 3, 4, 8 and 9, and $`p`$ mod 8 to 144. For the sign of $`B`$, no set of the bits fits the 178 and 149 values at $`\psi`$ and $`\psi^5`$ below 12,000, and the best one, two and three bits are right at 45 to 59% of the values held out. For $`\eta(B)`$, the one bit $`(i + \omega)`$ is right at all 297 and 269.
- Controls, counted where they predict another value. $`w_1^2`$ for $`w_1`$, which is $`\pi_p`$ for $`\bar\pi_p`$, is right at 0 of 14,369; the raw sign of $`B`$ for $`\eta`$ at 0 of 10,231; the value at the next $`n`$ in the list at 0 of 8,128. Without $`(-1)^{\lvert n_o \rvert}`$ it is right at 0 of 16,909, without $`\prod \lambda_p`$ at 0 of 7,438, and without $`(n_e/n_o)`$ at 0 of 8,758. With $`\bar\psi`$ for $`\psi^7`$ the cube is an integer at 0 of 11,238, and with $`\pi_p`$ for $`\bar\pi_p`$ it is real at 0 of 21,065.
- (263) is checked only, and no source found gives it.
