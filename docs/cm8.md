# Congruences between weights

Notation is on [notation.md](notation.md). What is checked, the controls and the scripts are on [status2.md](status2.md).

(137)–(156) compare the values $`X_j`$ of (134) at weights $`2j + 2`$ mod powers of a prime $`p`$. As $`\varphi_u^{(j)} N^{-(j+1)} = \varphi_u^{(0)} N^{-1} (\beta/\bar\beta)^j`$, $`X_j`$ is the value at $`s = 1`$ of the twist of $`\varphi_u^{(0)}`$ by the anticyclotomic character $`(\beta/\bar\beta)^j`$. Mod $`p^{n+1}`$ that character depends only on $`j`$ mod $`(p - 1)p^n`$ where $`p`$ splits and mod $`(p + 1)p^n`$ where $`p`$ is inert. Mod $`\mathfrak p`$ it does not depend on $`j`$ where $`p = \mathfrak p^2`$ ramifies. Where $`p`$ splits these are the Kummer congruences of the $`p`$-adic $`L`$-function of [Katz](https://web.math.princeton.edu/~nmk/old/padicinterp.pdf). Weight 2 brings one Euler factor for each prime $`\mathfrak q \mid p`$ where $`E_D`$ has good reduction, the count $`N_{\mathfrak q} = \#\tilde E_D(\mathbb F_{\mathfrak q})`$, and the higher weights bring none.

(137) is $`p = 2`$ at $`d = 7`$, for every pair of weights from 2 to 10. It contains (134) and (135), and completes (135) at the seven units where it failed. (138) and (139) are $`p = 3`$ at $`d = 2`$ and 11, $`p = 5`$ over $`\mathbb Q(i)`$ and at $`d = 19`$, and $`p = 7`$ at $`d = 19`$. (142) is the next level at $`p = 3`$, mod 9 where $`(p - 1)p = 6`$ divides $`j' - j`$, with the Euler factors at all weights. (140) and (141) are the inert primes 3 and 2, where the Euler factor is a unit. (145) is the inert primes 3 and 5 at weights 2 to 24, with a floor that limits (140). (143) and (144) are the ramified prime $`p = d`$, where all weights meet, with one constant $`\gamma_d = c_4^2/2c_6`$ for each field. (148) and (152) are the Kummer congruences of every order at split odd $`p`$ and at $`p = 2`$, with the Euler factors at every weight and $`a_{\mathfrak q}^2`$, the square of the Hasse invariant, at each step. (150) is the floor at every inert odd $`p`$, and (151) the digit above it, with the Eisenstein series $`E_{p+1}`$ at the CM point. (146), (147) and (149) are the next digits at the ramified prime: (149) bounds the differences in $`j`$, so the values extend to $`\mathbb Z_p`$, and (147) is their functional equation, with a second constant $`G_d`$ for each field. (153) and (154) are $`p = 2`$ over $`\mathbb Q(i)`$, where 2 ramifies: the floors of (108) and (109) at every weight, reached at one weight exactly where they are reached at all, and a bound on the differences in $`j`$. (155) is $`p = 2`$ over $`\mathbb Q(\sqrt{-2})`$: the floors of (77)–(80) at every weight, reached on a set of weights exactly where the Rédei determinant is 1.

## p = 2 at d = 7

With $`d = 7`$ and $`X_j(u)`$, $`f_u`$ and $`e`$ of (134), let $`F_0 = k + f_u`$, $`F_j = k + j + 1 + e`$ for $`j \ge 1`$, and $`\delta_j(u) = v_2(X_j(u)) - F_j`$, with $`\delta = \infty`$ at a zero. Let $`\mathfrak q`$ run over the primes $`z_7`$, $`\bar z_7`$ where $`\varepsilon_u`$ is unramified, so where $`E_D`$ has good reduction. There $`N_{\mathfrak q} = 3 - a_{\mathfrak q}`$ is 2 or 4. Let $`m`$ be the number of $`\mathfrak q`$ with $`N_{\mathfrak q} = 4`$. For $`0 \le j \lt j' \le 4`$ let $`b = v_2(j' - j) + 1`$ and $`u' = (-1)^{j'-j} u`$. Then at all 16 units and both parities

```math
\text{(137)}\quad \delta_j(u) \ge 0, \qquad \min(\delta_{j'}(u'), b) = \min(\delta_j(u) + [j = 0]\, m,\ b)
```

and each $`F_j`$ is reached in every class. So

```math
\frac{X_{j'}(u')}{2^{F_{j'}}} \equiv \pm \Bigl(\prod_{\mathfrak q} \frac{N_{\mathfrak q}}{2}\Bigr)^{[j = 0]} \frac{X_j(u)}{2^{F_j}} \pmod{2^b}
```

a congruence mod 2 between weights $`2j + 2`$ and $`2j' + 2`$, mod 4 when $`j' - j = 2`$ and mod 8 when $`j' - j = 4`$.

- (134) is (137) at $`j \le 2`$ without $`m`$, and (135) is (137) at $`(j, j') = (0, 1)`$ at the nine units of (135), where $`m = 0`$.
- At the other seven units $`u = 1`$ has two good primes and six units one. Where $`N_{\mathfrak q} = 4`$, $`X_1(-u)`$ is above its floor whatever $`X_0(u)`$ is, which is why (135) failed there.
- $`m \gt 0`$ at 2,306 of the 9,824 values checked. One bit more than $`b`$ fails at every pair, and so does $`m`$ left out wherever $`j = 0`$.

The congruences hold at every order. Let $`\mathfrak q = (\pi)`$ run over the good primes over 2 as above, with $`\varphi_u(\mathfrak q) = \pm\pi`$ read in $`K_{\mathfrak q} = \mathbb Q_2`$, let $`E_j(u)`$ be the $`\mathfrak q`$-Euler factors at $`s = j + 1`$ as in (142), $`u_j = (-1)^j u`$, and

```math
Z_j(u) = \pm \frac{E_j(u_j)\, X_j(u_j)}{2^{F_j + [j = 0]\, \#\mathfrak q}}
```

with $`\#\mathfrak q`$ the number of good $`\mathfrak q`$ and the signs that make $`Z_j \equiv 1 \pmod 4`$. As $`v_2(E_0) = \#\mathfrak q + m`$, $`Z_0`$ is odd exactly where $`\delta_0(u) = m = 0`$. There every $`Z_j`$ is odd, and with $`(\nabla Z)_j = Z_{j+1} - Z_j`$, at every $`\ell`$ and $`j`$

```math
\text{(152)}\quad v_2(\nabla^\ell Z_j(u)) \ge 2 \lceil \ell/2 \rceil
```

and the bound is reached at every $`\ell`$. At $`\ell = 1`$ and 2 it follows from the signs; from $`\ell = 3`$ on it does not. Through $`Z_{j+n} - Z_j = \sum_\ell \binom{n}{\ell} \nabla^\ell Z_j`$ it gives $`Z_{j+n} \equiv Z_j \pmod{2^{v_2(n) + 1}}`$ at $`n \le 4`$, the shape of (137), with the Euler factors at every weight.

- With one prime below 200 and products of two below 600, and $`j \le 15`$ at all of them, $`Z_0`$ is odd in 204 runs and even in 292. In the 204, (152) holds at every $`\ell \le 15`$: at all 3,060 differences at $`\ell = 1`$, down to all 204 at $`\ell = 15`$. With the 15 primes below 150 and $`j \le 31`$, it holds in all 96 runs to $`\ell = 31`$.
- The bound is reached at every $`\ell`$: at 1,650 of the 3,060 differences at $`\ell = 1`$, and 58 of 204 at $`\ell = 15`$. Without $`E_j`$ it holds at $`\ell \le 2`$ and fails from $`\ell = 3`$ on, at 85 of 150 differences at $`\ell = 15`$ and 39 of 69 at $`\ell = 31`$. With $`u`$ for $`u_j`$ it holds at even $`\ell`$ and fails at odd $`\ell \ge 3`$, at 60 of 84 at $`\ell = 15`$.
- At odd $`\ell`$ the bound is $`2^{\ell + 1}`$, one power more than the $`p^\ell`$ of (148). No source found gives (152).

At odd $`\ell \ge 3`$ the bound is reached at the $`j`$ of one parity, or at none:

```math
\text{(156)}\quad v_2(\nabla^\ell Z_j(u)) = \ell + 1 \iff \nabla^2 Z_0 \equiv 4 \pmod 8 \text{ and } j \equiv j_\ell \pmod 2
```

with $`j_\ell = 0`$ exactly where the bound is reached at $`(\ell_0, 0)`$, $`\ell_0 \in \{3, 5\}`$, $`\ell_0 \equiv \ell \pmod 4`$: where $`\nabla^3 Z_0 \equiv 16 \pmod{32}`$ at $`\ell \equiv 3`$, and where $`\nabla^5 Z_0 \equiv 64 \pmod{128}`$ at $`\ell \equiv 1 \pmod 4`$. So where $`8 \mid \nabla^2 Z_0`$, that is where the even bound of (152) is not reached, the odd bound is reached nowhere; elsewhere it is reached at half the $`j`$, the same half at each $`\ell`$ of a class mod 4. With one prime it is the same half at every $`\ell`$.

- (156) holds at all 9,996 pairs $`(\ell, j)`$ with odd $`3 \le \ell \le 15`$ in the 204 runs of (152), and at all 21,600 with $`\ell \le 31`$ in the 96 runs at one prime below 150. The bound is reached at even $`j`$ in 58 and 32 runs, at odd $`j`$ in 46 and 22, and nowhere in 100 and 42.
- With one prime, the halves at $`\ell \equiv 1`$ and $`3 \pmod 4`$ agree in all 72 and 54 runs with $`\nabla^2 Z_0 \equiv 4 \pmod 8`$; with two primes they differ in 14 of 32.
- Controls: the same rule one level up, $`v_2 = \ell + 2`$ decided by $`\ell = 3`$ at $`j \bmod 2`$ or $`j \bmod 4`$, holds at 7,468 and 7,718 of the 9,996. Without $`E_j`$ (156) fails in 70 of 150 runs, and with $`u`$ for $`u_j`$ in 42 of 84.
- No source found gives (156).

## Split odd p

Let $`K = \mathbb Q(i)`$, $`\mathbb Q(\sqrt{-2})`$, $`\mathbb Q(\sqrt{-11})`$ or $`\mathbb Q(\sqrt{-19})`$, with $`\mathfrak n`$, $`u`$, the parity and $`\varphi_u^{(j)}`$ as in (134), and over $`\mathbb Q(i)`$ as in (108) with $`\varepsilon`$ raised to $`2j + 1`$. Normalize $`X_j(u)`$ by $`\Omega = \lvert \eta(i) \rvert^2`$ over $`\mathbb Q(i)`$, $`\lvert \eta(\sqrt{-2}) \rvert^2 \sqrt 2`$ at $`d = 2`$ and $`\lvert \eta(\omega) \rvert^2`$ at 11 and 19. Over $`\mathbb Q(i)`$ multiply it by the least $`2^{s(2j+1)/4}`$, $`0 \le s \le 3`$, that makes it an integer; $`s`$ is the same at every weight where $`X_0 \ne 0`$. $`X_j`$ is an integer at every $`\mathfrak n`$ computed. Let $`p = \mathfrak q \bar{\mathfrak q}`$ split, and for each $`\mathfrak q \mid p`$

```math
N_{\mathfrak q} = N(1 - \varphi_u(\mathfrak q)) = p + 1 - a_{\mathfrak q}, \qquad a_{\mathfrak q} = \varphi_u(\mathfrak q) + \overline{\varphi_u(\mathfrak q)}
```

which is $`\#\tilde E_D(\mathbb F_{\mathfrak q})`$ where $`\varphi_u`$ is the character of $`E_D`$. Let $`a`$ be the number of $`\mathfrak q`$ with $`p \mid N_{\mathfrak q}`$. Then at $`(p, d) = (5, 1)`$, $`(3, 2)`$, $`(3, 11)`$, $`(5, 19)`$ and $`(7, 19)`$, at every unit and parity,

```math
\text{(138)}\quad X_{j+p-1}(u) \equiv \pm E_j\, X_j(u) \pmod p, \qquad E_0 = N_{\mathfrak q} N_{\bar{\mathfrak q}}, \quad E_j = a_{\mathfrak q}^2 \text{ for } j \ge 1
```

```math
\text{(139)}\quad v_p(X_{p-1}(u)) \ge a
```

checked at $`j = 0`$, and at $`j = 1`$ for $`p = 3`$ and 5. $`a_{\mathfrak q}^2`$ is the same at both $`\mathfrak q`$. So $`p \mid X_{p-1}`$ where $`a \gt 0`$, and $`p \mid X_0 \iff p \mid X_{p-1}`$ where $`a = 0`$.

- $`N_{\mathfrak q}`$ is 4 or 8 over $`\mathbb Q(i)`$, 2 or 6 at $`d = 2`$, 3 or 5 at $`d = 11`$, and 5 or 7 at $`d = 19`$ for $`p = 5`$ and 5 or 11 for $`p = 7`$. So $`a = 0`$ everywhere over $`\mathbb Q(i)`$ and at $`p = 7`$, and there (138) is $`p \mid X_0 \iff p \mid X_{p-1}`$ with $`E_0`$ fixing the sign.
- With one prime below 2,500 and products of two below 6,000, (138) holds at all 10,312 values at $`j = 0`$ and all 6,120 at $`j = 1`$. Without $`E_0`$ 5,279 pass, and mod $`p^2`$ 4,908 and 2,254.
- (139) follows from (138) at $`a = 1`$ but not at $`a = 2`$, where $`p^2 \mid X_{p-1}`$ though (138) fails mod $`p^2`$.
- $`\beta^{p-1} \equiv 1 \pmod{\mathfrak q}`$ would suggest the shift $`(p - 1)/2`$ as well, but $`(\beta/\bar\beta)^{(p-1)/2}`$ is not 1 mod $`\mathfrak q`$, and the shift fails. At $`p = 3`$, $`3 \mid X_1`$ at 5 of the 32 values at $`d = 2`$ where $`3 \nmid E_0 X_0`$, and at 11 of 38 at $`d = 11`$.

## The next level at p = 3

At $`d = 2`$ and 11, where $`3 = \mathfrak q \bar{\mathfrak q}`$, let $`\alpha_{\mathfrak q} = \varphi_u(\mathfrak q)`$ and

```math
E_j = \prod_{\mathfrak q \mid 3} \Bigl(1 - \frac{\varphi_u^{(j)}(\mathfrak q)}{3^{j+1}}\Bigr) = \prod_{\mathfrak q \mid 3} \Bigl(1 - \frac{\alpha_{\mathfrak q}^j}{\bar\alpha_{\mathfrak q}^{j+1}}\Bigr)
```

with each factor read in $`K_{\mathfrak q} = \mathbb Q_3`$, where $`\alpha_{\mathfrak q}`$ has valuation 1. These are the $`\mathfrak q`$-Euler factors of $`L(\varphi_u^{(j)}, s)`$ at the center $`s = j + 1`$. Then at every unit and parity

```math
\text{(142)}\quad X_{j+6}(u) \equiv \pm E_j\, X_j(u) \pmod 9
```

checked at $`j = 0`$ and 1. As $`(p - 1)p = 6`$, this is the second level of the Kummer congruences, $`\beta^{2j+13} \equiv \beta^{2j+1} \pmod{\mathfrak q^2}`$, with the Euler factors removed.

- With $`p`$ for 3 in $`E_j`$, at any split $`p`$, $`E_0 \equiv \pm N_{\mathfrak q} N_{\bar{\mathfrak q}} / a_{\mathfrak q}^2 \pmod p`$ and $`E_j \equiv 1 \pmod p`$ for $`j \ge 1`$. At $`p = 3`$, $`a_{\mathfrak q}^2 \equiv 1`$, so (142) gives (138). Mod 9 they differ, and the $`E_j`$ of (138) fails at $`d = 2`$ and at $`j = 1`$.
- With one prime below 1,000 and products of two below 2,500, (142) holds at all 3,360 values. Mod 27 1,548 pass, and with $`+`$ for $`\pm`$ 2,176.
- At $`p = 5`$ and $`d = 19`$, $`a_{\mathfrak q} = \pm 1`$. At $`p = 7`$, $`a_{\mathfrak q} = \pm 3`$ and $`1/a_{\mathfrak q}^2 \equiv 4 \pmod 7`$, so there (138) holds with $`N_{\mathfrak q} N_{\bar{\mathfrak q}}`$ and not with this $`E_0`$.

## Every order at split p

Let $`d`$ be 7, 11, 19 or 43, with $`X_j(u)`$ normalized by $`\Omega = \lvert \eta(\omega) \rvert^2`$ at the 16 or 8 units, and $`p = \mathfrak q \bar{\mathfrak q}`$ split and prime to $`\mathfrak n`$. Let $`E_j`$ be the Euler factors of (142) with $`p`$ for 3, and $`[a_{\mathfrak q}^2]`$ the Teichmüller lift of $`a_{\mathfrak q}^2 \bmod p`$. In each class $`j = j_0 + (p - 1)t`$, $`0 \le j_0 \lt p - 1`$, where $`p \nmid E_{j_0} X_{j_0}(u)`$, let

```math
Z_j(u) = \pm [a_{\mathfrak q}^2]^{-t} E_j X_j(u)
```

with the signs that make $`Z_j \equiv Z_{j_0} \pmod p`$. With $`(\nabla Z)_j = Z_{j+p-1} - Z_j`$, at every $`\ell`$ and $`j`$

```math
\text{(148)}\quad \nabla^\ell Z_j(u) \equiv 0 \pmod{p^\ell}
```

At $`\ell = 1`$ this is (138): $`E_j \equiv 1 \pmod p`$ for $`j \ge 1`$, which leaves $`a_{\mathfrak q}^2`$. At $`\ell = 2`$ and $`p = 3`$ it gives (142). These are the congruences of the moments of a measure, the shape of Katz's $`p`$-adic $`L`$-function, with the square of the Hasse invariant $`a_{\mathfrak q} \bmod p`$ at each step of $`p - 1`$.

- With one prime below 200 and products of two below 600, and $`j \le 15`$ at all of them, or 13 at $`d = 43`$, (148) holds at all 8,897 classes, at every order reached: 7 at $`(d, p) = (11, 3)`$, 3 at $`(11, 5)`$ and $`(19, 5)`$, 2 at $`(19, 7)`$, and 1 at $`(7, 11)`$, $`(19, 11)`$, $`(43, 11)`$ and $`(43, 13)`$. With the 15 primes below 150 at $`d = 7`$ and $`j \le 31`$, it holds at all 1,989, 2,109 and 831 classes at $`p = 11`$, 23 and 29.
- One power of $`p`$ more holds at 8% to 36% of the classes at each $`(d, p)`$ and order. Without $`E_j`$ the share that passes falls with the order, to none at $`(11, 3)`$ from order 3. Without $`[a_{\mathfrak q}^2]^{-t}`$ no class passes where $`a_{\mathfrak q}^2 \not\equiv 1`$.
- (138) at $`j \ge 1`$ was checked only at $`p = 3`$ and 5, where $`a_{\mathfrak q}^2 \equiv \pm 1`$. With $`E_j = 1`$ there, it fails at all 1,931 classes at $`(19, 7)`$, where $`a_{\mathfrak q}^2 \equiv 2`$.
- $`a_{\mathfrak q}^2 \equiv E_{p-1}(c_4/36,\, c_6/216)^2 \pmod p`$ at all nine $`(d, p)`$ with $`p \ge 5`$, with $`c_4`$, $`c_6`$ of the ramified section below. This is Deligne's congruence: $`E_{p-1}`$ lifts the Hasse invariant, which at an ordinary point is the unit root of Frobenius mod $`p`$.

## Inert p

Let $`K`$ be one of the six fields $`\mathbb Q(i)`$, $`\mathbb Q(\sqrt{-7})`$, $`\mathbb Q(\sqrt{-19})`$, $`\mathbb Q(\sqrt{-43})`$, $`\mathbb Q(\sqrt{-67})`$, $`\mathbb Q(\sqrt{-163})`$ where 3 is inert, with $`X_j(u)`$ as above at the 4, 16 or 8 units. In $`\mathcal O/3 = \mathbb F_9`$, $`\bar\beta \equiv \beta^3`$, so $`(\beta/\bar\beta)^4 = \beta^{-8} \equiv 1`$ and weights $`2j + 2`$ and $`2j + 10`$ meet. At every unit and parity

```math
\text{(140)}\quad X_{j+4}(u) \equiv \pm X_j(u) \pmod 3
```

at $`j = 0`$ and 1, so $`3 \mid X_j(u) \iff 3 \mid X_{j+4}(u)`$. It fails at $`j = 2`$, by the floor of (145). At inert $`p`$, $`\varphi_u((p)) = \pm p`$, so the Euler factor $`N_{(p)} = (p \mp 1)^2`$ is prime to $`p`$, and (140) is the shape of (138) with $`E_0 = 1`$.

At inert $`p`$ in general $`\bar\beta \equiv \beta^p`$, so $`(\beta/\bar\beta)^j`$ depends on $`j`$ mod $`p + 1`$. With $`r`$ the residue of $`j`$ mod $`p`$, let

```math
\kappa_j = \max\bigl(0,\ v_p(j!) - r\bigr)
```

so $`\kappa_j = 0`$ for $`j \lt p`$. At $`p = 3`$ and 5, at each of $`d = 7, 19, 43, 67, 163`$ where $`p`$ is inert, at every unit, parity and $`j \le 11`$,

```math
\text{(145)}\quad v_p(X_j(u)) \ge \kappa_j, \qquad X_{j+p+1}(u) \equiv \pm (N\mathfrak f\, N\mathfrak n)^{(p+1)/2} X_j(u) \pmod p \ \text{ where } \kappa_j = \kappa_{j+p+1} = 0
```

with $`N\mathfrak f`$ the norm of the conductor of $`\varphi_u`$, and each floor $`\kappa_j`$ is reached. At $`p = 3`$ the factor is 1 mod 3, and (145) is (140) at $`j = 0`$ and 1.

At every inert odd $`p`$, at each of the six fields $`d = 7, 11, 19, 43, 67, 163`$ where it is inert, at every unit, parity and $`j`$,

```math
\text{(150)}\quad v_p(X_j(u)) \ge v_p(j!) - \lfloor j/(p + 1) \rfloor
```

and the least $`v_p(X_j(u))`$ over $`\mathfrak n`$ and $`u`$ is the same at every field. It is

```math
v_p(j!) + \min_{0 \le t \le \lfloor j/(p+1) \rfloor} \Bigl(v_p\tbinom{j}{t} - t\Bigr)
```

at every $`(p, j)`$ checked but $`(3, 31)`$, where it is one more. So $`\kappa_j`$ of (145) is the least only to $`j = 11`$ at $`p = 3`$ and $`j = 14`$ at $`p = 5`$: at $`p = 3`$, $`\kappa_{12} = 5`$ and the least is 2.

Where the minimum is at $`t = \lfloor j/(p + 1) \rfloor`$ only, write $`j = j_0 + (p + 1)t`$, $`0 \le j_0 \le p`$. Let $`B_p = E_{p+1}(c_4/36,\, c_6/216) \bmod p`$, the Eisenstein series $`E_{p+1}`$ written in $`E_4`$ and $`E_6`$ and taken at the CM point, with $`c_4`$ and $`c_6`$ of the curve of the ramified section below. As $`p`$ is inert, $`E_D`$ is supersingular at $`p`$, and $`E_{p-1}`$, which is the Hasse invariant mod $`p`$, vanishes there; $`B_p`$ does not. Where $`v_p(X_{j_0}(u)) = v_p(j_0!)`$,

```math
\text{(151)}\quad X_j(u) \equiv \pm B_p^{2t} (N\mathfrak f\, N\mathfrak n)^{(p+1)t/2}\, \frac{j!}{j_0!} \binom{j}{t} p^{-t} X_{j_0}(u) \pmod{p^{v_p(j! \binom{j}{t}) - t + 1}}
```

the first digit above the least. $`B_p^2 \equiv \pm 1`$ at $`p = 3`$ and 5, where every square is $`\pm 1`$, $`\pm 3`$ at $`(d, p) = (7, 13), (7, 19), (11, 13)`$, $`\pm 4`$ at $`(7, 17)`$, $`\pm 2`$ at $`(11, 7)`$ and $`(67, 11)`$, and $`\pm 1`$ at $`(19, 13), (43, 7), (67, 7)`$.

Let $`d`$ be one of the five fields 11, 19, 43, 67, 163 where 2 is inert, with $`\mathfrak n`$, $`k_3`$, $`n`$, $`\rho`$ and $`u = \pm 2^a \sqrt{-d}^{\,b}`$ of (125), and $`F_0 = 1 + a + [k_3 \equiv b] + n`$ its floor. In $`\mathcal O/2 = \mathbb F_4`$, $`\beta^7 \equiv \beta`$, so weights 2 and 8 meet. Let $`s_u = 3`$ at $`u = -1`$ and 7 at the other seven units. At every unit and parity

```math
\text{(141)}\quad v_2(X_3(-u)) \ge F_0 + s_u, \qquad v_2(X_3(-u)) = F_0 + s_u \iff v_2(X_0(u)) = F_0
```

$`-u`$ has the same $`a`$ and $`b`$ as $`u`$, and $`-u`$ is the $`u'`$ of (137) at $`j' - j = 3`$. By (125) the right side is $`\rho = 0`$, so the value at weight 8 detects the 2-Selmer group at weight 2.

- With one prime below 1,500 and products of two below 4,000, (140) holds at all 16,200 values at $`j = 0`$ and all 10,560 at $`j = 1`$, the latter where $`N\mathfrak n \lt 2000`$. Mod 9, 6,440 and 4,091 pass. $`3 \mid X_3`$ at every value, as $`\kappa_3 = 1`$ in (145).
- (141) holds at all 13,208 values at the five fields, 7,534 at the floor, with no zeros. With $`X_3(u)`$ for $`X_3(-u)`$ 7,645 pass, with $`s_u = 7`$ at $`u = -1`$ 12,268, and with $`n`$ dropped from the floor at weight 8, 10,689.
- With one prime below 300 and products of two below 800, $`j \le 7`$ at all of them and $`j \le 11`$ where $`N\mathfrak n \lt 400`$, the floor of (145) holds at all 25,536 values at $`p = 3`$ and all 20,256 at $`p = 5`$, and is reached at every weight. The shift holds at all 6,384 and 6,400. One power of $`p`$ more than the floor holds at 9,589 and 4,928, the shift mod 9 at 2,472 at $`p = 3`$, and the shift without $`(N\mathfrak f\, N\mathfrak n)^3`$ at 3,819 at $`p = 5`$.
- Where a floor is positive the shift is not claimed. There 6,823 of 9,744 values pass at $`p = 3`$ and 1,577 of 2,672 at $`p = 5`$. At $`p = 3`$, $`j = 2`$, $`9 \mid X_6`$ at every value though $`3 \nmid X_2`$ at most, and (140) fails there.
- Weights 4 and 10 ($`j = 1`$ and 4) also meet mod 2. At $`d = 19`$, $`v_2(X_4(-u)) - v_2(X_1(u))`$ is 9 at most values, the least ones included, but not at all of them, and no law is claimed there.
- With one prime below 200 and products of two below 600, $`j \le 15`$ at $`d = 7`$, 11 and 19 and $`j \le 13`$ at 43, 67 and 163, (150) holds at all 96,768 values, at $`p = 3`$, 5, 7, 11 and 13 where inert, and the least is as stated at every $`j`$. With the 15 primes below 150 at $`d = 7`$ and $`j \le 31`$, it holds at all 7,680 values at each of $`p = 3`$, 5, 13, 17, 19 and 31. The least is as stated at every $`j`$ but $`j = 31`$ at $`p = 3`$, where it is 10, against 9.
- (151) holds at all 26,293 values where it applies, at the same $`(d, p)`$. With $`j \le 31`$ at $`d = 7`$ it holds at all values at $`p = 5`$, 13, 17 and 19, and at $`p = 3`$ to $`t = 6`$. At $`t = 7`$, where (150)'s least is one more at $`j = 31`$, it fails at 90 of 443.
- At $`p = 3`$ every unit is $`\pm 1`$, so (151) only gives $`v_3(X_j)`$, and no control can fail. At $`p \ge 5`$ and $`t = 1`$, with $`B_p`$ for $`B_p^2`$ none of the 7,733 values passes where $`B_p \not\equiv \pm 1`$. $`E_{p+1}(c_4, c_6)`$ is $`6^{(p+1)/2} B_p`$, so for $`B_p`$ it passes at every value at $`p = 5`$ and 7, where $`6^{p+1} \equiv 36 \equiv 1`$, and at none of the 3,214 at $`p = 11`$ and 13. With $`B_p^2`$ for $`B_p^{2t}`$ at $`t \ge 2`$ none of the 863 values at $`(7, 13)`$ with $`j \le 31`$ passes; in the main run $`t \ge 2`$ is reached only where $`B_p^2 \equiv \pm 1`$. Without $`(N\mathfrak f\, N\mathfrak n)^{(p+1)t/2}`$ 5,309 of the 14,176 values at $`p \ge 5`$ and $`t = 1`$ pass, and without $`j! \binom{j}{t}/j_0!`$ 7,808.
- $`B_p`$ came from a fit. The constant read off at the 10 $`(d, p)`$ then known was matched against 4,732 coefficients of $`x^{a'p + b'}`$ in $`f^{(ap + b)/2}`$, over several models $`y^2 = f(x)`$ of the curve, the shape of the Hasse invariant. Chance would give about 0.02 fits. The fit, at all 10, was $`B_p^2`$. It then gave $`\pm 4`$ at $`(7, 17)`$ and $`\pm 3`$ at $`(7, 19)`$, which no fit used, and (151) holds at all 3,153 and 2,719 values there. At $`d = 163`$ it gave $`\pm 3`$ at $`p = 7`$ and $`\pm 2`$ at 11 before those values were computed, and (151) holds at all 670 and 231 there.
- At $`t = 1`$ and $`j_0 \le p - 2`$, (151) is the shift of (145) times $`-B_p^2 (j_0 + 1)^2`$. That is $`\pm 1`$ only at $`p = 3`$ and 5, which is why (145) is stated there alone.
- $`E_2^*`$ at the CM point, divided by the period squared, is rational at all six fields: $`1/2`$, $`-4/3`$, $`-4`$, $`-24`$, $`-76`$ and $`-1448`$ at $`d = 7`$ to 163. As the constant of (151) it fails at $`(7, 19)`$ and $`(11, 7)`$.
- The digit after that of (151) varies with $`\mathfrak n`$ and $`u`$, with no dependence on Fermat quotients found. In the classes $`j_0 + (p + 1)t`$ the differences in $`t`$ have irregular least valuations, so no congruence of the shape of (148) holds at inert $`p`$.
- [Andreatta and Iovita](https://arxiv.org/abs/1905.00792) and [Kriz](https://arxiv.org/abs/2002.04767) build Katz-type $`p`$-adic $`L`$-functions at primes not split in $`K`$, which give congruences of the shape of (140). Neither gives these, the offsets $`s_u`$, or their link to $`\rho`$. [Larson and Smith](https://arxiv.org/abs/1406.2999) show that the Taylor coefficients of a modular form at a CM point vanish mod $`p^m`$ from degree $`(m - 1)p^2`$ on where $`p`$ is inert or ramified. The floor of (150) is of that kind, and grows like $`2j/(p^2 - 1)`$. Their proofs, and that of [Kim and Lee](https://arxiv.org/abs/2109.08778) in half-integral weight, use $`E_{p-1} \equiv 1`$ and $`E_{p+1} \equiv E_2 \pmod p`$; neither gives the least or the digit above it, where $`E_{p+1}`$ enters through $`B_p`$.

## Ramified p

Let $`d`$ be 7, 11, 19, 43, 67 or 163, and $`p = d = \mathfrak p^2`$ with $`\mathfrak p = (\sqrt{-d})`$. Let $`X_j(u)`$ be as above at the 16 or 8 units, $`N\mathfrak f = 2^h d^\nu`$ the norm of the conductor of $`\varphi_u`$, with $`\nu = 1`$ where $`\varphi_u`$ is ramified at $`\mathfrak p`$ and 0 elsewhere. With $`c_4`$, $`c_6`$ of the curve $`y^2 = x^3 - 27c_4 x - 54c_6`$ with CM by $`\mathcal O`$, for which $`\Delta = -d^3`$, let

```math
\gamma_d = \frac{c_4^2}{2c_6} \bmod p
```

which is a $`p`$-unit: $`\pm 3, \pm 5, \pm 4, \pm 19, \pm 9, \pm 19`$ at $`d = 7, 11, 19, 43, 67, 163`$. $`N\mathfrak f\, N\mathfrak n / d^\nu`$ is a square mod $`p`$; let $`\sigma`$ be a square root. In $`\mathcal O/\mathfrak p = \mathbb F_p`$, $`\bar\beta \equiv \beta`$, so all weights meet. At every unit, parity and $`j`$, where $`\nu = 0`$,

```math
\text{(143)}\quad X_j(u) \equiv \pm j!\, (\gamma_d \sigma)^j X_0(u) \pmod{p^{v_p(j!) + 1}}
```

and where $`\nu = 1`$

```math
\text{(144)}\quad X_j(u) \equiv \pm \binom{j}{j/2} j!\, \Bigl(\frac{\gamma_d \sigma}{2}\Bigr)^j d^{j/2} X_0(u) \pmod{p^{j/2 + v_p(j! \binom{j}{j/2}) + 1}} \ \text{ at even } j, \qquad v_p(X_j(u)) \ge \frac{j + 1}{2} + v_p(j!) \ \text{ at odd } j
```

checked at $`j \le 8`$ at $`d = 7, 11, 19`$ and $`j \le 6`$ at 43, 67, 163.

At odd $`j`$, where $`\nu = 1`$, the first digit above that floor is

```math
\text{(146)}\quad X_j(u) \equiv \pm j \binom{j-1}{(j-1)/2} j!\, \Bigl(\frac{\gamma_d \sigma}{2}\Bigr)^{j-1} d^{(j-1)/2} X_1(u) \pmod{p^{w_j + 1}}, \qquad w_j = \frac{j + 1}{2} + v_p\Bigl(j\, j! \tbinom{j-1}{(j-1)/2}\Bigr)
```

with $`p \mid X_1`$ by (144).

Where $`\nu = 0`$ and $`p \nmid X_0`$, lift $`\sigma`$ to the square root of $`N\mathfrak f\, N\mathfrak n`$ in $`\mathbb Z_p`$, take any $`g \in \mathbb Z_p`$ with $`g \equiv \gamma_d \pmod p`$, and let

```math
Y_j(u) = \pm \frac{X_j(u)}{j!\, (g\sigma)^j}
```

with the signs that make $`Y_j \equiv Y_0 \pmod p`$, as (143) allows. With $`(\nabla Y)_j = Y_{j+1} - Y_j`$, at every $`\ell`$ and $`j`$, whatever $`g`$,

```math
\text{(149)}\quad v_p(\nabla^\ell Y_j(u)) \ge \lceil \ell/2 \rceil - \lfloor (\ell + 1)/(p + 1) \rfloor
```

So $`Y`$ extends from $`j \ge 0`$ to a continuous function on $`\mathbb Z_p`$, its Mahler series $`Y(x) = \sum_\ell \binom{x}{\ell} \nabla^\ell Y_0`$. There is one $`G_d \in \mathbb Z_p`$ for each field, the same at every $`\mathfrak n`$ and unit, such that with $`g = G_d`$

```math
\text{(147)}\quad Y(-1 - j) = Y(j)
```

at every $`j`$. This is the reflection $`(\beta/\bar\beta)^j \mapsto (\beta/\bar\beta)^{-1-j}`$ that complex conjugation induces on $`\varphi_u^{(0)} (\beta/\bar\beta)^j`$. Mod $`p^2`$ it gives $`Y_j \equiv Y_0 + \binom{j+1}{2} (Y_1 - Y_0)`$. The digits found are

| $`d`$ | $`G_d`$ | mod |
| ---: | ---: | :--- |
| 7 | 1,273,526,138 | $`7^{12}`$ |
| 11 | 12,053,662 | $`11^7`$ |
| 19 | 12,217,587,142 | $`19^8`$ |
| 43 | 48,713,805,409 | $`43^7`$ |
| 67 | 5,245,478,843,679 | $`67^7`$ |
| 163 | 699,724,134,585,068 | $`163^7`$ |

- With $`\Lambda_j = X_j / \bigl(j!\, (N\mathfrak f\, N\mathfrak n)^{j/2}\bigr)`$, (143) is $`\Lambda_j \equiv \pm \gamma_d^j \Lambda_0 \pmod{\mathfrak p}`$. (144) is $`\Lambda_j \equiv \pm \gamma_d^j\, \mu_j \Lambda_0`$ with $`\mu_j = \binom{j}{j/2}/2^j`$, the mean of $`\cos^j \theta`$, and $`\mu_j = 0`$ at odd $`j`$. So $`p \mid X_j`$ for $`j \ge p`$.
- With one prime below 800 and products of two below 2,000, $`j \le 4`$ at all of them and higher $`j`$ where $`N\mathfrak n \lt 600`$, (143) holds at all 23,120 values, and (144) at all 11,560 at even $`j`$ and all 11,560 at odd $`j`$. With $`\gamma_d = 1`$ or $`2\gamma_d`$ in (143) 3,399 pass, and without $`j!`$ 7,731. Without $`\binom{j}{j/2}`$ in (144) 2,588 pass, with $`\gamma_d`$ for $`\gamma_d/2`$ 1,464, and with one power of $`p`$ more at odd $`j`$ 1,230.
- At $`d = 7`$, 11 and 19 each class first gave its own constant. Over the classes these were $`(\gamma_d \cdot 2^{h/2})^j`$ with one $`\gamma_d`$ for each field. Among the monomials in 2, 3, $`c_4/d`$ and $`c_6/d^2`$ with exponents up to 12 in 2 and 3 and up to 4 in the others, three fit $`\pm\gamma_d^2`$ at all six fields. They are one formula, $`(c_4^2/2c_6)^2`$, as $`\Delta = -d^3`$ gives $`(c_4/d)^3 \equiv -1728 \pmod d`$.
- Mod $`p^2`$ no constant works in (143): at $`d = 7`$, $`X_1 / (\sigma X_0)`$ takes all seven lifts of $`\pm 3`$ mod 49, each at 219 to 260 values. The next digits are those of (147), quadratic in $`j`$ mod $`p^2`$.
- With one prime below 200 and products of two below 600, $`j \le 15`$ at $`d = 7`$, 11 and 19 and $`j \le 13`$ at 43, 67 and 163, (146) holds at all 7,216 values at odd $`j \ge 3`$. With the 15 primes below 150 at $`d = 7`$ and $`j \le 31`$, it holds at all 1,800. Of 6,296 values, without the factor $`j`$ 382 pass, with $`X_0`$ for $`X_1/p`$ 777, and with $`\binom{j}{(j-1)/2}`$ for $`j \binom{j-1}{(j-1)/2}`$ 596.
- (149) holds at all 14,083 differences, and at all 3,255 with $`j \le 31`$ at $`d = 7`$. One power of $`p`$ more holds at 431 and 230. The bound is reached at every $`\ell \le 31`$ but $`\ell = 28`$.
- $`p \mid X_0`$ at only 2 of the 993 rows with $`\nu = 0`$ and $`X_0 \ne 0`$, both at $`d = 19`$, so (149) and (147) cover nearly all of them.
- Each digit of $`G_d`$ is the only one that works at any row; the next best fits none. With $`j \mapsto -j`$ or $`j \mapsto -2 - j`$ for $`-1 - j`$, the best digit fits 94 of the 991 rows mod $`p^2`$, 3 mod $`p^3`$ and none beyond. Mod $`p^2`$ the quadratic holds at all 13,092 values. Of 11,936, the linear $`Y_0 + j(Y_1 - Y_0)`$ holds at 816, and $`j^2`$ for $`j(j + 1)`$ at as many.
- $`G_d \equiv c_4^2/2c_6 \pmod p`$, as (143) needs, but not mod $`p^2`$: $`G_d / (c_4^2/2c_6) \equiv 1 + cp`$ with $`c = 1, -1, 2, 19, -4, -5`$ at $`d = 7, 11, 19, 43, 67, 163`$. At the CM point, $`E_{p+1}`$ and $`E_{p-1}`$ are both divisible by $`p^{(p+1)/4}`$, and $`-E_{p+1}/2E_{p-1} \equiv \gamma_d \pmod p`$ at all six fields; mod $`p^2`$ it is $`G_d`$ only at $`d = 7`$. Nor is $`G_d`$ a product $`\pm 2^a 3^b \prod_r \Gamma_p(r)^{e_r}`$ of Morita's $`\Gamma_p`$ at $`r = 1/2, 1/3, 1/4, 1/6, 1/8, 1/12`$, with $`\lvert e_r \rvert \le 4`$ and $`\lvert a \rvert, \lvert b \rvert \le 8`$: 1,764 of the 1.2 billion products fit mod $`7^7`$, as chance gives, and none mod $`7^{12}`$.
- [Andreatta and Iovita](https://arxiv.org/abs/1905.00792) define the $`p`$-adic $`L`$-function at ramified $`p`$ for characters of conductor divisible by a large power of $`p`$, which excludes these. [Burungale, Kobayashi, Nakamura and Ota](https://arxiv.org/abs/2608.06879) build an integral anticyclotomic $`p`$-adic $`L`$-function at ramified $`p`$ that interpolates these central values, but state no functional equation of the shape of (147) and no bound like (149).

## p = 2 over Q(i)

Over $`\mathbb Q(i)`$, with $`\mathfrak n`$, $`k`$, $`k_5`$, $`u`$, $`L`$ and $`s`$ of (108) and (109), let $`X_j(u)`$ be the value of (138) at weight $`2j + 2`$, with the scale $`2^{t(2j+1)/4}`$ of (108) at every weight, so $`X_0(u) = V_u(\mathfrak n)`$. Let

```math
F_j(1 \pm i) = 4j + 1, \qquad F_j(i) = 3j + [j \text{ odd}], \qquad F_j(1) = 3j + 2 \lfloor (j + 2)/4 \rfloor.
```

At $`u = 1 \pm i`$ at both parities, and at $`u = i`$ and 1 where $`k_5`$ is odd,

```math
\text{(153)}\quad v_2(X_j(u)) \ge k + F_j(u), \quad \text{with equality} \iff v_2(X_0(u)) = k + F_0(u)
```

with $`X_j \ne 0`$ where it holds. By (108) and (109) the right side is $`\det(L + \mathrm{diag}\, s) = 1`$, and $`\mathrm{rank}\, L = k - 1`$ at $`u = 1`$. So a value is at its floor at one weight exactly where it is at every weight, and the Rédei matrix of weight 2 decides it.

At $`u = 1 \pm i`$, where $`X_j(u)`$ is at its floor, let $`Z_j = \pm X_j/2^{k + F_j}`$ with the signs that make $`Z_j \equiv 1 \pmod 4`$, and $`(\nabla Z)_j = Z_{j+1} - Z_j`$. Then

```math
\text{(154)}\quad v_2(\nabla^\ell Z_j) \ge 3 \lfloor \ell/4 \rfloor + 2\, [4 \nmid \ell]
```

with equality at every $`\mathfrak n`$ and every $`j`$ where $`\ell \equiv 0`$ or $`3 \pmod 4`$.

- With one prime below 2,500 and products of two and three below 1,500 and 4,500, all conjugates but the first, and $`j \le 15`$: 312 $`\mathfrak n`$, values within $`2.8 \cdot 10^{-23}`$ of an integer up to $`1.3 \cdot 10^{56}`$. The scale of (108) makes every value an integer at every weight, at all 948 $`(\mathfrak n, u)`$. With the 16 primes below 150 and $`j \le 31`$, weights to 64, values within $`10^{-25}`$ of an integer up to $`1.3 \cdot 10^{100}`$, (153) holds at all 50, and each floor is reached at every $`j \le 31`$.
- (153) holds at all 948: 598 at the floor at every weight and 350 at no weight, 99 of them with a zero at some weight. Each floor is reached at every $`j \le 15`$ at one prime. With the condition of the other unit, $`1 \mp i`$ for $`1 \pm i`$, it holds at 66 of 324 where $`k_5`$ is odd and 238 of 300 where it is even, as at one prime $`p \equiv 1 \pmod 8`$ the two conditions are the same. With $`1 + i`$ for $`i`$ it holds at 89 of 162, and with $`\mathrm{rank}\, L = k`$ at $`u = 1`$ at 31 of 162.
- (154) holds at all 332 $`\mathfrak n`$ where $`X_j(1 \pm i)`$ is at its floor, at every $`\ell \le 15`$ and $`j`$, and the bound is reached at every $`\ell`$. Equality holds at every $`j`$ where $`\ell \equiv 0`$ or $`3 \pmod 4`$, at all 332. With $`j \le 31`$ at the primes below 150 it holds at all 17 to $`\ell = 31`$, the bound reached at every $`\ell`$ and met at every $`\mathfrak n`$ where $`\ell \equiv 0`$ or $`3 \pmod 4`$.
- At $`\ell \le 3`$ the bound is 2, which follows from $`Z_j \equiv 1 \pmod 4`$. From $`\ell = 4`$ on it does not. One power more where $`\ell \equiv 1`$ or $`2 \pmod 4`$ fails at every $`\mathfrak n`$, and with the values unsigned the bound holds at 6 of 332.
- The equality where $`\ell \equiv 0`$ or $`3 \pmod 4`$ comes from a part that every $`\mathfrak n`$ shares. The ratio $`Z_{j+3} Z_{j+1}^3/(Z_{j+2}^3 Z_j)`$, which is 1 for any $`Z_j = a\, b^j c^{j^2}`$, is 13 mod 16 at even $`j`$ and 5 at odd $`j`$ at every $`\mathfrak n`$. At one prime it is 29 and 5 mod 32 at all 190, and with two or three primes at 98 of 142.
- At $`u = i`$ and 1 the bound fails from $`\ell = 5`$ on: the least values of $`v_2(\nabla^\ell Z_j)`$ are 3 at $`\ell = 5`$ and 6 at $`u = i`$, and stay at 3 from $`\ell = 4`$ to 12 at $`u = 1`$. No factor $`c^j`$ with $`c`$ odd raises them, as $`\nabla^\ell c^j`$ has $`v_2 \ge 2\ell`$. No bound is claimed there.
- (109) does not cover $`u = i`$ and 1 where $`k_5`$ is even, and (153) is not claimed there.
- [Qiu and Zhang](https://arxiv.org/abs/math/0103242) and [Nomoto](https://arxiv.org/abs/2207.10380) give the floor of $`v_2(L(\psi_D, 1))`$ at weight 2 over $`\mathbb Q(i)`$, and [Rodriguez Villegas](https://people.mpim-bonn.mpg.de/zagier/files/mpim/92-68/fulltext.pdf) writes the central values at higher weights as squares. No source found gives a floor at higher weights, or a link between weights at the ramified prime. The Katz measure behind (148) needs $`p`$ split.


## p = 2 over Q(√−2)

Over $`\mathbb Q(\sqrt{-2})`$, with $`\mathfrak n`$, $`k_1`$, $`k_3`$, $`u`$, $`f`$ and the determinants of (77)–(80), let $`X_j(u)`$ be the value of (138) at weight $`2j + 2`$, with $`\Omega = \sqrt 2\, \lvert \eta(\sqrt{-2}) \rvert^2`$, so $`X_0(u) = V_u(\mathfrak n)`$. Let $`\delta = 0`$ at (77) and (78) and 1 at (79) and (80), and

```math
F_j = \begin{cases} 20 \lfloor j/8 \rfloor + c_{j \bmod 8}, \quad c = (0, 2, 8, 8, 10, 12, 17, 18) & \text{(77)} \\ v_2(j!) + j\, [u = -1] & \text{(78)} \\ \lceil 5j/2 \rceil + [j \text{ odd}] & \text{(79)} \\ \lceil 5j/2 \rceil & \text{(80)} \end{cases}
```

Let $`E`$ be every $`j`$ at (78), the $`j \not\equiv 2 \pmod 8`$ at (77), and the even $`j`$ at (79) and (80). Then

```math
\text{(155)}\quad v_2(X_j(u)) \ge f + \delta + F_j, \quad \text{with equality at every } j \in E \iff \text{the determinant is 1}
```

with $`X_j \ne 0`$ where it holds. So a value is at its floor at one weight of $`E`$ exactly where it is at all of them, and the Rédei matrix of weight 2 decides it. (155) is the shape of (153), with $`E`$ in place of every $`j`$.

- With one prime below 3,000 and products of two and three below 2,000 and 4,000, all conjugates but the first, and $`j \le 15`$: 287 $`\mathfrak n`$, values within $`1.4 \cdot 10^{-24}`$ of an integer up to $`1.3 \cdot 10^{49}`$. With one prime below 150 and $`j \le 31`$, weights 2 to 64: 16 $`\mathfrak n`$, values within $`1.3 \cdot 10^{-25}`$ of an integer up to $`4.0 \cdot 10^{86}`$, and (155) holds at all 64 $`(\mathfrak n, u)`$, each floor reached at every $`j \le 31`$, the period 8 of (77) included.
- (155) holds at all 1,148 $`(\mathfrak n, u)`$ of the four laws: 840 at the floor at every $`j \in E`$, and 308 at no $`j \in E`$, 89 of them with a zero at some weight. Each floor is reached at every $`j \le 15`$. With the control matrices of (77)–(80), $`R_0`$ for $`R_\beta`$, $`R_\beta`$ for $`R_{\alpha+\beta}`$ and $`R_\beta`$ for $`\hat R_z`$, it holds at 78 of 143 at (77), 118 of 144 at (78) and (79), and 99 and 95 of 143, at $`u = 1`$ and $`-1`$, at (80). At one prime $`p \equiv 3 \pmod 8`$ every matrix is empty, so the controls agree there.
- Off $`E`$ the matrix does not decide. Equality at every $`j`$ holds at 23 of 143 at (77), 64 and 69 of 144 at (79), and 57 of 143 at (80). Where the determinant is 1 at (79) and (80), the excess at odd $`j`$ is the same at every odd $`j`$ at 93 of 125 at (79), and at 51 of 51 and 97 of 99 at (80).
- No source found treats higher weights over $`\mathbb Q(\sqrt{-2})`$, as for (153).
