# Congruences between weights

Notation is on [notation.md](notation.md). What is checked, the controls and the scripts are on [status2.md](status2.md).

(137)–(145) compare the values $`X_j`$ of (134) at weights $`2j + 2`$ mod powers of a prime $`p`$. As $`\varphi_u^{(j)} N^{-(j+1)} = \varphi_u^{(0)} N^{-1} (\beta/\bar\beta)^j`$, $`X_j`$ is the value at $`s = 1`$ of the twist of $`\varphi_u^{(0)}`$ by the anticyclotomic character $`(\beta/\bar\beta)^j`$. Mod $`p^{n+1}`$ that character depends only on $`j`$ mod $`(p - 1)p^n`$ where $`p`$ splits and mod $`(p + 1)p^n`$ where $`p`$ is inert. Mod $`\mathfrak p`$ it does not depend on $`j`$ where $`p = \mathfrak p^2`$ ramifies. Where $`p`$ splits these are the Kummer congruences of the $`p`$-adic $`L`$-function of [Katz](https://web.math.princeton.edu/~nmk/old/padicinterp.pdf). Weight 2 brings one Euler factor for each prime $`\mathfrak q \mid p`$ where $`E_D`$ has good reduction, the count $`N_{\mathfrak q} = \#\tilde E_D(\mathbb F_{\mathfrak q})`$, and the higher weights bring none.

(137) is $`p = 2`$ at $`d = 7`$, for every pair of weights from 2 to 10. It contains (134) and (135), and completes (135) at the seven units where it failed. (138) and (139) are $`p = 3`$ at $`d = 2`$ and 11, $`p = 5`$ over $`\mathbb Q(i)`$ and at $`d = 19`$, and $`p = 7`$ at $`d = 19`$. (142) is the next level at $`p = 3`$, mod 9 where $`(p - 1)p = 6`$ divides $`j' - j`$, with the Euler factors at all weights. (140) and (141) are the inert primes 3 and 2, where the Euler factor is a unit. (145) is the inert primes 3 and 5 at weights 2 to 24, with a floor that limits (140). (143) and (144) are the ramified prime $`p = d`$, where all weights meet, with one constant $`\gamma_d = c_4^2/2c_6`$ for each field.

## p = 2 at d = 7

With $`d = 7`$ and $`X_j(u)`$, $`f_u`$ and $`e`$ of (134), let $`F_0 = k + f_u`$, $`F_j = k + j + 1 + e`$ for $`j \ge 1`$, and $`\delta_j(u) = v_2(X_j(u)) - F_j`$, with $`\delta = \infty`$ at a zero. Let $`\mathfrak q`$ run over the primes $`z_7`$, $`\bar z_7`$ where $`\varepsilon_u`$ is unramified, so where $`E_D`$ has good reduction. There $`N_{\mathfrak q} = 3 - a_{\mathfrak q}`$ is 2 or 4. Let $`m`$ be the number of $`\mathfrak q`$ with $`N_{\mathfrak q} = 4`$. For $`0 \le j < j' \le 4`$ let $`b = v_2(j' - j) + 1`$ and $`u' = (-1)^{j'-j} u`$. Then at all 16 units and both parities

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
- $`m > 0`$ at 2,306 of the 9,824 values checked. One bit more than $`b`$ fails at every pair, and so does $`m`$ left out wherever $`j = 0`$.

## Split odd p

Let $`K = \mathbb Q(i)`$, $`\mathbb Q(\sqrt{-2})`$, $`\mathbb Q(\sqrt{-11})`$ or $`\mathbb Q(\sqrt{-19})`$, with $`\mathfrak n`$, $`u`$, the parity and $`\varphi_u^{(j)}`$ as in (134), and over $`\mathbb Q(i)`$ as in (108) with $`\varepsilon`$ raised to $`2j + 1`$. Normalize $`X_j(u)`$ by $`\Omega = \lvert \eta(i) \rvert^2`$ over $`\mathbb Q(i)`$, $`\lvert \eta(\sqrt{-2}) \rvert^2 \sqrt 2`$ at $`d = 2`$ and $`\lvert \eta(\omega) \rvert^2`$ at 11 and 19. Over $`\mathbb Q(i)`$ multiply it by the least $`2^{s(2j+1)/4}`$, $`0 \le s \le 3`$, that makes it an integer; $`s`$ is the same at every weight where $`X_0 \ne 0`$. $`X_j`$ is an integer at every $`\mathfrak n`$ computed. Let $`p = \mathfrak q \bar{\mathfrak q}`$ split, and for each $`\mathfrak q \mid p`$

```math
N_{\mathfrak q} = N(1 - \varphi_u(\mathfrak q)) = p + 1 - a_{\mathfrak q}, \qquad a_{\mathfrak q} = \varphi_u(\mathfrak q) + \overline{\varphi_u(\mathfrak q)}
```

which is $`\#\tilde E_D(\mathbb F_{\mathfrak q})`$ where $`\varphi_u`$ is the character of $`E_D`$. Let $`a`$ be the number of $`\mathfrak q`$ with $`p \mid N_{\mathfrak q}`$. Then at $`(p, d) = (5, 1)`$, $`(3, 2)`$, $`(3, 11)`$, $`(5, 19)`$ and $`(7, 19)`$, at every unit and parity,

```math
\text{(138)}\quad X_{j+p-1}(u) \equiv \pm E_j\, X_j(u) \pmod p, \qquad E_0 = N_{\mathfrak q} N_{\bar{\mathfrak q}}, \quad E_j = 1 \text{ for } j \ge 1
```

```math
\text{(139)}\quad v_p(X_{p-1}(u)) \ge a
```

checked at $`j = 0`$, and at $`j = 1`$ for $`p = 3`$ and 5. So $`p \mid X_{p-1}`$ where $`a > 0`$, and $`p \mid X_0 \iff p \mid X_{p-1}`$ where $`a = 0`$.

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

- With $`p`$ for 3 in $`E_j`$, at any split $`p`$, $`E_0 \equiv \pm N_{\mathfrak q} N_{\bar{\mathfrak q}} / t^2 \pmod p`$, with $`t`$ the trace of the generator of $`\mathfrak q`$, and $`E_j \equiv 1 \pmod p`$ for $`j \ge 1`$. At $`p = 3`$, $`t^2 \equiv 1`$, so (142) gives (138). Mod 9 they differ, and the $`E_j`$ of (138) fails at $`d = 2`$ and at $`j = 1`$.
- With one prime below 1,000 and products of two below 2,500, (142) holds at all 3,360 values. Mod 27 1,548 pass, and with $`+`$ for $`\pm`$ 2,176.
- At $`p = 5`$ and $`d = 19`$, $`t = 1`$. At $`p = 7`$, $`t = 3`$ and $`1/t^2 \equiv 4 \pmod 7`$, so there (138) holds with $`N_{\mathfrak q} N_{\bar{\mathfrak q}}`$ and not with this $`E_0`$.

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

so $`\kappa_j = 0`$ for $`j < p`$. At $`p = 3`$ and 5, at each of $`d = 7, 19, 43, 67, 163`$ where $`p`$ is inert, at every unit, parity and $`j \le 11`$,

```math
\text{(145)}\quad v_p(X_j(u)) \ge \kappa_j, \qquad X_{j+p+1}(u) \equiv \pm (N\mathfrak f\, N\mathfrak n)^{(p+1)/2} X_j(u) \pmod p \ \text{ where } \kappa_j = \kappa_{j+p+1} = 0
```

with $`N\mathfrak f`$ the norm of the conductor of $`\varphi_u`$, and each floor $`\kappa_j`$ is reached. At $`p = 3`$ the factor is 1 mod 3, and (145) is (140) at $`j = 0`$ and 1.

Let $`d`$ be one of the five fields 11, 19, 43, 67, 163 where 2 is inert, with $`\mathfrak n`$, $`k_3`$, $`n`$, $`\rho`$ and $`u = \pm 2^a \sqrt{-d}^{\,b}`$ of (125), and $`F_0 = 1 + a + [k_3 \equiv b] + n`$ its floor. In $`\mathcal O/2 = \mathbb F_4`$, $`\beta^7 \equiv \beta`$, so weights 2 and 8 meet. Let $`s_u = 3`$ at $`u = -1`$ and 7 at the other seven units. At every unit and parity

```math
\text{(141)}\quad v_2(X_3(-u)) \ge F_0 + s_u, \qquad v_2(X_3(-u)) = F_0 + s_u \iff v_2(X_0(u)) = F_0
```

$`-u`$ has the same $`a`$ and $`b`$ as $`u`$, and $`-u`$ is the $`u'`$ of (137) at $`j' - j = 3`$. By (125) the right side is $`\rho = 0`$, so the value at weight 8 detects the 2-Selmer group at weight 2.

- With one prime below 1,500 and products of two below 4,000, (140) holds at all 16,200 values at $`j = 0`$ and all 10,560 at $`j = 1`$, the latter where $`N\mathfrak n < 2000`$. Mod 9, 6,440 and 4,091 pass. $`3 \mid X_3`$ at every value, as $`\kappa_3 = 1`$ in (145).
- (141) holds at all 13,208 values at the five fields, 7,534 at the floor, with no zeros. With $`X_3(u)`$ for $`X_3(-u)`$ 7,645 pass, with $`s_u = 7`$ at $`u = -1`$ 12,268, and with $`n`$ dropped from the floor at weight 8, 10,689.
- With one prime below 300 and products of two below 800, $`j \le 7`$ at all of them and $`j \le 11`$ where $`N\mathfrak n < 400`$, the floor of (145) holds at all 25,536 values at $`p = 3`$ and all 20,256 at $`p = 5`$, and is reached at every weight. The shift holds at all 6,384 and 6,400. One power of $`p`$ more than the floor holds at 9,589 and 4,928, the shift mod 9 at 2,472 at $`p = 3`$, and the shift without $`(N\mathfrak f\, N\mathfrak n)^3`$ at 3,819 at $`p = 5`$.
- Where a floor is positive the shift is not claimed. There 6,823 of 9,744 values pass at $`p = 3`$ and 1,577 of 2,672 at $`p = 5`$. At $`p = 3`$, $`j = 2`$, $`9 \mid X_6`$ at every value though $`3 \nmid X_2`$ at most, and (140) fails there.
- Weights 4 and 10 ($`j = 1`$ and 4) also meet mod 2. At $`d = 19`$, $`v_2(X_4(-u)) - v_2(X_1(u))`$ is 9 at most values, the least ones included, but not at all of them, and no law is claimed there.
- [Andreatta and Iovita](https://arxiv.org/abs/1905.00792) and [Kriz](https://arxiv.org/abs/2002.04767) build Katz-type $`p`$-adic $`L`$-functions at primes not split in $`K`$, which give congruences of the shape of (140). Neither gives these, the offsets $`s_u`$, or their link to $`\rho`$. [Larson and Smith](https://arxiv.org/abs/1406.2999) show that the Taylor coefficients of a modular form at a CM point vanish mod $`p^m`$ from degree $`(m - 1)p^2`$ on where $`p`$ is inert or ramified. The floor $`\kappa_j`$ of (145) is of that kind, and grows like $`j/(p - 1)`$.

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

- With $`\Lambda_j = X_j / \bigl(j!\, (N\mathfrak f\, N\mathfrak n)^{j/2}\bigr)`$, (143) is $`\Lambda_j \equiv \pm \gamma_d^j \Lambda_0 \pmod{\mathfrak p}`$. (144) is $`\Lambda_j \equiv \pm \gamma_d^j\, \mu_j \Lambda_0`$ with $`\mu_j = \binom{j}{j/2}/2^j`$, the mean of $`\cos^j \theta`$, and $`\mu_j = 0`$ at odd $`j`$. So $`p \mid X_j`$ for $`j \ge p`$.
- With one prime below 800 and products of two below 2,000, $`j \le 4`$ at all of them and higher $`j`$ where $`N\mathfrak n < 600`$, (143) holds at all 23,120 values, and (144) at all 11,560 at even $`j`$ and all 11,560 at odd $`j`$. With $`\gamma_d = 1`$ or $`2\gamma_d`$ in (143) 3,399 pass, and without $`j!`$ 7,731. Without $`\binom{j}{j/2}`$ in (144) 2,588 pass, with $`\gamma_d`$ for $`\gamma_d/2`$ 1,464, and with one power of $`p`$ more at odd $`j`$ 1,230.
- At $`d = 7`$, 11 and 19 each class first gave its own constant. Over the classes these were $`(\gamma_d \cdot 2^{h/2})^j`$ with one $`\gamma_d`$ for each field. Among the monomials in 2, 3, $`c_4/d`$ and $`c_6/d^2`$ with exponents up to 12 in 2 and 3 and up to 4 in the others, three fit $`\pm\gamma_d^2`$ at all six fields. They are one formula, $`(c_4^2/2c_6)^2`$, as $`\Delta = -d^3`$ gives $`(c_4/d)^3 \equiv -1728 \pmod d`$.
- Mod $`p^2`$ no constant works: at $`d = 7`$, $`X_1 / (\sigma X_0)`$ takes all seven lifts of $`\pm 3`$ mod 49, each at 219 to 260 values.
- [Andreatta and Iovita](https://arxiv.org/abs/1905.00792) define the $`p`$-adic $`L`$-function at ramified $`p`$ for characters of conductor divisible by a large power of $`p`$, which excludes these.
