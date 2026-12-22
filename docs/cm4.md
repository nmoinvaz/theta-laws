# Every CM curve over Q: twists by S-units

Notation is on [notation.md](notation.md), the setting on [cm.md](cm.md), and $`\mathfrak n`$, $`\lambda_i`$, $`k_3`$, $`n`$, $`U(\mathfrak n)`$ and $`W(\mathfrak n)`$ on [cm2.md](cm2.md). What is checked, the controls and the scripts are on [status2.md](status2.md).

(93)–(125) twist (72), (73), (83) and (84) by the S-units of $`K`$, the units outside the primes over 2 and $`d`$. At $`d = 7`$ the floor and equality come from a Rédei matrix with borders for the primes over 2, and the next power from quartic symbols, as in (86) and (87). At the five inert fields they come from the count $`n`$ of (72). Over $`\mathbb Q(\sqrt{-3})`$ they come from a Rédei matrix over $`\mathbb F_4`$, and over $`\mathbb Q(i)`$ from one over $`\mathbb F_2`$. (123)–(125) give the floor and equality at every unit at $`d = 7`$, over $`\mathbb Q(\sqrt{-3})`$ and at the inert fields by the 2-Selmer group.

## S-unit twists over Q(√−7)

Let $`d = 7`$, $`z_7 = (1 + \sqrt{-7})/2`$, $`z_7 \bar z_7 = 2`$, and $`\mathfrak n = \mathfrak p_1 \cdots \mathfrak p_k`$ with $`\mathfrak p_i = (p_i, z_7 - r_i) = (\lambda_i)`$, $`(\lambda_i/\sqrt{-7}) = 1`$. For $`u \in \langle -1, z_7, \bar z_7, \sqrt{-7} \rangle`$ let $`\varepsilon_u`$ be the even quadratic character with $`\varepsilon_u(\lambda) = (u/\mathfrak p)`$ at every split $`\mathfrak p = (\lambda)`$. Let $`\varepsilon = \varepsilon_u`$ where $`k_3`$ is odd and $`\varepsilon = (\cdot/\sqrt{-7})\, \varepsilon_u`$ where it is even. Then $`\varphi_u((\beta)) = \varepsilon(\beta)(\beta/\mathfrak n)\, \beta`$ is a Hecke character of conductor $`\mathfrak f \mathfrak n`$, and

```math
V_u(\mathfrak n) = \frac{(N\mathfrak f\, N\mathfrak n)^{1/4}\, |L(\varphi_u, 1)|}{\pi\, |\eta(z_7)|^2}
```

is an integer at every $`\mathfrak n`$ computed. $`V_1`$ is $`U(\mathfrak n)`$ where $`k_3`$ is odd and $`W(\mathfrak n)`$ where it is even.

At each $`\mathfrak p_i`$ let $`m_i = [p_i \equiv 3 \pmod 4]`$. Read $`\lambda_i`$ in $`K_{z_7} = \mathbb Q_2`$, and let $`a_i = [\lambda_i \equiv -1 \pmod{z_7^2}]`$ and $`b_i = [\lambda_i \equiv \pm 3 \pmod{z_7^3}]`$. Let $`a'_i`$ and $`b'_i`$ be the same at $`\bar z_7`$. Let $`\ell_i = [(z_7/\mathfrak p_i) = -1]`$, $`\ell'_i = [(\bar z_7/\mathfrak p_i) = -1]`$ and $`c_{ij} = [(\lambda_j/\mathfrak p_i) = -1]`$.

For bits $`t`$ and $`s`$ and a list $`B`$ of $`q`$ pairs of bits $`(x, y)`$, let $`R`$ be the matrix over $`\mathbb F_2`$ indexed by the $`\mathfrak p_i`$ and by the pairs, with

```math
R_{ij} = c_{ij} + m_i t_j \ (i \ne j), \qquad R_{ib} = x_i, \quad R_{bi} = y_i, \quad R_{bb'} = 1, \qquad R_{xx} = s_x + \sum_{y \ne x} R_{xy}
```

where $`s = 0`$ at the pairs. Off the diagonal $`R_{ij} = [(\mu_j/\mathfrak p_i) = -1]`$ with $`\mu_j = (-1)^{t_j} \lambda_j`$. Then

```math
v_2(V_u(\mathfrak n)) \ge k + f, \qquad v_2(V_u(\mathfrak n)) = k + f \iff \mathrm{rank}\, R = k + q - \delta
```

| Law | $`u`$ | $`k_3`$ | $`f`$ | $`t`$ | $`s`$ | $`B`$ | $`\delta`$ |
|---|---|---|---|---|---|---|---|
| (93) | $`\sqrt{-7}`$ | even | 0 | $`a`$ | 0 | $`(m, b)`$ | 1 |
| (94) | $`-\bar z_7`$ | odd | 0 | $`a`$ | $`b'`$ | none | 0 |
| (95) | $`-z_7\sqrt{-7}`$ | even | 0 | $`a`$ | $`\ell`$ | none | 0 |
| (96) | $`-2`$ | odd | 1 | $`a`$ | $`\ell`$ | $`(b', \ell')`$ | 0 |
| (97) | $`-z_7\sqrt{-7}`$ | odd | 1 | $`a'`$ | $`a`$ | $`(b, \ell)`$ | 0 |
| (98) | $`\sqrt{-7}`$ | odd | 1 | $`a`$ | 0 | $`(a', a), (m, b)`$ | 1 |
| (99) | $`z_7`$ | odd | 1 | $`a`$ | $`m`$ | $`(0, b'), (\ell, \ell)`$ | 0 |
| (100) | $`2`$ | odd | 1 | 0 | $`m`$ | $`(b, b), (b', b')`$ | 0 |
| (101) | $`-\bar z_7`$ | even | 1 | $`a`$ | 0 | $`(a', a), (b', b')`$ | 1 |
| (102) | $`-2\sqrt{-7}`$ | even | 1 | $`a`$ | 0 | $`(b, b), (b', \ell')`$ | 1 |

Each law holds for the conjugate unit $`\bar u`$ with $`a, b, \ell`$ and $`a', b', \ell'`$ swapped. So $`V_u(\mathfrak n) \ne 0`$ wherever the rank is $`k + q - \delta`$. With $`u = 1`$, (83) and (84) are the plain case $`B = \emptyset`$, $`t = 0`$.

- Checked at 9,602 $`\mathfrak n`$: every prime below 50,000, and products of two, three and four primes below 50,000, 300,000 and 3,000,000 at every choice of conjugates but the first. Each law is checked at $`u`$ and $`\bar u`$: all 96,064 values pass, within $`2.2 \cdot 10^{-10}`$ of an integer. 43,686 are at the floor and 8,888 are 0.
- Controls, against the same floor: the plain Laplacian, $`s = 0`$ and $`B = \emptyset`$, passes at 2,185 to 3,186 of the about 4,800 values of each $`u`$. Toggling $`t`$ between 0 and $`a`$ passes at 3,306 to 4,505, and at all 4,812 in (100), where $`t`$ is free. Dropping the last pair of $`B`$, or setting $`s = 0`$ where $`B`$ is empty, passes at 2,534 to 3,482.
- The forms were found by searching every $`R`$ with $`t`$, $`s`$ and up to two pairs over 15 bits of $`\lambda_i \bmod 8`$ and the symbols of $`z_7`$, $`\bar z_7`$ and 2, against one floor for each $`k`$. Most laws have several forms that agree at every $`\mathfrak n`$; the table lists one.
- 8 of the 20 classes of $`(u, k_3 \bmod 2)`$ up to conjugation have no such form. They are $`u = z_7\sqrt{-7}`$ and $`u = -1`$ at both parities, and $`u = z_7, -2, 2, -2\sqrt{-7}`$ at the other parity. The floors are still $`k + f`$. At one prime, six of them reach the floor by a product of two bits rather than a sum, for example $`u = z_7`$ at $`k_3`$ even, $`(a + b)(1 + a' + b' + [p \equiv 5, 7 \bmod 8])`$. No rank of an $`R`$ above fits them. (123) gives their floors and equality by the 2-Selmer group.
- [Li, Ouyang and Xu](https://arxiv.org/abs/2009.13262) give 4-ranks by Rédei matrices, and [Tian, Yuan and Zhang](https://arxiv.org/abs/1411.4728) the congruent number case over $`\mathbb Q`$. No source found gives a law for twists by non-rational units over $`K`$.

### The next power of 2

Let $`R`$ be the matrix of (94)–(97) or (100)–(102) at $`u`$, of rank $`k + q - \delta - 1`$, one less than in the law. Let $`y \ne 0`$ with $`yR = 0`$ and $`y = 0`$ at the pairs of $`B`$, and let every $`p_i`$ with $`y_i = 1`$ be $`\equiv 1 \pmod 4`$. Let $`\mu_j = (-1)^{t_j} \lambda_j`$ and $`\mu_y = \prod_{y_j = 0} \mu_j`$. Then the arguments below are squares mod $`\mathfrak p_i`$, and

```math
\text{(110)}\quad v_2(V_u(\mathfrak n)) = k + f + 1 \iff \prod_{y_i = 1} \Bigl(\frac{X \mu_y}{\mathfrak p_i}\Bigr)_4 \Bigl(\frac{Z}{\mathfrak p_i}\Bigr) = -1
```

with $`X = u`$ and $`Z = \bar z_7`$ where $`k_3`$ is odd, and $`X = u\sqrt{-7}`$ and $`Z = z_7\sqrt{-7}`$ where it is even. At (97), where $`t = a'`$, $`z_7`$ and $`\bar z_7`$ swap in $`Z`$. So $`V_u(\mathfrak n) \ne 0`$ wherever the product is $`-1`$. (110) is (86) and (87) for the twists by S-units, a shape repeat: at $`u = 1`$, with $`M`$ of (83) and (84) for $`R`$ and $`t = a`$, it agrees with them.

- Checked at the 4,724 $`\mathfrak n`$ in this setting among 12,298: those of (93)–(102), and products of two, three and four primes $`\equiv 1 \pmod 4`$ alone below 300,000, 1,000,000 and 10,000,000. All 5,449 nonzero values at $`u \ne 1`$ pass, 3,032 of them at $`k + f + 1`$, and the product is $`1`$ at all 560 zeros. At $`u = 1`$ all 4,806 values pass.
- Controls: $`u`$ dropped from $`X`$ passes at 1,208 of the 2,511 values where its argument is a square. Swapping $`z_7`$ and $`\bar z_7`$ in $`Z`$ passes at 1,786 of 4,573 at (94), (95), (97) and (101). At (96), (100) and (102) $`Z`$ is free: the swap passes at all 876.
- Found by searching $`X`$ and $`Z`$ over the 16 products of $`-1`$, $`z_7`$, $`\bar z_7`$ and $`\sqrt{-7}`$.
- Open: (93), (98) and (99), where no such $`X`$ and $`Z`$ fit, and every law where $`y`$ meets a pair of $`B`$, where none fits with a third quartic factor at the pair either.

## S-unit twists at the inert fields

Let $`d = 11, 19, 43, 67, 163`$, with $`\mathfrak n`$, $`\pi_{\mathfrak n} = \lambda_1 \cdots \lambda_k`$, $`k_3`$ and $`n`$ as in (72), and $`(\lambda_i/\sqrt{-d}) = 1`$. Let $`u = \pm 2^a \sqrt{-d}^{\,b}`$ and $`V_u(\mathfrak n)`$ as in (93), with $`(\cdot/\sqrt{-d})`$ for $`(\cdot/\sqrt{-7})`$ and $`\eta(\omega)`$ for $`\eta(z_7)`$. Then $`\pi_{\mathfrak n}^3 \equiv \sigma \sqrt{-d}^{\,k_3} \pmod 4`$ with a sign $`\sigma`$, at every $`\mathfrak n`$. With $`k_3`$ taken mod 2,

```math
v_2(V_u(\mathfrak n)) \ge c + n, \qquad v_2(V_u(\mathfrak n)) = c \iff n = 0 \text{ and the rule holds}
```

| Law | $`u`$ | $`d`$ | $`k_3 \not\equiv b`$: $`c`$, rule | $`k_3 \equiv b`$: $`c`$, rule |
|---|---|---|---|---|
| (72), (73) | $`1`$ | 11, 19, 67 | 1, always | 2, $`\sigma = -1`$ |
| (103) | $`-1`$ | 11, 19, 67 | 1, always | 2, $`\sigma = 1`$ |
| (104) | $`\pm\sqrt{-d}`$ | 11, 19, 67 | 1, always | 2, $`\sigma = \mp 1`$ |
| (105) | $`\pm 2`$ | 11, 43, 67, 163 | 2, always | 3, $`\sigma = \mp 1`$ |
| (106) | $`\pm 2\sqrt{-d}`$ | 19, 43, 163 | 2, always | 3, $`\sigma = \mp 1`$; $`\pm 1`$ at $`d = 19`$ |
| (107) | $`\pm 2\sqrt{-d}`$ | 11, 67 | open | 3, always |

So the rule at $`k_3 \equiv b`$ is $`\sigma = -\mathrm{sgn}\, u`$, except $`\pm 2\sqrt{-d}`$ at $`d = 19`$. (103)–(107) are (72) and (73) with a shifted constant: one statement for each $`u`$, shape repeats of the laws at $`u = 1`$.

- Checked at 19,917 $`\mathfrak n`$: every prime below 20,000, and products of two and three primes below 20,000 and 100,000 at every choice of conjugates but the first, at the five fields. All 114,134 values in the table pass, (72) and (73) among them; $`\sigma`$ is defined at every $`\mathfrak n`$.
- Controls, against the same bound: the other rule, $`\sigma`$ flipped where there is one and $`\sigma = 1`$ for "always", passes at 32% to 72% of the values of each line. The rule without $`n = 0`$ passes at 79% to 85% where the rule has a sign.
- The bound fails at $`\pm 2\sqrt{-d}`$ at 11 and 67 where $`k_3`$ is even, at $`\pm 2`$ at 19, and at $`\pm 1, \pm\sqrt{-d}`$ at 43 and 163, where (74) holds for $`u = 1`$. In the first case one three-root prime adds no power of 2 and two add one. (125) gives them: there $`\rho \ge 1`$ wherever $`n = 0`$.
- [Cai, Li and Zhai](https://arxiv.org/abs/1712.01271) find $`v_2 = r - 1`$ for twists over $`\mathbb Q`$ by products of $`r`$ primes from a set. No source found gives (103)–(107).

## Twists over Q(√−3)

Let $`K = \mathbb Q(\sqrt{-3})`$, $`\omega = (1 + \sqrt{-3})/2`$, $`E: y^2 = x^3 + 1`$, and $`\chi_0`$ the character of order 6 of $`(\mathcal O/12)^*`$ with $`\chi_0(\beta)\beta`$ the Hecke character of $`E`$. Let $`\mathfrak n = \mathfrak p_1 \cdots \mathfrak p_k`$ for distinct split $`p_i \gt 3`$, $`\mathfrak p_i = (p_i, \omega - r_i) = (\lambda_i)`$ with $`\lambda_i = A_i + B_i\omega`$ primary, $`\chi_0(\lambda_i) = 1`$, and $`k_3`$ the number of $`p_i \equiv 7 \pmod{12}`$. For $`u \in \langle -1, \sqrt{-3}, 2 \rangle`$ let $`\varepsilon_u`$ be the quadratic character of $`(\mathcal O/24)^*`$ with $`\varepsilon_u(\lambda) = (u/\mathfrak p)`$ at every primary $`\lambda`$ and $`\varepsilon_u(-1) = (-1)^{k_3}`$. Then $`\varphi_u((\beta)) = \chi_0(\beta)\varepsilon_u(\beta)(\beta/\mathfrak n)\, \beta`$ is the character of the twist of $`E`$ over $`K`$ by $`u\pi_{\mathfrak n}`$, of conductor $`\mathfrak f \mathfrak n`$, and

```math
Y_u(\mathfrak n) = 2^{2/3} \left( \frac{(N\mathfrak f\, N\mathfrak n)^{1/4}\, |L(\varphi_u, 1)|}{\pi\, |\eta(\omega)|^2} \right)^2
```

is an integer. Let $`m_i = [p_i \equiv 7 \pmod{12}]`$, $`\ell_i = [(\sqrt{-3}/\mathfrak p_i) = -1] = [A_i \equiv 3 \pmod 4]`$, $`\ell'_i = [(2/p_i) = -1]`$, $`\ell''_i = [(-2/p_i) = -1] = m_i + \ell'_i`$ and $`c_{ij} = [(\lambda_j/\mathfrak p_i) = -1]`$. Over $`\mathbb F_4 = \mathcal O/2 = \{0, 1, \omega, \omega^2\}`$, for a bit $`s`$ let $`M`$ be the $`k \times k`$ matrix with

```math
M_{ij} = c_{ij} \ (i \ne j), \qquad M_{ii} = s_i + \omega\, m_i + \sum_{j \ne i} c_{ij}
```

For bits $`x`$, $`y`$ and $`e \in \mathbb F_4`$ let $`\hat M`$ be $`M`$ bordered by a column $`x`$ and a row $`y`$ for the prime 2, with $`x_i`$ added to $`M_{ii}`$ and corner $`e + \sum_i y_i`$. Then $`v_2(Y_u(\mathfrak n)) \ge g`$, and $`v_2(Y_u(\mathfrak n)) = g`$ exactly where $`\det M \ne 0`$, or $`\det \hat M \ne 0`$ where there is a border:

| Law | $`u`$ | $`k_3`$ | $`g`$ | $`s`$ | $`(x, y, e)`$ |
|---|---|---|---|---|---|
| (111) | $`1, -1`$ | even | $`2k + 1, 2k + 2`$ | $`\ell`$ | none |
| (112) | $`1, -1`$ | odd | $`2k - 1, 2k`$ | 0 | none |
| (113) | $`\pm\sqrt{-3}`$ | odd | $`2k + 2`$ | $`\ell`$ | none |
| (114) | $`2`$ | odd | $`2k + 2`$ | 0 | $`(\ell'', \ell'', 0)`$ |
| (114) | $`-2`$ | odd | $`2k + 2`$ | 0 | $`(\ell', \ell', 0)`$ |
| (114) | $`2`$ | even | $`2k + 4`$ | $`\ell`$ | $`(\ell'', \ell'', 0)`$ |
| (114) | $`-2`$ | even | $`2k + 4`$ | $`\ell`$ | $`(\ell'', \ell', 1)`$ |
| (115) | $`2\sqrt{-3}`$ | odd | $`2k + 4`$ | $`\ell`$ | $`(\ell'', \ell + m + \ell', \omega^2)`$ |
| (115) | $`-2\sqrt{-3}`$ | odd | $`2k + 4`$ | $`\ell`$ | $`(\ell'', \ell + \ell', \omega)`$ |
| (115) | $`2\sqrt{-3}`$ | even | $`2k + 2`$ | 0 | $`(\ell', \ell + m + \ell', \omega)`$ |
| (115) | $`-2\sqrt{-3}`$ | even | $`2k + 2`$ | 0 | $`(\ell', \ell + \ell', \omega)`$ |

So $`L(\varphi_u, 1) \ne 0`$ wherever the determinant is not 0. At one prime $`p \equiv 7 \pmod{12}`$, $`M = (s + \omega)`$ is invertible: $`v_2(Y_{\pm 1}) = 1 + [u = -1]`$ and $`v_2(Y_{\pm\sqrt{-3}}) = 4`$ there.

- Checked at 22,094 $`\mathfrak n`$: every prime below 50,000, and products of two, three and four primes below 50,000, 300,000 and 3,000,000 at every choice of conjugates but the first. All 154,736 values pass, within $`9.0 \cdot 10^{-10}`$ of an integer, relative to their square root. 93,203 are at the floor and 16,818 are 0.
- $`M`$ is not symmetric: $`c_{ij} + c_{ji} = m_j \ell_i + m_i \ell_j + m_i m_j`$ at all 163,652 ordered pairs. The entry $`\omega m_i`$ makes $`M`$ a matrix over $`\mathbb F_4`$ rather than $`\mathbb F_2`$, as $`E[2] \cong \mathcal O/2`$ is.
- Controls, against the same floors: dropping $`\omega m_i`$ passes at 77,412 of the 154,736 values, toggling $`s`$ between 0 and $`\ell`$ at 87,541, and $`M`$ for $`\hat M`$ at 47,851 of the 88,376 values of (114) and (115).
- The forms were found by searching every $`M`$ and $`\hat M`$ over bits of $`\lambda_i \bmod 8`$ and $`p_i \bmod 12`$, the quadratic and cubic symbols of 2 and their sums, with up to one border and $`e \in \mathbb F_4`$, against one floor for each $`k`$. The four lines of (115) are two pairs of conjugates. Conjugation fixes $`c_{ij}`$, takes $`\ell`$ to $`\ell + m`$, and acts on $`\mathcal O/2`$ as $`x \mapsto x^2`$.
- No determinant fits $`u = \pm\sqrt{-3}`$ where $`k_3`$ is even. There the floor depends on whether some $`p_i \equiv 7 \pmod{12}`$: it is $`2k + 2`$ where none is and $`2k`$ where one is. (124) gives it by the 2-Selmer group.
- Qiu ([arXiv:1003.5289](https://arxiv.org/abs/1003.5289), and Proc. Roy. Soc. Edinburgh 2003) bounds $`L(1)`$ of $`y^2 = x^3 + D^3`$ from below, for $`D = \pi_1 \cdots \pi_n`$ with $`\pi_i \equiv 1 \pmod{12}`$: the twist by $`\pi_{\mathfrak n}`$ at $`k_3 = 0`$, a case of (111). No source found gives a criterion for equality or the twists by $`u \ne 1`$.

### The next power of 2 over Q(√−3)

Let $`M`$, or $`\hat M`$ where the law has a border, have rank one less than full, with its left kernel spanned by $`y \in \{0, 1\}^k`$, extended by 0 at the border. Let every $`p_i`$ with $`y_i = 1`$ be $`\equiv 1 \pmod{12}`$. Let $`a_i = [A_i \equiv \pm 3 \pmod 8]`$, $`\mu_j = (-1)^{\ell_j} \lambda_j`$ and $`\mu_y = \prod_{y_j = 0} \mu_j`$. Then the arguments below are squares mod $`\mathfrak p_i`$, and

```math
\text{(116)}\quad v_2(Y_u(\mathfrak n)) = g + 2 \iff \prod_{y_i = 1} (-1)^{a_i} \Bigl(\frac{X \mu_y}{\mathfrak p_i}\Bigr)_4 \Bigl(\frac{Z}{\mathfrak p_i}\Bigr) = -1
```

with $`X = u`$ and $`Z = 2`$ where $`k_3`$ is odd, and $`X = u\sqrt{-3}`$ and $`Z = \sqrt{-3}`$ where it is even. So $`Y_u(\mathfrak n) \ne 0`$ wherever the product is $`-1`$. This is (110) with the inert prime 2 for $`\bar z_7`$ and $`\sqrt{-3}`$ for $`\sqrt{-7}`$, and one new term, $`a_i`$, a bit of $`\lambda_i`$ at 2. At one prime it says $`v_2(Y_{\pm 1}(\mathfrak p)) = g + 2 \iff (-1)^{a}(\pm\sqrt{-3}/\mathfrak p)_4 = -1`$, for $`p \equiv 1 \pmod{12}`$ with $`(\sqrt{-3}/\mathfrak p) = 1`$.

- Checked at the 7,893 $`\mathfrak n`$ in this setting among 26,118: those of (111)–(115), and products of two, three and four primes $`\equiv 1 \pmod{12}`$ alone below 300,000, 1,000,000 and 10,000,000. All 16,530 nonzero values pass, 10,062 of them at $`g + 2`$, and the product is $`1`$ at all 3,706 zeros.
- Controls: dropping the $`a_i`$ passes at 8,164 of 16,530. At $`u \ne 1`$, dropping $`u`$ from $`X`$ passes at 3,356 of the 8,031 values where its argument is a square. $`Z = 1`$ passes at 3,281 of the 8,920 values of (112), (113) and (115) at $`k_3`$ even; at the other lines $`Z`$ is free. $`\mu_j = \lambda_j`$ passes at 5,976 of the 9,118 values of (111)–(113); at (114) and (115) the sign is free.
- Found by searching $`X`$ and $`Z`$ over the products of $`-1`$, $`\sqrt{-3}`$ and 2, with and without the $`a_i`$ and with $`\mu_j = (-1)^{t_j}\lambda_j`$ for seven bits $`t`$.
- Open: kernels not spanned by a vector of 0s and 1s, or meeting a prime $`\equiv 7 \pmod{12}`$, where the quartic symbols are not defined.

## Twists over Q(i)

Let $`K = \mathbb Q(i)`$, $`E: y^2 = x^3 - x`$, and $`\chi_0(\beta) = \zeta^{-1}`$ for $`\beta \equiv \zeta \pmod{2 + 2i}`$, $`\zeta`$ a unit, so that $`\chi_0(\beta)\beta`$ is the Hecke character of $`E`$, of conductor $`(1 + i)^3`$. Let $`\mathfrak n = \mathfrak p_1 \cdots \mathfrak p_k`$ for distinct $`p_i \equiv 1 \pmod 4`$, $`\mathfrak p_i = (\lambda_i)`$ with $`\lambda_i \equiv 1 \pmod{2 + 2i}`$, and $`k_5`$ the number of $`p_i \equiv 5 \pmod 8`$. For $`u = 1, i, 1 + i, 1 - i`$ let $`\varepsilon_u`$ be the quadratic character of $`(\mathcal O/8)^*`$ with $`\varepsilon_u(\lambda) = (u/\mathfrak p)`$ at every primary $`\lambda`$ and $`\varepsilon_u(i) = (i/\mathfrak n)`$. Then $`\varphi_u((\beta)) = \chi_0(\beta)\varepsilon_u(\beta)(\beta/\mathfrak n)\, \beta`$ is the character of the twist of $`E`$ over $`K`$ by $`u\pi_{\mathfrak n}`$, of conductor $`(1 + i)^c \mathfrak n`$, and

```math
V_u(\mathfrak n) = \frac{2^{t/4}\, (2^c N\mathfrak n)^{1/4}\, |L(\varphi_u, 1)|}{\pi\, |\eta(i)|^2}
```

is an integer, with $`(c, t) = (5, 2)`$ at $`u = 1 \pm i`$, $`(4, 0)`$ at $`u = i`$ and $`(3, 1)`$ at $`u = 1`$, $`k_5`$ odd. Let $`c_{ij} = [(\lambda_j/\mathfrak p_i) = -1]`$, $`L`$ the $`k \times k`$ matrix over $`\mathbb F_2`$ with $`L_{ij} = c_{ij}`$ and $`L_{ii} = \sum_{j \ne i} c_{ij}`$, and $`s_i = [(u/\mathfrak p_i) = -1]`$. Then

```math
\begin{aligned}
&\text{(108)}\quad v_2(V_u) \ge k + 1, \quad v_2(V_u) = k + 1 \iff \det(L + \mathrm{diag}\, s) = 1, && u = 1 \pm i \\
&\text{(109)}\quad v_2(V_u) \ge k, \quad v_2(V_u) = k \iff \det(L + \mathrm{diag}\, s) = 1, && u = i, \ k_5 \text{ odd} \\
&\phantom{\text{(109)}}\quad v_2(V_u) \ge k, \quad v_2(V_u) = k \iff \mathrm{rank}\, L = k - 1, && u = 1, \ k_5 \text{ odd}
\end{aligned}
```

and $`V_u \ne 0`$ wherever they give equality.

- Checked at 30,917 $`\mathfrak n`$: every prime $`\equiv 1 \pmod 4`$ below 50,000, and products of two, three and four below 50,000, 300,000 and 3,000,000 at every choice of conjugates but the first. All 92,844 values pass, within $`7.3 \cdot 10^{-10}`$ of an integer: 61,834 of (108) and 31,020 of (109), with 29,939 and 16,808 at the floor and 6,494 and 2,539 zeros.
- $`c_{ij} = c_{ji}`$ at every pair, as primary elements have quadratic reciprocity without sign. So $`L`$ is the Laplacian of a graph on the $`\mathfrak p_i`$, and (109) at $`u = 1`$ says the graph has an odd number of spanning trees.
- Controls, against the same floor: $`s = 0`$ passes at 31,895 of 61,834 values of (108) and 7,014 of 15,510 of (109) at $`u = i`$. The $`s`$ of the other unit, $`1 \mp i`$ for $`1 \pm i`$ and $`1 + i`$ for $`i`$, passes at 30,676 and 8,191. At $`u = 1`$, $`\mathrm{rank}\, L = k`$ for $`k - 1`$ passes at 7,198 of 15,510, and $`\det(L + \mathrm{diag}\, m) = 1`$, with $`m_i = [p_i \equiv 5 \pmod 8]`$, at 9,642.
- At $`k_5`$ even, (120) gives $`u = 1`$, and (109) at $`u = i`$ holds as stated, never at $`k_5 = 0`$, where the floor is $`k + 1`$ by (121).
- [Zhao](https://doi.org/10.1017/S0305004102006436) gives a lower bound and a combinatorial criterion for the lowest power of 2 in $`L(1)`$ of $`y^2 = x^3 - (2D)^2 x`$, $`D`$ a product of distinct odd Gaussian primes. As $`4D^2/(-D^2) = (1 + i)^4`$, that curve is the twist by $`i\pi_{\mathfrak n}`$, so (109) at $`u = i`$ is probably the case $`k_5`$ odd of his criterion. We could not read the paper to compare. His earlier paper treats $`D = (\pi_1 \cdots \pi_n)^2`$ with every $`\pi_i \equiv 1 \pmod 4`$: $`u = 1`$ at $`k_5 = 0`$, a case of (120). [Nomoto](https://arxiv.org/abs/2207.10380) gives a lower bound for $`y^2 = x^3 + Dx`$ with $`D`$ prime to 2, outside (108).

### The next power of 2 over Q(i)

Let $`u = i`$, $`k_5`$ odd, $`L + \mathrm{diag}\, s`$ of corank 1 with $`y \ne 0`$ in its kernel, and every $`p_i`$ with $`y_i = 1`$ $`\equiv 1 \pmod 8`$. With $`\lambda_i = A_i + B_i i`$, let $`a_j = [A_j \equiv 3 \pmod 4]`$, $`b_i = [B_i \equiv 4 \pmod 8]`$, $`\mu_j = i^{a_j} \lambda_j`$ and $`\mu_y = \prod_{y_j = 0} \mu_j`$. Then $`i\mu_y`$ is a square mod $`\mathfrak p_i`$, and

```math
\text{(117)}\quad v_2(V_i(\mathfrak n)) = k + 1 \iff \prod_{y_i = 1} (-1)^{b_i} \Bigl(\frac{i \mu_y}{\mathfrak p_i}\Bigr)_4 = -1
```

So $`V_i(\mathfrak n) \ne 0`$ wherever the product is $`-1`$. This is (110) and (116) over $`\mathbb Q(i)`$, with $`i`$ in the normalization of $`\mu_j`$ where they have $`-1`$.

- Checked at the 8,297 $`\mathfrak n`$ in this setting among 113,090 products of two, three and four primes below 100,000, 1,000,000 and 10,000,000. All 7,224 nonzero values pass, 4,192 of them at $`k + 1`$, and the product is $`1`$ at all 1,073 zeros.
- Controls: dropping the $`b_i`$ passes at 3,119 of 7,224, and $`\mu_j = \lambda_j`$ at 3,836.
- [Zhao](https://doi.org/10.1017/S0305004101005242) gives a combinatorial criterion for the second lowest power of 2 in $`L(1)`$ of $`y^2 = x^3 - D^2 x`$, $`D`$ a product of rational primes $`\equiv 1 \pmod 8`$. There $`\mathfrak n`$ holds both primes over each $`p_i`$, outside (117). His sequel (Acta Math. Sinica 21, 2005) counts Gaussian prime factors of $`D`$ and may meet (117) as (109) meets his lowest-power criterion. We could not read either to compare.
- Open: kernels that meet a $`p_i \equiv 5 \pmod 8`$, where $`i\mu_y`$ need not be a square. (122) gives (108) and $`k_5`$ even.

### The next power of 2 at u = 1 over Q(i)

Let $`u = 1`$, $`k_5`$ odd and $`\mathrm{rank}\, L = k - 2`$, so that the kernel of $`L`$ holds a $`y`$ other than 0 and $`(1, \ldots, 1)`$. Of $`y`$ and its complement at most one avoids the $`p_i \equiv 5 \pmod 8`$; let $`y`$ be that one. With $`b_i`$ as in (117) and $`\lambda_y = \prod_{y_j = 0} \lambda_j`$, $`i\lambda_y`$ is a square mod $`\mathfrak p_i`$ at every $`y_i = 1`$, and

```math
\text{(119)}\quad v_2(V_1(\mathfrak n)) = k + 1 \iff \prod_{y_i = 1} (-1)^{b_i} \Bigl(\frac{i \lambda_y}{\mathfrak p_i}\Bigr)_4 = -1
```

This is (117) at $`u = 1`$, a shape repeat, with $`\lambda_j`$ in place of $`\mu_j`$.

- Checked at the 8,106 $`\mathfrak n`$ in this setting among 113,090 products of two, three and four primes below 100,000, 1,000,000 and 10,000,000. All 7,002 nonzero values pass, 4,073 of them at $`k + 1`$, and the product is $`1`$ at all 1,104 zeros.
- Controls: dropping the $`b_i`$ passes at 3,042 of 7,002, and dropping $`i`$ at 3,734.
- Open: $`\mathfrak n`$ where both $`y`$ and its complement meet a $`p_i \equiv 5 \pmod 8`$.

## The corank bound

Each dimension of the kernel raises the floor of (93)–(115) by one power of 2 in $`V`$ and two in $`Y`$. With $`R`$, $`q`$ and $`\delta`$ of each line of (93)–(102), and $`M`$ or $`\hat M`$ and $`q`$ of each line of (111)–(115),

```math
\text{(118)}\quad v_2(V_u(\mathfrak n)) \ge k + f + \mathrm{corank}\, R, \qquad v_2(Y_u(\mathfrak n)) \ge g + 2\, \mathrm{corank}\, M
```

with $`\mathrm{corank}\, R = k + q - \delta - \mathrm{rank}\, R`$ over $`\mathbb F_2`$ and $`\mathrm{corank}\, M = k + q - \mathrm{rank}\, M`$ over $`\mathbb F_4`$. This is (85) for the twists by S-units, so a shape repeat. (110) and (116) decide its first step.

- Checked at the 9,602 $`\mathfrak n`$ of (93) and the 22,094 of (111). All 96,064 values at $`d = 7`$ and all 154,736 over $`\mathbb Q(\sqrt{-3})`$ meet it. At corank 2 or 3 it is attained at 1,442 of 3,472 values at $`d = 7`$, with 1,475 zeros, and at 2,933 of 5,235 over $`\mathbb Q(\sqrt{-3})`$, with 2,005 zeros.
- Controls: the corank with no border, and $`s = 0`$ at $`d = 7`$ or $`s`$ toggled over $`\mathbb Q(\sqrt{-3})`$, fails the bound at 51,867 and 38,620 values. Over $`\mathbb Q(i)`$ the corank of $`L + \mathrm{diag}\, s`$ in (108), and of $`L + \mathrm{diag}\, s`$ or $`L`$ in (109), fails it at 4,644 of 92,854 values among the 30,917 $`\mathfrak n`$ of (108). That matrix has no row for $`1 + i`$; (121) gives the bound there.
- Open: equality at corank 2. In a separate search at $`d = 7`$, take the 106 $`\mathfrak n`$ where the three nonzero kernel vectors avoid the borders and the $`p_i \equiv 3 \pmod 4`$. There $`v_2 = k + f + 2`$ at all 12 where the product of (110) is $`-1`$ on all three, and at none of the 46 where it is $`-1`$ on one. Where it is $`-1`$ on none or two, no bilinear form on the kernel tried, with that product on the diagonal, decides it.

## The Selmer matrix over Q(i)

With $`L`$, $`s`$ and $`k_5`$ of (108) and (109), let $`m_i = [(i/\mathfrak p_i) = -1]`$, that is $`p_i \equiv 5 \pmod 8`$, and $`\alpha_i = [((1 - i)/\mathfrak p_i) = -1]`$. Let $`S_u`$ be the matrix over $`\mathbb F_2`$ with one more column than rows

```math
S_u = (L + \mathrm{diag}\, s \mid s) \ \ \text{at } u = i, 1 \pm i, \qquad S_1 = (L \mid m) \ \ \text{at } k_5 \text{ odd}, \qquad S_1 = \begin{pmatrix} L & m \\ m^{\mathsf T} & \sum_i \alpha_i \end{pmatrix} \ \ \text{at } k_5 \text{ even}
```

and $`\sigma = k + 1 - \mathrm{rank}\, S_u`$. With $`V_1`$ at $`k_5`$ even normalized by $`(c, t) = (3, 3)`$,

```math
\begin{aligned}
&\text{(120)}\quad v_2(V_1(\mathfrak n)) \ge k + 1, \quad v_2(V_1(\mathfrak n)) = k + 1 \iff \sigma = 1, && u = 1, \ k_5 \text{ even} \\
&\text{(121)}\quad v_2(V_u(\mathfrak n)) \ge k + f_u + \lfloor \sigma/2 \rfloor, && \text{every } u \text{ and } k_5
\end{aligned}
```

with $`f_u = 1`$ at $`u = 1 \pm i`$ and at $`u = 1`$, $`k_5`$ even, and $`f_u = 0`$ at $`u = i`$ and at $`u = 1`$, $`k_5`$ odd. So $`V_1(\mathfrak n) \ne 0`$ wherever $`\sigma = 1`$ in (120).

- $`S_u`$ is the Selmer matrix of the descent by $`1 + i`$ on the twist $`y^2 = x^3 - D^2 x`$, $`D = u\pi_{\mathfrak n}`$. Its kernel is the Selmer group in coordinates on $`\lambda_1, \ldots, \lambda_k`$ and one unit, $`u`$ at $`u \ne 1`$ and $`i`$ at $`u = 1`$, so $`\sigma`$ is its dimension and $`D`$ lies in it. The script builds the group from the local conditions at every value: $`d`$ a square mod $`\mathfrak p_i`$ where $`\mathfrak p_i \nmid d`$ and $`D/d`$ a square where $`\mathfrak p_i \mid d`$, and $`d`$ in the image of $`x \mapsto x`$ mod squares on the twist over $`\mathbb Q_2(i)`$, found by a search for points. The kernel of $`S_u`$ is that group at all 123,668 values. The row of $`S_1`$ at $`k_5`$ even is the one condition at $`1 + i`$ that the rows at the $`\mathfrak p_i`$ do not imply.
- At $`u \ne 1`$, $`(L + \mathrm{diag}\, s)\mathbf 1 = s`$, so $`\sigma = 1 \iff \det(L + \mathrm{diag}\, s) = 1`$: (108) and (109). At $`u = 1`$, $`k_5`$ odd, $`\sigma = 1 \iff \mathrm{rank}\, L = k - 1`$: (109). At $`k_5 = 0`$, $`m = 0`$, and (120) asks $`\mathrm{rank}\, L = k - 1`$ and $`\sum_i \alpha_i`$ odd.
- (121) is (118) over $`\mathbb Q(i)`$, a shape repeat at half the rate: two dimensions of the Selmer group add one power of 2. It explains the floor $`k + 1`$ of $`u = i`$ at $`k_5 = 0`$: there $`s = m = 0`$, so $`\sigma \ge 2`$.
- Checked at the 30,917 $`\mathfrak n`$ of (108). All 15,407 values of (120) pass, 8,047 of them at $`k + 1`$, with 1,740 zeros. All 123,668 values meet (121); at $`\sigma \ge 2`$ it is attained at 30,736 of 61,196, with 12,070 zeros.
- Controls: in (120) the corner 0 in place of $`\sum_i \alpha_i`$ passes at 11,270 of 15,407, and $`\mathrm{rank}\, L = k - 1`$ at 7,261. In (121), one power per dimension, $`\sigma - 1`$ for $`\lfloor \sigma/2 \rfloor`$, fails at 5,642 values.
- Zhao's earlier paper, cited at (109), treats $`u = 1`$ at $`k_5 = 0`$, where (120) reduces to the condition above. We could not read it to compare.

### The next power of 2 at u = 1 ± i over Q(i)

Let $`u = 1 \pm i`$ and $`L + \mathrm{diag}\, s`$ of corank 1, so that $`\sigma = 2`$ in (121), with $`y \ne 0`$ in its kernel and every $`p_i`$ with $`y_i = 1`$ $`\equiv 1 \pmod 8`$. Let $`\lambda_y = \prod_{y_j = 0} \lambda_j`$. Then $`u\lambda_y`$ is a square mod $`\mathfrak p_i`$ at every $`y_i = 1`$, and

```math
\text{(122)}\quad v_2(V_u(\mathfrak n)) = k + 2 \iff \prod_{y_i = 1} \Bigl(\frac{u \lambda_y}{\mathfrak p_i}\Bigr)_4 = -1
```

at both parities of $`k_5`$. At $`u = i`$, $`k_5`$ even, in the same setting and with $`b_i`$ of (117),

```math
v_2(V_i(\mathfrak n)) = k + 1 \iff \prod_{y_i = 1} (-1)^{b_i} \Bigl(\frac{\lambda_y}{\mathfrak p_i}\Bigr)_4 = -1
```

At $`k_5`$ odd this is (117): there $`\sum_{y_j = 0} a_j`$ is odd, so $`(i\mu_y/\mathfrak p_i)_4 = (\lambda_y/\mathfrak p_i)_4`$. At $`k_5 = 0`$ the setting is $`\mathrm{rank}\, L = k - 1`$ with $`y = (1, \ldots, 1)`$, and the product is $`(-1)^{\sum_i b_i}`$. At one prime $`p \equiv 1 \pmod 8`$ with $`(u/\mathfrak p) = 1`$, (122) says $`v_2(V_u(\mathfrak p)) = 3 \iff (u/\mathfrak p)_4 = -1`$. So the values are nonzero wherever the product is $`-1`$. (122) is (110), (116) and (117) at $`u = 1 \pm i`$, a shape repeat, the first of them with no term at the prime over 2.

- Checked at the 16,470 $`\mathfrak n`$ in a setting among 117,873: every prime below 100,000, and products of two, three and four below 100,000, 1,000,000 and 10,000,000. At $`u = 1 \pm i`$ all 11,101 nonzero values pass, 6,485 of them at $`k + 2`$, and the product is $`1`$ at all 1,824 zeros. At $`u = i`$, $`k_5`$ even, all 9,106 pass, 5,193 at $`k + 1`$, and all 1,283 zeros.
- Controls: at $`1 \pm i`$, the conjugate unit passes at 5,043 of 11,101, $`u`$ dropped at 4,005 of the 7,905 values where $`\lambda_y`$ is a square, the $`b_i`$ of (117) added at 5,043, and $`\mu_j = i^{a_j}\lambda_j`$ at 2,109 of the 4,748 at $`k_5`$ odd; at $`k_5`$ even it agrees. At $`u = i`$, the $`b_i`$ dropped passes at 3,961 of 9,106, and (117) as stated at 4,746.
- Found by solving over $`\mathbb F_2`$ for a rule affine in the quartic symbol of $`D/d`$ over the support of the second Selmer element $`d`$, and in bits of the $`\lambda_j`$ mod 16 summed over the support and over its complement, with their products.
- Open: kernels that meet a $`p_i \equiv 5 \pmod 8`$, at every $`u`$; and $`u = 1`$ at $`k_5`$ even, where the Selmer element can be $`i`$ times a product of $`\lambda_j`$. There no rule in that span fits, nor with the Legendre terms $`\sum f_i g_j c_{ij}`$ over the support and its complement added. One fit, at $`u = i`$, $`k_5`$ odd, failed on new $`\mathfrak n`$ at 1,837 of 6,010.

## The 2-Selmer group at d = 7

Let $`E: y^2 = x(x^2 + 21x + 112)`$, the curve 49a1 with CM by $`\mathcal O_K`$, $`d = 7`$, and $`E_D: y^2 = x(x^2 + 21Dx + 112D^2)`$ its twist by $`D \in K^*`$. Its 2-torsion is defined over $`K`$: $`x^2 + 21x + 112 = (x - e_2)(x - e_3)`$ with $`e_2 = -10 - z_7`$. With $`u`$, $`\mathfrak n`$ and $`k_3`$ of (93), let $`w = \pm 1`$ where $`k_3`$ is even and $`w = \pm\sqrt{-7}`$ where it is odd, with the sign that makes $`w\pi_{\mathfrak n} \equiv 1 \pmod 4`$ in $`K_{z_7} = \mathbb Q_2`$, $`\pi_{\mathfrak n} = \lambda_1 \cdots \lambda_k`$. Let $`D = uw\pi_{\mathfrak n}`$. Then $`\varphi_u`$ is the character of $`E_D`$ over $`K`$, so $`V_u(\mathfrak n)^2`$ is $`L(E_D/K, 1)`$ up to a constant. Let $`\rho = (\dim \mathrm{Sel}_2(E_D/K) - 2)/2`$, so $`\rho = 0`$ where the Selmer group is $`E_D[2]`$. Then

```math
\text{(123)}\quad v_2(V_u(\mathfrak n)) \ge k + f_u + \rho, \qquad v_2(V_u(\mathfrak n)) = k + f_u \iff \rho = 0
```

at all 16 units and both parities, with $`f_u`$ unchanged by conjugation:

| $`u`$ | $`\bar u`$ | $`f_u`$, $`k_3`$ even | $`f_u`$, $`k_3`$ odd | Laws |
|---|---|---|---|---|
| $`1`$ | | 0 | $`-1`$ | (84), (83) |
| $`-1`$ | | 2 | 1 | none |
| $`2`$ | | 2 | 1 | (100) at odd |
| $`-2`$ | | 2 | 1 | (96) at odd |
| $`\sqrt{-7}`$ | $`-\sqrt{-7}`$ | 0 | 1 | (93), (98) |
| $`z_7`$ | $`\bar z_7`$ | 2 | 1 | (99) at odd |
| $`-z_7`$ | $`-\bar z_7`$ | 1 | 0 | (101), (94) |
| $`z_7\sqrt{-7}`$ | $`-\bar z_7\sqrt{-7}`$ | 1 | 2 | none |
| $`-z_7\sqrt{-7}`$ | $`\bar z_7\sqrt{-7}`$ | 0 | 1 | (95), (97) |
| $`2\sqrt{-7}`$ | $`-2\sqrt{-7}`$ | 1 | 2 | (102) at even |

So $`V_u(\mathfrak n) \ne 0`$ wherever $`\rho = 0`$. At $`k_3`$ odd, $`f_u`$ is its value at $`k_3`$ even plus 1 where $`\sqrt{-7} \mid u`$ and minus 1 where not. Where a law of (93)–(102) holds, $`f_u`$ is its $`f`$, so its rank condition is $`\rho = 0`$. (123) gives the 8 open classes, and is the shape the 2-part of the Birch and Swinnerton-Dyer conjecture predicts: where $`L(E_D/K, 1) \ne 0`$ the rank is 0, the 2-torsion of the Tate–Shafarevich group has dimension $`2\rho`$, and each $`\mathfrak p_i`$ gives a Tamagawa number 4. So it is a consistency check, like (118), at every class.

- The script builds $`\mathrm{Sel}_2(E_D/K)`$ at every value, in coordinates on $`-1, z_7, \bar z_7, \sqrt{-7}, \lambda_1, \ldots, \lambda_k`$ for each of $`x`$ and $`x - De_2`$. At $`\mathfrak p_i`$ the local image is that of $`E_D[2]`$. At $`z_7`$, $`\bar z_7`$ and $`\sqrt{-7}`$ it is found by a search for points for each class of $`D`$ in $`K_v^*/K_v^{*2}`$, and checked to be a group of order 8, 8 and 4. $`\varphi_u`$ is the character of $`E_D`$ at all 150,944 traces checked, at the split $`q \lt 2000`$.
- Checked at the 9,602 $`\mathfrak n`$ of (93): all 153,632 values of the 16 units pass, within $`3.5 \cdot 10^{-10}`$ of an integer. 66,441 are at the floor and 15,838 are 0. At $`\rho \ge 1`$ the bound is attained at 44,108 of 87,191.
- Controls: $`w = 1`$ passes at 98,160 of 153,632, the local images at $`z_7`$ and $`\bar z_7`$ swapped at 50,121, and $`2\rho`$ for $`\rho`$ at 108,686.
- [Coates, Li, Tian and Zhai](https://arxiv.org/abs/1312.3884) prove the full conjecture for the twists of 49a1 over $`\mathbb Q`$ by products of primes $`\equiv 1 \pmod 4`$ inert in $`K`$, and [Coates, Kim, Liang and Zhao](https://arxiv.org/abs/1303.5218) the lower bound by Tamagawa numbers for CM curves with good reduction at 2. Neither covers twists by $`D \notin \mathbb Q`$.

### The 2-Selmer group over Q(√−3)

With $`E`$, $`u`$, $`\mathfrak n`$, $`k_3`$ and $`Y_u`$ of (111), let $`w = \pm 1`$ where $`k_3`$ is even and $`w = \pm\sqrt{-3}`$ where it is odd, with the sign that makes $`w\pi_{\mathfrak n} \equiv 1 \pmod 4`$, and $`D = uw\pi_{\mathfrak n}`$. Then $`\varphi_u`$ is the character of $`E_D: y^2 = x^3 + D^3`$ over $`K`$, so $`Y_u(\mathfrak n)`$ is $`L(E_D/K, 1)`$ up to a constant. With $`\rho`$ as in (123),

```math
\text{(124)}\quad v_2(Y_u(\mathfrak n)) \ge 2k + f_u + 2\rho, \qquad v_2(Y_u(\mathfrak n)) = 2k + f_u \iff \rho = 0
```

at all 8 units and both parities. $`f_u`$ is $`g - 2k`$ of (111)–(115) at the 14 classes they cover, and 0 at $`u = \pm\sqrt{-3}`$ where $`k_3`$ is even. So $`Y_u(\mathfrak n) \ne 0`$ wherever $`\rho = 0`$, and the determinant conditions of (111)–(115) are $`\rho = 0`$. At $`\pm\sqrt{-3}`$ with $`k_3`$ even, $`\rho \ge 1`$ wherever no $`p_i \equiv 7 \pmod{12}`$, which gives the floor $`2k + 2`$ there. (124) is (123) over $`\mathbb Q(\sqrt{-3})`$, a shape repeat, and settles the open class.

- The script builds $`\mathrm{Sel}_2(E_D/K)`$ at every value, in coordinates on $`-1, 2, \sqrt{-3}, \lambda_1, \ldots, \lambda_k`$ for each of $`x + D`$ and $`x + D\omega^2`$. At $`\mathfrak p_i`$ the local image is that of $`E_D[2]`$. At 2 and $`\sqrt{-3}`$ it is found by a search for points for each class of $`D`$ in $`K_v^*/K_v^{*2}`$, and checked to be a group of order 16 and 4. $`\varphi_u`$ is the character of $`E_D`$ at all 112,200 traces checked, at the split $`q \lt 1500`$.
- Checked at the 22,094 $`\mathfrak n`$ of (111): all 176,752 values of the 8 units pass, within $`9.0 \cdot 10^{-10}`$ of an integer, relative to their square root. 104,027 are at the floor and 18,679 are 0. At $`\rho \ge 1`$ the bound is attained at 35,695 of 72,725. At $`\pm\sqrt{-3}`$ with $`k_3`$ even, $`\rho \ge 1`$ at all 4,096 values with no $`p_i \equiv 7 \pmod{12}`$.
- Controls: $`w = 1`$ passes at 128,426 of 176,752, and at every value of $`\pm 1`$ and $`\pm\sqrt{-3}`$ where $`k_3`$ is even, where the sign of $`w`$ does not change the Selmer group. The image at 2 cut to the 2-torsion passes at 127,427, and $`4\rho`$ for $`2\rho`$ at 140,647.

### The 2-Selmer group at the inert fields

With $`d`$, $`\mathfrak n`$, $`\pi_{\mathfrak n}`$, $`k_3`$, $`n`$ and $`V_u`$ of (103)–(107), and $`u = \pm 2^a\sqrt{-d}^{\,b}`$, let $`E: y^2 = g(x)`$ be the curve of (72) at $`d`$ and $`L = K(E[2])`$, a cubic extension of $`K`$ with class number 1 in which 2 is totally ramified and $`\sqrt{-d}`$ splits. Let $`w = \pm 1`$ where $`k_3`$ is even and $`w = \pm\sqrt{-d}`$ where it is odd, with the sign that makes $`w\pi_{\mathfrak n}^3 \equiv 1 \pmod 4`$, and $`D = uw\pi_{\mathfrak n}`$. Then $`\varphi_u`$ is the character of the twist $`E_D: y^2 = D^3 g(x/D)`$ over $`K`$. As $`E_D(K)[2] = 0`$, let $`\rho = \dim \mathrm{Sel}_2(E_D/K)/2`$. With $`k_3`$ taken mod 2,

```math
\text{(125)}\quad v_2(V_u(\mathfrak n)) \ge 1 + a + [k_3 \equiv b] + n + \rho, \qquad v_2(V_u(\mathfrak n)) = 1 + a + [k_3 \equiv b] + n \iff \rho = 0
```

at all five fields, all 8 units and both parities. The constant does not depend on $`d`$, and is $`c`$ of the table above wherever it gives one. $`n`$ counts the Tamagawa numbers 4 at the $`\mathfrak p_i`$ where $`g`$ has three roots. So (125) decides equality at $`n \gt 0`$ too.

The 24 classes the table leaves out are exactly those where $`\rho \ge 1`$ at every $`\mathfrak n`$ with $`n = 0`$: $`\pm 2\sqrt{-d}`$ at 11 and 67 where $`k_3`$ is even, $`\pm 2`$ at 19, and $`\pm 1, \pm\sqrt{-d}`$ at 43 and 163. There the least value at $`n = 0`$ is one power of 2 above the floor, the same as at $`n = 1`$ with $`\rho = 0`$, so no constant $`c`$ fits. (125) is (123) at the inert fields, a shape repeat.

- $`\mathrm{Sel}_2(E_D/K)`$ is the group of $`\alpha \in L^*/L^{*2}`$, unramified outside 2, $`\sqrt{-d}`$ and $`\mathfrak n`$, with $`N_{L/K}(\alpha)`$ a square, in the local images. As $`L`$ has class number 1, $`\alpha`$ runs over the S-units of $`L`$. At a $`\mathfrak p_i`$ where $`g`$ has one root the local condition follows from the norm, and where it has three the image is that of $`E_D[2]`$. At 2 and $`\sqrt{-d}`$ it is found by a search for points for each class of $`D`$, and checked to be a group of order 4. $`\varphi_u`$ is the character of $`E_D`$ at all 185,600 traces checked, at the split $`q \lt 1500`$.
- Checked at the 19,917 $`\mathfrak n`$ of (103): all 159,336 values pass, within $`3.8 \cdot 10^{-9}`$ of an integer. 90,779 are at the floor, 37,434 of them with $`n \gt 0`$, and 5,398 are 0. At $`\rho \ge 1`$ the bound is attained at 34,985 of 68,557.
- $`\rho = 0`$ at 69% to 70% of the values of $`\pm 1`$ and $`\pm\sqrt{-d}`$ at 11, 19 and 67, but at 26% and 19% at 43 and 163, where (74) holds.
- Controls: $`w = 1`$ passes at 110,128 of 159,336, no condition at 2 at 61,590, and $`n`$ dropped from the floor at 121,902.
