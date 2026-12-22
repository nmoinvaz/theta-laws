# Every CM curve over Q: Rédei matrices

Notation is on [notation.md](notation.md), the setting on [cm.md](cm.md), and $`\mathfrak n`$, $`\lambda_i`$, $`U(\mathfrak n)`$ and $`W(\mathfrak n)`$ on [cm2.md](cm2.md). What is checked, the controls and the scripts are on [status.md](status.md).

(77)–(87) give the 2-adic valuation of twists by products of split primes at $`d = 2`$ and $`d = 7`$ by the determinant of a matrix of Legendre symbols over $`\mathbb F_2`$, and at corank 1 the next power of 2 by quartic symbols.

## Twists over Q(√−2)

Let $`K = \mathbb Q(\sqrt{-2})`$, $`\mathcal O = \mathbb Z[\sqrt{-2}]`$, and $`\mathfrak n = \mathfrak p_1 \cdots \mathfrak p_k`$ for distinct split $`p_i \gt 3`$, $`\mathfrak p_i = (p_i, \sqrt{-2} - r_i) = (\lambda_i)`$, $`\lambda_i = a_i + b_i \sqrt{-2}`$. Let $`k_1`$ and $`k_3`$ count the $`p_i \equiv 1`$ and $`\equiv 3 \pmod 8`$.

Let $`\varepsilon_E`$ be the character of $`E: y^2 = x^3 + x^2 - 3x + 1`$, so that $`\varepsilon_E(\beta)\beta`$ is its Hecke character, odd, of conductor $`(\sqrt{-2})^5`$. For $`u = 1, -1, \sqrt{-2}, -\sqrt{-2}`$, let $`\varepsilon_u`$ be the even quadratic character mod $`4\sqrt{-2}`$ with $`\varepsilon_u(\lambda) = (u/\mathfrak p)`$ at every split $`\mathfrak p = (\lambda)`$. Let $`\varepsilon = \varepsilon_u`$ where $`k_3`$ is odd and $`\varepsilon = \varepsilon_E \varepsilon_u`$ where it is even. Then $`\varphi_u((\beta)) = \varepsilon(\beta)(\beta/\mathfrak n)\, \beta`$ is a Hecke character of conductor $`(\sqrt{-2})^t \mathfrak n`$, and

```math
V_u(\mathfrak n) = \frac{(2^t N\mathfrak n)^{1/4}\, |L(\varphi_u, 1)|}{\pi\, |\eta(\sqrt{-2})|^2 \sqrt 2}
```

is an integer at every $`\mathfrak n`$ computed. Where $`k_3`$ is even, $`L(\varphi_u, s)`$ is that of $`E`$ twisted over $`K`$ by the quadratic character $`\varepsilon_u(\beta)(\beta/\mathfrak n)`$. Where $`k_3`$ is odd and $`u = 1`$, $`V_u`$ is $`n(p)`$ of (55) at products of primes.

At $`p_i \equiv 1 \pmod 8`$ let $`\alpha_i = [(2/p_i)_4 = -1]`$, $`\beta_i = [(-4/p_i)_8 = -1]`$ and $`e_i = \alpha_i`$. At $`p_i \equiv 3 \pmod 8`$ let $`e_i = [\chi_{-8}(a_i)\chi_{-4}(b_i) = -1]`$. Let $`c_{ij} = [(\lambda_j/\mathfrak p_i) = -1]`$. For bits $`s_i`$, let $`R_s`$ be the matrix over $`\mathbb F_2`$ indexed by the $`p_i \equiv 1 \pmod 8`$, with

```math
(R_s)_{ii} = s_i + \sum_{j \ne i} c_{ij}, \qquad (R_s)_{ij} = c_{ij}
```

where the sum runs over all $`j`$. Let $`\hat R_\delta`$ be $`R_{\alpha + \beta}`$ bordered by a row and a column for 2, with entries $`\alpha_i`$ and corner $`\delta + \sum_j e_j`$. Let $`\ell = k_1 + \lfloor k_3/2 \rfloor`$. Then $`v_2(V_u(\mathfrak n))`$ is at least the value in each line, with equality exactly where the determinant is 1:

```math
\begin{aligned}
&\text{(77)}\quad v_2(V_u(\mathfrak n)) = \ell \iff \det R_\beta = 1, && k_3 \text{ even}, \ u = \pm\sqrt{-2} \\
&\text{(78)}\quad v_2(V_u(\mathfrak n)) = \ell \iff \det R_\beta = 1, && k_3 \text{ odd}, \ u = \pm 1 \\
&\text{(79)}\quad v_2(V_u(\mathfrak n)) = \ell + 1 \iff \det R_{\alpha+\beta} = 1, && k_3 \text{ odd}, \ u = \pm\sqrt{-2} \\
&\text{(80)}\quad v_2(V_u(\mathfrak n)) = \ell + 1 \iff \det \hat R_\delta = 1, \ \delta = [u = -1], && k_3 \text{ even}, \ u = \pm 1
\end{aligned}
```

The empty determinant is 1. So $`L(\varphi_u, 1) \ne 0`$ wherever the determinant is 1.

- Checked at 37,201 $`\mathfrak n`$, each at the two $`u`$ of its line: every prime below 500,000, and products of two, three and four primes below 150,000, 400,000 and 3,000,000 at every choice of conjugates up to conjugating all. All 74,402 values pass, within $`3.2 \cdot 10^{-10}`$ of an integer. The determinant is 1 at 21,902, 30,062, 30,014 and 19,140 values in (77)–(80), and 6,442 values are 0.
- At one prime $`p \equiv 3 \pmod 8`$ every matrix is empty: $`V_{\pm 1}`$ is odd, as (55) has for $`V_1`$, and $`V_{\pm\sqrt{-2}} \equiv 2 \pmod 4`$. At one prime $`p \equiv 1 \pmod 8`$, (77) is $`v_2(V_{\pm\sqrt{-2}}) = 1 \iff (-4/p)_8 = -1`$. (80) gives $`v_2(V_1) = 2`$ exactly where $`(2/p)_4 = (-4/p)_8 = -1`$, and $`v_2(V_{-1}) = 2`$ except where $`(2/p)_4 = (-4/p)_8 = 1`$.
- $`R_s`$ is a Rédei matrix: $`c_{ij} = c_{ji}`$ at all 10,100 pairs of primes $`\equiv 1 \pmod 8`$ below 3,000, both conjugates, and at about half the other pairs. The primes $`\equiv 3 \pmod 8`$ enter only through the diagonal and the corner, and each two of them add one power of 2 to the floor.
- Controls, against the same floors: $`s = 0`$ for $`\beta`$ passes at 20,390 of 37,220 values in (77) and 28,766 of 37,182 in (78), and $`s = \alpha`$ at 22,684 and 31,222. In (79), $`s = \beta`$ for $`\alpha + \beta`$ passes at 28,474 of 37,182. In (80), $`R_\beta`$ for $`\hat R_\delta`$ passes at 25,062 of 37,220, and the other $`\delta`$ at 15,796. The 20,834 one-prime values of (78) and (79) pass under any $`s`$, as their matrix is empty.

Let $`p \equiv 1 \pmod 8`$, $`k = 1`$, $`u = 1`$. In class A, $`(2/p)_4 = (-4/p)_8 = 1`$, $`\hat R_0`$ is zero. In class B, $`(2/p)_4 = 1 = -(-4/p)_8`$, it is $`\mathrm{diag}(1, 0)`$. Both give $`8 \mid V_1`$, and for every primitive 8th root of unity $`\zeta`$ mod $`p`$,

```math
\begin{aligned}
&\text{(81)}\quad V_1(\mathfrak p) \equiv 8 \pmod{16} \iff \Bigl(\frac{1 + \zeta}{p}\Bigr) = -1, && \text{class A} \\
&\text{(82)}\quad V_1(\mathfrak p) \equiv 8 \pmod{16} \iff \Bigl(\frac{2}{p}\Bigr)_8 = 1, && \text{class B}
\end{aligned}
```

- Found below 150,000, and checked at every prime below 500,000 with $`V_1 \ne 0`$: all 2,338 in class A and 2,315 in class B, with $`V_1 \equiv 8 \pmod{16}`$ at 1,282 and 1,289. The symbol in (81) is the same at all four $`\zeta`$ at every class A prime.
- Controls: $`((1 + \zeta^2)/p)`$ in (81) passes at 1,056 of 2,338, and $`(-1/p)_8`$ in (82) at 1,026 of 2,315.
- Open: $`u = -1`$ in class A, $`u = \pm\sqrt{-2}`$ at $`\beta = 0`$, and $`u = 1`$ in class C, $`(2/p)_4 = -1 = -(-4/p)_8`$. No quartic or octic symbol of a product of up to five units and primes over 2 and $`p`$ decides them. (82) at two primes is open too.

## Twists over Q(√−7)

At $`d = 7`$, with $`z_7`$, $`\bar z_7`$ and $`\mathfrak p_i = (p_i, z_7 - r_i)`$ as in (67), let $`c_{ij} = [(\lambda_j/\mathfrak p_i) = -1]`$ and $`M`$ the $`k \times k`$ matrix over $`\mathbb F_2`$ with

```math
M_{ii} = \tau_i + \sum_{j \ne i} c_{ij}, \qquad M_{ij} = c_{ij}
```

where $`\tau_i = [p_i \equiv 3 \pmod 4]`$ for $`U(\mathfrak n)`$, with an odd number of $`p_i \equiv 3`$, and $`\tau_i = [\lambda_i \equiv -1 \pmod{z_7^2}]`$ for $`W(\mathfrak n)`$, with an even number. Then

```math
\begin{aligned}
&\text{(83)}\quad v_2(U(\mathfrak n)) \ge k - 1, \text{ with equality} \iff \det M = 1 \\
&\text{(84)}\quad v_2(W(\mathfrak n)) \ge k, \text{ with equality} \iff \det M = 1 \\
&\text{(85)}\quad v_2(U(\mathfrak n)) \ge k - 1 + \mathrm{corank}\, M, \qquad v_2(W(\mathfrak n)) \ge k + \mathrm{corank}\, M
\end{aligned}
```

- Checked at 34,568 $`\mathfrak n`$: every prime below 300,000, products of two, three and four primes below 100,000, 300,000 and 4,000,000, and of primes $`\equiv 1 \pmod 4`$ alone below 1,000,000, 3,000,000 and 30,000,000, at every choice of conjugates up to conjugating all. All 11,854 values of $`U`$ and 22,714 of $`W`$ pass, within $`7.4 \cdot 10^{-11}`$ of an integer. $`\det M = 1`$ at 8,973 and 11,356, and 408 and 1,294 values are 0.
- (85) holds at all, and is attained at 36 of the 113 values of $`U`$ with corank at least 2 and at 442 of 1,141 of $`W`$.
- At one prime, (83) is that $`U(p)`$ is odd, and (84) that $`W(p) \equiv 2 \pmod 4`$ exactly where $`\lambda \equiv -1 \pmod{z_7^2}`$. $`c_{ij} = c_{ji}`$ at all 20,604 pairs of primes $`\equiv 1 \pmod 4`$ below 3,000, both conjugates. At $`p \equiv q \equiv 1 \pmod 4`$ with $`\pi_{\mathfrak n} \equiv 1`$, (84) is the fourth line of (68), $`W \equiv 4 \pmod 8 \iff \lambda_p \equiv \lambda_q \equiv -1 \pmod 4`$.
- Controls: $`\tau = 0`$ passes at 2,881 of 11,854 values of $`U`$ and 11,358 of 22,714 of $`W`$, and $`\tau`$ of the other case at 5,917 and 11,355. In (85), the corank at $`\tau = 0`$ bounds 2,333 and 9,222.

Let $`M`$ have corank 1 and $`y \ne 0`$ with $`yM = 0`$, and let every $`p_i`$ with $`y_i = 1`$ be $`\equiv 1 \pmod 4`$. Let $`\mu_j = \pm\lambda_j \equiv 1 \pmod{z_7^2}`$ and $`\mu_y = \prod_{y_j = 0} \mu_j`$. Then

```math
\begin{aligned}
&\text{(86)}\quad v_2(W(\mathfrak n)) = k + 1 \iff \prod_{y_i = 1} \Bigl(\frac{\sqrt{-7}\, \mu_y}{\mathfrak p_i}\Bigr)_4 \Bigl(\frac{z_7}{\mathfrak p_i}\Bigr) = -1 \\
&\text{(87)}\quad v_2(U(\mathfrak n)) = k \iff \prod_{y_i = 1} \Bigl(\frac{\mu_y}{\mathfrak p_i}\Bigr)_4 \Bigl(\frac{\bar z_7}{\mathfrak p_i}\Bigr) = -1
\end{aligned}
```

where the arguments of the quartic symbols are squares mod $`\mathfrak p_i`$. At one prime, (86) is (67).

- Checked at all 7,018 nonzero values of $`W`$ in the setting of (86): 3,051, 2,971, 832 and 164 at one to four primes, with $`v_2 = k + 1`$ at 3,764. And at all 1,383 of $`U`$ in (87): 1,071, 203 and 109 at two to four primes, with $`v_2 = k`$ at 765.
- Controls: the other prime over 2, $`\bar z_7`$ for $`z_7`$ and back, passes at 3,289 of 7,018 and 530 of 1,383. The quartic symbols alone pass at 3,423 and 612.
- Open: corank 1 with a prime $`\equiv 3 \pmod 4`$ in the kernel, 2,203 values of $`W`$ and 1,034 of $`U`$, where no quadratic bits decide it, and corank 2, where no four bits do.

## Sources

Over $`\mathbb Q`$, [Zhai](https://arxiv.org/abs/2102.11798) and [Adachi, Nomoto and Shii](https://arxiv.org/abs/2403.11474) give lower bounds for the 2-adic valuation of central values of quadratic twists, and [Nomoto](https://arxiv.org/abs/2207.10380) does for $`y^2 = x^3 + Dx`$ over $`\mathbb Q(i)`$. Rédei matrices of this shape give the 4-rank of narrow class groups of quadratic fields, and [Li, Ouyang and Xu](https://arxiv.org/abs/2009.13262) that of their 2-ramification torsion. They also enter [Smith](https://arxiv.org/abs/1806.06250) on 2-Selmer groups. No source found gives the equality cases (77)–(87), or a law at $`d = 2`$ or 7 by a determinant.
