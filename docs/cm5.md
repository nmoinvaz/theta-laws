# Quartic and sextic twists

Notation is on [notation.md](notation.md). What is checked, the controls and the scripts are on [status2.md](status2.md).

(126) and (127) take the twists of $`y^2 = x^3 - x`$ over $`\mathbb Q(i)`$ to every quartic twist, by any $`D`$ with any exponents. (126) is the 2-part of BSD through the $`(1+i)`$-Selmer group, the shape of (123)–(125). (127) gives the phase of the $`L`$-value through the root number of the Hecke character. (128)–(130) do the same for every sextic twist of $`y^2 = x^3 + 1`$ over $`\mathbb Q(\sqrt{-3})`$, at 3 and at 2.

## Quartic twists over Q(i)

Let $`K = \mathbb Q(i)`$, $`\mathcal O = \mathbb Z[i]`$, and

```math
D = i^m (1+i)^n \pi_1^{e_1} \cdots \pi_r^{e_r}, \qquad 0 \le m, n \le 3, \quad 1 \le e_j \le 3,
```

with $`\pi_j`$ distinct primary primes, $`\pi \equiv 1 \pmod{2 + 2i}`$, split or inert. $`E_D: y^2 = x^3 + Dx`$ has the character $`\psi_D((\pi)) = \overline{(-D/\pi)_4}\, \pi`$ at primary $`\pi \nmid 2D`$. Let

```math
V_D = N(D)^{1/8}\, \frac{L(\psi_D, 1)}{\Omega}, \qquad \Omega = 2.6220575\ldots,
```

the real period of $`y^2 = x^3 - x`$, and $`W`$ the root number of $`\psi_D`$. Then $`\lvert V_D \rvert^2 = 2^v o^2`$ with $`o`$ an odd rational.

Let $`\sigma = \dim \mathrm{Sel}_{1+i}(E_D/K)`$, for the isogeny $`1 + i`$ with kernel $`(0, 0)`$. Let $`t_j = 2`$ where $`e_j = 2`$ and $`D/\pi_j^2`$ is a square mod $`\pi_j`$, and $`t_j = 1`$ else. Let $`c`$ be the Tamagawa number at $`1 + i`$, $`k`$ the valuation at $`1 + i`$ of the change to a minimal model, and $`2^a = \lvert E_D(K)[2^\infty] \rvert`$, so $`a = 1 + [-D \in K^{*2}]`$ at every $`D`$ but $`-1`$, where $`a = 3`$. With

```math
f = t_1 + \cdots + t_r + \log_2 c + k - 2a,
```

```math
\text{(126)}\quad v \ge f + 2\lfloor \sigma/2 \rfloor, \qquad v \equiv f \pmod 2, \qquad v = f \iff \sigma = 1
```

```math
\text{(127)}\quad W^2 = (-1)^{f+1}\, \frac{D}{\lvert D \rvert}, \qquad \text{so} \quad \Bigl(\frac{L(\psi_D, 1)}{\Omega}\Bigr)^4 \bar D = (-1)^{f+1} \lvert V_D \rvert^4
```

at every $`D`$ checked, $`L(\psi_D, 1) = 0`$ included in (127).

- $`2^{t_j}`$ is the Tamagawa number at $`\pi_j`$, so $`f`$ is the 2-part of $`\prod c_v / \lvert E_D(K)_{\mathrm{tors}} \rvert^2`$ with $`k`$ for the model. (126) says $`\lvert Ш(E_D/K)[2^\infty] \rvert = 2^{v-f}`$ is a square, at least $`2^{2\lfloor \sigma/2 \rfloor}`$, and 1 exactly where $`\sigma = 1`$, the least $`\sigma`$.
- $`\sigma`$ is even at many nonzero values. $`Ш[(1+i)^\infty]`$ can be $`\mathcal O/(1+i)^{2s}`$, of square order with $`\dim Ш[1+i] = 1`$, so the bound is $`2\lfloor \sigma/2 \rfloor`$ and not $`\sigma - 1`$.
- With $`v \equiv f`$, (127) reads $`-\bar D\, (V_D/(1+i)^v)^4 \gt 0`$ where $`L(\psi_D, 1) \ne 0`$: the unit part of $`V_D`$ is a fourth root of $`-D/\lvert D \rvert`$, times a real number.
- $`\mathrm{Sel}_{1+i}`$ is the group of $`d \in \langle i, 1+i, \pi_j \rangle`$ mod squares with $`N^2 = dM^4 + (D/d)e^4`$ solvable everywhere locally, as $`[1+i]`$ is the isogeny with kernel $`(0,0)`$ followed by $`E_{-4D} \cong E_D`$. At $`\pi_j`$ the image is spanned by $`D`$ where $`t_j = 1`$, and by $`\pi_j\sqrt{-D/\pi_j^2}`$ where $`t_j = 2`$. At $`1 + i`$ it is found by a search for points for each of the 2,048 classes of $`D`$ mod fourth powers, and checked to be a group of order 4.
- $`\psi_D`$ is $`i^{x(\beta)} \prod (\beta/\pi_j)_4^{-e_j}\, \beta`$ at odd $`\beta`$, with $`x(\beta)`$ mod 4 from quartic reciprocity and its supplements, a function of $`\beta`$ mod 32. $`L(\psi_D, 1)`$ and $`W`$ come from the functional equation with two cuts, and $`\psi_D`$ is checked against point counts.

## Sextic twists over Q(√−3)

Let $`K = \mathbb Q(\sqrt{-3})`$, $`\mathcal O = \mathbb Z[\omega]`$ with $`\omega^2 = \omega - 1`$, $`\sqrt{-3} = 2\omega - 1`$, and

```math
D = \omega^k\, 2^a \sqrt{-3}^{\,b}\, \pi_1^{e_1} \cdots \pi_r^{e_r}, \qquad 0 \le k, a, b \le 5, \quad 1 \le e_j \le 5,
```

with $`\pi_j`$ distinct primary primes, $`\pi \equiv 2 \pmod 3`$, split or inert. $`E_D: y^2 = x^3 + D`$ has the character $`\psi_D((\pi)) = -\overline{(4D/\pi)_6}\, \pi`$ at primary $`\pi \nmid 6D`$. Let

```math
V_D = N(D)^{1/12}\, \frac{L(\psi_D, 1)}{\Omega}, \qquad \Omega = 4.2065463\ldots,
```

the real period of $`y^2 = x^3 + 1`$, and $`W`$ the root number of $`\psi_D`$. Let $`c_v`$ be the Tamagawa numbers of $`E_D/K`$, $`T = \lvert E_D(K)_{\mathrm{tors}} \rvert`$, $`u`$ the scaling to a minimal model at 2 and $`\sqrt{-3}`$, and $`v_\ell = v_\ell(\lvert V_D \rvert^2)`$. With

```math
f_3 = \sum_v v_3(c_v) - 2 v_3(T) + v_3(N u) - 1, \qquad f_2 = \sum_v v_2(c_v) - 2 v_2(T) + v_2(N u),
```

```math
\text{(128)}\quad v_3 \ge f_3, \qquad v_3 \equiv f_3 \pmod 2
```

```math
\text{(129)}\quad v_2 \ge f_2, \qquad v_2 \equiv f_2 \pmod 2
```

```math
\text{(130)}\quad W^3 = (-1)^{f_3}\, \frac{D}{\lvert D \rvert}, \qquad \text{so} \quad \Bigl(\frac{L(\psi_D, 1)}{\Omega}\Bigr)^6 \bar D = (-1)^{f_3} \lvert V_D \rvert^6
```

at every $`D`$ checked, $`L(\psi_D, 1) = 0`$ included in (130).

- (128) and (129) are the 3-part and 2-part of BSD, a shape repeat of (126). They give no equality: that needs $`\mathrm{Sel}_{\sqrt{-3}}`$, in $`K(\sqrt D)^*`$ mod cubes, and $`\mathrm{Sel}_2`$, over the cubic field $`K(\sqrt[3]{D})`$. Every class of $`(k, a, b, e)`$ at one prime reaches both floors.
- $`\lvert V_D \rvert^2 T^2`$ is $`2^{v_2} 3^{v_3}`$ times a square integer prime to 6. $`T`$ is 7 at two values.
- With $`v_3 \equiv f_3`$, (130) reads $`\bar D\, (V_D/\sqrt{-3}^{\,v_3})^6 \gt 0`$ where $`L(\psi_D, 1) \ne 0`$. The sign is that of $`f_3`$, not $`f_2`$.
- $`\psi_D`$ is $`X(\beta) \prod (\beta/\pi_j)_6^{-e_j}\, \beta`$ at $`\beta`$ prime to 6, with $`X`$ a character of $`(\mathcal O/216)^*`$. It is found from three prime representatives of each class, which must agree, and checked against point counts. $`X`$ has conductor $`2^{n_2}\sqrt{-3}^{\,n_3}`$ with $`n_2 \le 3`$, $`n_3 \le 6`$.
