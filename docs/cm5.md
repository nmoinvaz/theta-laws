# Quartic and sextic twists

Notation is on [notation.md](notation.md). What is checked, the controls and the scripts are on [status2.md](status2.md).

(126) and (127) take the twists of $`y^2 = x^3 - x`$ over $`\mathbb Q(i)`$ to every quartic twist, by any $`D`$ with any exponents. (126) is the 2-part of BSD through the $`(1+i)`$-Selmer group, the shape of (123)–(125). (127) gives the phase of the $`L`$-value through the root number of the Hecke character.

## Quartic twists over Q(i)

Let $`K = \mathbb Q(i)`$, $`\mathcal O = \mathbb Z[i]`$, and

```math
D = i^m (1+i)^n \pi_1^{e_1} \cdots \pi_k^{e_k}, \qquad 0 \le m, n \le 3, \quad 1 \le e_j \le 3,
```

with $`\pi_j`$ distinct primary primes, $`\pi \equiv 1 \pmod{2 + 2i}`$, split or inert. $`E_D: y^2 = x^3 + Dx`$ has the character $`\psi_D((\pi)) = \overline{(-D/\pi)_4}\, \pi`$ at primary $`\pi \nmid 2D`$. Let

```math
V_D = N(D)^{1/8}\, \frac{L(\psi_D, 1)}{\Omega}, \qquad \Omega = 2.6220575\ldots,
```

the real period of $`y^2 = x^3 - x`$, and $`W`$ the root number of $`\psi_D`$. Then $`\lvert V_D \rvert^2 = 2^v o^2`$ with $`o`$ an odd rational.

Let $`\sigma = \dim \mathrm{Sel}_{1+i}(E_D/K)`$, for the isogeny $`1 + i`$ with kernel $`(0, 0)`$. Let $`t_j = 2`$ where $`e_j = 2`$ and $`D/\pi_j^2`$ is a square mod $`\pi_j`$, and $`t_j = 1`$ else. Let $`c`$ be the Tamagawa number at $`1 + i`$, $`k`$ the valuation at $`1 + i`$ of the change to a minimal model, and $`2^a = \lvert E_D(K)[2^\infty] \rvert`$, so $`a = 1 + [-D \in K^{*2}]`$. With

```math
f = t_1 + \cdots + t_k + \log_2 c + k - 2a,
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
- With $`v \equiv f`$, (127) reads $`-\bar D\, (V_D/(1+i)^v)^4 > 0`$ where $`L(\psi_D, 1) \ne 0`$: the unit part of $`V_D`$ is a fourth root of $`-D/\lvert D \rvert`$, times a real number.
- $`\mathrm{Sel}_{1+i}`$ is the group of $`d \in \langle i, 1+i, \pi_j \rangle`$ mod squares with $`N^2 = dM^4 + (D/d)e^4`$ solvable everywhere locally, as $`[1+i]`$ is the isogeny with kernel $`(0,0)`$ followed by $`E_{-4D} \cong E_D`$. At $`\pi_j`$ the image is spanned by $`D`$ where $`t_j = 1`$, and by $`\pi_j\sqrt{-D/\pi_j^2}`$ where $`t_j = 2`$. At $`1 + i`$ it is found by a search for points for each of the 2,048 classes of $`D`$ mod fourth powers, and checked to be a group of order 4.
- $`\psi_D`$ is $`i^{x(\beta)} \prod (\beta/\pi_j)_4^{-e_j}\, \beta`$ at odd $`\beta`$, with $`x(\beta)`$ mod 4 from quartic reciprocity and its supplements, a function of $`\beta`$ mod 32. $`L(\psi_D, 1)`$ and $`W`$ come from the functional equation with two cuts, and $`\psi_D`$ is checked against point counts.

