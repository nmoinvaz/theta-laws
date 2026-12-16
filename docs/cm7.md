# S-unit twists at weights 4 and 6

Notation is on [notation.md](notation.md). What is checked, the controls and the scripts are on [status2.md](status2.md).

(134)–(136) take the S-unit twists of (93)–(125) to the characters $`\varphi_u^{(j)}((\beta)) = \varepsilon(\beta)(\beta/\mathfrak n)\, \beta^{2j+1}`$ of weight $`2j + 2`$, at $`j = 1, 2`$. At $`d = 7`$, where 2 splits, (134) gives their 2-adic floors and links the floors at weights 4 and 6. (135) links weight 4 to the floor of (123) at weight 2, so to the 2-Selmer group. (136) is (131) at these weights, a shape repeat.

## Floors at d = 7

With $`d = 7`$ and $`\mathfrak n`$, $`k`$, $`k_3`$, $`u`$, $`\varepsilon`$, $`w`$ and $`D = uw\pi_{\mathfrak n}`$ of (123), let

```math
X_j(u) = \frac{j!\, (N\mathfrak f\, N\mathfrak n)^{(2j+1)/4}\, \lvert L(\varphi_u^{(j)}, j + 1) \rvert}{\pi^{j+1}\, \lvert \eta(z_7) \rvert^{2(2j+1)}},
```

so $`X_0(u) = V_u(\mathfrak n)`$. $`X_1`$ and $`X_2`$ are integers at every $`\mathfrak n`$ computed. With $`e = [v_{\sqrt{-7}}(D) \text{ even}]`$,

```math
\text{(134)}\quad v_2(X_1(u)) \ge k + 2 + e, \qquad v_2(X_2(u)) \ge k + 3 + e, \qquad v_2(X_1(u)) = k + 2 + e \iff v_2(X_2(-u)) = k + 3 + e
```

at all 16 units and both parities, with a zero counted as above the floor. Each floor is reached in all 32 classes. Unlike $`f_u`$ of (123), the floor depends on $`u`$ only through $`e`$.

Let $`u`$ be one of the nine units with $`\varepsilon_u`$ ramified at both $`z_7`$ and $`\bar z_7`$: $`2, \pm 2\sqrt{-7}, -1, -2, z_7, \bar z_7, z_7\sqrt{-7}, -\bar z_7\sqrt{-7}`$. Then

```math
\text{(135)}\quad v_2(V_u(\mathfrak n)) = k + f_u \iff v_2(X_1(-u)) = k + 2 + e
```

So by (123), $`X_1(-u)`$ is at its floor exactly where $`\mathrm{Sel}_2(E_D/K) = E_D[2]`$. A value at weight 4 detects the 2-Selmer group of the twist at weight 2.

- $`\mathfrak n`$ runs over one prime below 10,000 and products of two and three below 40,000 and 200,000, with all choices of conjugates but the first. $`X_1`$ is within $`4.7 \cdot 10^{-6}`$ of an integer at values up to $`8.3 \cdot 10^6`$, and $`X_2`$ within 0.054 up to $`1.5 \cdot 10^{11}`$.
- Checked at 4,087 $`\mathfrak n`$, 65,392 values at each weight. (134): all 65,269 nonzero $`X_1`$ and 65,391 nonzero $`X_2`$ pass, 21,223 of each at the floor, with 123 and 1 zeros. The equivalence holds at all 65,392. (135): all 36,783 values of the nine units.
- Controls: $`1 - e`$ for $`e`$ passes at 54,235 and 54,357. $`X_2(u)`$ for $`X_2(-u)`$ at 39,602 of 65,392. In (135), $`X_1(u)`$ for $`X_1(-u)`$ at 22,086 of 36,783, and the other seven units at 21,806 of 28,609.
- At the other seven units $`\varepsilon_u`$ is unramified at $`z_7`$ or $`\bar z_7`$, and the link fails at about a quarter of the values. No product of the symbols of $`z_7`$, $`\bar z_7`$, $`-1`$ and $`\sqrt{-7}`$ at $`\mathfrak n`$ repairs it, but the Euler factor at the good prime over 2 does: (137) on [cm8.md](cm8.md).
- The link is one bit. $`X_1(u)/2^{k+2+e}`$ and $`X_2(-u)/2^{k+3+e}`$ have the same parity, but their odd parts agree up to sign mod 8 at only half the values.
- $`d = 7`$ is the one field of class number 1 where 2 splits, and the links have the shape of Kummer congruences for the 2-adic $`L`$-function of [Katz](https://web.math.princeton.edu/~nmk/old/padicinterp.pdf), with the Euler factor at an unramified prime over 2 in the way at the seven units. (137) on [cm8.md](cm8.md) states them for every pair of weights from 2 to 10.
- At $`d = 11`$, where 2 is inert, the least values at weight 4 grow with $`k`$ and those at weight 6 with the $`n`$ of (125), in a sample of 400 $`\mathfrak n`$. Their constants do not follow (125) in a simple way, and no law is claimed there. At weight 8 they do: (141) on [cm8.md](cm8.md). [Andreatta and Iovita](https://arxiv.org/abs/1905.00792) build Katz-type $`p`$-adic $`L`$-functions at primes not split in $`K`$.
- At weight 8 double precision is not enough: $`X_3`$ is only within $`8 \cdot 10^{-7}`$ of an integer relative to its square root. [fixedpoint.py](../laws/fixedpoint.py) computes weights 8 and 10 for (137).

## Root numbers at weights 4 and 6

With $`d`$, $`D`$ and $`s`$ of (131) at $`d = 7, 11, 19, 43, 67, 163`$, let $`W_j`$ be the root number of $`\varphi_u^{(j)}`$. Then

```math
\text{(136)}\quad W_j \left(\frac{\bar D}{\lvert D \rvert}\right)^{2j+1} = (-1)^j \left(\frac{-d}{2}\right) (-1)^{[d \mid N(D)]} \left(\frac{z_7}{\bar z_7}\right)^{(2j+1)s}
```

which is (131) at $`j = 0`$.

- $`\mathfrak n`$ runs over one prime below 10,000 and products of two and three below 10,000 and 50,000, with all choices of conjugates but the first. $`\lvert W_j \rvert`$ is within $`3.3 \cdot 10^{-11}`$ of 1.
- Checked at 10,665 $`\mathfrak n`$: all 95,168 values pass at each weight, 128 of them 0 at weight 4 and 2 at weight 6.
- Controls: without $`(-1)^j`$ fails at all values at weight 4. $`(z_7/\bar z_7)^s`$ for $`(z_7/\bar z_7)^{(2j+1)s}`$ fails at all 7,386 values with $`s \ne 0`$. $`D`$ for $`\bar D`$ passes at none.
