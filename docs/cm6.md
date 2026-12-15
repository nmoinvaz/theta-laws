# Root numbers of the S-unit twists

Notation is on [notation.md](notation.md). What is checked, the controls and the scripts are on [status2.md](status2.md).

(131) and (132) give the root number of the twists of (93)–(125) and of (77)–(80) in closed form, at $`L = 0`$ too. As $`L(\varphi, 1) = W\, \overline{L(\varphi, 1)}`$, they fix the phase of every value: $`L(\varphi, 1)^2 = W \lvert L(\varphi, 1) \rvert^2`$. They are root-number laws, not the shape of BSD, and (132) is (131) over $`\mathbb Q(\sqrt{-2})`$, a shape repeat.

## S-unit twists at d = 7 and the inert fields

With $`d`$, $`\mathfrak n`$, $`k_3`$, $`u`$, $`w`$ and $`D = uw\pi_{\mathfrak n}`$ of (123) at $`d = 7`$ and of (125) at $`d = 11, 19, 43, 67, 163`$, let $`W`$ be the root number of $`\varphi_u`$. At $`d = 7`$ let $`s = [\varepsilon_u \text{ unramified at } \bar z_7] - [\varepsilon_u \text{ unramified at } z_7]`$, and $`s = 0`$ at the inert fields. Then

```math
\text{(131)}\quad W\, \frac{\bar D}{\lvert D \rvert} = \left(\frac{-d}{2}\right) (-1)^{[d \mid N(D)]} \left(\frac{z_7}{\bar z_7}\right)^{s}
```

with $`(-d/2)`$ the Kronecker symbol, $`+1`$ at $`d = 7`$ and $`-1`$ at the inert fields. $`s = 1`$ at $`u = -z_7, -z_7\sqrt{-7}, \sqrt{-7}`$, $`s = -1`$ at their conjugates $`-\bar z_7, \bar z_7\sqrt{-7}, -\sqrt{-7}`$, and $`s = 0`$ at the other ten units. So where $`L(\varphi_u, 1) \ne 0`$, $`L(\varphi_u, 1)^2\, \bar D\, (\bar z_7/z_7)^s`$ is real, of the sign $`(-d/2)(-1)^{[d \mid N(D)]}`$.

- $`W`$ comes from the functional equation with two cuts, within $`2.1 \cdot 10^{-11}`$ of $`\lvert W \rvert = 1`$. $`\mathfrak n`$ runs over one prime below 20,000, products of two below 20,000 and of three below 100,000, with all choices of conjugates but the first.
- Checked at 22,543 $`\mathfrak n`$: all 201,352 values pass, 9,669 of them 0.

| $`d`$ | $`\mathfrak n`$ | Values | Zeros |
|---|---|---|---|
| 7 | 2,626 | 42,016 | 4,271 |
| 11 | 3,661 | 29,288 | 2,030 |
| 19 | 7,223 | 57,784 | 2,514 |
| 43 | 4,535 | 36,280 | 668 |
| 67 | 3,012 | 24,096 | 167 |
| 163 | 1,486 | 11,888 | 19 |

- Controls: without $`(z_7/\bar z_7)^s`$ fails at all 15,756 values with $`s \ne 0`$. Without $`(-1)^{[d \mid N(D)]}`$ passes at 50,352 of 201,352, the values with $`d \nmid N(D)`$. $`D`$ for $`\bar D`$ passes at none.
- It should follow from Tate's local root numbers at the primes over 2 and $`d`$, which the script does not compute.

## S-unit twists over Q(√−2)

With $`\mathfrak n`$, $`k_3`$, $`u`$, $`\varphi_u`$ and its conductor $`(\sqrt{-2})^t \mathfrak n`$ of (77)–(80), let $`\lambda_i`$ be the generator of $`\mathfrak p_i`$ with $`\varepsilon_E(\lambda_i) = 1`$, so that $`\lambda_i`$ is the Frobenius of $`E`$ at $`\mathfrak p_i`$. Let $`D = u \sqrt{-2}^{\,[k_3 \text{ odd}]} \lambda_1 \cdots \lambda_k`$ and $`W`$ the root number of $`\varphi_u`$. Then

```math
\text{(132)}\quad W\, \frac{\bar D}{\lvert D \rvert} = -(-1)^{[t > 0]\, v_{\sqrt{-2}}(D)} \left(\frac{\sqrt{-2}}{\mathfrak n}\right)
```

$`t = 0`$ only at $`u = 1`$ with $`k_3`$ odd, the one character unramified at $`\sqrt{-2}`$. So the constant is $`-1`$ at $`u = \pm 1`$ with $`k_3`$ even and at $`u = 1, \pm\sqrt{-2}`$ with $`k_3`$ odd, and $`+1`$ at $`u = \pm\sqrt{-2}`$ with $`k_3`$ even and $`u = -1`$ with $`k_3`$ odd.

- $`\mathfrak n`$ runs over one prime below 100,000 and products of two, three and four below 100,000, 300,000 and 2,000,000, with all choices of conjugates but the first. $`\lvert W \rvert`$ is within $`2.4 \cdot 10^{-12}`$ of 1.
- Checked at 15,442 $`\mathfrak n`$: all 61,768 values of the 4 units at both parities pass, 3,760 of them 0.
- Controls: without $`(\sqrt{-2}/\mathfrak n)`$ passes at 30,872. Without $`[t > 0]`$ fails at all 7,692 values of $`u = 1`$, $`k_3`$ odd. $`D`$ for $`\bar D`$ passes at none.
