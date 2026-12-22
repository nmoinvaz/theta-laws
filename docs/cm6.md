# Root numbers of the S-unit twists

Notation is on [notation.md](notation.md). What is checked, the controls and the scripts are on [status2.md](status2.md).

(131)–(133) give the root number of the S-unit twists of (77)–(80) and (93)–(125) in closed form, at $`L = 0`$ too, at all nine fields of class number 1. As $`L(\varphi, 1) = W\, \overline{L(\varphi, 1)}`$, they fix the phase of every value: $`L(\varphi, 1)^2 = W \lvert L(\varphi, 1) \rvert^2`$. They are root-number laws, not the shape of BSD, and (132) and (133) are (131) over the other fields, shape repeats.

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
\text{(132)}\quad W\, \frac{\bar D}{\lvert D \rvert} = -(-1)^{[t \gt 0]\, v_{\sqrt{-2}}(D)} \left(\frac{\sqrt{-2}}{\mathfrak n}\right)
```

$`t = 0`$ only at $`u = 1`$ with $`k_3`$ odd, the one character unramified at $`\sqrt{-2}`$. So the constant is $`-1`$ at $`u = \pm 1`$ with $`k_3`$ even and at $`u = 1, \pm\sqrt{-2}`$ with $`k_3`$ odd, and $`+1`$ at $`u = \pm\sqrt{-2}`$ with $`k_3`$ even and $`u = -1`$ with $`k_3`$ odd.

- $`\mathfrak n`$ runs over one prime below 100,000 and products of two, three and four below 100,000, 300,000 and 2,000,000, with all choices of conjugates but the first. $`\lvert W \rvert`$ is within $`2.4 \cdot 10^{-12}`$ of 1.
- Checked at 15,442 $`\mathfrak n`$: all 61,768 values of the 4 units at both parities pass, 3,760 of them 0.
- Controls: without $`(\sqrt{-2}/\mathfrak n)`$ passes at 30,872. Without $`[t \gt 0]`$ fails at all 7,692 values of $`u = 1`$, $`k_3`$ odd. $`D`$ for $`\bar D`$ passes at none.

## S-unit twists over Q(i) and Q(√−3)

Over $`\mathbb Q(i)`$ take $`\mathfrak n`$, the primary $`\lambda_i`$, $`k_5`$, $`u \in \{1, i, 1 + i, 1 - i\}`$ and $`\varphi_u`$ of (108). Over $`\mathbb Q(\sqrt{-3})`$ take $`\mathfrak n`$, the primary $`\lambda_i`$, $`k_3`$, $`u \in \langle -1, \sqrt{-3}, 2 \rangle`$ and $`\varphi_u`$ of (111), with $`\omega = (1 + \sqrt{-3})/2`$. Let $`D = u \lambda_1 \cdots \lambda_k`$ and $`W`$ the root number of $`\varphi_u`$. Then

```math
\text{(133)}\quad W\, \frac{\bar D}{\lvert D \rvert} = c_u \left(\frac{1 + i}{\mathfrak n}\right)^{[u = 1]} \ \text{over}\ \mathbb Q(i), \qquad W\, \frac{\bar D}{\lvert D \rvert} = c_u \left(\frac{-\sqrt{-3}}{\mathfrak n}\right) \left(\frac{2}{\mathfrak n}\right)^{[u = 1]} \ \text{over}\ \mathbb Q(\sqrt{-3})
```

with $`c_u`$ a root of unity fixed by $`u`$ and the parity:

| $`u`$ over $`\mathbb Q(i)`$ | $`k_5`$ even | $`k_5`$ odd |
|---|---|---|
| $`1`$ | $`1`$ | $`-i`$ |
| $`i`$ | $`-i`$ | $`i`$ |
| $`1 \pm i`$ | $`1`$ | $`1`$ |

| $`u`$ over $`\mathbb Q(\sqrt{-3})`$ | $`k_3`$ even | $`k_3`$ odd |
|---|---|---|
| $`1, \pm 2\sqrt{-3}`$ | $`1`$ | $`i`$ |
| $`-1, \pm 2`$ | $`-1`$ | $`i`$ |
| $`-\sqrt{-3}`$ | $`\omega^2`$ | $`-i\bar\omega`$ |
| $`\sqrt{-3}`$ | $`\bar\omega^2`$ | $`-i\omega`$ |

At both fields the twist by $`u = 1`$ is the one that takes the symbol of the prime over 2.

- $`\mathfrak n`$ runs over one prime below 20,000 and products of two and three below 100,000 and 1,000,000, with all choices of conjugates but the first. $`\lvert W \rvert`$ is within $`8.2 \cdot 10^{-12}`$ of 1.
- Checked at 41,215 $`\mathfrak n`$ over $`\mathbb Q(i)`$ and 33,176 over $`\mathbb Q(\sqrt{-3})`$: all 164,860 and 265,408 values pass, 12,453 and 21,902 of them 0.
- Controls: without the symbol at $`u = 1`$ passes at 20,610 of 41,215 and 16,629 of 33,176 values of $`u = 1`$. Over $`\mathbb Q(\sqrt{-3})`$, without $`(-\sqrt{-3}/\mathfrak n)`$ passes at 132,728 of 265,408. $`D`$ for $`\bar D`$ passes at none.
