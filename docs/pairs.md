# Pairs in the real cyclotomic field

Notation is on [notation.md](notation.md). What is proved, what is checked, the controls and the scripts are on [status3.md](status3.md).

(197)–(200) give the product of the theta values of $`\psi^h`$ over all $`h \in (\mathbb Z/m)^\times`$ as an integer $`T`$ times $`Q^{\varphi(m)/2}`$. The product splits into the pairs $`\psi^h, \psi^{-h}`$. (201) puts each pair, over $`Q`$, in the real cyclotomic field, with the Galois action on its characters. $`T`$ is then a norm from $`\mathbb Q(\zeta_m)^+`$. (202) writes all the pairs of one parity as character sums of one small integer function on $`(\mathbb Z/n)^\times`$.

## The law

Let $`\vartheta_\psi`$ and $`Q`$ be those of one of four laws:

- (197) over $`\mathbb Q(i)`$, with $`\vartheta_\psi = S_\psi(w)`$;
- (198) over $`\mathbb Q(\sqrt{-3})`$, with $`\vartheta_\psi = U_\psi`$ and $`Q = c\, \bar\Pi`$;
- (199) over the six fields of (189);
- (200) over $`\mathbb Q(\sqrt{-2})`$.

Let $`m > 2`$ be the order of $`\psi`$, and $`\mathbb Q(\zeta_m)`$ the field of its values. Let $`\varepsilon = 1`$, except over $`\mathbb Q(i)`$ at even $`b`$ when $`\prod_{p \equiv 1 \bmod 8} \psi_p(-1) = -1`$, where $`\varepsilon = i`$. Then:

```math
\text{(201)}\quad \beta_\psi = \frac{\vartheta_\psi\, \vartheta_{\bar\psi}}{\varepsilon\, Q} \in \mathbb Z[\zeta_m + \zeta_m^{-1}], \qquad \beta_{\sigma \circ \psi} = \sigma(\beta_\psi) \quad \text{for every } \sigma \in \mathrm{Gal}(\mathbb Q(\zeta_m)/\mathbb Q)
```

- (197)–(200) are its norms. The product over $`(\mathbb Z/m)^\times`$ is $`\varepsilon^{\varphi(m)/2} N(\beta_\psi)\, Q^{\varphi(m)/2}`$, with $`N`$ the norm from $`\mathbb Q(\zeta_m)^+`$ to $`\mathbb Q`$. So $`T = \varepsilon^{\varphi(m)/2} N(\beta_\psi)`$.
- The sign of $`T`$, open in (197)–(200), is the product of the signs of the $`\varphi(m)/2`$ real conjugates of $`\beta_\psi`$. $`\varepsilon = i`$ forces $`8 \mid m`$, so $`\varepsilon^{\varphi(m)/2} = \pm 1`$.
- Every prime $`q \nmid m`$ divides $`T`$ to a multiple of its residue degree in $`\mathbb Q(\zeta_m)^+`$, the order of $`q`$ in $`(\mathbb Z/m)^\times/\pm 1`$.
- At $`m = 3`$, 4 and 6, $`\beta_\psi`$ is the integer $`T`$.
- At $`8 \mid m`$ over $`\mathbb Q(i)`$, $`\varepsilon`$ is not the parity of $`\psi`$: the primes $`p \equiv 5 \pmod 8`$ do not count.

Over $`\mathbb Q(\sqrt{-2})`$ at $`n = 11`$, $`b = 223`$, $`\lambda = 3 - \sqrt{-2}`$ and $`\psi(2) = e^{2\pi i/5}`$, (201) gives $`\beta_\psi = -2 - 2(\zeta_5 + \zeta_5^{-1}) = -1 - \sqrt5`$, with norm $`T = -4`$. At $`n = 17`$, $`b = 313`$ and $`\psi(3) = e^{2\pi i/8}`$, it gives $`\beta_\psi = -2(\zeta_8 + \zeta_8^{-1}) = -2\sqrt2`$, with $`T = -8`$.

## Checks

[cyclotomic.py](../laws/cyclotomic.py) solves $`\beta_\psi = c_0 + \sum_k c_k (\zeta_m^k + \zeta_m^{-k})`$, $`k < \varphi(m)/2`$, from the $`\varphi(m)/2`$ values $`\beta_{\psi^h}`$. The law holds when every $`c_k`$ is an integer. The scripts of (197)–(200) run it on their ranges, wherever $`\varphi(m)/2 \le 12`$ and $`\lvert \beta \rvert < 10^7`$.

| Law | $`\beta_\psi`$ real | in $`\mathbb Z[\zeta_m]^+`$ | conjugates in an order no $`\sigma`$ gives |
|---|---|---|---|
| (197), [orbits.py](../laws/orbits.py) | 34,737 of 34,737 | 32,904 of 32,904 | 41 of 19,932 |
| (198), [hexorbits.py](../laws/hexorbits.py) | 8,007 of 8,007 | 7,725 of 7,725 | 20 of 4,820 |
| (199), [theta_orbits.py](../laws/theta_orbits.py) | 158,548 of 158,548 | 152,844 of 152,844 | 100 of 95,280 |
| (200), [sqrt2_orbits.py](../laws/sqrt2_orbits.py) | 27,902 of 27,902 | 26,116 of 26,116 | 27 of 17,345 |

With $`\varepsilon`$ from the parity of $`\psi`$ instead, $`\beta_\psi`$ is real at none of the 9,112 where the two differ. At the imaginary $`\beta`$, the action $`\sigma_h(i) = \chi_{-4}(h)\, i`$ on $`\varepsilon`$ puts $`\beta/i`$ in $`\mathbb Z[\zeta_m]^+`$ at none of 4,047, so $`\varepsilon`$ is a constant, not an element of $`\mathbb Q(\zeta_m)`$.

## One integer function

Let $`n = p`$ be prime, and $`\beta_\psi`$ as in (201) for every $`\psi`$ mod $`p`$ of one parity, of any order, with $`\vartheta_1 = \sum_{p \nmid k} e(k^2\tau)`$ at the trivial character, and with $`Q/3`$ for $`Q`$ over $`\mathbb Q(\sqrt{-3})`$. Let

```math
e_g = \frac{2}{p - 1} \sum_\psi \bar\psi(g)\, \beta_\psi, \qquad g \in (\mathbb Z/p)^\times
```

so that $`\beta_\psi = \sum_{g \in (\mathbb Z/p)^\times/\pm 1} e_g\, \psi(g)`$ at every $`\psi \ne 1`$ of the parity. Then:

```math
\text{(202)}\quad e_g \in \mathbb Z \text{ at odd } \psi, \qquad e_g - e_1 \in \mathbb Z \text{ at even } \psi, \qquad \lvert e_g \rvert \le M
```

| Law | Parity | $`e_g`$, or $`e_g - e_1`$ at even $`\psi`$ | $`M`$ |
|---|---|---|---|
| (197), $`\mathbb Q(i)`$ at even $`b`$ | odd | integers | 1 |
| (198), $`\mathbb Q(\sqrt{-3})`$ | both | integers | 1 |
| (200), $`\mathbb Q(\sqrt{-2})`$ | odd | even integers | 2 |
| (200), $`\mathbb Q(\sqrt{-2})`$ at odd $`b`$ | even | even integers | 2 or 4 |
| (199), $`d = 7`$ | even | even integers | 2 |
| (199), $`d = 11`$, 19, 43, 67, 163 | odd | even integers | 2, 2, 4, 6, 20 |

- $`M`$ is reached at almost every prime, and at $`d = 43`$, 67 and 163 by $`\lvert e_1 \rvert`$ at about two thirds of them.
- At odd $`\psi`$, $`e_{-g} = -e_g`$, so $`\beta_\psi`$ is a sum of $`(p-1)/2`$ terms $`e_g \psi(g)`$. At even $`\psi \ne 1`$ the same holds with $`e_g - e_1`$. So two nontrivial characters of one parity whose quotient has order $`\ell^k`$ give $`\beta`$ congruent mod the primes over $`\ell`$.
- The signs of $`\beta_\psi`$, which (197)–(200) leave open, carry the law: with $`\lvert \beta_\psi \rvert`$ it fails.
- At even $`\psi`$ over $`\mathbb Q(i)`$, $`e`$ is not integral.

At squarefree $`n = p_1 \cdots p_r`$, let $`E_g`$ be the same transform over the primitive $`\psi`$ of the parity, normalized by $`\varphi(n)/2`$, and $`D`$ its alternating sum over the coordinates set to 1:

```math
D_g = \sum_{S \subseteq \{1, \ldots, r\}} (-1)^{\lvert S \rvert}\, E_{g_S}, \qquad g_S \text{ the } g \text{ with } g_i = 1 \text{ for } i \in S
```

$`D`$ differs from $`E`$ by functions of fewer coordinates, so $`\beta_\psi = \frac12 \sum_{g \in (\mathbb Z/n)^\times} D_g\, \psi(g)`$ at every primitive $`\psi`$ of the parity. At a prime, $`D_g = e_g - e_1`$. (202) extends to:

```math
D_g \in \mathbb Z \text{ over } \mathbb Q(\sqrt{-3}), \qquad D_g \in 2\mathbb Z \text{ over } \mathbb Q(\sqrt{-2}) \text{ and the six fields of (199)}
```

- At two primes, $`\lvert D_g \rvert`$ reaches 8 over $`\mathbb Q(\sqrt{-2})`$, 4 at $`d = 7`$, and $`4M`$ at the odd $`\psi`$ elsewhere: 4 over $`\mathbb Q(\sqrt{-3})`$, and 8, 8, 16, 24 and 80 at the inert $`d`$.
- Over $`\mathbb Q(i)`$, $`D`$ is integral at 387 of 656 $`n`$ with two primes and none of 4 with three. There $`Q`$ depends on $`\psi`$ through $`Y`$, which it does not at a prime and odd $`\psi`$.
- [cyclotomic.py](../laws/cyclotomic.py), from [orbits.py](../laws/orbits.py), [hexorbits.py](../laws/hexorbits.py), [theta_orbits.py](../laws/theta_orbits.py) and [sqrt2_orbits.py](../laws/sqrt2_orbits.py), checks it on their ranges, every $`b`$ there. At primes it finds 3,377 cases at odd $`\psi`$ and 827 at even $`\psi`$, all integral, every $`e_g`$ even outside $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-3})`$. At two and three primes, $`D`$ is integral at all 17,140 cases over $`\mathbb Q(\sqrt{-3})`$, $`\mathbb Q(\sqrt{-2})`$ and the six fields, and even outside $`\mathbb Q(\sqrt{-3})`$. With $`\lvert \beta \rvert`$ for $`\beta`$, $`e`$ is integral at 6 of the 4,204 cases at primes, all over $`\mathbb Q(\sqrt{-3})`$ where $`M = 1`$, and $`D`$ at 13 of the 17,140.

## Sources

(201) and (202) are checked only, and no source found gives them. The nearest published results are those of Cohen and Zagier on $`B_\chi = A_\chi A_{\bar\chi}`$, $`A_\chi = \theta_\chi/\eta^{1+2\epsilon}`$ at $`\tau = ip`$, and [Bengoechea](https://arxiv.org/abs/1409.7214), who proves by Shimura reciprocity that the $`B_\chi(ip)`$ of order $`m`$ form one Galois orbit over a ring class field. There $`\theta_\chi(i)\, \theta_{\bar\chi}(i) = \lvert \theta_\chi(i) \rvert^2`$. Here $`\tau`$ is not on the imaginary axis, $`\vartheta_{\bar\psi} \ne \bar\vartheta_\psi`$, and the quotient by $`Q`$ falls to $`\mathbb Q(\zeta_m)^+`$. The group-ring elements with integer coefficients that interpolate twisted $`L`$-values are [Mazur and Tate's](https://www.arxiv.org/pdf/2511.07203), built from modular symbols; $`e`$ is built from theta values at one CM point.
