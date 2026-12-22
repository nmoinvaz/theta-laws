# Pairs in the real cyclotomic field

Notation is on [notation.md](notation.md). What is proved, what is checked, the controls and the scripts are on [status3.md](status3.md).

(197)–(200) give the product of the theta values of $`\psi^h`$ over all $`h \in (\mathbb Z/m)^\times`$ as an integer $`T`$ times $`Q^{\varphi(m)/2}`$. The product splits into the pairs $`\psi^h, \psi^{-h}`$. (201) puts each pair, over $`Q`$, in the real cyclotomic field, with the Galois action on its characters. $`T`$ is then a norm from $`\mathbb Q(\zeta_m)^+`$. (202) writes all the pairs of one parity as character sums of one small integer function on $`(\mathbb Z/n)^\times`$.

## The law

Let $`\vartheta_\psi`$ and $`Q`$ be those of one of four laws:

- (197) over $`\mathbb Q(i)`$, with $`\vartheta_\psi = S_\psi(w)`$;
- (198) over $`\mathbb Q(\sqrt{-3})`$, with $`\vartheta_\psi = U_\psi`$ and $`Q = c\, \bar\Pi`$;
- (199) over the six fields of (189);
- (200) over $`\mathbb Q(\sqrt{-2})`$.

Let $`m \gt 2`$ be the order of $`\psi`$, and $`\mathbb Q(\zeta_m)`$ the field of its values. Let $`\varepsilon = 1`$, except over $`\mathbb Q(i)`$ at even $`b`$ when $`\prod_{p \equiv 1 \bmod 8} \psi_p(-1) = -1`$, where $`\varepsilon = i`$. Then:

```math
\text{(201)}\quad \beta_\psi = \frac{\vartheta_\psi\, \vartheta_{\bar\psi}}{\varepsilon\, Q} \in \mathbb Z[\zeta_m + \zeta_m^{-1}], \qquad \beta_{\sigma \circ \psi} = \sigma(\beta_\psi) \quad \text{for every } \sigma \in \mathrm{Gal}(\mathbb Q(\zeta_m)/\mathbb Q)
```

- (197)–(200) are its norms. The product over $`(\mathbb Z/m)^\times`$ is $`\varepsilon^{\varphi(m)/2} N(\beta_\psi)\, Q^{\varphi(m)/2}`$, with $`N`$ the norm from $`\mathbb Q(\zeta_m)^+`$ to $`\mathbb Q`$. So $`T = \varepsilon^{\varphi(m)/2} N(\beta_\psi)`$.
- The sign of $`T`$, open in (197)–(200), is the product of the signs of the $`\varphi(m)/2`$ real conjugates of $`\beta_\psi`$. $`\varepsilon = i`$ forces $`8 \mid m`$, so $`\varepsilon^{\varphi(m)/2} = \pm 1`$.
- At a prime, (207) and (212) give $`e_g`$ of (202), and so $`\beta_\psi`$ and $`T`$ with its sign, from the supersingular curve: (207) for (199), and (212) for (197), (198) and (200).
- Every prime $`q \nmid m`$ divides $`T`$ to a multiple of its residue degree in $`\mathbb Q(\zeta_m)^+`$, the order of $`q`$ in $`(\mathbb Z/m)^\times/\pm 1`$.
- At $`m = 3`$, 4 and 6, $`\beta_\psi`$ is the integer $`T`$.
- At $`8 \mid m`$ over $`\mathbb Q(i)`$, $`\varepsilon`$ is not the parity of $`\psi`$: the primes $`p \equiv 5 \pmod 8`$ do not count.

Over $`\mathbb Q(\sqrt{-2})`$ at $`n = 11`$, $`b = 223`$, $`\lambda = 3 - \sqrt{-2}`$ and $`\psi(2) = e^{2\pi i/5}`$, (201) gives $`\beta_\psi = -2 - 2(\zeta_5 + \zeta_5^{-1}) = -1 - \sqrt5`$, with norm $`T = -4`$. At $`n = 17`$, $`b = 313`$ and $`\psi(3) = e^{2\pi i/8}`$, it gives $`\beta_\psi = -2(\zeta_8 + \zeta_8^{-1}) = -2\sqrt2`$, with $`T = -8`$.

## Checks

[cyclotomic.py](../laws/cyclotomic.py) solves $`\beta_\psi = c_0 + \sum_k c_k (\zeta_m^k + \zeta_m^{-k})`$, $`k \lt \varphi(m)/2`$, from the $`\varphi(m)/2`$ values $`\beta_{\psi^h}`$. The law holds when every $`c_k`$ is an integer. The scripts of (197)–(200) run it on their ranges, wherever $`\varphi(m)/2 \le 12`$ and $`\lvert \beta \rvert \lt 10^7`$.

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
| (197), $`\mathbb Q(i)`$ at even $`b`$ | even | integers | 1 or 2 |
| (198), $`\mathbb Q(\sqrt{-3})`$ | both | integers | 1 |
| (200), $`\mathbb Q(\sqrt{-2})`$ | odd | even integers | 2 |
| (200), $`\mathbb Q(\sqrt{-2})`$ at odd $`b`$ | even | even integers | 2 or 4 |
| (199), $`d = 7`$ | even | even integers | 2 |
| (199), $`d = 11`$, 19, 43, 67, 163 | odd | even integers | 2, 2, 4, 6, 20 |

- $`M`$ is reached at almost every prime, and at $`d = 43`$, 67 and 163 by $`\lvert e_1 \rvert`$ at about two thirds of them.
- At odd $`\psi`$, $`e_{-g} = -e_g`$, so $`\beta_\psi`$ is a sum of $`(p-1)/2`$ terms $`e_g \psi(g)`$. At even $`\psi \ne 1`$ the same holds with $`e_g - e_1`$. So two nontrivial characters of one parity whose quotient has order $`\ell^k`$ give $`\beta`$ congruent mod the primes over $`\ell`$.
- The signs of $`\beta_\psi`$, which (197)–(200) leave open, carry the law: with $`\lvert \beta_\psi \rvert`$ it fails.
- Over $`\mathbb Q(i)`$, $`Q`$ is that of (197) up to sign. $`Y`$ sums $`y_p`$ over the $`p`$ where $`\psi_p`$ is even, not where $`4 \nmid m_p`$. The two differ at $`p \equiv 1 \bmod 8`$, where $`\zeta_8^{y_p} = (2/p)_4`$. At a prime this changes only even $`\psi`$, where (197)'s $`Y`$ leaves $`e`$ integral at 184 of 210 primes.

At squarefree $`n = p_1 \cdots p_r`$, let $`E_g`$ be the same transform over the primitive $`\psi`$ of the parity, normalized by $`\varphi(n)/2`$, and $`D`$ its alternating sum over the coordinates set to 1:

```math
D_g = \sum_{S \subseteq \{1, \ldots, r\}} (-1)^{\lvert S \rvert}\, E_{g_S}, \qquad g_S \text{ the } g \text{ with } g_i = 1 \text{ for } i \in S
```

$`D`$ differs from $`E`$ by functions of fewer coordinates, so $`\beta_\psi = \frac12 \sum_{g \in (\mathbb Z/n)^\times} D_g\, \psi(g)`$ at every primitive $`\psi`$ of the parity. At a prime, $`D_g = e_g - e_1`$. (202) extends to:

```math
D_g \in \mathbb Z \text{ over } \mathbb Q(i) \text{ and } \mathbb Q(\sqrt{-3}), \qquad D_g \in 2\mathbb Z \text{ over } \mathbb Q(\sqrt{-2}) \text{ and the six fields of (199)}
```

- At two primes, $`\lvert D_g \rvert`$ reaches 8 over $`\mathbb Q(\sqrt{-2})`$, 4 at $`d = 7`$, and $`4M`$ at the odd $`\psi`$ elsewhere: 4 over $`\mathbb Q(\sqrt{-3})`$, and 8, 8, 16, 24 and 80 at the inert $`d`$.
- Over $`\mathbb Q(i)`$, $`Q`$ also gains the sign $`(-1)^{(p-1)(q-1)/16}`$ of quartic reciprocity for each pair $`p, q`$ with $`\psi_p`$ and $`\psi_q`$ odd. Then $`D`$ is integral at every $`n`$ tested, both parities: 656 with two primes and 4 with three. With (197)'s $`Y`$, at 387 and 0 of them at odd $`\psi`$. Without the sign, at all 656 and 1 of 4.
- [cyclotomic.py](../laws/cyclotomic.py), from [orbits.py](../laws/orbits.py), [hexorbits.py](../laws/hexorbits.py), [theta_orbits.py](../laws/theta_orbits.py) and [sqrt2_orbits.py](../laws/sqrt2_orbits.py), checks it on their ranges, every $`b`$ there. At primes it finds 3,377 cases at odd $`\psi`$ and 1,037 at even $`\psi`$, all integral, every $`e_g`$ even outside $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-3})`$. At two and three primes, $`D`$ is integral at all 18,460 cases, and even outside $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-3})`$. With $`\lvert \beta \rvert`$ for $`\beta`$, $`e`$ is integral at 8 of the 4,414 cases at primes, all over $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-3})`$, and $`D`$ at 13 of the 18,460.

## A weight-2 form

Let $`e`$ be the function of (202) at a prime $`p`$ and odd $`\psi`$, and $`e_g - e_0`$ of (208) at even $`\psi`$. Then:

```math
\text{(203)}\quad \sum_{g \in (\mathbb Z/p)^\times} e_g^2 = a_p(F), \qquad F = c\, E_N + \sum_{w_N f = -f} \mathrm{Tr}(\lambda_f f), \qquad a_1(F) = 0
```

$`E_N`$ is the weight-2 Eisenstein series of level $`N`$ with $`a_p = p + 1`$. $`f`$ runs over the Galois orbits of weight-2 newforms of level $`N`$ with Atkin–Lehner sign $`-1`$, and $`\lambda_f`$ lies in the Hecke field of $`f`$. The forms of sign $`+1`$ have $`\lambda_f = 0`$.

| Law | $`N`$ | $`c`$ | Cusp part |
|---|---|---|---|
| (197), $`\mathbb Q(i)`$ at even $`b`$ | 64 | 1/2 | $`-c \cdot`$ 64a |
| (198), $`\mathbb Q(\sqrt{-3})`$, with $`Q/3`$ | 27 | 2/3 | $`-c \cdot`$ 27a |
| (200), $`\mathbb Q(\sqrt{-2})`$ at even $`b`$ | 64 | 2 | $`-c \cdot`$ 64a |
| (199), $`d = 7`$ | 49 | 2 | $`-c \cdot`$ 49a |
| (197), $`\mathbb Q(i)`$, even $`\psi`$, by (208) | 256 | 3/2 | $`\frac12 f_{x^3 + x} - 2 f_{x^3 + 2x}`$ |
| (198), $`\mathbb Q(\sqrt{-3})`$, even $`\psi`$, by (208) | 27 | 2/3 | $`-c \cdot`$ 27a |
| (200), $`\mathbb Q(\sqrt{-2})`$ at odd $`b`$, by (208) | 256 | 6 | $`2 f_{x^3 - x} - 8 f_{x^3 - 4x^2 + 2x}`$ |
| (199), $`d = 11`$ | 11 | 8/5 | $`-c \cdot`$ 11a |
| (199), $`d = 19`$ | 19 | 8/3 | $`-c \cdot`$ 19a |
| (199), $`d = 43`$ | 43 | 48/7 | 43b, $`\lambda = (20\sqrt 2 - 24)/7`$ |
| (199), $`d = 67`$ | 67 | 152/11 | 67a, $`\lambda = 56/5`$; 67b, $`\lambda = -\frac{128}{11} - \frac{96}{55}\cdot\frac{1 + \sqrt 5}{2}`$ |
| (199), $`d = 163`$ | 163 | 2896/27 | the orbit of dimension 7 |

- $`f_{x^3 + ax^2 + bx}`$ is the newform of $`y^2 = x^3 + ax^2 + bx`$, of level 32, 64 or 256. At these levels the forms of every level dividing $`N`$ enter.
- In the first six rows, $`\sum_g e_g^2 = c\,(p + 1 - a_p) = c\, \#E(\mathbb F_p)`$, with $`E`$ the curve 64a, 27a, 49a, 11a or 19a. At $`N = 11`$, 19, 27 and 49 that curve is $`X_0(N)`$.
- Where $`e`$ takes only the values 0 and $`\pm M`$, (203) counts its support. It has $`\frac12 (p + 1 - a_p)`$ points over $`\mathbb Q(i)`$, $`\mathbb Q(\sqrt{-2})`$ and $`\mathbb Q(\sqrt{-7})`$. It has $`\frac23 (p + 1 - a_p)`$ points over $`\mathbb Q(\sqrt{-3})`$ and $`\mathbb Q(\sqrt{-19})`$, and $`\frac25 (p + 1 - a_p)`$ over $`\mathbb Q(\sqrt{-11})`$.
- At $`d = 11`$, 19, 43, 67 and 163, the denominator of $`c`$ is the numerator of $`(d - 1)/12`$. That is the order of the cuspidal subgroup of $`J_0(d)`$.
- Only forms of sign $`-1`$, whose $`L(f, 1)`$ can be nonzero, appear. That is the shape of Gross's series $`\sum_m \langle e_D, T_m e_D \rangle q^m`$ for a CM point $`e_D`$ in the supersingular module of level $`N`$. (204) makes that precise at the five inert $`d`$.
- (208) gives the rows of even $`\psi`$ over $`\mathbb Q(i)`$, $`\mathbb Q(\sqrt{-2})`$ and $`\mathbb Q(\sqrt{-3})`$. With $`e_g - e_1`$ for $`e_g - e_0`$ there, (203) has no fit. At $`n = p_1 p_2`$, the analogous $`\frac{4}{\varphi(n)} \sum_\psi \lvert \beta_\psi \rvert^2`$ over the primitive $`\psi`$ is not an integer. (209) gives every $`n`$ over the lattices of $`\mathbb P^1(\mathbb Z/n)`$.
- [cyclotomic.py](../laws/cyclotomic.py) solves (203) exactly over $`\mathbb Q`$ at every prime of the ranges of the four scripts, every $`b`$ there: $`2 \times 210`$, $`2 \times 115`$ and $`5 \times 144`$ primes over $`\mathbb Q(i)`$, $`\mathbb Q(\sqrt{-3})`$ and $`\mathbb Q(\sqrt{-2})`$, both parities, and 142, 115, 117, 112, 125 and 114 at the six fields. The coefficients of $`p`$ and 1 come out equal, and $`a_1(F) = 0`$ is not imposed. Without the forms of sign $`-1`$, or with each $`\sum e_g^2`$ moved to the next prime, no exact fit exists.

## Supersingular curves

By its definition, $`e_g`$ is a theta sum over the lattice $`\{(k, l) : k \equiv g l \bmod p\}`$, divided by $`Q`$. These are the index-$`p`$ sublattices of $`\mathbb Z^2 = \mathbb Z[i]`$, and $`g \in \mathbb P^1(\mathbb F_p)`$ indexes them as it indexes the $`p`$-isogenies of $`y^2 = x^3 - x`$, of $`j = 1728`$. At the five $`d`$ where 2 is inert, $`\lvert e_g \rvert`$ follows the reduction mod $`d`$ of those isogenies:

```math
\text{(204)}\quad \{\lvert e_g \rvert : g \in (\mathbb Z/p)^\times\} \cup \{0, 0\} = \{\varphi_d(j) : \Phi_p(1728, j) \equiv 0 \bmod d\}
```

as multisets. $`\Phi_p`$ is the modular polynomial, and its roots $`j \in \mathbb F_{d^2}`$, all supersingular, count with multiplicity. $`\varphi_d`$ is one function on the supersingular $`j`$ mod $`d`$:

| $`d`$ | Supersingular $`j`$ | $`\varphi_d`$ |
|---|---|---|
| 11 | 2 | 0 at 1728, 2 at 0 |
| 19 | 2 | 0 at 1728, 2 at 7 |
| 43 | 4 | 0 at 1728; 2 at the roots of $`j^2 + 19j + 16`$; 4 at 41 |
| 67 | 6 | 0 at 1728; 2 at the roots of $`j^2 + 8j + 45`$; 4 at those of $`j^2 + 44j + 24`$; 6 at 66 |
| 163 | 14 | 0 at 1728; 2, 4, 8, 10, 12, 14 at the roots of $`j^2 + 72j + 61`$, $`j^2 + 152j + 110`$, $`j^2 + 70j + 135`$, $`j^2 + 125j + 27`$, $`j^2 + 119j + 21`$, $`j^2 + 24j + 78`$; 20 at 127 |

- $`\varphi_d`$ vanishes only at 1728, the reduction of $`j`$ at both $`\mathbb Z[i]`$ and $`\mathcal O_{-d}`$: $`-960^3 \equiv 1728 \bmod 43`$, and $`-640320^3 \equiv 1728 \bmod 163`$. At the other $`j`$ in $`\mathbb F_d`$ it takes its largest value, the bound $`M`$ of (202). Elsewhere it is constant on each pair $`j, j^d`$.
- The sign of $`e_g`$ is not a function of $`j`$: $`e_{-g} = -e_g`$ falls on $`j^d`$, so at $`j \in \mathbb F_d`$ both signs occur. (207) gives it, from the differential that the isogeny carries.
- (204) gives (203) at these $`d`$. With $`B_{1728, j}(p)`$ the number of roots $`j`$ of $`\Phi_p(1728, Y)`$, (204) reads $`\sum_g e_g^2 = \sum_j \varphi_d(j)^2 B_{1728, j}(p)`$. Eichler's Brandt series $`\sum_n B_{ij}(n) q^n`$ are weight-2 forms of level $`d`$, with Eisenstein part $`\frac{12}{(d - 1) w_j} E_d`$ for $`w_j = \lvert \mathrm{Aut}(E_j) \rvert / 2`$. That gives $`c = \frac{12}{d - 1} \sum_j \varphi_d(j)^2 / w_j`$: $`\frac{2}{7}(4 + 4 + 16) = \frac{48}{7}`$ at $`d = 43`$. Frobenius acts on the $`j`$ as the Atkin–Lehner involution, and $`\varphi_d`$ and 1728 are fixed by it, so only one sign of $`w_d`$ enters. $`a_1(F) = 0`$ because $`\varphi_d(1728) = 0`$. Each level set of $`\lvert e \rvert`$ is likewise the coefficient at $`p`$ of a weight-2 form.
- [(218)](inert-2.md#hopkinss-sum) finds $`\varphi_d`$ again, as the moduli of the terms of Hopkins's sum at the Gross points of discriminant $`-p`$, with $`\varphi_d(j)`$ the theta constant of $`\mathrm{Hom}(E, E_j)`$ at its canonical characteristic. By [Pacetti's](https://arxiv.org/abs/math/0309023) Theorem 62 those moduli are twice the coordinates of the eigenvector of the Brandt matrices of level $`d^2`$ for the CM form, so that is what $`\varphi_d`$ is.
- At $`\mathbb Q(i)`$, $`\mathbb Q(\sqrt{-2})`$, $`\mathbb Q(\sqrt{-3})`$ and $`\mathbb Q(\sqrt{-7})`$ there is one supersingular $`j`$ in characteristic 2, 2, 3 and 7, so (204) says nothing there; (203) needs the levels 64, 27 and 49.
- [supersingular.py](../laws/supersingular.py), run by [theta_orbits.py](../laws/theta_orbits.py), fits $`\varphi_d`$ from the counts of each value, as 0 or 1 per $`j`$, then checks the multisets at every prime below 300: 24, 27, 32, 34 and 21 of 24, 27, 32, 34 and 21 at $`d = 11`$, 19, 43, 67 and 163. From the other $`j`$ in $`\mathbb F_d`$ in place of 1728, no fit exists at $`d = 43`$, 67 and 163. With two supersingular $`j`$ at $`d = 11`$ and 19, every base fits.

## The value at 1

At $`g = 1`$, $`e`$ depends only on $`\lambda`$ modulo a power of 2, with $`\lambda`$ the $`K`$-integer in $`Q`$. Over $`\mathbb Q(\sqrt{-d})`$ with $`d = 3`$, 11, 19, 43, 67 and 163, where 2 is inert, write $`\lambda = (u + t\sqrt{-d})/2`$ and $`\omega = (1 + \sqrt{-d})/2`$, so that $`\lambda \bmod 2`$ is 1, $`\omega`$ or $`\omega^2`$ in $`\mathbb F_4^\times`$. At odd $`\psi`$:

```math
\text{(205)}\quad e_1 = s_d M \kappa(\lambda), \qquad \kappa(\lambda) = 0, 1, -1 \text{ at } \lambda \equiv 1, \omega, \omega^2 \bmod 2, \qquad s_d = \chi_{-4}\Big(\frac{d + 1}{4}\Big)
```

$`M`$ is the bound of (202), and 1 at $`d = 3`$ with $`Q/3`$. In terms of $`u`$ and $`t`$, $`\kappa = 0`$ at even $`u`$, 1 at $`u \equiv t \bmod 4`$, and $`-1`$ at $`u \equiv -t \bmod 4`$.

- Over $`\mathbb Q(\sqrt{-2})`$, with $`\lambda = x + y\sqrt{-2}`$: $`e_1 = 0`$ at even $`y`$, and $`\pm 2\chi_{-4}(xy)`$ at odd $`y`$, with $`+`$ at $`b \equiv 1, 2 \bmod 4`$.
- Over $`\mathbb Q(i)`$ at even $`b`$: $`e_1 = 0`$ at $`p \equiv 1 \bmod 8`$, and $`-1`$ at $`p \equiv 5 \bmod 8`$.
- So $`e_1 = 0`$ exactly when $`\lambda \in \mathbb Z + 2\mathcal O_K`$ ($`\mathbb Z + 4\mathcal O_K`$ over $`\mathbb Q(i)`$). At the five inert $`d \gt 3`$, that is when $`p = x^2 + d y^2`$, which holds exactly when the class polynomial $`H_{-4d}`$ has a root mod $`p`$ (Cox, Theorem 9.2): a third of the primes. Elsewhere $`\lvert e_1 \rvert = M`$, the two thirds noted under (202).
- $`\kappa = (\chi(\lambda) - \bar\chi(\lambda))/\sqrt{-3}`$ for the cubic character $`\chi`$ of $`(\mathcal O_K/2)^\times = \mathbb F_4^\times`$ with $`\chi(\omega) = e^{2\pi i/3}`$. At $`d \gt 3`$, that group is the ring class group of conductor 2.
- In (204), $`\varphi_d = M`$ only at the second $`j`$ in $`\mathbb F_d`$, and $`\varphi_d = 0`$ only at 1728. If (204) comes from a map $`g \mapsto j`$, the isogeny at $`g = 1`$ ends at 1728 when $`p = x^2 + dy^2`$ and at the second $`j`$ otherwise.
- [cyclotomic.py](../laws/cyclotomic.py) checks (205) at every prime of the four scripts, every $`b`$: 2,332 cases at the five inert $`d \gt 3`$, 115 over $`\mathbb Q(\sqrt{-3})`$, $`4 \times 144`$ over $`\mathbb Q(\sqrt{-2})`$ and 210 over $`\mathbb Q(i)`$, all exact. With $`\bar\lambda`$ for $`\lambda`$, or $`+1`$ for $`-1`$ over $`\mathbb Q(i)`$, $`e_1`$ matches at none of the 2,107 cases with $`e_1 \ne 0`$.

## The value at a/c

(205) is the case $`g = 1`$ of a rule at every $`g`$ with a short representative. For coprime integers $`a`$ and $`c`$, let $`g \equiv a/c \bmod p`$, and write $`\lambda`$ in a basis $`1, \omega`$ of $`\mathcal O_K`$. Then, for a modulus $`N = 2^r(a^2 + c^2)`$ below $`p`$:

```math
\text{(206)}\quad e_{a/c} \text{ depends only on the class of } \lambda \text{ in } (\mathcal O_K/N)^\times/(\mathbb Z/N)^\times
```

At $`d \gt 3`$, that group is the ring class group of conductor $`N`$, $`\mathrm{Pic}(\mathbb Z + N\mathcal O_K)`$.

| Field | $`2^r`$ | Value fixed by the class |
|---|---|---|
| $`d = 3`$, 11, 19, 43, 67, 163, where 2 is inert | 1 | $`e_{a/c}`$ at odd $`\psi`$; $`e_{a/c} - e_0`$ of (208) at even $`\psi`$ at $`d = 3`$ |
| $`d = 7`$, where 2 splits | 1 | $`(u/7)\, D_{a/c}`$ at even $`\psi`$, $`D_g = e_g - e_1`$, $`\lambda = u + t\sqrt{-7}`$ |
| $`\mathbb Q(\sqrt{-2})`$, $`\lambda = x + y\sqrt{-2}`$ | 4 | $`\eta(b)\,e_{a/c}`$ at odd $`\psi`$, $`\eta`$ of (205); $`e_{a/c} - e_0`$ at even $`\psi`$ |
| $`\mathbb Q(i)`$, $`\lambda = x + yi`$, $`b`$ even | 8; 4 at even $`\psi`$ | $`e_{a/c}`$ at odd $`\psi`$, its absolute value already at $`2^r = 4`$; $`e_{a/c} - e_0`$ at even $`\psi`$ |

- The lattice $`\{(k, l) : k \equiv g l \bmod p\}`$ of (204) contains $`(a, c)`$, of norm $`a^2 + c^2`$. At $`a/c = 1`$, (205) gives the function.
- The modulus is sharp. With $`2^r(a^2 + c^2 + 1)`$ in place of $`N`$, most classes hold two values. So do classes mod $`a^2 + c^2`$ over $`\mathbb Q(\sqrt{-2})`$ and $`\mathbb Q(i)`$.
- At $`d = 7`$, $`D_{a/c}`$ alone has one value in 52 of the 100 classes met twice. (207) gives the factor $`(u/7)`$.
- [cyclotomic.py](../laws/cyclotomic.py) checks (206) at $`a/c = 1`$, 2, 3, 4, 2/3, 3/4 and 2/5, at every prime and $`b`$ of [theta_orbits.py](../laws/theta_orbits.py), [hexorbits.py](../laws/hexorbits.py), [sqrt2_orbits.py](../laws/sqrt2_orbits.py) and [orbits.py](../laws/orbits.py). Each class met at two primes or more holds one value:

| Fields | Cases | Classes | Control: one value |
|---|---|---|---|
| The six where 2 is inert, and $`d = 7`$ | 20,918 | 744 of 744 | 22 of 1,008 |
| $`\mathbb Q(\sqrt{-2})`$, each of six settings | 966 | 233 of 233 | 54 to 70 of 218 |
| $`\mathbb Q(i)`$ | 1,392 | 271 of 271 | 111 of 328 |
| $`\mathbb Q(i)`$, even $`\psi`$, $`e - e_0`$ | 1,429 | 172 of 172 | 47 of 218 |
| $`\mathbb Q(\sqrt{-3})`$, even $`\psi`$, $`e - e_0`$ | 794 | 113 of 113 | 18 of 95 |

## The Eisenstein value

(207) gives $`e_g`$ itself, sign included, at the six fields of (199). It holds (204) at each $`g`$, and gives (206) there.

Let $`E`$ be $`y^2 = x^3 - x`$ over $`\mathbb F_{d^2}`$, with $`\omega = dx/2y`$. Let $`i`$ act as $`(x, y) \mapsto (-x, \iota y)`$, $`\iota^2 = -1`$, and $`\sqrt{-d}`$ as the Frobenius $`(x, y) \mapsto (x^d, y^d)`$, so that $`\mathcal O_K`$ acts on $`E`$. At squarefree $`n`$ built from split primes, $`\lambda`$ of norm $`n`$ kills a cyclic subgroup $`\ker\lambda`$ of order $`n`$. Each lattice $`L`$ of (209), a point $`(g_p)`$ of $`\mathbb P^1(\mathbb Z/n)`$, gives the subgroup $`\ell_L`$ of order $`n`$ whose $`p`$-part is $`(1 + g_p\, i) \ker\lambda`$, or $`i \ker\lambda`$ at $`g_p = \infty`$; so $`\ell_{L_0} = \ker\lambda`$. Let $`E_L = E/\ell_L`$, and $`\omega_L`$ the differential on $`E_L`$ that $`E \to E_L`$ pulls back to $`\omega`$. Write $`\ell_g`$, $`E_g`$ and $`\omega_g`$ at the lattice $`k \equiv g l`$, $`g \in (\mathbb Z/n)^\times`$. Let $`k = (d + 1)/2`$, and $`E_k`$ the Eisenstein series of weight $`k`$, read on $`y^2 = x^3 + Ax + B`$ with $`dx/2y`$ through $`E_4 = -48A`$ and $`E_6 = 864B`$. With $`e(L)`$ of (209), mod $`\sqrt{-d}`$, at every $`L`$:

```math
\text{(207)}\quad \lambda \left(e(L) - e(L_0)\right) \equiv C_d \left(E_k(E_L, \omega_L) - E_k(E_{L_0}, \omega_{L_0})\right)
```

| $`d`$ | 7 | 11 | 19 | 43 | 67 | 163 |
|---|---|---|---|---|---|---|
| $`k`$ | 4 | 6 | 10 | 22 | 34 | 82 |
| $`C_d`$ | $`-1`$ | $`4\iota`$ | $`14\iota`$ | $`38\iota`$ | $`45\iota`$ | $`42\iota`$ |

- At odd $`\psi`$, $`e(L_0) = 0`$ and $`E_k(E_{L_0}, \omega_{L_0}) = \lambda^k E_k(E, \omega) = 0`$, so at a prime $`\lambda\, e_g \equiv C_d\, E_k(E_g, \omega_g)`$. Over the units alone, with $`D`$ and $`g_S`$ of (202), $`\lambda\, D_g \equiv C_d \sum_S (-1)^{\lvert S \rvert} E_k(E_{g_S}, \omega_{g_S})`$.
- $`\lambda \bmod \sqrt{-d}`$ is $`u/2`$, and $`u`$ at $`d = 7`$. At a prime, with $`(2u/d) = 1`$, it is $`p^{(d+1)/4} \bmod d`$. Without $`\lambda`$ the constant changes from prime to prime.
- Mod $`d`$, $`E_k`$ is the theta series $`\theta_K = \sum_{\alpha \in \mathcal O_K} q^{N\alpha}`$. $`h(-d) = 1`$ makes $`\theta_K = 1 + 2 \sum_n \sum_{m \mid n} \chi_{-d}(m)\, q^n`$, and $`\chi_{-d}(m) \equiv m^{(d-1)/2}`$. $`e_g`$ is the theta series of the lattice $`\{(k, l) : k \equiv g l \bmod n\}`$ of $`\mathbb Z[i]`$ at a CM point of $`K`$. (207) reduces it to the theta series of $`\mathcal O_K`$ at the curve $`E_g`$, $`n`$-isogenous to $`\mathbb C/\mathbb Z[i]`$: the two fields trade places.
- At the inert $`d`$, $`k \equiv 2 \bmod 4`$. So $`E_k`$ vanishes at $`j = 1728`$, and $`\omega \mapsto \iota\omega`$ changes its sign, as $`g \mapsto -1/g`$ changes the sign of $`e`$. At $`d = 7`$, $`k = 4`$ and $`\psi`$ is even, and at a prime $`E_4(E_1, \omega_1) = E_4(E, \lambda^{-1}\omega)`$, the value at $`\ell_0 = \ker\lambda`$. That is (208): $`e_1 = e_0`$ at $`d = 7`$.
- $`2\lvert e_g \rvert \le 2M \lt d`$, so (207) fixes $`e_g`$. It gives (204) at each $`g`$: $`\lvert e_g \rvert`$ depends only on $`j(E_g)`$, and $`\varphi_d(j)^2 \equiv C_d^2\, E_k(E_g, \omega_g)^2/p`$.
- It gives the sign of $`T`$ in (199) at a prime $`n`$ from $`\mathbb F_{d^2}`$ alone: $`e_g`$ is the least residue of $`C_d \lambda^{-1} E_k(E_g, \omega_g)`$, $`\beta_\psi = \sum e_g \psi(g)`$ over $`(\mathbb Z/p)^\times/\pm 1`$, and $`T`$ is its norm.
- It gives (206) at these fields. $`\lambda(c - ai)`$ kills $`\ell_{a/c}`$, so it factors through $`E_{a/c}`$ by an $`N`$-isogeny to $`E`$, $`N = a^2 + c^2`$, whose dual has kernel $`\lambda \ker(c + ai) \subset E[N]`$. So $`E_{a/c}`$, and $`\omega_{a/c}`$ up to the factor $`\lambda (c - a\iota)/N`$, depend only on $`\lambda \bmod N`$, and $`\lambda^{k-1} \equiv (2u/d) = 1`$. At $`d = 7`$ the factor $`\lambda^3 \equiv (u/7)`$ is left, so the class fixes $`(u/7)\, D_{a/c}`$.
- [supersingular.py](../laws/supersingular.py), run by [theta_orbits.py](../laws/theta_orbits.py), finds $`\ker\lambda`$, $`\ell_g`$ and Vélu's model of $`E_g`$ over $`\mathbb F_{d^{2m}}`$, $`m`$ the order of $`-d`$ mod $`n`$, at every $`n \lt 300`$ and $`b`$. (207) holds at all 330 cases at primes, every $`g`$, and all 136 at two primes, with one constant at each $`d`$, and $`\lvert e_g \rvert`$ takes one value at each of the 28 supersingular $`j`$. Without $`\lambda`$, 5 to 26 constants at each $`d`$. With $`e_{2g}`$ for $`e_g`$ it holds at none of the 466, and from a base line other than $`\ker\lambda`$, fixed by a seeded random point, at 14. At every lattice of $`\mathbb P^1(\mathbb Z/n)`$ it holds with the same constant in all 466 cases, and with $`e(2L)`$ for $`e(L)`$ in none.

## The line at zero

At a prime $`p`$ the function $`e`$ of (202) is a theta series of lattices: with $`A_x`$ the theta sum over $`k \equiv x \bmod p`$,

```math
e_g = \frac{1}{Q} \sum_{y \not\equiv 0} \left(A_{gy} + A_{-gy}\right) A_y, \qquad e_0 = \frac{2 A_0 \vartheta_1}{Q}
```

with $`\vartheta_1 = \sum_{y \not\equiv 0} A_y`$. $`Q e_g`$ is the sum over the lattices $`k \equiv g l`$ and $`k \equiv -g l`$, less their points with $`p \mid k, l`$, and $`Q e_0`$, also $`Q e_\infty`$, the same over $`p \mid k`$ and $`p \mid l`$. At odd $`\psi`$, $`A_{-x} = -A_x`$ and $`e_0 = 0`$. At even $`\psi`$:

```math
\text{(208)}\quad e_0 - e_1 \in \mathbb Z, \qquad \sum_{g \in (\mathbb Z/p)^\times} (e_g - e_0)^2 = a_p(F)
```

with $`F`$ in the table of (203), so the integer function of (202) lives on the $`p + 1`$ points of $`\mathbb P^1(\mathbb F_p)`$, and (203) holds at every field and parity with one base point.

| Law | $`e_0 - e_1`$ | $`F`$ |
|---|---|---|
| (197), $`\mathbb Q(i)`$ at even $`b`$ | $`-1`$ at $`p \equiv 5 \bmod 8`$; at $`p \equiv 1 \bmod 8`$, 0 where 2 is a fourth power mod $`p`$, else 2 | $`\frac32 E + \frac12 f_{x^3 + x} - 2 f_{x^3 + 2x}`$ |
| (198), $`\mathbb Q(\sqrt{-3})`$ | 0 where 2 is a cube mod $`p`$, else 1 | $`\frac23 (E - f_{27a})`$ |
| (200), $`\mathbb Q(\sqrt{-2})`$ at odd $`b`$ | 2 at $`p \equiv 3 \bmod 8`$; at $`p \equiv 1 \bmod 8`$, 0 at $`p = x^2 + 32y^2`$, else $`-4`$ | $`6E + 2 f_{x^3 - x} - 8 f_{x^3 - 4x^2 + 2x}`$ |
| (199), $`d = 7`$ | 0 | $`2(E - f_{49a})`$ |

- $`e_0 - e_1`$ is fixed by the Frobenius of $`p`$ in the ring class field of discriminant $`-256`$, $`-108`$ and $`-128`$: $`p = x^2 + 64y^2`$, $`x^2 + 27y^2`$ and $`x^2 + 32y^2`$.
- (206) holds for $`e - e_0`$ at even $`\psi`$, sign included: mod $`a^2 + c^2`$ over $`\mathbb Q(\sqrt{-3})`$ and mod $`4(a^2 + c^2)`$ over $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-2})`$, but not mod $`2(a^2 + c^2)`$. With $`e - e_1`$, only $`\lvert D \rvert`$ over $`\mathbb Q(\sqrt{-2})`$ had one. $`e_1 - e_0`$ is its value at $`a/c = 1`$, fixed by $`\lambda`$ mod 2 over $`\mathbb Q(\sqrt{-3})`$ and mod 8 over $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-2})`$.
- At $`d = 7`$, $`e_0 = e_1`$: the theta series of $`k \equiv l`$ and $`p \mid k`$, the forms $`2x^2 + 2pxy + p^2y^2`$ and $`x^2 + p^2y^2`$, differ but agree at the CM point. So (203) at $`d = 7`$, and (207) there, already used $`e_0`$.
- Over $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-3})`$ both parities come from one $`b`$. Their sums add up to one curve: $`2\,\#E(\mathbb F_p)`$ with $`E: y^2 = x^3 + 2x`$ over $`\mathbb Q(i)`$, and $`\frac43\, \#E(\mathbb F_p)`$ with $`E`$ = 27a over $`\mathbb Q(\sqrt{-3})`$.
- $`F`$ has $`a_1 = 0`$ and only forms of Atkin–Lehner sign $`-1`$, as in (203), but at $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-2})`$ it takes forms of level 32 and 64 into level 256.
- [cyclotomic.py](../laws/cyclotomic.py), run by the four scripts of (197)–(200), tests $`e_0 - e_1`$ and the rule at every prime: $`e_0 - e_1`$ is an integer, with the value of the table, at all 210, 115 and 144 primes over $`\mathbb Q(i)`$, $`\mathbb Q(\sqrt{-3})`$ and $`\mathbb Q(\sqrt{-2})`$, and is 0 at all 568 cases at $`d = 7`$. With 3 for 2 the rule holds at 158 of 210 and 68 of 115, and with $`x^2 + 64y^2`$ for $`x^2 + 32y^2`$ at 110 of 144. With $`A_0 \vartheta_1/Q`$ for $`e_0`$, $`e_0 - e_1`$ is an integer at none. (203) on $`e - e_0`$ fits exactly at 210, 115 and 144 primes; with $`e - e_1`$, without the forms of sign $`-1`$, or moved to the next prime, it has no fit.

## Every n

For $`n`$ built from split primes, the lattices $`L \supset n\mathbb Z^2`$ of index $`n`$ are the $`\sigma_1(n)`$ points of the Hecke operator $`T_n`$. At squarefree $`n`$ they are the points of $`\mathbb P^1(\mathbb Z/n) = \prod_{p \mid n} \mathbb P^1(\mathbb F_p)`$, with $`\mathbb Z^2/L`$ cyclic: at each $`p`$, $`k \equiv g_p l`$ or $`p \mid l`$. At $`p^e`$ they are the $`p^j L'`$, $`L'`$ cyclic of index $`p^{e-2j}`$. Let $`A_x`$ be the part of the theta sum over $`k \equiv x \bmod n`$ of the parity of $`\psi`$, and

```math
e(L) = \frac{2}{Q} \sum_{(x, y) \in L / n\mathbb Z^2} A_x A_y, \qquad L_0 = \{(k, l) : n \mid k\}
```

At a prime, $`e(L) - e(L_0)`$ is the $`e_g - e_0`$ of (208). At every such $`n`$:

```math
\text{(209)}\quad e(L) - e(L_0) \in \mathbb Z, \qquad \sum_{[\mathbb Z^2 : L] = n} \left(e(L) - e(L_0)\right)^2 = a_n(F)
```

with $`F`$ the form of (203) and (208), $`a_n(F) = c\, \sigma_1(n) + \sum_f \mathrm{Tr}(\lambda_f a_n(f))`$.

- (203) and (208) read $`F`$ at the primes, and (209) at every $`n`$. That is the shape of Gross's series $`\sum_m \langle e_D, T_m e_D \rangle q^m`$: $`T_n`$ moves a point along its cyclic $`n`$-isogenies, and at $`n`$ with a square factor also to the multiples $`p^j L'`$.
- The cyclic $`L`$ alone fall short at $`p^3`$ and $`p^2 q`$. At $`p^2`$ the one other lattice, $`p\mathbb Z^2`$, adds 0 at odd $`\psi`$. Over the units $`g \bmod n`$ alone, the lattices $`k \equiv g l`$, the sum fits at no composite $`n`$.
- Over $`\mathbb Q(i)`$, $`Q`$ depends on the parity of $`\psi`$ at each prime, as in (197). There $`e(L)`$ sums the parts of the theta sums even or odd at each prime power, each over its own $`Q`$. At $`p^e`$, $`\pi^e`$ stands in $`Q`$ for a prime of norm $`p^e`$: the factors of (197) read $`p^e \bmod 8`$ and the imaginary part of $`\pi^e`$. With $`p`$ and $`e`$ times that of $`\pi`$, $`e(L) - e(L_0)`$ is an integer at only 20 of the 56 cases with a square factor.
- At $`p^e`$ over the other fields, $`\lambda = \pi^e`$, primitive of norm $`p^e`$, and $`b^2 \equiv -d \bmod 4n^2`$ as at squarefree $`n`$.
- At the five fields $`d \ne 7`$ of (204), (209) is (204) at every lattice, as (203) is at primes. There $`\lvert e(L) - e(L_0) \rvert = \varphi_d(j(E/\ell_L))`$ at every $`L`$ of $`\mathbb P^1(\mathbb Z/n)`$, and Eichler's Brandt matrix of $`T_n`$ counts the isogenies of degree $`n`$, cyclic or not. At $`d = 7`$ and over $`\mathbb Q(\sqrt{-3})`$, $`\mathbb Q(\sqrt{-2})`$ and $`\mathbb Q(i)`$ no such reading is known.
- [cyclotomic.py](../laws/cyclotomic.py), run by the four scripts of (197)–(200) at every $`n \lt 3000`$ built from split primes, every $`b`$: $`e(L) - e(L_0)`$ is an integer at all 8,788, 442, 2,190 and 688 cases of $`n`$, $`b`$ and parity over the six fields of (199), $`\mathbb Q(\sqrt{-3})`$, $`\mathbb Q(\sqrt{-2})`$ and $`\mathbb Q(i)`$, and at none with $`\bar\lambda`$ for $`\lambda`$ in $`Q`$. $`F`$ fit at the primes holds at every composite $`n`$: 711, 212, 1,320 and 266. Over the units alone it holds at none of them, and over the cyclic $`L`$ alone at 38 of the 170 $`n`$ with a square factor over the six fields, and at 12 of 34, 36 of 408 and 14 of 56 over the other three. [supersingular.py](../laws/supersingular.py) finds $`j(E/\ell_L)`$ at every lattice at $`n \lt 300`$, and $`\lvert e(L) - e(L_0) \rvert`$ takes there the value of (204) at each of the 28 supersingular $`j`$.

## A few values

At every lattice of every $`n`$, $`e(L) - e(L_0)`$ takes a few values, the same at all $`n`$. At the five fields $`d \ne 7`$ they are the values of $`\varphi_d`$, by (204) at every lattice. Elsewhere:

| field | even $`\psi`$, or $`\theta`$ | odd $`\psi`$, or $`\vartheta`$ | level |
|---|---|---|---|
| $`d = 7`$ | $`0, \pm 2`$ | | 49 |
| $`\mathbb Q(\sqrt{-3})`$ | $`0, -1`$ | $`0, \pm 1`$ | 27 |
| $`\mathbb Q(\sqrt{-2})`$ | $`0, \pm 2, \pm 4`$ | $`0, \pm 2`$ | 256, 64 |
| $`\mathbb Q(i)`$ | $`0, \pm 1, \pm 2`$ | $`0, \pm 1`$ | 256, 64 |

Let $`N_v(n)`$ count the lattices of index $`n`$ with $`\lvert e(L) - e(L_0) \rvert = v`$. At every $`n`$:

```math
\text{(210)}\quad N_v(n) = a_n(F_v), \qquad F = \sum_{v \gt 0} v^2 F_v
```

with $`F_v`$ a weight-2 form of the level of $`F`$, the form of (209).

- Over $`\mathbb Q(i)`$ at even $`\psi`$, $`F_1`$ and $`F_2`$ have $`c = \frac{1}{2}`$ and $`\frac{1}{4}`$, and $`F = F_1 + 4F_2`$ has $`\frac{3}{2}`$. Over $`\mathbb Q(\sqrt{-2})`$ on the $`\theta`$ line, $`F_2`$ and $`F_4`$ have $`\frac{1}{2}`$ and $`\frac{1}{4}`$, and $`F = 4F_2 + 16F_4`$ has 6. (209) sees only these sums. With one value of $`v`$, as in the other rows, (210) is (209).
- Over $`\mathbb Q(\sqrt{-3})`$ at even $`\psi`$, $`e(L) = e(L_0)`$ at $`\frac{1}{3}(\sigma_1(n) + 2a_n(f_{27a}))`$ of the $`\sigma_1(n)`$ lattices, the split of $`T_n`$ by a Brandt matrix with two classes.
- The parities agree lattice by lattice. Over $`\mathbb Q(\sqrt{-3})`$ the even $`e(L) - e(L_0)`$ is minus the square of the odd. Over $`\mathbb Q(\sqrt{-2})`$ each $`\vartheta`$ line is $`\theta`$ mod 4. Over $`\mathbb Q(i)`$ the even is the odd mod 2 where every $`p^e \mid n`$ lies in one class mod 8, and not where $`n`$ has $`p^e \equiv 1`$ and $`p^e \equiv 5 \bmod 8`$. (212) on [ramified.md](ramified.md) explains all three: over $`\mathbb Q(\sqrt{-3})`$ the odd $`e`$ is $`y`$ and the even $`\frac23 - y^2`$, and over $`\mathbb Q(\sqrt{-2})`$ $`F = \pm 2`$, with the $`\theta`$ and $`\vartheta`$ lines on complementary classes.
- At the five fields $`d \ne 7`$, (210) is (204) at every lattice: each level set of $`\varphi_d`$ gives one of Eichler's Brandt series. Over $`\mathbb Q(\sqrt{-3})`$, $`\mathbb Q(\sqrt{-2})`$, $`\mathbb Q(i)`$ and at $`d = 7`$, the few values and the modular level sets point to such a set of classes, at level 27, 64 or 256, or 49. (211) finds them, on [brandt.md](brandt.md).
- The signed level sets, where both signs of a value occur, fit at no $`n`$ over $`\mathbb Q(i)`$ at even $`\psi`$ or on the $`\theta`$ line over $`\mathbb Q(\sqrt{-2})`$. At each $`n`$, $`e(L) - e(L_0)`$ has the sign of $`-e(L_0)`$ or is 0. Over $`\mathbb Q(i)`$, $`e(L_0) = \chi_8(n)`$, and the signed level sets are forms with the Eisenstein series $`\chi_8(n)\, \sigma_1(n)`$, outside the basis above. On the $`\theta`$ line the sign of $`e(L_0)`$ is no character; [brandt.md](brandt.md) has both.
- [cyclotomic.py](../laws/cyclotomic.py), run by the four scripts of (197)–(200) at every $`n \lt 3000`$ built from split primes: the values above at every lattice, at all 8,788, 442, 2,190 and 688 cases of (209). Each $`F_v`$ fit at the primes holds at every composite $`n`$: 711 over the six fields, 106 for each parity over $`\mathbb Q(\sqrt{-3})`$, 220 in each setting over $`\mathbb Q(\sqrt{-2})`$ and 133 for each parity over $`\mathbb Q(i)`$. The parities agree at all 221 $`n`$ over $`\mathbb Q(\sqrt{-3})`$, all 365 in each $`\vartheta`$ setting over $`\mathbb Q(\sqrt{-2})`$, and over $`\mathbb Q(i)`$ at all 282 $`n`$ in one class mod 8 and none of the 62 in both.

## Sources

(201)–(210) are checked only, and no source found gives them. The nearest published results are those of Cohen and Zagier on $`B_\chi = A_\chi A_{\bar\chi}`$, $`A_\chi = \theta_\chi/\eta^{1+2\epsilon}`$ at $`\tau = ip`$, and [Bengoechea](https://arxiv.org/abs/1409.7214), who proves by Shimura reciprocity that the $`B_\chi(ip)`$ of order $`m`$ form one Galois orbit over a ring class field. There $`\theta_\chi(i)\, \theta_{\bar\chi}(i) = \lvert \theta_\chi(i) \rvert^2`$. Here $`\tau`$ is not on the imaginary axis, $`\vartheta_{\bar\psi} \ne \bar\vartheta_\psi`$, and the quotient by $`Q`$ falls to $`\mathbb Q(\zeta_m)^+`$. The group-ring elements with integer coefficients that interpolate twisted $`L`$-values are [Mazur and Tate's](https://www.arxiv.org/pdf/2511.07203), built from modular symbols; $`e`$ is built from theta values at one CM point.

(203) has the shape of a reciprocity formula: a moment over the characters mod $`p`$ equals the Hecke eigenvalues at $`p`$ of a fixed level. The known exact formulas of that shape are for $`L`$-values: Conrey and Young's twisted second moment of Dirichlet $`L`$-functions, [Bui's](https://arxiv.org/abs/0903.4003) for weight-2 forms, and [Dasgupta, Khan and Tang's](https://arxiv.org/abs/2508.12401) first moment of $`GL(2)`$ $`L`$-functions twisted by Dirichlet characters. Gross (Heights and the special values of $`L`$-series, 1987) shows that $`\sum_m \langle e_D, T_m e_D \rangle q^m`$ is a weight-2 form of prime level whose cusp part is weighted by $`L(f, 1)\, L(f \otimes \varepsilon_D, 1)`$. None of them is about theta values or gives (203).

(204) reads $`\lvert e \rvert`$ on the supersingular $`j`$ mod $`d`$ as Gross's height pairing reads CM points there, through Eichler's Brandt matrices. The vector $`\varphi_d`$ is not the reduction of one class polynomial: below $`\lvert D \rvert = 1600`$, the reduction of $`H_D`$ mod 67 is proportional to $`\varphi_{67}`$ only at $`D = -419`$.

(206) is not in [Burungale, He, Kobayashi and Ota](https://arxiv.org/abs/2408.13932), the nearest work found: it reads Hecke $`L`$-values on definite Shimura sets, as (204) does, but only mod $`\ell`$, and fixes no value at $`a/c`$. (207) is not in it either. The congruence it rests on, $`E_{(p+1)/2}`$ to a theta series of discriminant $`-p`$, is the first case of the $`p`$-adic limit of Eisenstein series that [Nagaoka](https://arxiv.org/abs/2212.00917) quotes: the genus theta series of discriminant $`-p`$. No source found evaluates it at the curves $`p`$-isogenous to $`j = 1728`$ against theta values.
