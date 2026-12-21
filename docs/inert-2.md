# Q(√−d) where 2 is inert

Notation is on [notation.md](notation.md). What is proved, what is checked, the controls and the scripts are on [status2.md](status2.md), and from (190) on [status3.md](status3.md).

(177) carries (176) to the five fields of class number 1 where 2 is inert: $`L(1)`$ of the curve of conductor $`d^2`$, twisted by any ring class character of conductor $`n`$ with $`n`$ odd and built from split primes, is $`|\vartheta|^2`$ at one CM point, with the weights $`(-4/k)`$ of the fourth line of (19). (187) gives the products of the $`\lambda`$-division values of $`\wp'^2`$ on the curve of conductor $`d^2`$, with their sign, at these fields and at $`d = 7`$. (189) gives the square of the theta value of (177) with the sign of (187). (190) gives every imaginary twist, at all five fields, from ternary counts weighted by characters. (191) gives the Heegner points of the same curves from those counts, with their signs. (192) gives, at $`d = 11`$, the CM points of the non-split Cartan curve where 11 is inert.

Let $`d = 11`$, 19, 43, 67 or 163 and $`K = \mathbb Q(\sqrt{-d})`$, so $`d \equiv 3 \pmod 8`$ and 2 is inert in $`K`$. $`E`$ is the curve of conductor $`d^2`$ with complex multiplication by $`\mathcal O_K`$:

| $`d`$ | $`E`$ |
|---|---|
| 11 | $`y^2 + y = x^3 - x^2 - 7x + 10`$ |
| 19 | $`y^2 + y = x^3 - 38x + 90`$ |
| 43 | $`y^2 + y = x^3 - 860x + 9707`$ |
| 67 | $`y^2 + y = x^3 - 7370x + 243528`$ |
| 163 | $`y^2 + y = x^3 - 2174420x + 1234136692`$ |

Its Hecke character is $`\varepsilon(\beta)\, \beta`$ with $`\varepsilon((a + c\sqrt{-d})/2) = (2a/d)`$. Let $`n`$ be odd and squarefree with every prime split in $`K`$, $`b^2 \equiv -d \pmod{4n^2}`$, $`\tau = (b + \sqrt{-d})/(16n^2)`$ and $`q = \prod_{p \mid n} q_p`$ with $`\sqrt{-d} \equiv b \pmod{q_p}`$. For a character $`\varphi`$ of $`(\mathbb Z/n)^\times`$ nontrivial at each prime of $`n`$, let $`L(E \otimes \varphi, s) = \tfrac12 \sum_\beta \varepsilon(\beta)\, \varphi(\bar\beta/\beta \bmod q)\, \beta\, N\beta^{-s}`$ over $`\beta \in \mathcal O_K`$ prime to $`n`$. Then:

```math
\text{(177)}\quad L(E \otimes \varphi, 1) = \frac{\pi\, |\vartheta_\varphi(\tau)|^2}{d^{1/4}\, n}, \qquad \vartheta_\varphi(\tau) = \sum_{k \in \mathbb Z} (-4/k)\, \varphi(k)\, e^{2\pi i k^2 \tau}
```

- At even $`\varphi`$ both sides vanish. At $`\varphi = (\cdot/n)`$, $`L(E \otimes \varphi, 1) = L(E^{(n^*)}, 1)`$ with $`n^* = (-1/n)\, n`$, so (177) gives $`L(E^{(-n)}, 1)`$ at $`n \equiv 3 \pmod 4`$.
- By (180) on [families.md](families.md#1-l1-as-one-theta-square), (177) holds at every odd conductor $`N`$ built from split primes, prime powers included, for $`\Phi`$ primitive mod $`N`$.
- The proof is that of (176), line by line ([inert-2-lines.md](../proofs/inert-2-lines.md)). Where 2 splits, the dual lattice of the Poisson step is an ideal of norm $`2n`$. Here there is none, and the weights $`(-4/k)`$ restrict $`k`$ to odd values. That makes the dual lattice the ideal of norm $`n`$ over $`(b + \sqrt{-d})/2`$, and gives the sign $`(-1)^t`$ that the phase needs mod 2.
- With weight 1, as in (176), $`\pi\, |\theta_\varphi(\tau)|^2/(d^{1/4} n)`$ matches $`L(E \otimes \varphi, 1)`$ at no character. At $`\tau = (b + \sqrt{-d})/(2n^2)`$ the Poisson sum of $`\theta_\varphi`$ runs over a lattice of discriminant $`-4d`$, of class number 3, whose theta series has a cusp form part.
- The constant is $`d^{1/4}`$, as $`28^{1/4}`$ is in (176) and $`12^{1/4}`$ in the fourth line of (19).
- [Rodriguez Villegas and Yang](https://people.math.wisc.edu/~tonghaiyang/center.pdf) need every prime over 2 split, so their Theorem 3.2 stops at $`d = 7`$. [Hopkins](https://arxiv.org/abs/1005.1240) writes $`L(E^{(-N)}, 1)`$ at a split prime $`N \equiv 3 \pmod 4`$, the case $`\varphi = (\cdot/N)`$, as a sum over split-CM points in genus 2. No source found gives (177).

## Division values

Let $`A(d)`$ be [Gross's](https://link.springer.com/book/10.1007/BFb0096754) curve over $`\mathbb Q`$ with CM by $`\mathcal O_K`$, of conductor $`d^2`$ and minimal discriminant $`\Delta = -d^3`$, at $`d = 7, 11, 19, 43, 67, 163`$, and $`\wp`$ the Weierstrass function of the period lattice $`\Omega\,\mathcal O_K`$ of its minimal model. Let $`\lambda = (a + c\sqrt{-d})/2`$ be primitive of odd squarefree norm $`n`$ prime to $`d`$, with $`(2a/d) = 1`$, $`m = (n - 1)/2`$, and let $`P`$ run over the $`m`$ classes of $`(E[\lambda] \setminus 0)/\pm`$. Then

```math
\text{(187)}\quad \lambda^3 \prod_P \wp'(P)^2 = s\, (d\sqrt{-d})^m, \qquad s = \Bigl(\frac{d\, ac}{n}\Bigr) = \begin{cases} \chi_{-4}(x - y) & a = 2x, \ c = 2y \\ -\chi_{-4}(a) & a, c \text{ odd}, \ n \equiv 1 \pmod 4 \\ \chi_{-4}(c) & a, c \text{ odd}, \ n \equiv 3 \pmod 4 \end{cases}
```

- Where 2 is inert, $`\lambda`$ permutes the three 2-torsion points, which lie in a cubic extension of $`K`$, so no single one gives a product in $`K`$ as in (160) or (186). Their product $`\prod_e (\wp(P) - e) = \wp'(P)^2/4`$ does: its fourth power is $`\Delta^{2m}`$ at every $`\lambda`$, and $`\sqrt\Delta = d\sqrt{-d}`$.
- (187) is proved on [class-one-division.md](../proofs/class-one-division.md) by the steps of (160), and its closed form in Lean. For either sign of $`\lambda`$ the sign is $`(2a/d)\, s`$, as $`\psi((\lambda)) = (2a/d)\, \lambda`$.
- At $`d = 7`$, 2 splits and (187) is the product of the three lines of (186).
- Checked at all 4,832 pairs $`(n, \lambda)`$ below 3,000 over the six fields, 1,258 prime $`n`$ and 541 composite, to 40 digits. $`\bar\lambda`$ for $`\lambda`$ and $`s = 1`$ each hold nowhere.
- [Matthews](https://geodesic.mathdoc.fr/item/IM_1979__52_142647) and [Asai](https://arxiv.org/abs/0707.3711) give such products over $`\mathbb Q(\sqrt{-3})`$ and $`\mathbb Q(i)`$. No source found gives (187).

With the $`\tau`$ and $`\vartheta_\varphi`$ of (177) at $`\varphi = (\cdot/n)`$, $`n \equiv 3 \pmod 4`$, and $`\vartheta_n = \vartheta_\varphi`$, let $`\lambda = (a + c\sqrt{-d})/2`$ be the divisor of $`(b - \sqrt{-d})/2`$ of norm $`n`$ with $`(2a/d) = 1`$, $`\omega`$ the real period of $`A(d)`$, and $`B = Ш \prod c_\ell/\lvert E_{\mathrm{tors}} \rvert^2`$ for $`E^{(-n)}`$. Then, with $`s`$ of (187):

```math
\text{(189)}\quad \vartheta_n(\tau)^2 = s\, \zeta_8^{b+2}\, \frac{\omega}{\pi\, d^{1/4}}\, B\, \lambda, \qquad \vartheta_n(\tau)^6 \prod_P \wp'(P)^2 = \zeta_8^{3b+6} \Bigl(\frac{\omega}{\pi\, d^{1/4}}\Bigr)^3 B^3\, (d\sqrt{-d})^m
```

- The sign is $`s`$ of (187), so the product has none, as at $`d = 7`$ on [sqrt-7.md](sqrt-7.md#division-values).
- No theta constant at $`n = 1`$ serves: there $`\vartheta = 0`$, and the sum over odd $`k`$ at $`(b + \sqrt{-d})/16`$ lies in the cubic extension that holds the 2-torsion. The lattice is $`\Omega\, \mathcal O_K`$ with $`\Omega = i\omega/\sqrt d`$.
- At $`n \equiv 1 \pmod 4`$, $`\vartheta_n = 0`$.
- [theta_square.py](../laws/theta_square.py) checks it at 1,279 $`n`$ below 12,000 over the five fields, every $`b`$: $`B`$ an integer at all 8,700 $`(n, b)`$, the law at all 7,980 nonzero, and $`B`$ by PARI at 2,860. $`\bar\lambda`$, $`-1`$, $`s = 1`$ and $`\zeta_8^b`$ hold nowhere.
- $`\lvert \vartheta_n(\tau) \rvert^2`$ is (177); the phase is checked only. No source found gives it.

At characters of higher order the number that (189) multiplies by $`B`$ returns, raised to half the orbit. Let $`d`$, $`n`$, $`b`$, $`\tau`$, $`\lambda`$ and $`\omega`$ be as in (189) at $`d = 7`$ or here, with $`n`$ of either parity, and $`\theta_\varphi`$ that of (176) at $`d = 7`$ and $`\vartheta_\varphi`$ that of (177) at the inert $`d`$. Let $`\varphi`$ be nontrivial at every prime of $`n`$, of order $`m > 2`$, and even at $`d = 7`$, odd at the inert $`d`$, so that the sum does not vanish by symmetry. The $`\varphi^h`$, $`h \in (\mathbb Z/m)^\times`$, are its conjugates over $`K`$ at $`d \nmid m`$, and the two orbits over $`K`$ together at $`d \mid m`$, and:

```math
\text{(199)}\quad \prod_{h \in (\mathbb Z/m)^\times} \vartheta_{\varphi^h}(\tau) = T\, Q^{\varphi(m)/2}, \qquad Q = \begin{cases} \zeta_8^{\chi_{-4}(b)}\, \varpi\, \dfrac{7^{1/4}\, \omega}{\pi}\, \lambda & d = 7 \\ \zeta_8^{b+2}\, \dfrac{\omega}{\pi\, d^{1/4}}\, \lambda & d \text{ inert} \end{cases}
```

with $`T`$ an integer, $`\varpi`$ as in (189), and $`\theta_\varphi`$ for $`\vartheta_\varphi`$ at $`d = 7`$.

- (189) is $`\vartheta_n(\tau)^2 = \pm B\, Q`$ at the quadratic $`\varphi = (\cdot/n)`$. So where $`\vartheta_n(\tau) \ne 0`$, the product over each orbit is a rational multiple of $`\vartheta_n(\tau)^{\varphi(m)}`$.
- The sign of $`T`$ is $`+`$ at about half the values, and it is not the sign of (189) to the power $`\varphi(m)/2`$. At $`d \mid m`$ the product over one orbit has other phases.
- [theta_orbits.py](../laws/theta_orbits.py) checks it over the six fields at every prime below 2000 at $`d = 7`$ and 1500 at the inert $`d`$ at every order, and at $`n < 12{,}000`$ with two primes at $`m \le 48`$, every $`b`$. That is 158,548 nonzero products, with $`T`$ an integer at the 105,404 where $`\lvert T \rvert < 10^7`$. With $`\bar\lambda`$ for $`\lambda`$, $`\bar\varpi`$ for $`\varpi`$, $`\zeta_8^{-\chi_{-4}(b)}`$ at $`d = 7`$, or $`\zeta_8^b`$ at the inert $`d`$, it holds at none.
- The $`L`$-values are those of (176) and (177) at each $`\varphi^h`$. (199) is checked only, and no source found gives it. (201) on [pairs.md](pairs.md) puts each pair $`\vartheta_\psi \vartheta_{\bar\psi}/Q`$ in $`\mathbb Z[\zeta_m]^+`$, with $`T`$ its norm.

## Every imaginary twist

(177) gives $`L(E^{(-m)}, 1)`$ only at $`m \equiv 3 \pmod 4`$ with every prime of $`m`$ split. (190) gives it at every fundamental $`-m < 0`$ with $`d \nmid m`$, from ternary counts weighted as in Mao, Rodriguez Villegas and Tornaría.

At $`d = 11`$ one form serves each class. Let $`Q_+ = 4x^2 + 33y^2 + 45z^2 - 4xz - 22yz`$ and $`Q_- = 13x^2 + 21y^2 + 24z^2 - 6xy - 4xz - 16yz`$, of discriminant $`2^4 \cdot 11^3`$ and level 484. Mod 11 each is a unit times a square, $`Q_+ \equiv \mu_+^2`$ and $`Q_- \equiv 7\mu_-^2`$ with $`\mu_+ = 2x - z`$ and $`\mu_- = x + 4y - z`$. Mod 7, $`v_+ = (1, 3, 0)`$ and $`v_- = (0, 1, 0)`$ are isotropic, with $`\langle v_+, x \rangle \equiv x + 2y`$ and $`\langle v_-, x \rangle \equiv x + 5z`$. Where $`7 \mid Q_\pm(x)`$, let $`\omega_\pm(x) = (\langle v_\pm, x \rangle/7)`$ if $`7 \nmid \langle v_\pm, x \rangle`$, and $`(k/7)`$ if $`x \equiv k v_\pm \pmod 7`$. With $`\Omega`$ the real period of $`E`$, for every fundamental $`-m < 0`$ with $`11 \nmid m`$:

```math
\text{(190) at } d = 11\quad \frac{\sqrt{11m}\, L(E^{(-m)}, 1)}{\Omega} = \begin{cases} S_+(7m)^2/4 & (-m/11) = 1 \\ S_-(7m)^2/2 & (-m/11) = -1 \end{cases}, \qquad S_\pm(n) = \sum_{x \in \mathbb Z^3,\ Q_\pm(x) = n} \Bigl(\frac{\mu_\pm(x)}{11}\Bigr)\, \omega_\pm(x)
```

At every $`d`$, let $`Q`$ run over the classes of even ternary forms of level $`4d^2`$ and discriminant $`16d^3`$ or $`d^3`$ that are a unit times $`\mu_Q^2`$ mod $`d`$. Take a prime $`q \equiv 3 \pmod 4`$ with $`L(E^{(-q)}, 1) \ne 0`$, a vector $`v_Q`$ isotropic mod $`q`$, and $`S_Q`$ the count above with $`q`$ for 7 and $`d`$ for 11. Let $`g_\pm`$ be the primitive combination of the $`S_Q(qm)`$ that each $`T(p^2)`$ multiplies by $`a_p(E)`$ and that vanishes off the class $`(-m/d) = \pm 1`$. Then:

```math
\text{(190)}\quad \frac{\sqrt{dm}\, L(E^{(-m)}, 1)}{\Omega} = c_\pm\, g_\pm(m)^2 \quad \text{at } (-m/d) = \pm 1
```

| $`d`$ | $`q`$ | classes | with $`S_Q \ne 0`$ | $`c_+`$ | $`c_-`$ |
|---|---|---|---|---|---|
| 11 | 7 | 20 | 4 | 4 | 2 |
| 19 | 31 | 44 | 20 | 4 | 2 |
| 43 | 7 | 180 | 132 | 4 | 8 |
| 67 | 7 | 412 | 340 | 4 | 2 |
| 163 | 7 | 2300 | 2132 | 4 | 8 |

- $`S_Q`$ are generalized theta series of [Mao, Rodriguez Villegas and Tornaría](https://arxiv.org/abs/math/0606762): $`\omega`$ is their weight of the first kind at the auxiliary prime $`q`$ (Definition 3.1), and $`(\mu_Q/d)`$ that of the second kind (Definition 3.2). Their (3.1), stated at prime level, makes the square of such a coefficient a multiple of $`L(E^{(-q)}, 1)\, L(E^{(-m)}, 1)`$.
- Plain theta series give none: a coefficient of a sum with the eigenvalues of $`E`$ squares to a multiple of $`L(E, 1)\, L(E^{(d_K)}, 1) = 0`$, and [Pacetti and Tornaría](https://arxiv.org/abs/math/0412104) find their level-$`p^2`$ forms for 121B zero (§7.3). The weight at $`q`$ twists the toric period by $`\chi_{-q}`$, which puts $`L(E^{(-q)}, 1)`$ where $`L(E, 1)`$ was.
- At $`d = 11`$ and 19, $`g_\pm`$ are the forms of Kohnen's plus space of weight 3/2 and level $`4d^2`$ with the eigenvalues of $`E`$, and fixed combinations give them: $`g_+ = -S_+/4`$ and $`g_- = S_-/2`$ at $`d = 11`$, three and five forms at $`d = 19`$. At $`d = 43`$ an $`L^1`$ search finds combinations of 17 and 33 forms; at $`d \ge 43`$ the script solves for $`g_\pm`$ with $`T(9)`$ and $`T(25)`$ over all the classes.
- At an auxiliary prime with $`L(E^{(-q)}, 1) = 0`$, namely 19, 67, 11, 79 and 43 in the order of the table, the counts do not span $`g_\pm`$. With $`x`$ for $`\mu_Q`$ they give no such $`g_\pm`$ at $`d \ge 43`$. At $`d = 11`$, the auxiliary prime 43 gives the same $`\lvert g_\pm \rvert`$.
- (190) holds at inert primes and at $`2 \mid m`$, so it gives the twists by $`-4n`$ and $`-8n`$ that (177) misses.
- So (190) gives $`L(E^{(D)}, 1)`$ at every fundamental $`D`$. As $`a_p(E) = 0`$ wherever $`(-d/p) = -1`$, the twist by $`-d`$ fixes $`L(E, s)`$, so $`L(E^{(dk)}, 1) = L(E^{(-k)}, 1)`$. At $`d \nmid D`$ the root number of $`E^{(D)}`$ is $`-\chi_D(-1)`$, so $`-1`$ at $`D > 0`$, and the twists at $`D < 0`$ with $`d \mid D`$ are those at $`D/(-d) > 0`$.
- $`c_-`$ is 8 at $`d = 43`$ and 163 and 2 at 11, 19 and 67, the split of $`v_2(c_4)`$ and of the parity of Ш in (53) on [cm.md](cm.md).
- Where $`g_\pm(m) \ne 0`$, $`E^{(-m)}(\mathbb Q)`$ is finite by Coates and Wiles. Where $`g_\pm(m) = 0`$, it has rank at least 2 if an [unrefereed preprint](https://www.alphaxiv.org/abs/2612.birch-and-swinnerton-dyer-rank-conjecture) of 19 December 2026 holds. That preprint claims that every elliptic curve over $`\mathbb Q`$ has rank equal to its analytic rank.
- [inert_weighted.py](../laws/inert_weighted.py) checks it at every fundamental $`-m`$ with $`d \nmid m`$, to $`-2500`$ at $`d = 11`$, $`-1500`$ at 19, $`-1000`$ at 43 and 67 and $`-1200`$ at 163, zero exactly where $`E^{(-m)}`$ has analytic rank at least 2. No source found gives (190): Mao, Rodriguez Villegas and Tornaría treat prime level, and Pacetti and Tornaría levels $`p^2`$, 27, 15 and 75.

## Heegner points

Where $`(-m/d) = 1`$, $`d`$ splits in $`\mathbb Q(\sqrt{-m})`$ and the Heegner points of discriminant $`-m`$ lie on $`X_0(d^2)`$. Let $`\varphi(\tau) = \sum a_n e^{2\pi i n\tau}/n`$ be the modular parametrization of $`E`$, and $`\beta^2 \equiv -m \pmod{4d^2}`$. Let $`y_{-m}`$ be the sum of $`\varphi(\tau_Q)/u_Q`$ over the $`\Gamma_0(d^2)`$-classes of forms $`Q = [A, B, C]`$ of discriminant $`-m`$, primitive or not, with $`d^2 \mid A`$ and $`B \equiv \beta \pmod{2d^2}`$. Here $`\tau_Q = (-B + \sqrt{-m})/(2A)`$, and $`u_Q`$ is 3 or 2 at a multiple of $`x^2 + xy + y^2`$ or $`x^2 + y^2`$, else 1. With $`g_+`$ of (190), for every $`m \equiv 0, 3 \pmod 4`$ with $`d \nmid m`$ and $`(-m/d) = 1`$:

```math
\text{(191)}\quad y_{-m} = 2\, g_+(m)\, P
```

for one of the two generators $`P`$ of $`E(\mathbb Q)`$. At $`d = 11`$, $`y_{-m} = (S_+(7m)/2) \cdot (4, 5)`$: the Heegner point is one weighted count times $`(4, 5)`$.

- [Gross, Kohnen and Zagier](https://doi.org/10.1007/BF01458081) (Theorem C) show that, at $`(m, 2N) = 1`$, the $`y_{-m}`$ are the coefficients of a Jacobi form of index $`N`$ times one point. (191) gives those coefficients as the weighted counts, so the sign of $`S_+(7m)`$ is the side of $`y_{-m}`$. The squares are (190), by Gross and Zagier.
- (191) holds at $`4 \mid m`$ as well, outside Theorem C, and at $`m`$ that are not fundamental, where the forms that are not primitive are needed. The point lies in $`\mathbb Z P`$, with no torsion, and $`-\beta`$ gives the same point.
- At $`(-m/d) = -1`$ there is no Heegner point on $`X_0(d^2)`$. [Kohen and Sirolli](https://arxiv.org/abs/1905.05048) encode the points of non-split Cartan curves there in a Jacobi form of weight 6.
- [inert_heegner.py](../laws/inert_heegner.py) checks (191) at 226, 141, 145, 148 and 150 values of $`m`$ at $`d = 11`$, 19, 43, 67 and 163, to $`m = 1000`$ at $`d = 11`$ and 600 elsewhere, 311 of them not fundamental. No source found gives the Heegner points of these curves as counts.

## CM points of the non-split Cartan curve

Where $`(-m/11) = -1`$, 11 is inert in $`\mathbb Q(\sqrt{-m})`$ and $`X_0(121)`$ has no Heegner point. The CM points live instead on $`X_{\mathrm{ns}}^+(11)`$, the modular curve of the normalizer of a non-split Cartan subgroup, which is $`E`$ itself: $`Y^2 + 11Y = X^3 + 11X^2 + 33X`$, with $`E(\mathbb Q) = \mathbb Z \cdot (0, 0)`$. Take Halberstadt's isomorphism, which puts the five cusps at the zeros of $`Y - 11/X`$, and its $`j`$-map $`h(X, Y)/(XY - 11)^{11}`$ as given by [Schoof and Tzanakis](https://arxiv.org/abs/1107.2776). For $`-n`$ with 11 inert, let $`T_{-n}`$ be the sum of the conjugates of the point above $`j(\mathcal O_{-n})`$ that is rational over $`\mathbb Q(j(\mathcal O_{-n}))`$. Then for every $`m \equiv 0, 3 \pmod 4`$ with $`(-m/11) = -1`$:

```math
\text{(192)}\quad \sum_{f^2 \mid m} \frac{T_{-m/f^2}}{u_{-m/f^2}} = g_-(m) \cdot (0, 0) = \frac{S_-(7m)}{2} \cdot (0, 0)
```

with $`u`$ as in (191).

- At class number 1 these are the seven integral points of Schoof and Tzanakis: $`(-11/4, -33/8)`$, $`(-2, -5)`$, $`\infty`$, $`(0, -11)`$, $`(-2, -6)`$, $`(0, 0)`$ and $`(-6, -2)`$ at $`-3`$, $`-4`$, $`-12`$, $`-16`$, $`-27`$, $`-67`$ and $`-163`$. They are 3, 2, 0, $`-1`$, $`-2`$, 1 and 4 times $`(0, 0)`$, and (192) gives $`g_-(163) = 4`$.
- [Kohen and Sirolli](https://arxiv.org/abs/1905.05048) prove a Gross–Kohnen–Zagier theorem for these points, with a Jacobi form of lattice index. (192) identifies it with the classical form $`g_-`$ of Kohnen's plus space. Their table for the curve of conductor $`17^2`$ gives $`m(D) = -g_-(\lvert D \rvert)`$ at all 48 $`D`$, with $`g_-`$ of level $`4 \cdot 17^2`$ supported on $`(D/17) = -1`$.
- With (191), the two classes of (190) carry the Heegner points of $`X_0(121)`$ and the CM points of $`X_{\mathrm{ns}}^+(11)`$, each as one weighted count times a generator.
- [inert_cartan.py](../laws/inert_cartan.py) checks (192) at all 92 $`m \le 400`$, 36 of them not fundamental, zero at 15. With $`x`$ for $`\mu`$ it holds at 15 of 92, and from the primitive orders alone at 5 of the 36 not fundamental. No source found gives (192). At $`d \ge 19`$, $`X_{\mathrm{ns}}^+(d)`$ has genus above 1, and the check would need its map to $`E`$.

## Hopkins's sum

In the setting of [(53)](cm.md), let $`t`$ be odd with $`t^2 \equiv -d \pmod{4p}`$, $`\tau = (-t + \sqrt{-d})/(2p)`$, and $`\theta_Q(\tau)`$ the terms of Hopkins's sum, as in [(213)](sqrt-7.md). Then $`|\sum_Q \theta_Q(\tau)| = p^{1/4} |\eta(z_d)|^2\, U(p)`$, and each $`|\theta_Q(\tau)|`$ is an even multiple of $`p^{1/4} |\eta(z_d)|^2`$. For $`Q = [a, b, c]`$:

```math
\text{(214)}\quad \theta_Q(\tau) = 0 \iff \text{there are } u, v \in \mathcal O_K^2 \text{ with } |u|^2 = 2c,\ |v|^2 = 2a,\ u_1 \bar v_1 + u_2 \bar v_2 = -b
```

- Such $`u, v`$ exist exactly when the lattice $`\Lambda_Q`$ of (213) is $`\mathcal O_K^2`$ as a hermitian lattice. Its theta characteristic is then $`q \oplus q`$ with $`q(z) = N(z) \bmod 2`$ on $`\mathcal O_K/2 = \mathbb F_4`$. That is 1 at every $`z \ne 0`$, so $`q`$ is odd, and the theta constant vanishes, which proves $`\Leftarrow`$. At $`d = 7`$, $`\mathcal O_K/2 = \mathbb F_2^2`$ and $`q`$ is even. There every class has such $`u, v`$, no term vanishes, and (213) gives each one.
- For $`\Rightarrow`$: $`\theta_Q(\tau)`$ is the genus 2 theta constant at $`\Omega_Q = \tau M_Q`$. If it vanishes, so does Igusa's $`\chi_{10}`$, the product of the squares of the ten even theta constants. By [Malmendier and Shaska, Prop. 2.2](https://arxiv.org/abs/1607.08294), after Gritsenko and Nikulin, the surface is then a product of elliptic curves: $`\Lambda_Q = L_1 \perp L_2`$, each $`L_i`$ in a complex line of $`\mathbb C^2`$. $`\mathcal O_K`$ acts by scalars, so it keeps each line and each $`L_i = \Lambda_Q \cap (L_i \otimes \mathbb R)`$. So $`L_i = \mathcal O_K u_i`$, as $`K`$ has class number 1, and $`h(u_i, u_i) = 1`$, as the polarization is unimodular on $`L_i`$. So $`\Lambda_Q \cong \mathcal O_K^2`$, and (214) is proved.
- These are the zeros of Hopkins's Table 2 at $`d = 11`$, which she lists without a reason. With the even values, which are checked only, they give the evenness of $`U(p)`$ at $`d \ne 7`$ noted under (53).
- [hopkins_zero.py](../laws/hopkins_zero.py) checks the equivalence at every class at the primes below 3,000: 1,695, 1,872, 1,802, 1,888 and 1,810 classes at $`d = 11`$, 19, 43, 67 and 163, of which 1,023, 627, 251, 178 and 56 vanish. The even values and the sum hold at every class and prime. Without the factor 2, the pairs find 216, 92, 16, 16 and 6 of the zeros.

Let $`Z(p)`$ be the number of classes $`Q`$ with such $`u, v`$: the terms that vanish where 2 is inert, and every class at $`d = 7`$. Then

```math
\text{(215)}\quad Z(p) = \tfrac14\, \#\{(y, w, z) \in \mathbb Z^3 : 4y^2 + 4yw + (d+1)w^2 + dz^2 = p\}
```

- The form is Gross's ternary lattice of the maximal order $`\mathbb Z\langle 1, i, (1+j)/2, (i+k)/2\rangle`$ of the quaternion algebra $`(-1, -d)`$, ramified at $`d`$ and $`\infty`$. Its norm form, $`x^2 + xz + c_0 z^2 + y^2 + yw + c_0 w^2`$ with $`c_0 = (d+1)/4`$, is the hermitian form of $`\mathcal O_K^2`$. Hopkins's Theorems 3.2 and 3.3 put $`h_R(-p)/2`$ classes over each maximal order $`R`$ of this algebra, and Gross counts $`h_R`$ by such lattices. Her order at $`z`$ is the endomorphisms $`M`$ with Rosati adjoint $`M^\iota`$. At $`\Lambda_Q \cong \mathcal O_K^2`$ that is $`\{[\begin{smallmatrix} a & b \\ -\bar b & \bar a \end{smallmatrix}]\} = \mathcal O_K + \mathcal O_K i`$, whose Gross lattice $`dw^2 + 4N(z)`$ is the form of (215). So (215) is (214) with her count; the factor 4 between vectors and classes is checked, not proved.
- Each modulus depends only on the class of $`\Lambda_Q`$. $`|\theta(\Omega)| (\det \mathrm{Im}\, \Omega)^{1/4}`$ is invariant under the matrices of $`\mathrm{Sp}_4(\mathbb Z)`$ that fix the characteristic, and the isometries of $`\Lambda_Q`$ fix $`q`$. As $`\det \mathrm{Im}(\tau M_Q) = d/(4p)`$, $`c = |\theta_Q(\tau)|/(p^{1/4} |\eta(z_d)|^2)`$ is a constant of the class of $`\Lambda_Q`$. This is Hopkins's $`\Theta_{[R]}`$ of her Corollary 3.9, an integer in her tables, and at $`d = 7`$ it gives the modulus in (213) at every class with $`u, v`$.
- The classes of $`\Lambda_Q`$ are as many as the types of maximal orders of $`(-1, -d)`$, and their shares fit the masses: $`1/2`$ at the order above, 1 at the other $`j`$ in $`\mathbb F_d`$ ($`1/3`$ at $`j = 0`$ for $`d = 11`$), and 2 at a pair of conjugate $`j`$. Her Table 2 gives 0 and 2 at $`d = 11`$. [Pacetti](https://arxiv.org/abs/math/0309023), in the same setting and before her, lists them class by class at $`d = 11`$ and 163 (§5), and his Theorem 62 makes them, up to sign, the coordinates of the eigenvector of the Brandt matrices of level $`d^2`$ for the CM form. The table follows from his. (218) identifies them with (204).

| $`d`$ | The order above | The other $`j`$ in $`\mathbb F_d`$ | The pairs of conjugate $`j`$ |
|---|---|---|---|
| 11 | 0 | 2 | |
| 19 | 0 | 2 | |
| 43 | 0 | 4 | 2 |
| 67 | 0 | 6 | 2, 4 |
| 163 | 0 | 20 | 2, 4, 8, 10, 12, 14 |

- [hopkins_gross.py](../laws/hopkins_gross.py) checks (215) at every prime below 3,000 at the six fields: 108, 109, 108, 108, 112 and 102 primes at $`d = 7`$, 11, 19, 43, 67 and 163. Without the parity, $`2y`$ in place of $`2y + w`$, it holds at 0, 5, 17, 31, 39 and 61 of them. It labels each $`\Lambda_Q`$ by its number of vectors of each norm up to 16. Then $`c`$ is one value at each of the 20 labels, and the theta constant at the characteristic $`(1, 0, 0, 0)`$, the control, at 1.
- Gross (Heights and the special values of $`L`$-series, 1987) counts optimal embeddings by these ternary lattices. Pacetti and Hopkins tie the orders to the sum, and their tables show the zeros at the order above without a count. (215) adds the count.

Write $`c_2`$ for $`c`$ at the lattice of minimum 2: 2, 2, 4, 6 and 20 at $`d = 11`$, 19, 43, 67 and 163. Then

```math
\text{(216)}\quad U(p) \equiv \begin{cases} 0 & p = x^2 + dy^2 \\ c_2 & \text{otherwise} \end{cases} \pmod 4
```

- So $`4 \mid U(p)`$ at every prime for $`d = 43`$ and 163, and for $`d = 11`$, 19 and 67 exactly where $`p = x^2 + dy^2`$. This is the note under (53), made exact.
- $`\theta_{[a,-b,c]} = \theta_{[a,b,c]}`$, so Hopkins's sum is $`\theta_{Q_0}(\tau)`$ plus twice a sum over the pairs $`Q, Q^{-1}`$. By her Theorem 3.6 the terms are $`\pm\Theta_{[R]}`$ times one number, and every $`\Theta_{[R]} = c`$ is even. So $`U(p) \equiv c(\Lambda_{Q_0}) \pmod 4`$.
- $`\Lambda_{Q_0}`$ has $`e_2`$, of norm $`2a = 2`$. A lattice with a vector $`v`$ of norm 2 contains $`\mathcal O_K v \perp \mathcal O_K v'`$ with index 4, glued by $`\alpha \in \mathbb F_4^\times`$. $`\alpha = 1`$ gives $`\mathcal O_K^2`$, and the other two, swapped by $`v \leftrightarrow v'`$, give one lattice, that of minimum 2.
- In $`\mathcal O_K^2`$ a vector of norm 2 is $`(\pm 1, \pm 1)`$. With $`v = (1, 1)`$, $`u = (u_1, -1 - u_1)`$ needs $`2N(u_1) + \mathrm{Tr}\, u_1 = (p-1)/2`$, that is $`(2x + y + 1)^2 + dy^2 = p`$ for $`u_1 = x + y\omega`$. So $`\Lambda_{Q_0} \cong \mathcal O_K^2`$ exactly when $`p = x^2 + dy^2`$, and (216) is proved, given Hopkins's Theorem 3.6 and the 20 values of $`c`$, which are computed.
- At $`d = 11`$ and 19 every nonzero $`c`$ is 2, and the same pairing gives $`U(p) \equiv \pm(2h(-p) - r(p)/2) \pmod 8`$, with $`r(p)`$ the count of (215).
- [hopkins_mod4.py](../laws/hopkins_mod4.py) checks (216) from the $`L`$-values of [heegner.py](../laws/heegner.py), not from the theta series, at every prime below 30,000: 817, 819, 811, 808 and 821 primes, of which 275, 272, 273, 265 and 275 have the form $`x^2 + dy^2`$. With the norm form of the order of conductor 3 in its place, the control, it holds at 410, 482 and 472 of them at $`d = 11`$, 19 and 67. The law mod 8 holds at all 817 and 819, and without the count at 542 and 547.
- Hopkins's Table 2 shows (216) at $`d = 11`$ below 250, without remark. No source found gives (216).

The values of $`c`$ are those of (204). Each class of $`\Lambda_Q`$ is $`\mathrm{Hom}(E, E_j)`$, with the degree as its norm, for $`E: y^2 = x^3 - x`$ over $`\mathbb F_{d^2}`$ and a supersingular $`j`$. Then

```math
\text{(218)}\quad c(\Lambda_Q) = \varphi_d(j)
```

- $`\varphi_d`$ is the function of [(204)](pairs.md#supersingular-curves) on the supersingular $`j`$ mod $`d`$, found there from the theta sums $`e_g`$ of (202) at the $`p`$-isogenies of $`j = 1728`$. So one function gives both the $`|e_g|`$ there and the moduli of Hopkins's terms here, at the Gross points of discriminant $`-p`$. (218) gives $`\varphi_d(j)`$ an analytic form: the theta constant of $`\mathrm{Hom}(E, E_j)`$ at its characteristic $`q`$, normalized as $`c`$.
- The order of $`i`$ is $`\mathrm{End}(E)`$, so $`j = 1728`$ there, where both vanish. The other $`j`$ in $`\mathbb F_d`$ is the lattice of minimum 2 of (216), where both take their largest value $`M`$. So (205) and (216) are one statement: the principal object of each lands at 1728 exactly when $`p = x^2 + dy^2`$.
- [hopkins_phi.py](../laws/hopkins_phi.py) matches each label of $`\Lambda_Q`$ to its $`j`$ at the primes below 3,000. At each prime $`n \le 37`$ other than $`d`$, its number of vectors of norm $`n`$ must be $`|\mathrm{Aut}(E_j)|`$ times the multiplicity of $`j`$ as a root of $`\Phi_n(1728, Y)`$ mod $`d`$. One Frobenius orbit fits each of the 2, 2, 3, 4 and 8 labels, and $`c = \varphi_d`$ there at all 19. With the other $`j`$ in $`\mathbb F_d`$ as the base, the control, none fits. At $`n \le 13`$ the orbits of 8 and 10 at $`d = 163`$ agree, and the primes to 37 separate them.
- (218) is checked, not proved: the labels are matched to $`j`$ by these counts, as Deuring's correspondence predicts. Pacetti's Theorem 62 gives the moduli as twice the Brandt eigenvector of level $`d^2`$: 0, 10, 1, 5, 7, 6, 2 and 4 up to sign at $`d = 163`$. So (218) makes $`\varphi_d`$ of (204) that eigenvector, doubled. No source found ties the eigenvector to the sums $`e_g`$ of (202).

Let $`s = -t`$, so that $`s \equiv \sqrt{-d} \bmod \mathfrak p`$, and $`\pi_{\mathfrak p} = u + v\omega`$ the generator of $`\mathfrak p`$ of trace $`a_p`$. Where $`p \ne x^2 + dy^2`$, $`v`$ is odd and $`\theta_{Q_0}(\tau) \ne 0`$. With $`U^\varepsilon = c(\Lambda_{Q_0}) \sum_Q \theta_Q(\tau)/\theta_{Q_0}(\tau) = \pm U(p)`$, as in (217), and $`k`$ and $`e_k`$ as in (53):

```math
\text{(223)}\quad U^\varepsilon \equiv -(-1)^{(h-1)/2} \Bigl(\frac{2}{v}\Bigr) \Bigl(\frac{2}{p}\Bigr)^{[u \text{ even}]} s^{-k/2}\, e_k \pmod{\mathfrak p}, \qquad h = h(-p)
```

- $`(2/v)`$ is the Kronecker symbol, 1 at $`v \equiv \pm 1`$ and −1 at $`v \equiv \pm 3 \pmod 8`$, and $`[u \text{ even}]`$ is 1 or 0. With $`e_k \equiv (-1)^{(p-3)/4} h^*(-p) E_k(c_4, c_6)`$ from (53), it reads $`U^\varepsilon \equiv -(-1)^{(p-3)/4} (2/v) (2/p)^{[u \text{ even}]}\, h(-p)\, s^{-k/2} E_k(c_4, c_6)`$, with the class number unsigned.
- At $`d = 7`$, (52) and (217) give $`U^\varepsilon = h^\varepsilon \equiv (-1)^{(h-1)/2} (\lambda/\mathfrak p)\, s^{-k/2} e_k`$, the same shape with $`(\lambda/\mathfrak p)`$, also a function of $`\pi_{\mathfrak p} \bmod 8`$, in place of $`-(2/v)(2/p)^{[u \text{ even}]}`$.
- So the sign of the sum against $`e_k`$, which (217) leaves open where 2 is inert, depends only on $`\pi_{\mathfrak p} \bmod 8`$ and $`h(-p) \bmod 4`$. The $`(\lambda/\mathfrak p)`$ of (52) drops out. No product of two Kronecker symbols of linear forms in $`u`$ and $`v`$ gives the factor $`(2/v)(2/p)^{[u \text{ even}]}`$.
- The line of (217) where 2 is inert, $`U^\varepsilon \equiv \sum_Q c_Q \pmod 8`$, fixes the sign of $`U^\varepsilon`$ where $`U(p) \equiv 2 \pmod 4`$. There (223) gives the sign of $`U(p)`$ against $`e_k`$, which (53) leaves open. Where $`4 \mid U(p)`$ the sign of $`U^\varepsilon`$ is open.
- (223) came from the classes of $`\pi_{\mathfrak p} \bmod 8`$ at the primes below 3,000. The sign against $`(\lambda/\mathfrak p)\, s^{-k/2} e_k`$, the form of (52), took both values in nearly every class. Times $`(-1)^{(h-1)/2} (\lambda/\mathfrak p)`$ it took one value in each class at four fields, and at $`d = 43`$ every exception was a zero of $`L(\varphi, 1)`$. It then held at all 3,131 nonzero primes from 3,000 to 40,000, which the fit never saw.
- No source found gives (223). [Pacetti](https://arxiv.org/abs/math/0309023) writes that it is not clear how to fix the signs of the terms a priori. (223) fixes the sign of their sum mod $`\mathfrak p`$, not of each term.
- [hopkins_inert_sign.py](../laws/hopkins_inert_sign.py) checks (223) at every prime below 40,000 with $`\theta_{Q_0} \ne 0`$: 702, 699, 706, 703 and 708 primes at $`d = 11`$, 19, 43, 67 and 163, 29 of them zeros. $`\theta_{Q_0} = 0`$ exactly where $`v`$ is even, at 1,755 more. Without $`(2/p)^{[u \text{ even}]}`$, the control, it holds at 2,377 of the 3,153 held-out primes, and without $`(-1)^{(h-1)/2}`$ at 1,625.

## Discriminant −dp

Hopkins's sum needs $`p \equiv 3 \pmod 4`$. At $`p \equiv 1 \pmod 4`$ the classes of discriminant $`-dp`$ take its place, at a Heegner point of level $`dp`$. In the setting of [(58)](cm.md), with $`d = 7`$, 11, 19, 43, 67 or 163, let $`p \equiv 1 \pmod 4`$ be split in $`K`$, $`s \equiv \sqrt{-d} \bmod \mathfrak p`$ and $`\varphi = \psi\, (\cdot/\mathfrak p)`$. Let $`b`$ be odd with $`b \equiv s \pmod p`$ and $`b^2 \equiv -d \pmod{4dp}`$, $`\tau = (-b + \sqrt{-d})/(2dp)`$, and $`\theta_Q(\tau) = \sum_{x, y} e^{2\pi i \tau Q(x, y)}`$ over the classes $`Q`$ of discriminant $`-dp`$. Then

```math
\text{(219)}\quad L(\varphi, 1) = \frac{\pi}{\sqrt{dp}}\; \overline{\sum_Q \theta_Q(\tau)}, \qquad |\theta_Q(\tau)| = c(\Lambda_Q)\, (dp)^{1/4}\, |\eta(z_d)|^2
```

with $`c`$ of (215) on the class of $`\Lambda_Q = \mathbb Z^2 + \tau M_Q \mathbb Z^2`$, and the ratios of the terms real. So $`W(p)`$ of (58) is $`|\sum_Q \pm c(\Lambda_Q)|`$, and $`\theta_Q(\tau) = 0`$ exactly where $`\Lambda_Q \cong \mathcal O_K^2`$.

- The first equation is Hecke's. As $`d \mid b`$, $`\omega_b = (-b + \sqrt{-d})/2`$ lies in $`\sqrt{-d}\, \mathfrak p`$, so on $`\beta = n + m\omega_b`$ the character of $`\varphi`$ mod $`\sqrt{-d}\, \mathfrak p`$ is $`\chi_{-dp}(n)`$. Then $`2\bar L(\varphi, 1) = \sum' \chi_{-dp}(n)/(n + m\omega_b)`$ is Hecke's weight 1 Eisenstein series of $`\chi_{-dp}`$ at $`\tau`$, which is $`(2\pi/\sqrt{dp}) \sum_Q \theta_Q`$. This proves it, phase included, by the route of Pacetti and Hopkins at a prime of norm $`\equiv 3 \pmod 4`$.
- $`\Lambda_Q`$ is again a unimodular hermitian $`\mathcal O_K`$-lattice, and mod 2 its trace form is $`x' \cdot x''`$ at every class checked. So the proofs of (214) and of the modulus in (215) apply: $`c`$ is a constant of the class of $`\Lambda_Q`$, and it vanishes exactly at $`\mathcal O_K^2`$. The classes are those of (215), with its values, and so (218) holds here too.
- Hopkins and Pacetti both need the prime to have norm $`\equiv 3 \pmod 4`$. No source found gives (219).

At the inert $`d`$ the zeros are counted by the ternary form of (215), now at $`dp`$ and with $`\tfrac12`$ for $`\tfrac14`$:

```math
\text{(225)}\quad \#\{Q : \theta_Q(\tau) = 0\} = \tfrac12\, \#\{(y, w, z) \in \mathbb Z^3 : 4y^2 + 4yw + (d+1)w^2 + dz^2 = dp\} = \tfrac12\, \#\{(x, w, z) \in \mathbb Z^3 : w^2 + z^2 + dx^2 = p,\ w \equiv x \ (\mathrm{mod}\ 2)\}
```

- For the second form, $`d \mid 2y + w`$; put $`2y + w = dx`$.
- The factor fits Gross's count with one orientation at $`d`$, which ramifies in $`\mathbb Q(\sqrt{-dp})`$, in place of the two at $`-p`$, where $`d`$ is inert and Hopkins puts $`h_R(-p)/2`$ classes over each order $`R`$. Her theorems are at $`-p`$ only, so (225) is checked, not proved.
- (225) came from (215): the count with $`\tfrac14`$ failed, and with $`\tfrac12`$ it held at all 228 primes below 1,200. No source found gives it.
- [hopkins_dp.py](../laws/hopkins_dp.py) checks (225) at every prime below 3,000: 99, 103, 99, 109 and 98 primes at $`d = 11`$, 19, 43, 67 and 163. With the $`\tfrac14`$ of (215), the control, it holds at none.

Let $`A = [d, d, (d+p)/4]`$, the class of order 2 over $`d`$, and $`\chi(Q) = (n/d)`$ for $`n`$ prime to $`d`$ represented by $`Q`$, the genus character. Then

```math
\text{(220)}\quad \theta_{QA}(\tau) = \varepsilon\, \chi(Q)\, \theta_Q(\tau), \qquad \varepsilon = +1 \iff \begin{cases} 8 \mid h(-dp) & d = 7 \\ 8 \nmid h(-dp) & d \text{ inert} \end{cases}
```

- So each genus is a sum of pairs $`Q, QA`$ that cancel or agree. The genus with $`\chi = -\varepsilon`$ sums to 0, and the sum is twice a sum over the other genus mod $`A`$.
- By Rédei, $`4 \mid h(-dp)`$, as $`(-d/p) = (p/d) = 1`$. At $`d = 7`$ each term is $`\pm\theta_{Q_0}`$, $`Q`$ and $`Q^{-1}`$ agree, and only $`Q_0`$ and $`A`$ are their own inverses. So $`W^\varepsilon = \sum_Q \theta_Q/\theta_{Q_0} \equiv h - 1 + \varepsilon \pmod 4`$: $`W(p)`$ is even, and $`v_2(W) = 1`$ exactly where $`8 \nmid h(-7p)`$. The bullet under (58) puts $`v_2(W) = 1`$ exactly where $`\pi_{\mathfrak p} \equiv -1 \pmod 4`$, so the two agree.
- At the inert $`d`$ every $`c`$ is even, so $`4 \mid W(p)`$: the bound of (58) at $`d = 11`$, 19 and 67.
- (220) is checked only. No source found gives it.

At $`d = 7`$ every $`c`$ is 1. With $`\lambda = (1 + s)/2`$, the prime over 2, and $`P_a = a\omega/\sqrt{-7}`$ over the squares $`a`$ mod 7, as in (58):

```math
\text{(221)}\quad \sum_Q \theta_Q(\tau) = W^\varepsilon\, \theta_{Q_0}(\tau), \qquad W^\varepsilon \equiv -\Bigl(\frac{\lambda}{\mathfrak p}\Bigr)\, s^{(p-5)/4} \cdot 2 \sum_a \wp^{((p-3)/2)}(P_a) \pmod{\mathfrak p}
```

- $`W^\varepsilon = \pm W(p)`$, and this is the sign that (58) leaves open. Squared it is (58), as $`((p-1)/2)!^2 \equiv -1`$. It has the shape of (52) with (217) at $`p \equiv 3 \pmod 4`$, with $`(\lambda/\mathfrak p)`$ again carrying the prime over 2.
- Without the factorial of (58) the square root of $`-1`$ drops out. No product of quartic symbols of $`s`$, $`\lambda`$ and small primes gives it, nor the unit of $`\mathbb Q(\sqrt p)`$.
- The rule came from a search over products of up to three bits at the 50 primes below 1,500. It then held at all 130 primes from 1,500 to 6,000, which the search never saw.
- At $`d = 11`$ and 19 the same ratio is $`\pm 1`$ at every prime below 2,500. No product of up to three bits from $`h`$, $`W`$, $`c(\Lambda_{Q_0})`$, $`p`$, $`(2/p)`$, $`(3/p)`$, $`(-d/p)_4`$ and the symbols of $`1 \pm s`$, $`2 + s`$, $`r`$ and $`r - 1`$ gives its sign above 70%, as for (53). (224) below gives it from $`\pi_{\mathfrak p} \bmod 8`$.

Where $`8 \mid h(-7p)`$, let $`B`$ be a class with $`B^2 = A`$, one of the two classes of order 4, which share their term. Then

```math
\text{(222)}\quad \theta_B(\tau) = (-1)^{h/8} \Bigl(\frac{\lambda}{\mathfrak p}\Bigr) \Bigl(\frac{s}{\mathfrak p}\Bigr)_4\, \theta_{Q_0}(\tau), \qquad h = h(-7p)
```

- The $`\varepsilon`$ of (220) is $`(s/\mathfrak p)`$ at $`d = 7`$, as $`8 \mid h(-7p)`$ exactly where $`(-7/p)_4 = 1`$, a case of the quartic criteria for the 8-rank of [Lu](https://arxiv.org/abs/1312.1237).
- Where $`8 \mid h`$, the sum lives on the principal genus mod $`A`$, where the classes fixed by inversion are those of $`Q_0`$ and $`B`$. So $`W^\varepsilon/2`$ is $`1 + \theta_B/\theta_{Q_0}`$ plus twice a sum over $`h/8 - 1`$ pairs, and $`v_2(W) = 2`$ exactly where $`(\lambda/\mathfrak p)(s/\mathfrak p)_4 = -1`$.
- So at $`d = 7`$: $`v_2(W) = 1`$ where $`(s/\mathfrak p) = -1`$, $`v_2(W) = 2`$ where $`(s/\mathfrak p) = 1`$ and $`(\lambda/\mathfrak p)(s/\mathfrak p)_4 = -1`$, and $`v_2(W) \ge 3`$ otherwise. No class of $`\pi_{\mathfrak p}`$ mod 32 decides the second level under (58).
- The same pairing at $`d = 11`$, 19 and 67 gives $`v_2(W) = 2`$ exactly where $`8 \nmid h(-dp)`$ and $`p \ne x^2 + dy^2`$. There the sum lives on the principal genus, its only fixed class is $`Q_0`$, and $`c(\Lambda_{Q_0}) = c_2 \equiv 2 \pmod 4`$ unless $`p = x^2 + dy^2`$, as in (216). Where $`8 \mid h`$ the other genus carries the sum, with no fixed class. This is the rule under (58) through $`\pi_{\mathfrak p}`$, proved given (220).
- The class of order 8 does not continue (222): no product of up to four of these symbols gives its sign above 63% at the 92 primes below 12,000 with $`16 \mid h`$.
- (222) came from a search over products of up to three bits at the 49 primes below 3,000 with $`8 \mid h`$. It then held at all 85 from 3,000 to 9,000. No source found gives it.
- [hopkins_dp.py](../laws/hopkins_dp.py) checks (219) and (220) at every class at the primes below 3,000, and below 9,000 at $`d = 7`$: 270, 99, 103, 99, 109 and 98 primes, 93,608 classes, of which 10,672 vanish, all at $`\mathcal O_K^2`$. At the Heegner point of level $`p`$, the control, the sum matches $`L(\varphi, 1)`$ at none. Without $`\chi`$, (220) holds at about half the classes. (221) holds at all 270 primes, and with $`+(\lambda/\mathfrak p)`$ at the 13 where $`W = 0`$. (222) holds at all 134 with $`8 \mid h`$, and without $`(-1)^{h/8}`$ at 72. No source found gives (221).

At the inert $`d`$, let $`\pi_{\mathfrak p} = u + v\omega`$ be the generator of $`\mathfrak p`$ of trace $`a_p`$ and $`P_a = a\omega/\sqrt{-d}`$ over the squares $`a`$ mod $`d`$. Where $`p \ne x^2 + dy^2`$, $`v`$ is odd and $`\theta_{Q_0}(\tau) \ne 0`$. With $`W^\varepsilon = c(\Lambda_{Q_0}) \sum_Q \theta_Q(\tau)/\theta_{Q_0}(\tau) = \pm W(p)`$:

```math
\text{(224)}\quad W^\varepsilon \equiv \Bigl(\frac{-2}{v}\Bigr) \Bigl(\frac{2}{p}\Bigr)^{[u \text{ even}]} s^{-(p+3)/4} \cdot 2 \sum_a \wp^{((p-3)/2)}(P_a) \pmod{\mathfrak p}
```

- $`(-2/v)`$ is 1 at $`v \equiv 1, 3`$ and −1 at $`v \equiv 5, 7 \pmod 8`$, the $`\chi_{-8}`$ of (55). In this form (221) has $`-(\lambda/\mathfrak p)(s/\mathfrak p)`$ in place of the sign at $`d = 7`$.
- So the sign that (58) leaves open at the inert $`d`$ depends only on $`\pi_{\mathfrak p} \bmod 8`$. No quadratic character of $`(\mathcal O_K/8)^\times`$ or $`(\mathcal O_K/16)^\times`$ gives it. (223) has the same factor $`(2/p)^{[u \text{ even}]}`$, with $`-(2/v)`$ for $`(-2/v)`$ and $`(-1)^{(h-1)/2}`$ for the class number.
- $`W^\varepsilon \equiv \sum_{\chi(Q) = \varepsilon} c(\Lambda_Q) \pmod{16}`$. By (220) the genus with $`\chi = \varepsilon`$ carries the sum in pairs $`Q, QA`$ of equal terms, and inversion pairs these again. Only the pair of $`Q_0`$ is fixed, and only where $`8 \nmid h(-dp)`$. Every $`c`$ is even, so the signs drop out mod 16. This fixes the sign of $`W^\varepsilon`$ where $`v_2(W) = 2`$, at $`d = 11`$, 19 and 67, and there (224) gives (58) with its sign. It is proved given (219) and (220), and it holds at all 968 primes; with $`-W^\varepsilon`$, the control, it holds only where $`8 \mid W`$.
- (224) came from the classes of $`\pi_{\mathfrak p} \bmod 8`$ at the primes below 4,000 at $`d = 11`$ and 19 and below 2,500 at the others, after the bits above gave at most 70%. Each class took one sign. It then held at all 580 nonzero primes beyond, to 12,000 and 8,000. No source found gives it.
- [hopkins_inert_sign.py](../laws/hopkins_inert_sign.py) checks (224) at every prime below 12,000 at $`d = 11`$ and 19 and below 8,000 at the others with $`\theta_{Q_0} \ne 0`$: 232, 231, 168, 168 and 169 primes, 44 of them zeros. With $`(2/v)`$ for $`(-2/v)`$, the control, it holds at 339 of the 608 held-out primes, and without $`(2/p)^{[u \text{ even}]}`$ at 457.

## Two primes

Hopkins's sum also runs over a conductor of two primes. In the setting of (53), let $`p \equiv 3`$ and $`q \equiv 1 \pmod 4`$ be primes split in $`K`$, $`N = pq`$, $`\mathfrak p`$ and $`\mathfrak q`$ primes over them, and $`\varphi((\beta)) = (\beta/\mathfrak p)(\beta/\mathfrak q)\, \beta`$, of conductor $`\mathfrak p \mathfrak q`$, as $`(-1/\mathfrak p \mathfrak q) = -1`$. Let $`t`$ be odd with $`t \equiv \sqrt{-d}`$ mod $`\mathfrak p`$ and mod $`\mathfrak q`$, $`\tau = (-t + \sqrt{-d})/(2N)`$, and $`\theta_Q(\tau)`$ over the classes $`Q`$ of discriminant $`-N`$. Then

```math
\text{(226)}\quad L(\varphi, 1) = \frac{\pi}{\sqrt N}\; \overline{\sum_Q \theta_Q(\tau)}, \qquad |\theta_Q(\tau)| = c(\Lambda_Q)\, N^{1/4}\, |\eta(z_d)|^2
```

with $`c`$ of (215) on the class of $`\Lambda_Q`$, the ratios real, and $`\theta_Q(\tau) = 0`$ exactly where $`\Lambda_Q \cong \mathcal O_K^2`$. Where 2 is inert the zeros are counted by (215) at $`N`$, with its $`\tfrac14`$. So $`U(N) = N^{1/4} |L(\varphi, 1)|/(\pi |\eta(z_d)|^2) = |\sum_Q \pm c(\Lambda_Q)|`$.

- The first equation is Hecke's, as in (219): $`\omega_t = (-t + \sqrt{-d})/2`$ lies in $`\mathfrak p \mathfrak q`$, so on $`n + m\omega_t`$ the character is $`(n/N) = \chi_{-N}(n)`$. The rest is checked, by the route of (219).
- $`d`$ is inert in $`\mathbb Q(\sqrt{-N})`$, as in $`\mathbb Q(\sqrt{-p})`$, so the $`\tfrac14`$ of (215) returns, against the $`\tfrac12`$ of (225).

Let $`A = [p, p, (p+q)/4]`$, the class of order 2, and $`\pi_{\mathfrak p} = u + v\omega`$ a generator of $`\mathfrak p`$, with conjugate $`\bar\pi_{\mathfrak p}`$. Where $`\theta_{Q_0}(\tau) \ne 0`$:

```math
\text{(227)}\quad \theta_A(\tau) = \kappa \Bigl(\frac{\bar\pi_{\mathfrak p}}{\mathfrak q}\Bigr) \frac{c(\Lambda_A)}{c(\Lambda_{Q_0})}\, \theta_{Q_0}(\tau), \qquad \kappa = \begin{cases} -1 & 2 \text{ inert and } p = x^2 + dy^2 \\ 1 & \text{otherwise} \end{cases}
```

- The symbol does not depend on the generator, as $`(-1/\mathfrak q) = 1`$. At $`d = 7`$ every $`c`$ is 1.
- Where 2 is inert, $`c(\Lambda_{Q_0}) = 0`$ exactly where $`\pi_{\mathfrak p}\pi_{\mathfrak q} \equiv \pm 1 \pmod 2`$, $`c(\Lambda_A) = 0`$ exactly where $`\pi_{\mathfrak p}\bar\pi_{\mathfrak q} \equiv \pm 1 \pmod 2`$, and each is $`c_2`$ otherwise. This is the criterion of (216) for the two ideals $`\mathfrak p \mathfrak q`$ and $`\mathfrak p \bar{\mathfrak q}`$ of norm $`N`$: each vanishes where its ideal has a generator $`x + y\sqrt{-d}`$.
- Inversion fixes only $`Q_0`$ and $`A`$. Where 2 is inert every $`c`$ is even, so $`U(N) \equiv c(\Lambda_{Q_0}) + c(\Lambda_A) \pmod 4`$. At $`d = 11`$, 19 and 67, $`U(N) \equiv 2 \pmod 4`$ exactly where neither $`p`$ nor $`q`$ is $`x^2 + dy^2`$: the condition of (216) at each prime. At $`d = 43`$ and 163, $`4 \mid U(N)`$.
- At $`d = 7`$, $`U^\varepsilon \equiv h(-N) - 1 + (\bar\pi_{\mathfrak p}/\mathfrak q) \pmod 4`$. By Rédei, $`4 \mid h(-N)`$ exactly where $`(p/q) = 1`$, and $`(p/q) = (\pi_{\mathfrak p}/\mathfrak q)(\bar\pi_{\mathfrak p}/\mathfrak q)`$. So $`U(N)`$ is even, and $`4 \mid U(N)`$ exactly where $`(\pi_{\mathfrak p}/\mathfrak q) = 1`$, against $`H(p)`$ odd in (52).
- (227) came from a search over the residue symbols of each prime at the other at the 81 cases below 8,000 at $`d = 7`$, and over the 2-adic bits of the generators where 2 is inert. It then held at all 2,058 cases from 8,000 to 60,000. No source found gives (226) or (227); Hopkins and Pacetti take a prime conductor.
- [hopkins_composite.py](../laws/hopkins_composite.py) checks (226) and (227) at every $`N`$ below 60,000: 715, 897, 1,296, 1,011, 850 and 360 cases at $`d = 7`$, 11, 19, 43, 67 and 163, and 411,432 classes, with $`L(\varphi, 1)`$ from its Dirichlet series. Without the conjugate, the control, the sum matches $`L`$ at 189 of the 5,129 cases. The zeros with $`\tfrac12`$ for $`\tfrac14`$ match at 113 of 4,414. With $`(\pi_{\mathfrak p}/\mathfrak q)`$ for $`(\bar\pi_{\mathfrak p}/\mathfrak q)`$, (227) holds at 326 of 715 at $`d = 7`$, and with $`\kappa = 1`$ at 621 of 1,610 where 2 is inert.

The sum also satisfies a congruence of the shape of (53). Let $`E`$, $`\Lambda = \Omega\, \mathcal O_K`$ and $`k = (p+1)/2`$ be as in (53), $`\pi_{\mathfrak q}`$ a generator of $`\mathfrak q`$, and $`e_k(\mathfrak q) = \sum'_{\beta \in \mathcal O_K} (\beta/\mathfrak q)\, (\Omega \beta)^{-k}`$ the Eisenstein sum $`e_k`$ twisted at $`\mathfrak q`$. Then

```math
\text{(228)}\quad U(N)^2 \equiv \Bigl(\frac{\pi_{\mathfrak p}}{\mathfrak q}\Bigr) (-d)^{-k/2}\, \pi_{\mathfrak q}^{k}\, e_k(\mathfrak q)^2 \pmod{\mathfrak p}
```

- Without $`\mathfrak q`$ it is (53). Mod $`\mathfrak p`$, $`\varphi`$ agrees with $`\beta \mapsto (\beta/\mathfrak q)\, \beta^k`$, whose Eisenstein sum over $`\Lambda`$ is $`e_k(\mathfrak q)`$.
- At $`P = \Omega/\pi_{\mathfrak q}`$, $`\pi_{\mathfrak q}^k e_k(\mathfrak q) = \sum_{a \bmod q} (a/q)\, \wp^{(k-2)}(aP)/(k-1)!`$. Galois acts on it through the residue symbol at $`\mathfrak q`$, so its square lies in $`K`$. Frobenius at $`\mathfrak p`$ acts on $`E[\mathfrak q]`$ as $`\pi_{\mathfrak p}`$, so mod $`\mathfrak p`$ the sum lies in $`\mathbb F_p`$ exactly where $`(\pi_{\mathfrak p}/\mathfrak q) = 1`$. The symbol in (228) is forced, and the content is the constant, that of (53) times $`\pi_{\mathfrak q}^k`$.
- [hopkins_composite.py](../laws/hopkins_composite.py) reduces $`E`$ mod $`p`$ and takes $`P`$ of order $`q`$ on the line where Frobenius acts as $`\pi_{\mathfrak p} \bmod \mathfrak q`$. It skips the 436 cases where $`\pi_{\mathfrak p} \equiv \pm \bar\pi_{\mathfrak p} \pmod{\mathfrak q}`$, where Frobenius does not tell $`E[\mathfrak q]`$ from $`E[\bar{\mathfrak q}]`$. (228) holds at the other 2,870 cases with $`q \le 400`$ below 60,000, 113 of them with $`U(N) = 0`$, where the sum vanishes too. The constant came from 28 cases at $`d = 11`$ and the symbol from 171 at five fields, all with $`p < 400`$ and $`q \le 53`$. It then held at all 2,558 cases beyond those bounds, 208 at $`d = 163`$. With $`\bar\pi_{\mathfrak q}`$ for $`\pi_{\mathfrak q}`$, the control, it holds at 24 of the 2,757 cases with $`U(N) \ne 0`$.
- No source found gives (228). Pacetti's formula and Hopkins's take a prime conductor.

Mod $`\mathfrak q`$ the weight is odd, as in (58). Let $`k' = (q+1)/2`$ and $`e_{k'}(\mathfrak p) = \sum'_{\beta \in \mathcal O_K} (\beta/\mathfrak p)\, (\Omega\beta)^{-k'}`$. Let $`\pi^*_{\mathfrak p} = u + v z_d`$ be the generator of $`\mathfrak p`$ with $`u \equiv 1 \pmod 4`$ at $`d = 7`$. Where 2 is inert, take $`v \equiv 1 \pmod 4`$, or $`u \equiv 1`$ where $`v`$ is even. Then

```math
\text{(230)}\quad U(N)^2 \equiv (-d)^{(q-1)/4}\, \frac{\pi^*_{\mathfrak p}}{\sqrt{-d}}\, e_{k'}(\mathfrak p)^2 \pmod{\mathfrak q}
```

- (58) reads $`W^2 \equiv -(-d)^{(k-1)/2} S_k^2`$, with the twist at $`\sqrt{-d}`$. Here the twist is at $`\mathfrak p`$, and the constant carries $`\pi^*_{\mathfrak p}/\sqrt{-d}`$. As $`k'`$ is odd, the sign of the generator matters, and $`-1`$ is a square mod $`q`$, so the sign is not forced.
- For the Frobenius generators $`\psi(\mathfrak p)`$ and $`\psi(\mathfrak q)`$, of trace $`a_p`$ and $`a_q`$, $`(\psi(\mathfrak q)/\mathfrak p) = (\psi(\mathfrak p)/\mathfrak q)(\sqrt{-d}/\mathfrak q)`$ at all 5,129 cases of (226). Frobenius at $`\mathfrak q`$ acts on $`E[\mathfrak p]`$ as $`\psi(\mathfrak q)`$, so $`e_{k'}(\mathfrak p)`$ lies in $`\mathbb F_q`$ exactly where $`(\psi(\mathfrak q)/\mathfrak p) = 1`$. This relation makes that consistent with (230).
- The monomial came from 301 cases with $`p < 120`$. Then $`\pi^*_{\mathfrak p}`$ came from the sign at 263 primes below 1,000, with two $`q`$ each, by a search over the 2-adic digits of $`u`$ and $`v`$, $`h(-p) \bmod 4`$ and their products. It then held at all 98 cases at the 53 primes from 1,000 to 1,300.
- [hopkins_composite.py](../laws/hopkins_composite.py) checks (230) at every $`N`$ below 60,000 with $`p \le 400`$, on the $`\mathfrak p`$-torsion of $`E`$ mod $`q`$. It holds at all 3,173 cases, 1,366 of them with $`q \ge 600`$, beyond the fit, and 114 with $`U(N) = 0`$. It skips 202 where $`\pi_{\mathfrak q} \equiv \pm \bar\pi_{\mathfrak q} \pmod{\mathfrak p}`$. With $`\bar\pi^*_{\mathfrak p}`$ for $`\pi^*_{\mathfrak p}`$, the control, it holds at 12 of 3,059, and with $`\psi(\mathfrak p)`$ at 1,628 of 3,053. No source found gives (230).

## Several primes

(227) is the first case of a rule at every product of split primes. Let $`p_1, \dots, p_n`$ be distinct primes split in $`K`$ with $`N = p_1 \cdots p_n \equiv 3 \pmod 4`$, $`\mathfrak p_i`$ a prime over $`p_i`$, $`\mathfrak N = \mathfrak p_1 \cdots \mathfrak p_n`$ and $`\varphi((\beta)) = (\beta/\mathfrak N)\, \beta`$, with $`t`$, $`\tau`$ and $`\theta_Q`$ as in (226) at $`N`$. Each factorization $`N = mn`$ with $`m \equiv 3 \pmod 4`$ gives the class $`A_m = [m, m, (m+n)/4]`$. Let $`\mathfrak m`$ and $`\mathfrak n`$ be the parts of $`\mathfrak N`$ over $`m`$ and $`n`$, and $`\pi_{\mathfrak m}`$ a generator of $`\mathfrak m`$. Where $`\theta_{Q_0}(\tau) \ne 0`$:

```math
\text{(229)}\quad \theta_{A_m}(\tau) = \kappa_m \Bigl(\frac{\bar\pi_{\mathfrak m}}{\mathfrak n}\Bigr) \frac{c(\Lambda_{A_m})}{c(\Lambda_{Q_0})}\, \theta_{Q_0}(\tau), \qquad \kappa_m = \begin{cases} -1 & 2 \text{ inert and } \pi_{\mathfrak m} \equiv 1 \pmod 2 \\ 1 & \text{otherwise} \end{cases}
```

- As $`N \equiv 3 \pmod 4`$, exactly one factor of each factorization is $`3 \bmod 4`$, so each class of order 2 is one $`A_m`$. The symbol does not depend on the generator, as $`(-1/\mathfrak n) = (-1/n) = 1`$.
- At $`n = 2`$, $`m = p`$ and (229) is (227); there $`\pi_{\mathfrak p} \equiv 1 \pmod 2`$ exactly where $`p = x^2 + dy^2`$. At $`d = 7`$ the signs multiply with the classes, at all 497 cases with three primes below 400,000.
- Where 2 is inert, $`c(\Lambda_{A_m}) = 0`$ exactly where $`\bar\pi_{\mathfrak m} \pi_{\mathfrak n} \equiv 1 \pmod 2`$, the criterion of (216) for $`\bar{\mathfrak m} \mathfrak n`$, and it is $`c_2`$ otherwise. Likewise $`c(\Lambda_{Q_0}) = 0`$ exactly where $`\pi_{\mathfrak N} \equiv 1 \pmod 2`$.
- (229) came from three primes below 400,000. The symbol came from $`d = 7`$, by a fit over GF(2) to the residue symbols of each generator and its conjugate at the other primes. Then $`\kappa`$ came from the five other fields, as a function of $`\pi_{\mathfrak m}`$ and $`\pi_{\mathfrak n}`$ mod 2. It then held at all 70,337 classes at three primes from 400,000 to 3,000,000, at all 11,968 at four primes, and at all 485 at five.
- [hopkins_genus.py](../laws/hopkins_genus.py) computes $`\theta_{Q_0}`$ and the classes of order 2 alone. It covers every $`N`$ below 3,000,000 that is a product of at least three split primes with $`N \equiv 3 \pmod 4`$: 59,913 cases with 196,215 classes, 3,906 of them with four primes and 71 with five. With $`(\pi_{\mathfrak m}/\mathfrak n)`$ for $`(\bar\pi_{\mathfrak m}/\mathfrak n)`$, the control, (229) holds at 44,822 of the 90,678 classes with both terms nonzero. With $`\kappa_m = 1`$ it holds at 32,988 of the 72,582 where 2 is inert, and the zero rule with $`\pi_{\mathfrak m} \pi_{\mathfrak n}`$ at 85,741 of 178,119. No source found gives (229).
