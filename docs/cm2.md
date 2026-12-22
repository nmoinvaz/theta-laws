# Every CM curve over Q, continued

Notation is on [notation.md](notation.md), and the setting on [cm.md](cm.md): $`K = \mathbb Q(\sqrt{-d})`$, $`E`$, $`f`$ and $`g`$, $`U(p)`$ of (53) and $`W(p)`$ of (58), and $`L`$, $`\sigma`$, $`\mathfrak P`$ and the spin of (65). What is checked, the controls and the scripts are on [status.md](status.md).

(67)–(71) give the next power of 2 past (52), (58) and (64), at one prime and, at $`d = 7`$, at two. (72)–(76) carry (54), (58) and (64)–(66) to twists by products of primes.

## Products of primes

Let $`\mathfrak n = \mathfrak p_1 \cdots \mathfrak p_k`$, with $`\mathfrak p_i`$ a prime of $`K`$ over $`p_i`$, for distinct primes $`p_i \nmid 2d`$ split in $`K`$. Let $`\lambda_i`$ be the generator of $`\mathfrak p_i`$ with $`(\lambda_i/\sqrt{-d}) = 1`$, which is $`\pi_{\mathfrak p_i}`$ of (58), and $`\pi_{\mathfrak n} = \prod_i \lambda_i`$. With $`(\cdot/\mathfrak n) = \prod_i (\cdot/\mathfrak p_i)`$, where an odd number of the $`p_i`$ are $`\equiv 3 \pmod 4`$, $`\varphi((\beta)) = (\beta/\mathfrak n)\, \beta`$ is a Hecke character of conductor $`\mathfrak n`$. Where an even number are, $`\varphi((\beta)) = (\beta/\sqrt{-d})(\beta/\mathfrak n)\, \beta`$ is one of conductor $`\sqrt{-d}\, \mathfrak n`$. In the two cases let

```math
U(\mathfrak n) = \frac{N(\mathfrak n)^{1/4}\, |L(\varphi, 1)|}{\pi\, |\eta(z_d)|^2}, \qquad W(\mathfrak n) = \frac{(d\, N(\mathfrak n))^{1/4}\, |L(\varphi, 1)|}{\pi\, |\eta(z_d)|^2}
```

At one prime they are $`U(p)`$ and $`W(p)`$. Both are integers at every $`\mathfrak n`$ computed. Let $`n`$ be the number of $`p_i`$ mod which $`f`$ has three roots.

## The next power of 2 at d = 7

At $`d = 7`$, $`z_7 = (1 + \sqrt{-7})/2`$ is a prime over 2, with $`z_7 \bar z_7 = 2`$. Let $`p \equiv 1 \pmod 4`$ split in $`K`$, $`\mathfrak p = (p, z_7 - r)`$ and $`\pi_{\mathfrak p} \equiv 1 \pmod 4`$, so that $`4 \mid W(p)`$ by (58). Then $`(\sqrt{-7}/\mathfrak p) = 1`$, so the quartic symbol $`(\sqrt{-7}/\mathfrak p)_4 \equiv (\sqrt{-7})^{(p-1)/4} \pmod{\mathfrak p}`$ is $`\pm 1`$, and

```math
\text{(67)}\quad W(p) \equiv 4 \pmod 8 \quad \Longleftrightarrow \quad \Bigl(\frac{\sqrt{-7}}{\mathfrak p}\Bigr)_4 = -\Bigl(\frac{z_7}{\mathfrak p}\Bigr)
```

- By (58), $`W(p) \equiv 2 \pmod 4`$ where $`\pi_{\mathfrak p} \equiv -1 \pmod 4`$. (67) settles the next power at the other half. So $`L(\varphi, 1) \ne 0`$ at three quarters of the primes $`p \equiv 1 \pmod 4`$, by two powers mod $`p`$: $`(2r - 1)^{(p-1)/4}`$ and $`r^{(p-1)/2}`$, with $`\sqrt{-7} \equiv 2r - 1`$.
- At $`\bar{\mathfrak p}`$ both sides change by $`(-1/p)_4 = (2/p)`$, so (67) does not depend on the prime over $`p`$.
- Below 300,000: $`\pi_{\mathfrak p} \equiv 1 \pmod 4`$ at 3,223 primes, $`W \equiv 4 \pmod 8`$ at 1,612, and (67) holds at all 3,223. The 172 zeros of $`L(\varphi, 1)`$ all lie where the symbols differ. $`W \equiv 2 \pmod 4`$ at all 3,247 primes with $`\pi_{\mathfrak p} \equiv -1`$.
- Controls: $`(\bar z_7/\mathfrak p)`$ for $`(z_7/\mathfrak p)`$ holds at 1,594 of 3,223, and the quartic symbol alone at 1,598.
- At the other five fields, the quartic symbols of $`\sqrt{-d}`$, $`-1`$ and 2 decide nothing. At $`d = 7`$, no quartic symbol of these with $`p \bmod 16`$ decides the next power.

At $`d = 7`$, with $`\mathfrak n = \mathfrak p\mathfrak q`$ over two primes $`p`$ and $`q`$,

```math
\text{(68)}\quad \begin{aligned}
& U(\mathfrak p\mathfrak q) \equiv 2 \pmod 4 \iff (\lambda_p/\mathfrak q) = -1, \text{ else } 4 \mid U(\mathfrak p\mathfrak q), && p \equiv 3,\ q \equiv 1 \pmod 4 \\
& W(\mathfrak p\mathfrak q) \equiv 4 \pmod 8 \iff (\lambda_p/\mathfrak q) = -1, \text{ where } \pi_{\mathfrak n} \equiv -1 \pmod 4, && p \equiv q \pmod 4 \\
& 8 \mid W(\mathfrak p\mathfrak q) \text{ where } \pi_{\mathfrak n} \equiv 1 \pmod 4, && p \equiv q \equiv 3 \pmod 4 \\
& W(\mathfrak p\mathfrak q) \equiv 4 \pmod 8 \iff \lambda_p \equiv \lambda_q \equiv -1 \pmod 4, \text{ where } \pi_{\mathfrak n} \equiv 1 \pmod 4, && p \equiv q \equiv 1 \pmod 4
\end{aligned}
```

- $`U(p)`$ is odd at $`d = 7`$ by (52). At two primes every value is even, and (68) gives the next power: $`L(\varphi, 1) \ne 0`$ at half the pairs of mixed class and 879 of the 2,436 of one class below 100,000. It takes one Legendre symbol, or the class of $`\lambda_p`$ mod 4.
- In the second line $`(\lambda_p/\mathfrak q) = (\lambda_q/\mathfrak p)`$, so the order of the primes does not matter.
- Below $`pq \lt 100{,}000`$, at both $`\mathfrak p\mathfrak q`$ and $`\mathfrak p\bar{\mathfrak q}`$: mixed class at 2,414 $`\mathfrak n`$, $`U \equiv 2 \pmod 4`$ at 1,236, and the first line at all. At $`p \equiv q \equiv 3`$, $`\pi_{\mathfrak n} \equiv -1`$ at 812, the second line at all, with $`W \equiv 4 \pmod 8`$ at 404, and $`8 \mid W`$ at all 812 with $`\pi_{\mathfrak n} \equiv 1`$. At $`p \equiv q \equiv 1`$, the second line holds at all 402 with $`\pi_{\mathfrak n} \equiv -1`$, and the fourth at all 410 with $`\pi_{\mathfrak n} \equiv 1`$, with $`W \equiv 4 \pmod 8`$ at 278.
- Controls: $`(\lambda_q/\mathfrak p)`$ for $`(\lambda_p/\mathfrak q)`$ in the first line holds at 1,046 of 2,414. The second line where $`\pi_{\mathfrak n} \equiv 1`$ holds at 406 of 812 and 202 of 410.
- At three primes $`v_2(U) \ge 2`$, and the rank of the matrix of $`(\lambda_i/\mathfrak p_j)`$ alone does not decide equality. With $`\tau`$ on its diagonal it does, at any number of primes: that is (83) and (84) on [cm3.md](cm3.md#twists-over-q7).
- (68) came from asking what (52) becomes at two primes. $`(\lambda_p/\mathfrak q)`$ is an entry of a matrix of Legendre symbols, as in Monsky's matrices for the congruent number curves. [Cai, Li and Zhai](https://arxiv.org/abs/1712.01271) and [Zhai](https://arxiv.org/abs/2102.11798) treat twists over $`\mathbb Q`$ by products of primes. No source found gives (67) or (68).

## The next power of 2 at three-root primes

With $`d`$, $`p \equiv 1 \pmod 4`$, $`\mathfrak p`$, $`\pi_{\mathfrak p}`$ and $`W(p)`$ as in (58), let $`f`$ have three roots mod $`p`$. The twist of (58) is bad at $`\sqrt{-d}`$, and the class of $`\varpi`$ that matters is the one mod $`4\sqrt{-d}`$, not mod 4 as in (65).

Let $`F`$ be the cubic field of $`f`$, where $`d = \mathfrak a^2 \mathfrak b`$, and $`\alpha`$ a generator of $`\mathfrak a`$ with conjugates $`\alpha_1, \alpha_2, \alpha_3`$. Its quartic has the roots $`\sum_{i\lt j} \varepsilon_i \varepsilon_j \sqrt{\alpha_i \alpha_j}`$, over the four $`\varepsilon \in \{\pm 1\}^3`$ with $`\varepsilon_1 \varepsilon_2 \varepsilon_3 = 1`$. Up to sign and squares, $`\mathfrak a`$ has two generators, $`\alpha`$ and $`\alpha\upsilon`$ with $`\upsilon`$ the unit of $`F`$. Let $`G_d`$ be the quartic of the one whose discriminant has the lower power of 2. At 43 and 163 both give one field. Reduced,

```math
\begin{aligned}
G_{11} &= x^4 - 2x^3 - 4x^2 - 6x - 2, & G_{19} &= x^4 - x^3 - 2x^2 - 6x - 2, & G_{67} &= x^4 - 2x^3 - 32x^2 - 34x - 46 \\
G_{43} &= x^4 - x^3 - 5x^2 - 35x + 64, & G_{163} &= x^4 - x^3 - 20x^2 + 112x - 170
\end{aligned}
```

$`S_4`$ quartics of discriminant $`-2^4 \cdot 11^3`$, $`-2^2 \cdot 19^3`$, $`-2^4 \cdot 67^3`$, $`-2^2 \cdot 43^3`$ and $`-2^2 \cdot 163^3`$, with cubic resolvent $`F`$ and quadratic subfield $`K`$, as $`g`$ is in (64). Where $`f`$ has three roots mod $`p`$, $`G_d`$ has none or four, and four exactly where $`\mathfrak P`$ splits in $`L(\sqrt{\alpha_1}, \sqrt{\alpha_2})`$.

At $`d = 11, 19, 67`$, $`v_2(W) \ge 3`$ by (58). There is a sign $`\nu'_d(\varpi)`$ that depends only on $`\varpi \bmod 4\sqrt{-d}`$, such that for every generator $`\varpi`$ of $`\mathfrak P`$

```math
\begin{aligned}
&\text{(69)}\quad W(p) \equiv 8 \pmod{16} \iff \Bigl(\frac{\sigma\varpi}{\mathfrak P}\Bigr) = \nu'_d(\varpi), && \pi_{\mathfrak p}^3 \equiv -1 \pmod 4 \\
&\text{(70)}\quad W(p) \equiv 8 \pmod{16} \text{ if } G_d \text{ has no root mod } p, \quad 16 \mid W(p) \text{ if it has four}, && \pi_{\mathfrak p}^3 \equiv 1 \pmod 4
\end{aligned}
```

At $`d = 43`$ and 163, let $`g`$ have four roots mod $`p`$, so that $`16 \mid W(p)`$ by (64). There is a sign $`\mu'_d(\varpi)`$ that depends only on $`\varpi \bmod 4\sqrt{-d}`$, such that for every generator $`\varpi`$ of $`\mathfrak P`$

```math
\text{(71)}\quad 32 \mid W(p) \quad \text{wherever} \quad \begin{cases} (\sigma\varpi/\mathfrak P) = \mu'_d(\varpi), & \pi_{\mathfrak p}^3 \equiv 1 \pmod 4 \\ G_d \text{ has four roots mod } p, & \pi_{\mathfrak p}^3 \equiv -1 \pmod 4 \end{cases}
```

- (69) and (70) settle $`W \bmod 16`$ at every three-root $`p \equiv 1 \pmod 4`$ at 11, 19, 67, as (65) settles $`U \bmod 8`$ at $`p \equiv 3`$. $`L(\varphi, 1) \ne 0`$ at the half where (69) gives $`W \equiv 8 \pmod{16}`$, and at the three quarters where $`G_d`$ has no root. With (58), that shows $`L(\varphi, 1) \ne 0`$ at about 13/24 of the primes $`p \equiv 1 \pmod 4`$, against a third by (58) alone. Open are the primes where $`f`$ has no root and $`\pi_{\mathfrak p}^3 \equiv 1 \pmod 4`$, a third of all, where $`v_2(W) \ge 3`$.
- (70) is a Frobenius class, as (64) is: the roots of a fixed quartic mod $`p`$, with no generator of $`\mathfrak P`$. It is the first such law for the next power of 2 at 11, 19, 67, where (65) and (69) need spins.
- (70) was found as a set of classes mod $`4\sqrt{-d}`$, fitted below 100,000, which held at all eight generators. The classes with $`16 \mid W`$ form a coset of index 4. Its two conditions are the symbols at $`\mathfrak P`$ of generators of two of the three primes of $`L`$ over $`\sqrt{-d}`$. The product of two of these generates a conjugate of $`\mathfrak a`$.
- $`G_d`$ decides nothing else tried: not $`U \bmod 16`$ at $`p \equiv 3 \pmod 4`$ where the spin differs from $`\nu_d`$ or $`\mu_d`$, and not (69)'s family. Where $`G_d`$ has no root in the second line of (71), no spin law mod $`4\sqrt{-d}`$ fits either.
- $`\nu'_d`$ was fitted below 100,000, over all eight generators of each $`\mathfrak P`$, with none against: 128 classes at each $`d`$. From 100,000 to 300,000, (69) holds at all 625, 638 and 668 primes with $`W \ne 0`$ at 11, 19, 67, with $`W \equiv 8 \pmod{16}`$ at 345, 361 and 339. The 78, 47 and 5 zeros all lie where the spin differs from $`\nu'_d`$.
- (70) needs no fit. Below 300,000 it holds at all 1,066, 1,063 and 1,098 primes, where $`G_d`$ has no root at 800, 807 and 832. The 65, 37 and 5 zeros all lie where it has four.
- $`\mu'_d`$ was fitted at the 94 and 82 four-root primes below 100,000 with $`\pi_{\mathfrak p}^3 \equiv 1`$, each with $`W \equiv 16 \pmod{32}`$ forcing it to be minus the spin, with none against. From 100,000 to 300,000 the spin equals $`\mu'_d`$ at 82 primes at each of 43 and 163, and $`32 \mid W`$ at all. Where it differs, $`W \equiv 16 \pmod{32}`$ at 52 of 89 and 50 of 87. Where $`\pi_{\mathfrak p}^3 \equiv -1`$, below 300,000, $`G_d`$ has four roots at 67 and 61 primes, and $`32 \mid W`$ at all. Where it has none, $`W \equiv 16 \pmod{32}`$ at 92 of 195 and 99 of 208.
- Controls, for (69) and the first line of (71): classes mod 4 for mod $`4\sqrt{-d}`$, fitted the same way, have 1,248, 1,056, 1,496, 40 and 64 generators against in the fit. They match at 319, 408 and 332 primes, and give $`32 \mid W`$ at 66 of 82 and 71 of 82. The spin alone matches at 269, 287 and 279, and gives $`32 \mid W`$ at 53 of 89 and 48 of 87.
- Controls, for (70): the other quartic of $`\mathfrak a`$ holds at 655, 669 and 693 primes, and $`G`$ of the next field, 11 → 19 → 67 → 11, at 769, 784 and 806. For the second line of (71): the same line where $`\pi_{\mathfrak p}^3 \equiv 1`$ gives $`32 \mid W`$ at 33 of 54 and 47 of 66.
- (69)–(71) came from asking what (65) and (66) become at $`p \equiv 1 \pmod 4`$. [Nomoto](https://arxiv.org/abs/2207.10380), and [Adachi, Nomoto and Shii](https://arxiv.org/abs/2403.11474), give lower bounds for $`v_2`$ of central values. [Kezuka and Li](https://arxiv.org/abs/2305.08689) prove non-vanishing in the Gross family at inert primes. No source found gives (69)–(71), or ties $`L`$-values to the quartics $`G_d`$.

## Roots and spins at products of primes

With $`\mathfrak n`$, $`n`$, $`U(\mathfrak n)`$ and $`W(\mathfrak n)`$ as above, at $`d = 11, 19, 67`$,

```math
\begin{aligned}
&\text{(72)}\quad v_2(U(\mathfrak n)) \ge 1 + n, \qquad U(\mathfrak n) \equiv 2 \pmod 4 \iff n = 0 \\
&\text{(73)}\quad v_2(W(\mathfrak n)) \ge 2 + n, \qquad W(\mathfrak n) \equiv 4 \pmod 8 \iff n = 0 \text{ and } \pi_{\mathfrak n}^3 \equiv -1 \pmod 4
\end{aligned}
```

At $`d = 43`$ and 163, let $`g`$ of (64) have no root mod exactly one $`p_i`$ and one root mod the others. Then $`U(\mathfrak n) \equiv 4 \pmod 8`$, and $`W(\mathfrak n) \equiv 8 \pmod{16}`$ where $`\pi_{\mathfrak n}^3 \equiv 1 \pmod 4`$. Let $`g`$ instead have no root mod two or more $`p_i`$, or four mod one. Then

```math
\text{(74)}\quad 8 \mid U(\mathfrak n), \qquad 16 \mid W(\mathfrak n)
```

and $`16 \mid W(\mathfrak n)`$ also wherever $`\pi_{\mathfrak n}^3 \equiv -1`$. At every $`\mathfrak n`$, $`4 \mid U`$ and $`8 \mid W`$.

- At one prime these are (54), (58) and (64). At 11, 19, 67 each three-root prime adds a power of 2. At 43 and 163 a second prime where $`g`$ has no root adds one, and a prime where it has one root adds none. So at 11, 19, 67, $`L(\varphi, 1) \ne 0`$ wherever $`f`$ has no root mod any $`p_i`$, with $`\pi_{\mathfrak n}^3 \equiv -1`$ at even $`\mathfrak n`$: at $`(2/3)^k`$ of the odd $`\mathfrak n`$ over $`k`$ primes, and half that of the even.
- Below $`p_1p_2 \lt 100{,}000`$, at both $`\mathfrak p_1\mathfrak p_2`$ and $`\mathfrak p_1\bar{\mathfrak p}_2`$, and $`p_1p_2p_3 \lt 300{,}000`$: (72) at all 3,680, 6,038 and 3,280 $`\mathfrak n`$ at 11, 19, 67, of which 658, 1,744 and 446 are over three primes. $`n = 0`$ at 2,109, 3,435 and 1,882. (73) at all 3,657, 6,063 and 3,287, with $`W \equiv 4 \pmod 8`$ at 1,052, 1,738 and 973.
- (74) at 43 and 163: $`U \equiv 4 \pmod 8`$ at all 1,382 and 380 $`\mathfrak n`$ of the first kind, $`8 \mid U`$ at all 499 and 82 of the second. $`W \equiv 8 \pmod{16}`$ at all 682 and 182, $`16 \mid W`$ at all 2,424 and 724.
- Controls: the cubic of the next field, 11 → 19 → 67 → 11, decides $`U \equiv 2 \pmod 4`$ at 1,909, 3,311 and 1,713 $`\mathfrak n`$, and $`W \equiv 4 \pmod 8`$ at 2,740, 4,683 and 2,481. $`\pi_{\mathfrak n}^3 \equiv 1`$ for $`-1`$ holds at 1,580, 2,609 and 1,388. The quartic of the other field, 43 ↔ 163, gives $`U \equiv 4 \pmod 8`$ at 469 of 780 and 179 of 305, and $`W \equiv 8 \pmod{16}`$ at 206 of 366 and 87 of 161.
- Open: at 43 and 163, $`g`$ with one root mod every $`p_i`$, where the symbols $`(\lambda_i/\mathfrak p_j)`$ decide nothing.

At $`d = 11, 19, 67`$, with an odd number of $`p_i \equiv 3 \pmod 4`$, let $`f`$ have three roots mod exactly one $`p_i`$, so that $`n = 1`$. With $`L`$, $`\sigma`$ and the spin as in (65), let $`\mathfrak P`$ be a prime of $`L`$ over $`\mathfrak p_i`$, $`\varpi`$ a generator, and

```math
X = \prod_{j \ne i} \Bigl(\frac{\lambda_i}{\mathfrak p_j}\Bigr) \text{ if } p_i \equiv 3 \pmod 4, \qquad X = \prod_{j \ne i} \Bigl(\frac{\lambda_j}{\mathfrak p_i}\Bigr) \text{ if } p_i \equiv 1 \pmod 4
```

With $`\nu_d`$ of (65), there is a sign $`\nu^+_d(\varpi)`$ that depends only on $`\varpi \bmod 4`$, such that for every generator $`\varpi`$

```math
\text{(75)}\quad U(\mathfrak n) \equiv 4 \pmod 8 \quad \Longleftrightarrow \quad \Bigl(\frac{\sigma\varpi}{\mathfrak P}\Bigr) X = \begin{cases} \nu_d(\varpi), & p_i \equiv 3 \pmod 4 \\ \nu^+_d(\varpi), & p_i \equiv 1 \pmod 4 \end{cases}
```

At $`d = 43`$ and 163, with an odd number of $`p_i \equiv 3 \pmod 4`$, let $`g`$ have four roots mod one $`p_i`$ and one root mod the others, so that $`8 \mid U(\mathfrak n)`$ by (74). With $`\mu_d`$ of (66), there is a sign $`\mu^+_d(\varpi)`$ that depends only on $`\varpi \bmod 4`$, such that

```math
\text{(76)}\quad 16 \mid U(\mathfrak n) \quad \text{wherever} \quad \Bigl(\frac{\sigma\varpi}{\mathfrak P}\Bigr) X = \begin{cases} \mu_d(\varpi), & p_i \equiv 3 \pmod 4 \\ \mu^+_d(\varpi), & p_i \equiv 1 \pmod 4 \end{cases}
```

- At one prime, $`X = 1`$, and these are (65) and (66). At a three-root $`p_i \equiv 3 \pmod 4`$ the twist $`X`$ carries $`\nu_d`$ and $`\mu_d`$ to products with no new fit. So (72) and (75) decide whether $`v_2(U(\mathfrak n)) = 1 + n`$, and with it $`L(\varphi, 1) \ne 0`$, at every odd $`\mathfrak n`$ with $`n \le 1`$.
- $`\nu^+_d`$ is $`\nu_d`$ shifted: $`\nu^+_d(c) = \epsilon\, \chi(c)\, \nu_d(c + t)`$ for a class $`t`$, a character $`\chi`$ and a sign $`\epsilon`$. No choice of them is canonical.
- $`\nu_d`$ and $`\mu_d`$ were fitted at single primes below 30,000, as in (65) and (66). $`\nu^+_d`$ and $`\mu^+_d`$ were fitted at the pairs below 50,000 with $`p_i \equiv 1 \pmod 4`$, over all eight generators, with none against: 32 classes at each $`d`$ for $`\nu^+_d`$, 8 for $`\mu^+_d`$.
- (75) then predicted every $`\mathfrak n`$ outside the fit, below $`p_1p_2 \lt 150{,}000`$ and $`p_1p_2p_3 \lt 300{,}000`$: all 1,602, 2,498 and 1,566 with $`U \ne 0`$ at 11, 19, 67, of which 270, 707 and 170 are over three primes. The 222, 211 and 20 zeros all lie where the two sides differ.
- (76): the two sides agree at 168 $`\mathfrak n`$ at 43 and 66 at 163, and $`16 \mid U`$ at all. Where they differ, $`U \equiv 8 \pmod{16}`$ at 82 of 164 and 24 of 52.
- Controls: the other orientation of $`X`$, $`(\lambda_j/\mathfrak p_i)`$ for $`(\lambda_i/\mathfrak p_j)`$, has 384, 1,264 and 664 generators against in the fit of $`\nu^+_d`$, and matches at 655, 1,361 and 989. The spin alone, $`X = 1`$, matches at 819, 1,265 and 803. In (76), they give $`16 \mid U`$ at 132 of 169 and 46 of 52, and at 100 of 135 and 55 of 68.
- Open: $`n = 2`$, two three-root primes. Neither the symbols $`(\lambda_i/\mathfrak p_j)`$ nor those at the primes of $`L`$ decide it.
- (72)–(76) came from asking what the laws at one prime become at two. [Cai, Li and Zhai](https://arxiv.org/abs/1712.01271) find $`v_2 = r - 1`$ for twists over $`\mathbb Q`$ by products of $`r`$ primes from a set. Here the twists are over $`K`$, and only the three-root primes add a power of 2. No source found gives (72)–(76).

## The next power at products, and past (70) and (71)

With $`\mathfrak n`$, $`\pi_{\mathfrak n}`$ and $`W(\mathfrak n)`$ as above, let an even number of the $`p_i`$ be $`\equiv 3 \pmod 4`$. At $`d = 11, 19, 67`$ let $`f`$ have three roots mod exactly one of them, $`p_i`$, so that $`8 \mid W(\mathfrak n)`$ by (73). With $`G_d`$ of (70),

```math
\text{(88)}\quad W(\mathfrak n) \equiv 8 \pmod{16} \text{ if } G_d \text{ has no root mod } p_i, \quad 16 \mid W(\mathfrak n) \text{ if it has four}, \qquad \pi_{\mathfrak n}^3 \equiv 1 \pmod 4
```

With $`\mathfrak P`$ over $`\mathfrak p_i`$, $`\varpi`$ and $`X`$ as in (75), and $`\nu'_d`$ of (69), there are signs $`\nu'^+_d(\varpi)`$ and $`\nu'^3_d(\varpi)`$ that depend only on $`\varpi \bmod 4\sqrt{-d}`$, such that where $`\pi_{\mathfrak n}^3 \equiv -1 \pmod 4`$, for every generator $`\varpi`$

```math
\text{(89)}\quad W(\mathfrak n) \equiv 8 \pmod{16} \iff \Bigl(\frac{\sigma\varpi}{\mathfrak P}\Bigr) X = \begin{cases} \nu'_d(\varpi), & p_i \equiv 1 \pmod 4,\ \lambda_i^3 \equiv -1 \\ \nu'^+_d(\varpi), & p_i \equiv 1 \pmod 4,\ \lambda_i^3 \equiv 1 \\ \nu'^3_d(\varpi), & p_i \equiv 3 \pmod 4 \end{cases}
```

At $`d = 43`$ and 163, let $`g`$ have four roots mod $`p_i`$ and one mod the others. Then

```math
\text{(90)}\quad 32 \mid W(\mathfrak n) \text{ wherever } G_d \text{ has four roots mod } p_i, \qquad \pi_{\mathfrak n}^3 \equiv -1 \pmod 4
```

- At one prime, $`X = 1`$, and these are (70), (69) and the second line of (71). (88) and (90) need no fit, and (89) none where $`\lambda_i^3 \equiv -1`$: there $`X`$ carries $`\nu'_d`$ to products, as it carries $`\nu_d`$ in (75). So (88) and (89) decide $`W(\mathfrak n) \bmod 16`$ at every even $`\mathfrak n`$ with $`n = 1`$ at 11, 19, 67.
- Below $`p_1p_2 \lt 150{,}000`$ at both conjugates and $`p_1p_2p_3 \lt 300{,}000`$: (88) at all 1,001, 1,553 and 875 $`\mathfrak n`$ at 11, 19, 67, where $`G_d`$ has no root at 826, 1,300 and 739. The 49, 38 and 2 zeros all lie where it has four.
- $`\nu'_d`$ is the table of (69), fitted at single primes below 100,000. $`\nu'^+_d`$ and $`\nu'^3_d`$ were fitted at the pairs below 50,000, over all eight generators, with none against: 128, 104 and 16 classes for $`\nu'^+_d`$, and 112, 256 and 168 for $`\nu'^3_d`$. Outside the fit (89) holds at all 564, 1,162 and 707 $`\mathfrak n`$ with $`W \ne 0`$, of which 92, 339 and 296 need no fit. The 95, 101 and 10 zeros all lie where the sides differ. 49, 8 and 53 $`\mathfrak n`$ have classes the fit did not see.
- (90): $`G_d`$ has four roots mod $`p_i`$ at 39 of the 191 $`\mathfrak n`$ with $`\pi_{\mathfrak n}^3 \equiv -1`$ at 43, and at 22 of 67 at 163, and $`32 \mid W`$ at all.
- Controls: in (88), $`\lambda_i^3 \equiv 1`$ for $`\pi_{\mathfrak n}^3 \equiv 1`$ holds at 369 of 572, 428 of 553 and 220 of 244, and $`G`$ of the next field, 11 → 19 → 67 → 11, at 247, 450 and 320. In (89), classes mod 4 for mod $`4\sqrt{-d}`$ have 624, 584 and 128 generators against in the fit, and match at 348 of 519, 607 of 831 and 390 of 442; the spin alone at 264 of 564, 551 of 1,162 and 354 of 707. In (90), the same line where $`\pi_{\mathfrak n}^3 \equiv 1`$ gives $`32 \mid W`$ at 27 of 36 and 16 of 22.

At one prime $`p \equiv 1 \pmod 4`$ with three roots, let $`G_d`$ have four roots. There are signs $`\nu''_d(\varpi)`$ and $`\mu''_d(\varpi)`$ that depend only on $`\varpi \bmod 4`$, such that

```math
\begin{aligned}
&\text{(91)}\quad 32 \mid W(p) \text{ wherever } (\sigma\varpi/\mathfrak P) = \nu''_d(\varpi), && d = 11, 19, 67, \ \pi_{\mathfrak p}^3 \equiv 1 \pmod 4 \\
&\text{(92)}\quad 64 \mid W(p) \text{ wherever } (\sigma\varpi/\mathfrak P) = \mu''_d(\varpi), && d = 43, 163, \ \pi_{\mathfrak p}^3 \equiv -1 \pmod 4, \ g \text{ with four roots}
\end{aligned}
```

- There $`16 \mid W`$ by (70), and $`32 \mid W`$ by (71). (91) and (92) give the next power where the spin matches, as (66) and (71) do. Where it differs, both residues occur.
- $`\nu''_d`$ and $`\mu''_d`$ were fitted below 100,000, over all eight generators, from the primes with $`W \equiv 16 \pmod{32}`$ in (91) and $`W \equiv 32 \pmod{64}`$ in (92), which force the sign to be minus the spin: 32 classes at each $`d`$ for $`\nu''_d`$, 8 for $`\mu''_d`$, with none against. From 100,000 to 300,000 the spin matches at 101, 75 and 89 primes at 11, 19, 67, and $`32 \mid W`$ at all. It matches at 18 and 15 at 43 and 163, and $`64 \mid W`$ at all. Where it differs, $`32 \mid W`$ at 31 of 70, 48 of 83 and 43 of 85, and $`64 \mid W`$ at 8 of 21 and 4 of 19.
- Controls: the spin alone gives $`32 \mid W`$ at 79 of 98, 73 of 88 and 77 of 86, and $`64 \mid W`$ at 8 of 21 and 4 of 19.
- (88)–(92) came from asking what (69)–(71) become at two primes, and what lies past (70) and (71). The sources of (69)–(76) cover none of them.
