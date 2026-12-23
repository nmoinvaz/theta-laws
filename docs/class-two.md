# Hopkins's sum at class number 2

Notation is on [notation.md](notation.md), and what is proved, what is checked, the controls and the scripts are on [status3.md](status3.md). Hopkins's sum, (226) on [several-primes.md](several-primes.md), takes one Heegner point because the class number is 1. At class number 2 there is a point in each class. (243) is the sum over both. (244) gives the product of the two values at each class as an integer times one period, as (240) gives the single modulus. (246) gives the terms that vanish, as (214) does. (247) gives the product over the class group at every class number.

## The sum

Let $`D`$ be one of the 18 discriminants of class number 2 and $`K = \mathbb Q(\sqrt D)`$, with the principal class $`A`$ and the other class $`B = [a_B, \cdot, \cdot]`$. Let $`N = p_1 \cdots p_n \equiv 3 \pmod 4`$ be a product of distinct primes split in $`K`$ and prime to $`a_B`$, with $`b_i^2 \equiv D \pmod{4p_i}`$, $`\mathfrak p_i = (p_i, (\sqrt D - b_i)/2)`$ and $`\mathfrak N = \prod \mathfrak p_i`$. For $`X = A, B`$ let $`\tau_X = (-b_X + \sqrt D)/(2a_X N)`$, with $`a_A = 1`$, $`b_X \equiv b_i \pmod{p_i}`$ and $`b_X^2 \equiv D \pmod{4a_X N}`$. These are the Heegner points over $`\mathfrak N`$ in the two classes.

Let $`\mathfrak a = [a_B, (b_B + \sqrt D)/2]`$, a prime of norm $`a_B`$ in $`B`$, with $`\mathfrak a^2 = (\alpha)`$. On principal ideals let $`\varphi((\beta)) = (\beta/\mathfrak N)\, \beta`$, and extend it to $`K`$ by either root $`\varphi(\mathfrak a) = \pm\sqrt{(\alpha/\mathfrak N)\, \alpha}`$. With $`S_X = \sum_Q \theta_Q(\tau_X)`$ over the classes of discriminant $`-N`$, and $`[1, 1, 1]`$ counted $`\tfrac13`$ at $`N = 3`$,

```math
\text{(243)}\quad L(\varphi, 1) = \frac{\pi}{\sqrt N} \Bigl(\overline{S_A} + \frac{\varphi(\mathfrak a)}{a_B}\, \overline{S_B}\Bigr).
```

- (243) is Hecke's formula, as for (219), with a lattice for each class. $`\omega = (-b_A + \sqrt D)/2`$ lies in $`\mathfrak N`$ and $`\mathbb Z + \mathbb Z\omega = \mathcal O`$, so the character at $`a + c\,\omega`$ is $`\chi_{-N}(a)`$, which gives $`\overline{S_A}`$. The ideals of $`B`$ are $`(\beta)\, \mathfrak a^{-1}`$ for $`\beta \in \mathfrak a`$, with $`\varphi = \varphi((\beta))/\varphi(\mathfrak a)`$ and norm $`|\beta|^2/a_B`$. They give $`\overline{S_B}`$ with the factor $`1/\overline{\varphi(\mathfrak a)} = \varphi(\mathfrak a)/a_B`$.
- At $`D = -4k`$, $`\mathfrak a`$ is the prime above 2, $`\alpha = 2`$ and $`\varphi(\mathfrak a) = \pm\sqrt{2\chi(2)}`$, with $`\chi(2) = (2/N)`$.
- [hopkins_class2.py](../laws/hopkins_class2.py) checks (243) at both roots, at every $`N`$ of one prime below 6,000 or two primes below 30,000. That is 10,905 cases at the 18 discriminants, and (243) holds at both roots at all of them. With $`-\varphi(\mathfrak a)/a_B`$, the control, it holds at none of the 21,734 where $`S_B \ne 0`$.
- [ClassTwo.lean](../lean/ThetaLaws/Ternary/ClassTwo.lean) proves that the character at $`a + c\omega`$ is $`(a/N)`$, the terms of the ideals of $`B`$ ($`\varphi(\mathfrak b)\varphi(\mathfrak a) = \varphi((\beta))`$, $`N(\mathfrak b) a_B = \lvert\beta\rvert^2`$) and (243) cleared of $`a_B`$, from Hecke's formula at each lattice, as hypotheses, and from $`\lvert\varphi(\mathfrak a)\rvert^2 = a_B`$. A model at $`N = 3`$ and mutants are there; the row is in [lean-ternary.md](lean-ternary.md).

## The products

With $`\eta_A`$ and $`\eta_B`$ the values of $`\eta`$ at the CM points of $`A`$ and $`B`$, at every class $`Q`$ of discriminant $`-N`$

```math
\text{(244)}\quad |\theta_Q(\tau_A)\, \theta_Q(\tau_B)| = 2\sqrt N\, |\eta_A \eta_B|^2\, u_D\, m(Q), \qquad m(Q) \in \mathbb Z,
```

where $`u_D = 2^{-(D/2)}`$, with the Kronecker symbol, times $`\sqrt k`$ at $`D = -4k`$ with $`k \equiv 1 \pmod 4`$ and $`\chi(2) = -1`$. So $`u_D`$ is 2 where 2 is inert in $`K`$, as at $`D \equiv 5 \pmod 8`$, and $`\tfrac12`$ where it splits, as only at $`D = -15`$. Every prime factor of $`m(Q)`$ is inert or ramified in $`K`$ and below $`\lvert D \rvert/4`$. Where $`\mathfrak N`$ is not principal,

```math
\text{(245)}\quad |\theta_Q(\tau_B)|^2\, \mathrm{Im}\, \tau_B = |\theta_Q(\tau_A)|^2\, \mathrm{Im}\, \tau_A.
```

- At class number 1, $`\tau_A = \tau_B`$, and the modulus of (240) is (244) with $`m = 1`$. The product $`|\eta_A \eta_B|^2`$, which the formula of Chowla and Selberg gives in values of $`\Gamma`$, takes the place of $`|\eta(\sqrt{-2})|^4`$.
- At $`D = -4k`$ the class of $`\mathfrak N`$ is fixed by $`\chi(2)`$, as $`N \equiv 3 \pmod 4`$. $`\mathfrak N`$ is principal where $`\chi(2) = 1`$ at $`k = 6`$ and 22, where $`\chi(2) = -1`$ at $`k = 10`$ and 58, and never at $`k = 5`$, 13 and 37.
- $`m(Q)`$ takes these values other than 0, the same at $`N`$ below 1,500 as below 30,000:

| $`D`$ | $`\mathfrak N`$ principal | $`\mathfrak N`$ not principal |
|---|---|---|
| $`-15`$ | 1 | 1, 3 |
| $`-20`$ | none | 1 where $`\chi(2) = 1`$; 1 where $`\chi(2) = -1`$ |
| $`-24`$ | 1 | 1, 3 |
| $`-35`$ | 1 | 1, 2 |
| $`-40`$ | 1 | 1, 3 |
| $`-51`$ | 2 | 1, 3 |
| $`-52`$ | none | 1, 5 where $`\chi(2) = 1`$; 1 where $`\chi(2) = -1`$ |
| $`-88`$ | 1, 7 | 1, 9, 11 |
| $`-91`$ | 1, 3 | 1, 2, 4 |
| $`-115`$ | 1, 5 | 1, 4, 6 |
| $`-123`$ | 2, 5 | 1, 3, 4, 7, 12 |
| $`-148`$ | none | 1, 5, 13, 17, 29 where $`\chi(2) = 1`$; 1, 5 where $`\chi(2) = -1`$ |
| $`-187`$ | 1, 2, 4, 8 | 1, 3, 5, 11, 15 |
| $`-232`$ | 1, 7, 23 | 1, 9, 11, 19, 33, 43, 57, 99 |
| $`-235`$ | 1, 4, 5, 11 | 1, 4, 9, 12, 14, 16 |
| $`-267`$ | 4, 5, 22, 36 | 1, 3, 4, 7, 12, 13, 25, 28, 39, 75 |
| $`-403`$ | 1, 3, 4, 13, 17, 23, 51 | 1, 4, 10, 14, 20, 25, 38, 40, 49, 76 |
| $`-427`$ | 1, 3, 5, 19, 20, 39, 65, 75 | 1, 4, 7, 8, 9, 22, 44, 46, 56, 121 |

- As with the differences of singular moduli of Gross and Zagier, the primes are never split and are bounded by the discriminant. Which class takes which value is open.
- Where a cell has one value and $`\mathfrak N`$ is not principal, (244) and (245) fix every modulus. So at $`D = -20`$, every class has $`|\theta_Q(\tau_A)|^2 = \sqrt{2N}\, |\eta_A \eta_B|^2\, 5^{(1 - \chi(2))/4}`$.
- $`m(Q) = 0`$ at 35,390 of the 511,127 classes, all where 2 is inert, and (246) gives them.
- (244) and the rule on its primes hold at all 511,127 classes. Of the 475,737 with $`m \ne 0`$, 462,815 are held out, the fit being at one prime below 1,500. With $`|\eta_A|^4`$ for $`|\eta_A \eta_B|^2`$, the control, (244) holds at none of them. (245) holds at all 296,930 classes where $`\mathfrak N`$ is not principal, and where it is principal, the control, at none of the 178,807.

## The zeros

Where 2 is inert in $`K`$, at the ten $`D \equiv 5 \pmod 8`$, terms vanish, as in (214). Give $`\mathcal O`$ the form $`z \bar z'`$ and $`\mathfrak a`$ the form $`z \bar z'/a_B`$. Then $`\mathcal O \perp \mathcal O`$, $`\mathcal O \perp \mathfrak a`$ and $`\mathfrak a \perp \mathfrak a`$ are the unimodular hermitian lattices of rank 2 that split into lines. At every class $`Q = [a, b, c]`$, $`\theta_Q(\tau_A) = 0`$ exactly when $`\theta_Q(\tau_B) = 0`$, and

```math
\text{(246)}\quad \theta_Q(\tau_A) = 0 \text{ for some } \mathfrak N \text{ of norm } N \iff \text{there are } u, v \in \mathcal O \perp \mathcal O,\ \mathcal O \perp \mathfrak a \text{ or } \mathfrak a \perp \mathfrak a \text{ with } h(u, u) = 2c,\ h(v, v) = 2a,\ h(u, v) = -b
```

- At one prime, $`\mathfrak p`$ and $`\bar{\mathfrak p}`$ give the same zeros, so (246) gives the zeros at $`\mathfrak N = \mathfrak p`$, and exactly one of the three lattices holds $`u, v`$. At two primes the zeros at $`\mathfrak p_1 \mathfrak p_2`$ and $`\mathfrak p_1 \bar{\mathfrak p}_2`$ differ, and the pairs give both.
- (214) is the case of class number 1, where only $`\mathcal O \perp \mathcal O`$ occurs. On each of the three lattices $`L`$, $`h(z, z) \bmod 2`$ on $`L/2L`$ is $`q \oplus q`$ with $`q`$ the norm of $`\mathbb F_4`$, which is odd. That is the mechanism of (214), but the link between the pairs and $`\mathfrak N`$ is not worked out, so (246) is checked only.
- At $`D = -15`$, where 2 splits, no term vanishes, though 2,089 of the 2,274 classes have $`u, v`$, as at $`d = 7`$. At even $`D`$ none vanishes either.
- [hopkins_class2_zero.py](../laws/hopkins_class2_zero.py) checks (246) at every $`N`$ of one prime below 1,500 or two below 6,000. That is 1,228 cases and 24,337 classes at the ten discriminants, 5,040 of which vanish at some $`\mathfrak N`$. (246) and the equivalence of $`\tau_A`$ and $`\tau_B`$ hold at all of them, and at one prime exactly one lattice holds $`u, v`$ at each of the 914 zeros. With $`\mathcal O \perp \mathcal O`$ alone, the control, it finds 1,335 of the 5,040 classes that vanish somewhere.

## The product at every class number

(244) holds at every class number $`h`$, with the product over the class group. Let $`D \ne -3, -4`$ be a fundamental discriminant of class number $`h`$, and $`N`$, $`\mathfrak N`$ as above, prime to the first coefficient of every reduced form $`X = [a_X, b_X, c_X]`$ of discriminant $`D`$. Let $`\tau_X = (-b + \sqrt D)/(2a_X N)`$, with $`b \equiv b_X \pmod{2a_X}`$, $`b \equiv b_i \pmod{p_i}`$ and $`b^2 \equiv D \pmod{4a_X N}`$, and let $`\eta_X = \eta((-b_X + \sqrt D)/(2a_X))`$. At every class $`Q`$ of discriminant $`-N`$,

```math
\text{(247)}\quad \Bigl|\prod_X \theta_Q(\tau_X)\Bigr| = 2^{h(1 - (D/2))/2}\, N^{h/4} \prod_X |\eta_X|^2\, u\, m(Q), \qquad m(Q) \in \mathbb Z,
```

with $`u = \sqrt k`$ at $`D = -4k`$ with $`k`$ a prime $`\equiv 1 \pmod 4`$ and $`\chi(2) = -1`$, and $`u = 1`$ otherwise. Every prime factor of $`m(Q)`$ is inert or ramified in $`K`$ and below $`\lvert D \rvert/4`$.

- At $`h = 1`$, (247) is the modulus of (240), with $`m = 1`$, and the values under (214): $`m = 1`$ at $`d = 7`$, and the even multiples where 2 is inert. At $`h = 2`$ it is (244).
- At $`k \equiv 1 \pmod 4`$ composite, as at $`k = 21`$, 33, 57 and 85, no factor $`\sqrt k`$ occurs.
- [hopkins_norm.py](../laws/hopkins_norm.py) checks (247) at every fundamental $`D`$ with $`h \le 5`$, at every $`N`$ of one prime below 1,500 or two below 4,000. The fit was at $`h \le 3`$ and one prime below 400, so every case at $`h = 4`$ and 5 is held out. The control puts $`\theta_Q(\tau_A)^h`$, the principal point alone, in place of the product.

| $`h`$ | fields | classes | zeros | (247) | held out | control |
|---|---|---|---|---|---|---|
| 1 | 7 | 13,062 | 3,014 | 10,048 of 10,048 | 9,358 | |
| 2 | 18 | 31,308 | 2,144 | 29,164 of 29,164 | 27,068 | 45 |
| 3 | 16 | 29,232 | 2,657 | 26,575 of 26,575 | 24,628 | 30 |
| 4 | 54 | 81,181 | 2,241 | 78,940 of 78,940 | 78,940 | 471 |
| 5 | 25 | 39,246 | 1,947 | 37,299 of 37,299 | 37,299 | 901 |

- The rule on the primes holds at all 120 fields. The terms vanish only where 2 is inert, and they do at every such field but $`D = -1867`$. The control holds at 1,447 of the 171,978 classes at $`h \ge 2`$.
- As a function for class polynomials, $`f = \theta_Q(\tau)/\eta(N\tau)^2`$ cuts heights by a factor of about 12 against $`j`$. $`f^{24}`$ is a function on $`X_0(N)`$ with $`2(N + 1)`$ poles, as $`\theta_Q`$ vanishes at no cusp, and $`j`$ has $`N + 1`$. At $`N = 7`$, $`Q = x^2 + xy + 2y^2`$ and $`D = -1039`$, $`-10079`$, $`-100019`$ and $`-1000039`$, of class number 23, 135, 193 and 877, the sum of $`\log^+ \lvert j \rvert`$ over the classes is 15.2, 14.5, 17.7 and 13.3 times that of $`\log^+ \lvert f/c \rvert`$, with $`c = 2^{(1 - (D/2))/2} N^{1/4}`$. Weber's $`\mathfrak f`$ cuts them by 72 ([Houben and Streng](https://link.springer.com/article/10.1007/s40993-022-00400-2)), so (247) gives no smaller class polynomials. [hopkins_height.py](../laws/hopkins_height.py) measures it.

## The pairing of the classes

The terms of (247) pair up. If $`XY[\mathfrak N] = 1`$ in $`\mathrm{Cl}(D)`$, then

```math
\text{(248)}\quad \theta_Q(\tau_Y) = F\, \overline{\theta_Q(\tau_X)}, \qquad F = \frac{\lambda}{a_X \sqrt{-N}}, \quad (\lambda) = \overline{\mathfrak a_X \mathfrak a_Y \mathfrak N},
```

with $`F`$ the same for every class $`Q`$ of discriminant $`-N`$, $`\lambda \in \mathcal O_K`$ and $`\mathfrak a_X = [a_X, (-b_X + \sqrt D)/2]`$. So $`\lvert F \rvert^2 = a_Y/a_X`$, and the generator $`\lambda`$ is fixed up to sign. Where $`X = Y`$ and $`\lvert D \rvert = q`$ is prime, the sign is

```math
\text{(250)}\quad \Bigl(\frac{2\lambda}{\sqrt D}\Bigr) = \Bigl(\frac{\sqrt D}{\mathfrak N}\Bigr),
```

with the quadratic residue symbols of $`K`$. As $`-1`$ is not a square mod $`q`$, this fixes $`\lambda`$. At $`h = 1`$ it fixes the sign of $`F`$ that (236) gives at $`m = N`$, without the constant $`\kappa`$. Where $`X \ne Y`$, no product of up to three of $`(\lambda/\mathfrak N)`$, $`(\lambda/\bar{\mathfrak N})`$, $`(a_X/N)`$, $`(a_Y/N)`$, $`(2/N)`$ and $`(N/a_X a_Y)`$ gives the sign at more than 67% of 1,706 cases. The proof, by the Fricke involution as for the real ratios at class number 1, is on [theta-ratios.md](../proofs/theta-ratios.md#at-every-class-number).

- At $`h = 2`$, $`Y = X[\mathfrak N]`$, so (245) is the modulus of (248) where $`\mathfrak N`$ is not principal. Where it is principal, the ratios at each point are real.
- `law245` in [ClassTwo.lean](../lean/ThetaLaws/Ternary/ClassTwo.lean) derives (245) from `pair248` of [ThetaRatios.lean](../lean/ThetaLaws/Ternary/ThetaRatios.lean) at $`X = A`$, $`Y = [\mathfrak N]`$, given $`[\mathfrak N]^2 = 1`$.
- [hopkins_norm.py](../laws/hopkins_norm.py) checks (248) at every class $`X`$ and every class $`Q`$, up to inversion, with $`\theta_Q(\tau_X) \ne 0`$, in the run of (247): 351,563 pairs at 120 fields with $`h \le 5`$, and that $`a_X \sqrt{-N}\, F`$ generates $`\overline{\mathfrak a_X \mathfrak a_Y \mathfrak N}`$ at all 41,301 classes $`X`$ where some $`\theta_Q(\tau_X) \ne 0`$. With $`Y = X^{-1}`$, the control, the ratio is the same at every $`Q`$ at 18 of 13,662 points.
- The same run checks (250) at all 4,763 classes with $`X = Y`$ at the 47 fields of prime $`\lvert D \rvert`$. With $`(2\lambda/\sqrt D) = 1`$, the control, it holds at 2,401.

## The other conductors

At two or more primes, the conductors of norm $`N`$ differ in which prime above each $`p_i`$ they take. Let $`m \mid N`$ be prime, $`\mathfrak m`$ the prime of $`\mathfrak N`$ above it, $`\mathfrak N_m = \mathfrak N \bar{\mathfrak m}/\mathfrak m`$, and $`\tau'_X`$ the points of $`\mathfrak N_m`$. With $`A_m`$ and $`\chi_m`$ as in (236) on [several-primes.md](several-primes.md#the-atkinlehner-involutions),

```math
\text{(249)}\quad \theta_Q(\tau'_X) = F\, \chi_m(Q)\, \theta_{QA_m}(\tau_{X'}), \qquad X' = X[\mathfrak m]^{-1}, \quad \lvert F \rvert^2 = a_X/a_{X'},
```

with $`F`$ the same for every class $`Q`$ of discriminant $`-N`$.

- At $`h = 1`$, (249) is (236) at prime $`m`$, without the argument of $`F`$.
- The $`\lvert F \rvert`$ multiply to 1 over the classes. So $`m(Q)`$ of (247) at $`\mathfrak N_m`$ is $`m(QA_m)`$ at $`\mathfrak N`$, and $`m`$ takes the same values at every conductor of norm $`N`$.
- (249) would follow as (248) does, as $`W_m`$ moves the Heegner points of $`\mathfrak N`$ to those of $`\mathfrak N_m`$ and shifts the class by $`[\mathfrak m]`$, if $`\theta_Q \mid W_m`$ is $`\chi_m(Q)\, \theta_{QA_m}`$ times a constant fixed in $`Q`$. (236) checks this at $`h = 1`$. No source found states it.
- [hopkins_norm.py](../laws/hopkins_norm.py) checks (249) at every prime $`m`$ of every $`N`$ of two primes in the run of (247), at every class $`X`$ and every class $`Q`$ up to inversion: 374,962, at all 120 fields. The products of (247) at $`\mathfrak N_m`$ and $`QA_m`$ agree at all 201,544 classes. With $`X[\mathfrak m]`$ for $`X'`$, the control, $`F`$ is the same at every $`Q`$ at 10 of 16,866 points, all at $`h \ge 3`$, as at $`h = 2`$ the two classes agree.

## At N ≡ 1 mod 4

(247) carries to $`N \equiv 1 \pmod 4`$ over the classes of discriminant $`-\lvert D \rvert N`$, as Hopkins's sum does in (233). Let $`D`$ be odd, $`N \equiv 1 \pmod 4`$ and $`\mathfrak N`$ as above, and $`n = \lvert D \rvert N`$. For each class $`X`$ take a form $`[a_X, b_X, c_X]`$ of $`X`$ with $`a_X`$ prime to $`DN`$. Let $`\tau_X = (-b + \sqrt D)/(2a_X n)`$ with $`D \mid b`$, $`b \equiv b_X \pmod{2a_X}`$, $`b \equiv b_i \pmod{p_i}`$ and $`b^2 \equiv D \pmod{4a_X n}`$, and let $`\tau^0_X = (-b_X + \sqrt D)/(2a_X)`$. At every class $`Q`$ of discriminant $`-n`$,

```math
\text{(251)}\quad \prod_X \frac{|\theta_Q(\tau_X)|\, (\mathrm{Im}\, \tau_X)^{1/2}}{|\eta(\tau^0_X)|^2\, (\mathrm{Im}\, \tau^0_X)^{1/2}} = 2^{h(1 - (D/2))/2}\, n^{-h/4}\, m(Q), \qquad m(Q) \in \mathbb Z,
```

with every prime factor of $`m(Q)`$ inert or ramified in $`K`$ and below $`\lvert D \rvert/4`$.

- $`\lvert\theta_Q\rvert (\mathrm{Im}\, \tau)^{1/2}`$ is invariant under $`\Gamma_0(n)`$ and $`\lvert\eta\rvert^2 (\mathrm{Im}\, \tau)^{1/2}`$ under $`\mathrm{SL}_2(\mathbb Z)`$, so (251) does not depend on the forms chosen. With the reduced forms and $`N`$ for $`n`$, it is (247).
- At $`h = 1`$ it is the moduli of (233), with $`c_Q = 2^{(1 - (D/2))/2}\, m(Q)`$.
- The pairing of (248) holds at these points with the same proof, as the steps of [theta-ratios.md](../proofs/theta-ratios.md) apply at $`D \mid n`$, as in (233).
- [hopkins_norm.py](../laws/hopkins_norm.py) checks (251) at the 77 odd $`D`$ with $`h \le 5`$, at $`n`$ of one prime below 30,000 and two below 60,000: 1,742 cases, 123,056 classes, 101,412 with $`m \ne 0`$. It holds at all of them, with the rule on the primes at every field, and the pairing of (248) at all 138,548 classes. With $`\lvert \eta_A \rvert`$ for every $`\lvert \eta_X \rvert`$, the control, it holds at 44 of the 66,686 classes at $`h \ge 2`$.

## Orders

(247) holds as it stands at the orders of odd conductor. Let $`D = f^2 D_0`$ with $`f \ge 3`$ odd and $`D_0 \ne -3, -4`$ fundamental, $`h = h(D)`$ the number of classes of primitive forms of discriminant $`D`$, and $`N`$, $`\mathfrak N`$, $`\tau_X`$ and $`\eta_X`$ as in (247), with the primes of $`N`$ prime to $`f`$. Then

```math
\text{(252)}\quad \Bigl|\prod_X \theta_Q(\tau_X)\Bigr| = 2^{h(1 - (D/2))/2}\, N^{h/4} \prod_X |\eta_X|^2\, m(Q), \qquad m(Q) \in \mathbb Z,
```

with every prime factor of $`m(Q)`$ inert or ramified in $`K`$, or dividing $`f`$, and below $`\lvert D \rvert/4`$.

- The primes of $`f`$ occur where they split in $`K`$, as 5 at $`D = -275 = 5^2 \cdot (-11)`$.
- (253) covers the even conductors and $`D_0 = -3`$.
- [hopkins_norm.py](../laws/hopkins_norm.py) with `--orders` checks (252) at the 49 orders of odd conductor with $`\lvert D \rvert`$ below 3,000 and $`h \le 8`$, at the $`N`$ of (247): 4,239 cases, 62,597 classes, 60,683 with $`m \ne 0`$. It holds at all of them, with the rule on the primes at every order. The pairing (248) with its factor, and (249), hold there too, at all 209,856, 26,642 and 191,766. With $`\theta_Q(\tau_A)^h`$, the control, it holds at 2,842 of the 60,683. The results are in [hopkins_norm_orders.txt](../results/hopkins_norm_orders.txt).

## Every conductor

At an even conductor the power of 2 comes from the odd part of $`f`$, and at $`D_0 = -3`$ the units add a cube root. Let $`D = f^2 D_0`$ with $`f \ge 2`$ and $`D_0 \ne -4`$ fundamental, $`f'`$ the odd part of $`f`$, $`h' = h(f'^2 D_0)`$, and $`\Lambda`$ the von Mangoldt function. Then

```math
\text{(253)}\quad \Bigl|\prod_X \theta_Q(\tau_X)\Bigr| = 2^{h'(1 - (D_0/2))/2}\, N^{h/4} \prod_X |\eta_X|^2\, u\, c\, m(Q), \qquad m(Q) \in \mathbb Z,
```

with the primes of $`m(Q)`$ as in (252), and

- $`u = \sqrt q`$ at $`D = -4k`$ with $`k`$ a power of an odd prime $`q`$ and $`(2/N) = -1`$, and $`u = 1`$ otherwise;
- $`c = e^{\Lambda(f)/3}`$ at $`D_0 = -3`$, the cube root of $`p`$ when $`f`$ is a power of $`p`$, and $`c = 1`$ otherwise;
- the power of 2 read as 1 at $`D_0 = -3`$ and $`f' = 1`$.

At odd $`f`$ and $`D_0 \ne -3`$ it is (252). At $`f = 1`$ the $`u`$ of (247) is this $`u`$, since $`-4k`$ is fundamental at odd $`k`$ only when $`k \equiv 1 \pmod 4`$ is squarefree.

- The rule on $`u`$ is the same at $`k \equiv 1`$ and $`k \equiv 3 \pmod 4`$, as $`\sqrt 7`$ at $`D = -28`$ and $`\sqrt{11}`$ at $`D = -44`$, at one, two and three primes. Prime powers count, as $`\sqrt 3`$ at $`D = -108 = -4 \cdot 27`$ and $`\sqrt 7`$ at $`D = -1372 = -4 \cdot 7^3`$. Composite $`k`$ give none, as at $`D = -60`$ and $`-140`$.
- $`\Lambda(f) = -\sum_{d \mid f} \mu(d) \log d`$ is the derivative at 0 of the Euler factors at $`f`$ that turn $`\zeta_K`$ into the zeta function of the order. Divided by the index 3 of the units, it would give $`c`$, as in the Chowla–Selberg formula. This is a reading, not a proof.
- [hopkins_norm.py](../laws/hopkins_norm.py) with `--orders` checks (253) at the 166 orders with $`\lvert D \rvert`$ below 3,000, $`h \le 8`$ and $`D_0 \ne -4`$, the 49 of (252) among them: 14,809 cases, 217,439 classes, 214,203 with $`m \ne 0`$. It holds at all of them, with the rule on the primes at every order. (248) with its factor, and (249), hold there too, at all 695,055, 86,834 and 632,168. With $`\theta_Q(\tau_A)^h`$, the control, it holds at 7,792 of the 210,584 at $`h \ge 2`$. The 239 values at $`D = -2832`$ that doubles cannot settle, past $`10^9`$ or at $`\mathrm{Im}\,\tau`$ near $`10^{-4}`$, are integers at 40 digits, with the phases reduced exactly.

- [Hopkins](https://arxiv.org/abs/1005.1240) (3.6)–(3.10), after [Pacetti](https://arxiv.org/abs/math/0309023) Proposition 23, divides each term by $`\eta(\bar{\mathfrak N})\eta(\mathcal O_K)`$ and has the quotient an algebraic integer, at $`\lvert D \rvert`$ and $`N`$ prime. (247) is the product of the terms over the class group at a fixed $`Q`$, a rational integer up to $`2^{h(1 - (D/2))/2} u`$, and it holds at composite $`D`$ and $`N`$. No source found gives the product or the rule on its primes.
- Hecke's method is classical. [Hopkins](https://arxiv.org/abs/1005.1240) and [Pacetti](https://arxiv.org/abs/math/0309023) take $`-d`$ prime, and [Stoll and Yang](https://www.mathe2.uni-bayreuth.de/stoll/papers/StollYang-2002-09-18.pdf) work over $`\mathbb Q(\zeta_5)`$. No source found gives (243) at class number 2 in this form, or (244)–(247).
