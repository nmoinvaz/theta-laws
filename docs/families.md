# Families of laws

Notation is on [notation.md](notation.md). What is proved and checked is on [status.md](status.md), [status2.md](status2.md) and [status3.md](status3.md).

The 189 laws fall into eleven families. In each family one shape recurs over fields, curves and characters, and most of its laws share one proof. This page gives each family's shape, its most general laws, and the laws they contain. A contained law is a case of a more general one, but it keeps its number, as later laws, scripts and proofs cite it.

## 1. L(1) as one theta square

```math
L(E \otimes \Phi, 1) = \frac{\pi\, \lvert \vartheta_\Phi(\tau) \rvert^2}{c\, N}
```

$`\Phi`$ is a primitive ring class character of conductor $`N`$, built from primes split in $`K`$, and $`\tau`$ is a CM point of conductor $`N`$. At squarefree $`N = n`$, primitive means nontrivial at each prime of $`n`$. Each law is proved line by line, as (19) is on [composite-19.md](../proofs/composite-19.md). The weight-one Eisenstein sum of each line expands as a theta series, and Poisson summation turns the product of two theta sums into the same series.

| Field | Law | Curve | Sum over $`k`$ | $`\tau`$ | $`c`$ |
|---|---|---|---|---|---|
| $`\mathbb Q(i)`$ | (178), (180) | $`y^2 = x^3 - x`$ | $`k \equiv 1 \pmod 4`$ | $`(b + i)/(16N^2)`$, $`b`$ odd | 2 |
| | (178), (180) | $`y^2 = x^3 + 2x`$ | $`k \equiv 1 \pmod 4`$ | $`(b + i)/(16N^2)`$, $`b`$ even | 1 |
| | (178), (180) | $`y^2 = x^3 + x`$ | all | $`(b + i)/(2N^2)`$, $`b`$ odd | $`2\sqrt2`$ |
| | (178), (180) | $`y^2 = x^3 - x`$, $`\Phi`$ even | all | $`(b + i)/(2N^2)`$, $`b`$ even | $`4\sqrt2`$ |
| $`\mathbb Q(\sqrt{-2})`$ | (158), (180) | $`y^2 = x^3 - 4x^2 + 2x`$ | all | $`(b + \sqrt{-2})/(2N^2)`$, $`b`$ odd | $`2^{3/4}`$ |
| | (158), (180) | $`y^2 = x^3 + 4x^2 + 2x`$, the curve of (158) | weights $`(-4/k)`$ | $`\tau/4`$ | $`2^{3/4}`$ |
| $`\mathbb Q(\sqrt{-3})`$ | (19), (180) | $`y^2 = x^3 + 1`$ | all | $`(b + \sqrt{-3})/(2N^2)`$ | $`c_\Phi`$, by $`\Phi(w)`$ |
| | (19), (180) | $`y^2 = x^3 - 8`$ | all | $`\tau + \tfrac12`$ | $`12^{1/4}`$ |
| | (19), (180) | $`y^2 = x^3 + 8`$ | weights $`(-4/k)`$ | $`\tau/4`$ | $`12^{1/4}`$ |
| | (181), (180) | $`y^2 = x^3 - 1`$ | all | $`\tau/2`$ | $`48^{1/4}`$ |
| | (182), (180) | $`y^2 = x^3 + 4`$ | weights $`\omega^k`$ | $`(b_3 + \sqrt{-3})/(6N^2)`$, $`3 \mid b_3`$ | $`\tfrac{\sqrt3}{2}\, c_{\bar\Phi}`$, by $`\Phi(w)`$ |
| | (20), (183), (180) | $`x^3 + y^3 = 1`$ | as in (20) | as in (20) | $`9 \cdot 3^{1/4}/2`$ |
| $`\mathbb Q(\sqrt{-7})`$ | (176), (179) | 49a1 | all | $`(b + \sqrt{-7})/(8N^2)`$ | $`28^{1/4}`$ |
| $`d = 11, \ldots, 163`$ | (177), (180) | conductor $`d^2`$ | weights $`(-4/k)`$ | $`(b + \sqrt{-d})/(16N^2)`$ | $`d^{1/4}`$ |


The squarefree laws (19), (158), (176), (177), (178), (181), (182) and (183) take $`N = n`$. At every $`N`$, the line of $`\mathbb Q(\sqrt{-7})`$ is (179), with $`N`$ prime to 7 and even $`N`$ allowed, as 2 splits. Every other row is (180): for $`N`$ odd and prime to the discriminant, with $`b`$ as in each law with $`N`$ for $`n`$,

```math
\text{(180)}\quad L(E \otimes \Phi, 1) = \frac{\pi\, \lvert \vartheta_\Phi(\tau) \rvert^2}{c\, N}
```

over $`\mathbb Q(i)`$, $`\mathbb Q(\sqrt{-2})`$, $`\mathbb Q(\sqrt{-3})`$ and the inert fields, with the first line of $`\mathbb Q(\sqrt{-3})`$ at $`\Phi(w) \ne \omega^2`$, and with $`\theta_\Phi`$ for $`\vartheta_\Phi`$ in the first line of (183). It is proved on [power-lines.md](../proofs/power-lines.md), by the squarefree proofs with lines cut by $`\gcd(u - 1, N)`$.

- (9) and (10) are the first and third lines of (19) at $`\varphi = (\cdot/p)`$, $`p \equiv 1 \pmod{12}`$.
- The $`\lvert \theta \rvert^2`$ of (3) is (178) at $`\varphi = (\cdot/n)`$. Its $`\theta(\tau_n + \tfrac12)`$ is the line of $`y^2 = x^3 + x`$, and its $`\theta(\tau_n)`$ is a second form of the line of $`y^2 = x^3 - x`$ at even $`\varphi`$, proved on [gaussian-lines.md](../proofs/gaussian-lines.md#the-θτ_n-form-at-even-φ).
- The $`L`$-values of (24) and (25) are (178) at a quartic $`\varphi`$, and those of (22) and (23) are (20) at a sextic $`\varphi`$.
- Rodriguez Villegas and Yang's Theorem 3.2 is (176) at $`\varphi = (\cdot/n)`$, and Guo, Ye and Yin's formulas are (178) there.
- (183) contains (20). At $`\Phi(w_1) = \omega^k`$, $`F \otimes \Phi`$ is $`y^2 = x^3 + 16`$, $`x^3 + 1`$, $`x^3 + 4`$ away from 2, so its first line is that of $`y^2 = x^3 + 16`$ at $`\Phi(w) = 1`$, and its second gives (19) at $`\Phi(w) = \omega^2`$.
- (179) contains (176), and (180) contains the $`L`$ lines of (19), (158), (177), (178), (181), (182) and (183). (179) holds at 2-power conductors too: as 2 splits in $`\mathbb Q(\sqrt{-7})`$, the twists by characters of 2-power conductor need no new curve, and at $`\Phi = (D/\cdot)`$ it gives $`L(E^{(D)}, 1)`$ at every $`D \gt 0`$ built from split primes.
- At even $`\varphi`$ in (177), and at odd $`\varphi`$ in the line of $`y^2 = x^3 + x`$, both sides vanish. $`y^2 = x^3 - 2x`$, of rank 1, has every line 0.

## 2. θ itself, sign included

The theta value is a root of unity or residue symbol, times a theta constant at the base point, times an integer such as Tunnell's count or $`\sqrt{Ш}`$, times an elliptic product whose square is the prime.

| Field | Trivial character | Square root, sign included | Elliptic product |
|---|---|---|---|
| $`\mathbb Q(i)`$ | (2) | (3), (4); (24), (25) at a quartic $`\varphi`$, (185) at every even $`\varphi`$ of squarefree $`n`$, (188) at every $`\varphi`$ | (1) |
| $`\mathbb Q(\sqrt{-3})`$ | (8) | (28) at a prime, (30) at squarefree $`n`$, (31) | (7) |
| $`x^3 + y^3`$ | | (13), (14), (21); (22), (23) at a sextic $`\varphi`$, (184) at every $`\varphi`$ of squarefree $`n`$ | |
| $`\mathbb Q(\sqrt{-2})`$ | (157) | (158) | (160)–(162) |
| $`\mathbb Q(\sqrt{-7})`$ | | (189) | (186), (187) |
| $`\mathbb Q(\sqrt{-d})`$, 2 inert | | (189) | (187) |
| Every CM curve, at a prime | | (52), (53), (55), (58): $`\lvert L(\varphi, 1) \rvert`$ as the integers $`H`$, $`U`$, $`n`$, $`W`$; (213), each term of $`H`$ at $`d = 7`$ | |
| Every CM curve, at several primes | | (219), (226), (233): Hopkins's sum at every conductor above $`N`$; (237) at the conductors at 2 over $`\mathbb Q(\sqrt{-7})`$; (240) over $`\mathbb Q(\sqrt{-2})`$; (243) at class number 2 | |

- (184) contains (22) and (23). Its sign is the product of theirs at the primes where $`\varphi`$ is sextic or quadratic, $`-1`$ at each prime where it is cubic, and the Jacobi symbol between the two sets of primes. (185) contains (24) and (25). Each further prime where $`\varphi`$ is quartic multiplies the fourth power by $`-4`$, and each where it is quadratic by 4 and the same Jacobi symbol.
- (188) is a second fourth power for the $`L`$-values of (185), at the point of (178), and the only one at odd $`\varphi`$, where $`\vartheta_\varphi = 0`$. Its sign is that of (185) times $`i^b`$, and it adds the twists $`y^2 = x^3 + 2Dx`$.
- (161) follows from (160) and (162), and adds one sign.
- (186) is (160) over $`\mathbb Q(\sqrt{-7})`$, at all three 2-torsion points. As no unit enters, its sign $`\chi_{-4}(x + y)`$ is the whole content.
- (187) is the product of the three lines of (186) at $`d = 7`$, and the same product at the five fields where 2 is inert, where the single lines leave $`K`$. Its sign is $`(d \cdot ac/n)`$ at all six.
- (189) gives the theta squares of (176) and (177) at $`\varphi = (\cdot/n)`$ as $`\lambda`$ with the signs of (186) and (187), so their products with those division values have no sign. Where 2 is inert no theta constant serves, and the real period takes its place.
- (236), (238) and (242) give the Atkin–Lehner involutions on these sums. Each moves the Heegner point to another conductor above $`N`$, with a constant $`\pm\psi(\mathfrak m)/\sqrt{m^*}`$ and a genus character, so the twisted sums at one point give every conductor. At the principal class, (236) explains the classes of order 2 in (227), (229) and (234).
- (244) is the modulus of (240) at class number 2. The two Heegner points give one product at each class, an integer times the period, whose primes are never split. (245) makes the two moduli equal where $`\mathfrak N`$ is not principal. (246) is (214) there, with the three unimodular lattices that split into lines in place of $`\mathcal O_K^2`$. (247) takes (244) to every class number, with the product over the class group, and contains the modulus of (240) and the values under (214) at class number 1. (248) pairs its terms, by the argument for the real ratios at class number 1, and contains (245). (249) takes (236) to every class number, without the argument of its constant. (250) gives the sign of the factor of (248) at a class it fixes, as (236) does at $`m = N`$. (251) is (247) at $`N \equiv 1 \pmod 4`$, over the classes of discriminant $`-\lvert D \rvert N`$ as in (233), (252) is (247) at the orders of odd conductor, and (253) at every conductor, where the √k of (247) becomes $`e^{\Lambda(k)/2}`$ and $`D_0 = -3`$ adds $`e^{\Lambda(f)/3}`$.
- (52) squared is (53) at $`d = 7`$. (213) gives each term of Hopkins's sum in (52), sign included, from the Lagrangian of its class in $`\mathcal O_K^2`$. (217) gives the sign of the sum: the class number mod 4, against the principal term. (214) gives the terms that vanish at the five fields where 2 is inert, those whose class has that Lagrangian. (215) counts them as Gross points of the quaternion algebra ramified at $`d`$ and $`\infty`$. (216) gives $`U(p)`$ of (53) mod 4 from the lattice of the principal form.

## 3. Counts of ternary forms

(26)–(29) and (45) give the integers of family 2 as differences of ternary counts, as Tunnell does with the $`A - 2B`$ and $`C - 2D`$ of (3)–(6). (29) and the first line of (45) come from Waldspurger's theorem in Purkait's form ([twists-29.md](../proofs/twists-29.md), [twists-45.md](../proofs/twists-45.md)). (190) gives the imaginary twists of the curves of conductor $`d^2`$, of rank 1, from weighted counts: each point has a character weight mod an auxiliary prime and mod $`d`$.

## 4. The integer mod p is a Taylor coefficient

Mod $`p`$, the integer of family 2 is a Taylor coefficient of the theta constant at the base point, of index $`(p - 1)/r`$: (5), (6), (11), (12), (15), (16), (17), (18), (38), (39), (40), (46), and the congruences of (22)–(25), (52), (53), (55)–(63), (228)–(231), (235), (239) and (241).

- (16) is (5) and (6) at $`n = 1`$, and by CRT it gives $`A - 2B`$ and $`C - 2D`$ at every $`n`$.
- (18) carries them to $`p^2`$.
- (235) puts (53), (58), (228), (230) and (231) in one form at every conductor, and (239) carries it to the conductors at 2 over $`\mathbb Q(\sqrt{-7})`$. (241) is its first line over $`\mathbb Q(\sqrt{-2})`$.
- (39) with (42) at $`k = (p + 1)/2`$ gives (12) squared at $`p \equiv 1 \pmod{12}`$ and (40) at $`p \equiv 3 \pmod 4`$.

## 5. Central values of higher weight as squares

$`L(\psi^{2k-1} \otimes \chi, k)`$, over the period, is a square: (41)–(44), (159), (163)–(165) and (168).

- (163) is (159) at $`n \equiv 1 \pmod 8`$, and (168) is (165) at $`n = 1`$, with $`m_{1,j}`$ a value of the polynomials of family 7.
- The lines of (159) and (163)–(165) hold at every character, as in family 1 ([sqrt-2-lines.md](../proofs/sqrt-2-lines.md)).

## 6. Rodriguez Villegas's B(1, p)

Sums $`\sum_n \chi(n^2 + d)\, \theta_{1/2}\bigl((n + \sqrt{-d})/p\bigr)`$, with a quartic $`\chi`$, are a constant times the integer of family 2: (32)–(37) and (51), with (17) and (38) mod $`p`$.

## 7. Recursions at supersingular primes

The integers $`m_{n,j}`$ of (165) and their analogues over other fields satisfy recursions mod $`p`$ in $`j`$: (166), (167) and (169)–(175).

- (175) is (172) before the reduction, and at the split primes it proves (167).

## 8. The 2-part of BSD

The 2-adic valuation of the integers of family 2 at twists by products of primes and by S-units is a floor plus a term from a Rédei matrix or the 2-Selmer group: (54), (64)–(126), (128) and (129). They come from the BSD formula of Burungale and Flach and the 2-converse of Burungale and Tian ([two-adic.md](../proofs/two-adic.md)). The most general are (118), (121) and (123)–(125), which bound $`v_2`$ by the corank or the 2-Selmer rank, and (126) for the quartic twists. (128) is the 3-part at the sextic twists.

- At one prime, (72)–(74) are (54), (58) and (64); (75) and (76) are (65) and (66); (88)–(90) are (70), (69) and the second line of (71); and (86) is (67).
- Shape repeats: (103)–(107) of (72) and (73), (110) of (86) and (87), (119) of (117) at $`u = 1`$, (121) of (118), (122) of (110), (116) and (117), (124) and (125) of (123), and (128) and (129) of (126).
- (118) contains (85), carried to the S-unit twists.

## 9. Root numbers

(127), (130)–(133) and (136) give the root numbers of the twists of family 8 in closed form, at $`L = 0`$ too. (132), (133) and (136) are (131) over the other fields and at weights 4 and 6.

## 10. Congruences between weights

Central values at different weights, linked mod powers of $`p`$: (48)–(50) for the curves themselves, and (134), (135) and (137)–(156) for the twists of family 8 at weights 2 to 64.

- (48) ties the weight $`(p + 1)/2`$ to weight 2 mod $`p`$, and (49) carries it to every weight at split $`p`$. Squared, (17) is (48) for 49a1, and (39) is (48) for 36a1 and its twists.
- (137) contains (134) and (135).
- (139) follows from (138) at $`a = 1`$, but not at $`a = 2`$.
- (145) is (140) at $`j = 0`$ and 1, and (150) and (151) are the floor and the next digit at every inert odd $`p`$.

## 11. Derivatives at a CM point

(47) gives the third branch of Rodriguez Villegas and Zagier as the Taylor coefficients of $`\eta^3`$ at the CM point.

## Open cells

Where a family covers some fields and not others:

- Family 1 has every quadratic twist of 2-power conductor at $`\mathbb Q(i)`$, $`\mathbb Q(\sqrt{-2})`$, $`\mathbb Q(\sqrt{-3})`$ and $`\mathbb Q(\sqrt{-7})`$. That is four curves at $`\mathbb Q(i)`$, with the quartic twists, two at $`\mathbb Q(\sqrt{-2})`$, where the twist by $`-8`$ is that of the field, four at $`\mathbb Q(\sqrt{-3})`$ with (181), and (179) at $`\mathbb Q(\sqrt{-7})`$, where 2 splits. Over $`\mathbb Q(\sqrt{-3})`$ the cubic twists by 2 are $`y^2 = x^3 + 4`$ and $`y^2 = x^3 + 16`$, which is $`x^3 + y^3 = 1`$. (182) gives the first at $`\Phi(w) = 1`$ and $`\omega^2`$, and $`L = 0`$ at $`\omega`$. The second has $`L = 0`$ at $`\Phi(w) \ne 1`$ by (182), and its line at $`\Phi(w) = 1`$ is (183), at every $`N`$ by (180). At the five inert fields one curve has a line. There the twists by $`-4`$, 8 and $`-8`$ are $`E \otimes \Phi`$ with $`\Phi`$ a ring class character of conductor $`2^a n`$, as $`\chi_D \circ N`$ is trivial on $`\mathbb Z`$. [inerttwists.py](../laws/inerttwists.py) finds no line for them at $`d = 11`$ and 19: at no $`\tau = (b + jn^2 + \sqrt{-d})/(2^e n^2)`$ with $`e \le 8`$ do the theta sums over $`k \bmod 8`$ match their lines, while those of (177) match to $`10^{-15}`$. [inerttwists_wide.py](../laws/inerttwists_wide.py) fits each line at several points $`(c + \sqrt{-d})/(2^e n^2)`$ at once, $`e \le 8`$, at $`c`$ odd and at $`c`$ even, with weights on $`k`$ up to mod 64: at $`d = 11`$ the best residual is 0.09 at $`-4`$ and 0.35 at $`\pm 8`$, while (177) fits to $`10^{-15}`$. Nor are the twisted lines sums of the norm-form thetas of $`\mathcal O_K`$ split by class mod $`8\mathcal O_K`$ at $`z/(2^j d)`$, $`-2 \le j \le 6`$: residual 0.6 to 0.7, against $`10^{-13}`$ for (177). By their root numbers the lines left are $`L(E^{(-4n)}, 1)`$ at $`n \equiv 1 \pmod 4`$ and $`L(E^{(-8n)}, 1)`$ at every $`n`$. Their values are Waldspurger's: at $`d = 11`$, [inert_waldspurger.py](../laws/inert_waldspurger.py) checks for every fundamental $`-m \ge -600`$ with $`11 \nmid m`$ that $`\sqrt{11m}\, L(E^{(-m)}, 1)/(2\Omega)`$ is $`2g_+(m)^2`$ at $`(-m/11) = 1`$ and $`g_-(m)^2`$ at $`(-m/11) = -1`$, where $`\Omega`$ is the real period and $`g_\pm`$ are the forms of Kohnen's plus space of weight 3/2 and level 484 with the Hecke eigenvalues of $`E`$, each supported on its class. Unlike Tunnell's forms and those of (45), these are no sums of ternary theta series: none of level dividing $`4 \cdot 11^3`$ has the eigenvalues of $`E`$, while the same search finds Tunnell's at level 128. This holds at every level: a coefficient of such a sum is a toric period, over an imaginary quadratic field $`K`$, of an eigenform on a definite quaternion algebra, so by Waldspurger's formula its square is a multiple of $`L(E, 1)\, L(E^{(d_K)}, 1)`$, and $`L(E, 1) = 0`$. Weighted counts escape this: (190) on [inert-2.md](inert-2.md#every-imaginary-twist) writes these forms, at all five fields, as ternary counts weighted by characters mod an auxiliary prime $`q`$ and mod $`d`$, whose coefficients are periods twisted by $`\chi_{-q}`$. So it gives every imaginary twist, those by $`-4n`$ and $`-8n`$ included.
- Family 2 at every character: the signs are known at quadratic $`\varphi`$, at every $`\varphi`$ of order dividing 4 at each prime $`\equiv 1 \pmod 4`$ by (185) and (188), odd $`\varphi`$ included, and at every $`\varphi`$ of order dividing 6 at each prime $`\equiv 1 \pmod 6`$ by (184). At order 8, (193) gives the sign of $`(S_\psi S_{\psi^5})^4`$, the norm to $`\mathbb Q(i)`$ of the eighth power, and (195) gives that norm at every order. At orders prime to 4, (197) gives the product over all of $`(\mathbb Z/m)^\times`$ itself, the norm at $`4 \nmid m`$, as an integer times a power of one number $`Q`$. At orders 4 and 12 over $`\mathbb Q(\sqrt{-3})`$, (194) gives $`(U_\psi U_{\psi^7})^3`$ as an integer cube. At order 4, $`\psi^7 = \bar\psi`$ and its root is $`\beta_\psi`$ of (201), which (212) gives at a prime, sign included, from $`\mathcal O/3\mathcal O`$ alone through (202). At order 12 the sign stays open, and (196) gives the sixth power of the norm to $`\mathbb Q(\sqrt{-3})`$ at every order, with the sign of (184) at orders $`3^k`$ and $`2 \cdot 3^k`$. At orders prime to 3, (198) gives the product over all of $`(\mathbb Z/m)^\times`$ itself, the norm at $`3 \nmid m`$, as an integer times $`(c \bar\Pi)^{\varphi(m)/2}`$. At a prime, (207) and (212) give the signs of the integers of (197)–(200) from the supersingular curve. Families 1 and 5 give only $`\lvert \theta \rvert^2`$ elsewhere.
- Family 2's elliptic products exist at all nine fields of class number 1: (1), (7), (160)–(162), (186) and (187). There (189) gives the theta squares with their signs at $`\varphi = (\cdot/n)`$. At characters of higher order, whose values leave $`K`$, (176) and (177) give $`\lvert \theta_\varphi \rvert^2`$, and (199) gives the product over all of $`(\mathbb Z/m)^\times`$ as an integer times a power of the number of (189). (200) does the same over $`\mathbb Q(\sqrt{-2})`$ with the number of (158), and (197) and (198) over $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-3})`$. (201) splits all four into pairs $`\vartheta_\psi \vartheta_{\bar\psi}/Q`$ in $`\mathbb Z[\zeta_m]^+`$, so the open sign of each integer is that of a norm. (202) makes the pairs of one parity the character sums of one integer function, bounded at a prime by 1, 2, 4, 6 or 20, over every field and parity, over $`\mathbb Q(i)`$ once $`Q`$ carries the sign of quartic reciprocity. (203) makes its sum of squares the coefficient at $`p`$ of a weight-2 form of level 11, 19, 27, 43, 49, 64, 67, 163 or 256, the level $`d`$ itself at the inert $`d`$. There (204) explains it: $`\lvert e \rvert`$ is a function on the supersingular $`j`$ mod $`d`$, read at the $`p`$-isogenies of $`j = 1728`$, and Brandt matrices are weight-2 forms. (218) finds the same $`\varphi_d`$ as the moduli of the terms of Hopkins's sum, which Pacetti's Theorem 62 makes twice the Brandt eigenvector of level $`d^2`$ for the CM form. (219) carries Hopkins's sum to $`p \equiv 1 \pmod 4`$ over the classes of discriminant $`-dp`$, and (221) gives its sign at $`d = 7`$. (205) gives its value at 1 from $`\lambda \bmod 2`$: zero exactly when $`p = x^2 + dy^2`$. (206) extends it: the value at $`a/c`$ depends only on $`\lambda \bmod a^2 + c^2`$, times 4 over $`\mathbb Q(\sqrt{-2})`$ and 8 over $`\mathbb Q(i)`$. (207) gives the function itself, sign included, at the six fields of (199): mod $`\sqrt{-d}`$, $`\lambda e_g`$ is a constant times the Eisenstein series of weight $`(d + 1)/2`$, which is $`\theta_K`$ mod $`d`$, at the curve $`E/(1 + g\, i)\ker\lambda`$. The theta series of $`\mathbb Z[i]`$ at a CM point of $`K`$ reduces to that of $`\mathcal O_K`$ at a curve isogenous to $`\mathbb C/\mathbb Z[i]`$, and (204) and (206) follow there. (208) extends the function at even $`\psi`$ to the $`p + 1`$ lines, the line $`p \mid k`$ set by the ring class field of discriminant $`-256`$, $`-108`$ or $`-128`$, and gives (203) and (206), with its sign, at even $`\psi`$ over $`\mathbb Q(i)`$, $`\mathbb Q(\sqrt{-2})`$ and $`\mathbb Q(\sqrt{-3})`$. (209) reads the same form at every $`n`$: over the lattices of index $`n`$, the points of $`T_n`$, the sum of squares is its $`n`$-th coefficient. At the five fields $`d \ne 7`$ that is (204) at every lattice, through Eichler's Brandt matrices. (210) finds the same shape over Family 1 and at $`d = 7`$: a few values, each level set a weight-2 form, as if read on a set of classes. (211) finds the classes: $`e`$ is a function on a finite graph whose edges are the $`p`$-isogenies, with three vertices over $`\mathbb Q(\sqrt{-3})`$, $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-2})`$ and two at $`d = 7`$, and Hecke matrices $`B(p)`$ in closed form in $`a_p`$ of $`f_{27a}`$, $`f_{64a}`$, the CM forms of level 256 and $`f_{49a}`$. Over $`\mathbb Q(\sqrt{-3})`$, (212) names them: they are the classes mod 3 of the endomorphisms of the supersingular curve in characteristic 3, as (207) reads the inert $`d`$ on the curve mod $`d`$. Over $`\mathbb Q(\sqrt{-2})`$ and $`\mathbb Q(i)`$ it reads $`e`$ itself, sign included, from the classes mod a power of the prime over 2.
