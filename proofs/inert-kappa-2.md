# The fit of κ(q) as the formula of (256) at a generator

[inert-kappa.md](inert-kappa.md) finds an exact affine fit of $`\kappa(q)`$ in the symbols of one normalized generator of a prime of $`F`$ at $`d = 11`$ and $`67`$, and no affine fit at $`d = 19`$, $`43`$, $`163`$. This page proves that the fit is the formula of that page with $`\alpha`$ replaced by the generator, in full at $`d = 11, 67`$, and finds the correction at the other $`d`$. It also says what is data. The scripts are the parts `oor`, `defect`, `normal` and `share` of [inert_kappa_field.py](../laws/inert_kappa_field.py), with output in [inert_kappa_field.txt](../results/inert_kappa_field.txt). Notation of [inert-kappa.md](inert-kappa.md), [inert-base.md](inert-base.md) and [inert-h6.md](inert-h6.md). The next section states the result at every $`d`$, proved in [inert-kappa-3.md](inert-kappa-3.md); $`\nu(\xi'')`$, $`\xi''`$, $`R_s`$, $`R_2`$, $`N_{3@j}`$ are defined below.

## The fit at a normalized generator, at every $`d`$

[inert-kappa-3.md](inert-kappa-3.md) proves that the fit holds at one explicit generator at each $`d`$ (its Theorem 5, with Theorems 3 and 4 and the proofs). Here $`g`$ is a totally positive element of $`F`$ whose ideal is $`\mathfrak Q_2'`$ times primes over $`d`$, with $`N_{F/L}(g)\,\xi''`$ a square (a power of $`\xi_E`$ at $`d = 43, 163`$), chosen by the rule of the table. For every eligible $`q`$:

```math
\kappa(q) = P_2 + [q \equiv 3 \bmod 4] + N_{3@1}(g) + N_{3@2}(g) + R_s(g) + R_2(g), \qquad R_s(g) = 0 .
```

| $`d`$ | rule for $`g`$ |
|---|---|
| 11, 67 | any totally positive generator of $`\mathfrak Q_2'`$ (Theorem 2 below: every generator of $`\mathfrak Q_2'`$ works, with its own $`R_s`$) |
| 19 | a totally positive generator $`g_0`$ of $`\mathfrak Q_2'`$, times a fixed totally positive unit $`\eta_0`$ if $`(N_{F/L}(g_0), t - 4)_{w_2} = -1`$ |
| 43, 163 | a totally positive generator of $`\mathfrak Q_2'`$ if $`\nu(\xi'') = 0`$, of $`\mathfrak Q_2' \mathfrak W_a \mathfrak W_b`$ if $`\nu(\xi'') = 1`$, where $`\nu(\xi'')`$ is a Frobenius bit of $`q`$ ([inert-kappa-3.md](inert-kappa-3.md), Lemma 6) |

At $`d = 43, 163`$ a totally positive generator of $`\mathfrak Q_2'`$ alone is admissible at the $`q`$ with $`\nu(\xi'') = 0`$ only, one half of them.

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`q`$ an eligible prime (inert in $`K`$, $`P_E \in 2E(\mathbb F_q)`$), $`S_0 = \{2, d\}`$, $`\sigma`$ the non-trivial automorphism of $`F / L`$, and $`\nu(x) = [x \text{ is nonzero at } d]`$ as in [inert-h6.md](inert-h6.md). $`F`$ has class number 1 (PARI, certified at the five $`d`$ in [inert-h6.md](inert-h6.md)), so $`F(S_0, 2)`$ is the group of $`S_0`$-units modulo squares, of rank 7, 8, 9, 7, 9 at the five $`d`$. $`L(S_0, 2)`$ has rank 5. $`F/L`$ splits at $`\mathfrak q_1`$ and at $`\mathfrak q_2`$, and $`\sigma`$ exchanges the two primes over each. Let $`\mathfrak Q_1, \mathfrak Q_1'`$ be the primes of $`F`$ of degree 1 over $`q`$ and $`\mathfrak Q_2, \mathfrak Q_2'`$ those of degree 2, with $`\mathfrak Q_1, \mathfrak Q_2`$ aligned with $`H`$ as in the formula, and $`\varpi`$ a generator of $`\mathfrak Q_2'`$. Let $`\xi''`$ be the class of $`G_q \setminus \langle \xi_E \rangle`$ used for $`\alpha`$: the one with $`\nu(\xi'') = 0`$ where $`\nu(\xi_E) = 1`$ ($`d = 11, 19, 67`$, the only one that has an $`\alpha`$, [inert-h6.md](inert-h6.md)), either one at $`d = 43, 163`$. The bits of the fit, at a generator $`g`$ of $`\mathfrak Q_2'`$ (the script takes $`g = \hat\varpi`$, the generator of PARI times a unit of $`F`$):

- $`N_{3@j}(g)`$ is the quadratic symbol of $`g`$ at the $`j`$-th prime in the order $`\mathfrak Q_1, \mathfrak Q_1', \mathfrak Q_2, \mathfrak Q_2'`$ ($`j = 0, 1, 2`$).
- $`R_{s}(g) = [g \lt 0]`$ at the second real place of $`F`$.
- $`R_{2}(g) = [(g, z_D)_{F_w} = -1]`$ at the first prime over 2, with $`D = -q`$ as in the formula.

## Statement

For $`x \in F^\times`$ put $`\Phi_q(x) = R_2(x) + R_s(x) + [(-q, x)_{\mathfrak Q_1} (-q, x)_{\mathfrak Q_2} = -1]`$ with these fixed choices of the prime over 2, the real place and the aligned primes. Each term is a character of $`F^\times / F^{\times 2}`$.

**Theorem 1.** Let $`g`$ be a generator of $`\mathfrak Q_2'`$ and $`\zeta = N_{F/L}(g)\, \xi'' \in L^\times / L^{\times 2}`$.

1. $`\zeta \in L(S_0, 2)`$ and $`\zeta = N_{F/L}(u)`$ for some $`u \in F(S_0, 2)`$, unique modulo the image of $`L(S_0, 2)`$. The element $`\alpha = g u`$ is admissible: $`(\alpha)`$ is supported on the primes over $`2`$, $`d`$, $`q`$ and $`N_{F/L}(\alpha) \equiv \xi''`$.
2. $`\kappa(q) = P_2 + [q \equiv 3 \bmod 4] + N_{3@1}(g) + N_{3@2}(g) + R_s(g) + R_2(g) + \Gamma`$, with $`\Gamma = [\zeta \text{ is a nonsquare at } \mathfrak q_1] + \Phi_q(u)`$.
3. If $`\zeta`$ is a square then $`g`$ is admissible, $`u = 1`$ and $`\Gamma = 0`$. The same holds for the generator $`g' = g u`$ in place of $`g`$, at every $`d`$: $`\kappa(q) = P_2 + [q \equiv 3 \bmod 4] + N_{3@1}(g') + N_{3@2}(g') + R_s(g') + R_2(g')`$ with $`g'`$ as in part 1, whose $`\zeta`$ is a square.

**Theorem 2 ($`d = 11, 67`$).** For every eligible $`q`$ and every generator $`g`$ of a prime of $`F`$ of degree 2 over $`q`$, $`N_{F/L}(g) \equiv \xi''`$. So $`g`$ is admissible, and $`\kappa(q) = P_2 + [q \equiv 3 \bmod 4] + N_{3@1}(g) + N_{3@2}(g) + R_s(g) + R_2(g)`$, which is the fit of [inert-kappa.md](inert-kappa.md), for every eligible $`q`$ and every choice of $`g`$, not only for the normalized generator.

## Proof of Theorem 1

**Valuations.** The ideal $`(g) = \mathfrak Q_2'`$, and $`F/L`$ splits at $`\mathfrak q_2`$ with $`\mathfrak Q_2' \cap L = \mathfrak q_2`$ of residue degree 1 over it, so $`(N_{F/L}(g)) = \mathfrak q_2`$. A class of $`G_q`$ nonzero at $`q`$ has odd valuation at $`\mathfrak q_2`$ and even at $`\mathfrak q_1`$ ([inert-base.md](inert-base.md), Step 4 and Lemma Q), and $`\xi''`$ is such a class. At every other prime outside $`S_0`$ both factors are units up to squares. So $`\zeta`$ has even valuation outside $`S_0`$, and as $`L`$ has class number 1, $`\zeta \in L(S_0, 2)`$.

**The norm.** By [inert-h6.md](inert-h6.md), Theorem 1 with $`S = S_0`$ (the argument holds for $`T = \emptyset`$), $`\zeta = N_{F/L}(u)`$ for some $`u \in F(S_0, 2)`$ exactly where $`(\xi_E, \zeta)_w = 1`$ at every place $`w`$ of $`L`$ over $`2`$, $`d`$ and $`\infty`$. For $`w`$ of $`L`$ the symbol $`(\xi_E, N_{F/L}g)_w = \prod_{W \mid w} (\xi_E, g)_{F_W} = 1`$ by the projection formula, as $`\xi_E`$ is a square in $`F`$. And $`(\xi_E, \xi'')_w = 1`$ at every $`w`$ by [inert-h6.md](inert-h6.md), Theorem 2 (the symbols are $`-1`$ only if $`\nu(\xi_E) = \nu(\xi'') = 1`$, which the choice of $`\xi''`$ excludes). So $`u`$ exists. If $`N_{F/L}(u') \equiv \zeta`$ too, then $`N_{F/L}(u u')`$ is a square, $`= l_0^2`$, and by Hilbert 90 $`u u' \equiv l_0\, N_{F/L}(z)`$ modulo $`F^{\times 2}`$ lies in $`L^\times`$ (Proposition 7 of [inert-base.md](inert-base.md)), and it has even valuation outside $`S_0`$, so it is in the image of $`L(S_0, 2)`$. The element $`g u`$ has $`(gu) = \mathfrak Q_2' \cdot (\text{primes over } 2, d)`$ and $`N_{F/L}(gu) \equiv N_{F/L}(g) \zeta \equiv \xi''`$. This is part 1.

**The formula at $`\alpha = gu`$.** [inert-base.md](inert-base.md), Corollary 4 holds for every admissible $`\alpha`$, and every term of it is a character of $`\alpha`$ with the fixed choices above (they agree at the other choices for an admissible $`\alpha`$: the two real places by $`\alpha \cdot \sigma\alpha = \xi'' \gt 0`$, the two primes over 2 in type A by $`(\alpha, D)_{P_1} (\alpha, D)_{P_2} = (\xi'', D)_{L_w} = 1`$, and the pair $`\mathfrak Q_1, \mathfrak Q_2`$ by the alignment). Hence

```math
\kappa(q) = [H \notin 2E(\mathbb F_q)] + \Phi_q(g) + \Phi_q(u), \qquad [H \notin 2E(\mathbb F_q)] = 1 + P_2 .
```

The second equality is the data of [inert-kappa.md](inert-kappa.md), checked at every $`q`$ of the runs below, and proved for $`q \equiv 3 \bmod 4`$ by Remark 1 of [inert-base.md](inert-base.md) and for $`q \equiv 1 \bmod 4`$ by the choice of the half $`H \in 2E`$ ($`P_2 = 1`$ there as $`4 \nmid q + 1`$).

**The symbols of $`g`$.** $`g`$ is a unit at $`\mathfrak Q_1`$, $`\mathfrak Q_1'`$ and $`\mathfrak Q_2`$. At a prime of degree 1 the symbol $`(-q, g)_{\mathfrak Q}`$ is the Legendre symbol of $`g`$ (a unit against the uniformizer $`-q`$), and at $`\mathfrak Q_2`$, with $`F_{\mathfrak Q_2} = \mathbb Q_{q^2}`$, it is $`(-q, N g)_q`$, which is the quadratic character of $`g`$ in $`\mathbb F_{q^2}`$. So $`[(-q, g)_{\mathfrak Q_1} (-q, g)_{\mathfrak Q_2} = -1] = N_{3@0}(g) + N_{3@2}(g)`$. $`\sigma`$ exchanges $`\mathfrak Q_1`$ and $`\mathfrak Q_1'`$, so $`N_{3@0}(g) + N_{3@1}(g)`$ is the Legendre symbol of $`N_{F/L}(g) = \zeta \xi''`$ at $`\mathfrak q_1`$. By Lemma Q of [inert-base.md](inert-base.md) the symbol of $`\xi''`$ at $`\mathfrak q_1`$ is $`[q \equiv 1 \bmod 4]`$, so

```math
N_{3@0}(g) = N_{3@1}(g) + [q \equiv 1 \bmod 4] + [\zeta \text{ is a nonsquare at } \mathfrak q_1] .
```

With $`1 + [q \equiv 1 \bmod 4] = [q \equiv 3 \bmod 4]`$ this is part 2. Part 3: if $`\zeta`$ is a square then $`u = 1`$ is a solution, and $`\Gamma = 0`$. The generator $`g' = g u`$ has the same shape ($`u`$ is a unit at the primes over $`q`$), with $`N_{F/L}(g') \equiv \xi''`$, so the same steps with $`\zeta = 1`$ give the fit for $`g'`$. $`\square`$

## Proof of Theorem 2

Let $`d \in \{11, 67\}`$, where $`\xi_E`$ is nonzero at $`2`$ (type B) and at $`d`$ ($`\nu(\xi_E) = 1`$), and let $`g`$ generate a prime of degree 2 over $`q`$. By Theorem 1, $`\zeta = N_{F/L}(g)\, \xi'' \in N_{F/L} F(S_0, 2)`$.

**(a) The real signs of $`g`$ agree.** The script checks the following exact facts at both $`d`$: $`h(F) = 1`$, the narrow class number $`h^+(F) = 2`$ (`bnrinit`; $`h(F)`$ and the units are certified by `bnfcertify`, and $`h^+(F) = h(F)\, 2^{r_1}`$ over the number of sign vectors of units is checked, so this is exact), and $`\lvert \mathrm{disc}(FK) \rvert = \mathrm{disc}(F)^2`$, so $`FK / F`$ is unramified at the finite places and, being non-trivial, is the narrow Hilbert class field. A prime of degree 2 over $`q`$ has residue field $`\mathbb F_{q^2}`$ and completion containing $`\mathbb Q_{q^2} = K_q`$ ($`q`$ is inert in $`K`$), so it splits in $`FK`$, and is trivial in the narrow class group. So it has a totally positive generator. The norms of the units of $`F`$ are squares in $`L`$ (script, all four generators of the unit group), so every unit has equal signs at the two real places, and so does every generator of the prime. Hence $`N_{F/Q}(g) = q^2 \gt 0`$ and $`N_{F/L}(g) \gt 0`$ at the real place of $`L`$. The same data show the contrast: the primes of $`F`$ of degree 1 of prime norm $`p \lt 400`$ have generators with different signs exactly where $`(-d/p) = -1`$ (58 of 58 at $`d = 11`$, 60 of 60 at $`d = 67`$).

**(b) The local classes of $`\zeta`$ at 2 and $`d`$.** Let $`w \in \{2, d\}`$ and $`P_w = H^1(\mathbb Q_w, V)`$, the classes of $`L \otimes \mathbb Q_w`$ with square norm. It has dimension 2 (at 2 by the Euler characteristic, with $`h^0 = h^2 = 0`$ by H1 and $`\dim V = 2`$; at $`d`$ as $`h^1 = h^0 + h^2`$ with $`h^0 = h^2 = 1`$) and a non-degenerate pairing, the sum over $`w' \mid w`$ of the Hilbert symbols ([inert-h6.md](inert-h6.md), Step 3; [inert-base.md](inert-base.md), Step 4). $`(N_{F/L}g)_w`$ lies in $`P_w`$, as its norm to $`\mathbb Q`$ is $`N_{F/Q}(g) = q^2`$, and it is orthogonal to $`\xi_{E,w}`$ by the projection formula as above. $`\xi_{E,w} \ne 0`$ is isotropic (it is the class of a point of $`E(\mathbb Q_w)`$), and in a non-degenerate plane the orthogonal line of an isotropic vector is the line it spans: $`(N_{F/L}g)_w \in \{0, \xi_{E,w}\}`$. The class $`\xi''`$ lies in the image of $`E^{(D)}(\mathbb Q_w)/2`$, a line that holds $`\xi_{E,w}`$ (because $`\xi_E \in G_q`$), so $`\xi''_w \in \{0, \xi_{E,w}\}`$ too. So $`\zeta`$ is locally in $`\langle \xi_E \rangle`$ at $`2`$ and at $`d`$, and positive at $`\infty`$.

**(c) The finite check.** The script computes the 32 classes of $`L(S_0, 2)`$ and finds that those that are positive and locally in $`\langle \xi_E \rangle`$ at the primes over 2 and over $`d`$ are $`\{1, \xi_E\}`$, and that $`\xi_E`$ is not in $`N_{F/L} F(S_0, 2)`$ (the image has 8 elements, the norms of the 7 basis elements are in the output). So $`\zeta = 1`$. $`\square`$

## What differs at $`d = 19, 43, 163`$

Theorem 2 needs three things, and each fails at some $`d`$. The table is from `--part defect` ($`q \le 10^6`$ at $`d = 19, 43, 163`$ and $`q \le 5 \cdot 10^5`$ at $`d = 11, 67`$, at every eligible $`q`$). $`\hat g`$ is the normalized generator of $`\mathfrak Q_2'`$ of the script and $`\zeta`$ is its class as above, in the basis of $`L(S_0, 2)`$ of the script.

| $`d`$ | $`\xi_E`$ at 2, at $`d`$ | $`h(F)`$, $`h^+(F)`$ | $`FK/F`$ unramified | rank $`N F(S_0, 2)`$ | rank $`N(\mathcal O_F^\times)`$ | classes $`\zeta`$ | $`\hat g`$ admissible | equal real signs | eligible $`q`$ | $`\Gamma = 1`$ |
|---|---|---|---|---|---|---|---|---|---|---|
| 11 | nonzero, nonzero | 1, 2 | yes | 3 | 0 | 0 | 10,449 | 10,449 | 10,449 | 0 |
| 67 | nonzero, nonzero | 1, 2 | yes | 3 | 0 | 0 | 10,454 | 10,454 | 10,454 | 0 |
| 19 | trivial, nonzero | 1, 2 | yes | 4 | 1 | 0, 8 | 9,835 | 19,607 | 19,607 | 4,864 |
| 43 | nonzero, trivial | 1, 1 | no | 5 | 2 | 0, 6, 24, 30 | 9,910 | 19,623 | 19,623 | 4,814 |
| 163 | nonzero, trivial | 1, 1 | no | 5 | 2 | 0, 8, 22, 30 | 9,746 | 9,746 | 19,658 | 4,869 |

"Admissible" counts the $`q`$ at which $`\zeta`$ is trivial, or is $`\xi_E`$ where both classes $`\xi'', \xi_E \xi''`$ have an $`\alpha`$ ($`d = 43, 163`$): then $`\hat g`$ itself is admissible and the fit of [inert-kappa.md](inert-kappa.md) holds. At $`d = 19`$ it counts $`\zeta = 1`$ only.

- **$`d = 19`$ (type A at 2).** Step (a) holds: $`h^+(F) = 2`$, $`FK / F`$ is unramified, the signs of the generators agree at all 19,607 $`q`$ and the degree-1 primes have mixed signs exactly where $`(-d/p) = -1`$ (56 of 56). Step (b) holds at $`d`$ but not at 2, where $`\xi_E`$ is trivial and the plane $`P_2`$ is not cut down to a line. So $`\zeta \in \{1, 8\}`$ (class 8 is a basis element of $`L(S_0, 2)`$), at half of the $`q`$, independently at the two primes of degree 2. The class 8 is the norm of a unit of $`F`$ ($`N(\mathcal O_F^\times)`$ has rank 1): $`\zeta`$ is the norm of a unit at 19,607 of 19,607 $`q`$. By Theorem 1 the generator $`g \eta`$, with $`\eta`$ a unit with $`N_{F/L}(\eta) \equiv \zeta`$, is admissible, and the fit of the page holds for it. So at $`d = 19`$ a normalization by units alone works, if the unit is chosen by $`N_{F/L}(\eta) \equiv \zeta`$ and not by four symbols. The fits of [inert-kappa.md](inert-kappa.md) have no column that sees $`\zeta`$: their ray class bits are $`R_d`$, $`R_s`$, $`R_2`$ only, and not the Hilbert symbols of the generator with elements of $`L`$ at the primes over 2 and $`d`$.
- **$`d = 43, 163`$ ($`\xi_E`$ trivial at $`d`$).** Step (a) fails: $`h^+(F) = 1`$, so a prime of degree 2 has generators of both sign types, and which one $`\hat g`$ is depends on the units that `bnfinit` returns: at $`d = 43`$ $`\hat g`$ has equal signs at 9,910 of the 19,623 $`q`$ on one machine and at all of them on another. What does not depend on that choice: $`\zeta`$ lies in $`N(\mathcal O_F^\times) + \langle \xi_E \rangle`$ at 9,910 of 19,623 $`q`$ at $`d = 43`$ and 9,746 of 19,658 at $`d = 163`$, and at the other $`q`$ no unit multiple of $`\hat g`$ is admissible, so $`u`$ must have valuation at the primes over 2 or $`d`$. Step (b) at 2 allows 4 classes for a generator with equal signs ($`\{0, 6, 24, 30\}`$ at $`d = 43`$ and $`\{0, 6, 8, 14\}`$ at $`d = 163`$ in the basis of the script, with $`\xi_E`$ the class 24 and 8), and at $`d = 43`$ all four occur. For a totally positive generator, $`\zeta \in \{1, \xi_E\}`$ exactly where $`\xi''`$ has even valuation at $`d`$ ([inert-kappa-3.md](inert-kappa-3.md), Theorem 3). The class of $`\zeta`$ modulo $`N(\mathcal O_F^\times) + \langle \xi_E \rangle`$ is a bit of the prime $`\mathfrak Q_2'`$, as the next paragraph shows.
- **$`\zeta`$ is a ray class bit.** At every $`q`$ of every run each of the 5 coordinates of $`\zeta`$ is an $`\mathbb F_2`$-affine function of the Hilbert symbols of $`\hat g`$ with 14 elements of $`L`$ at the primes of $`F`$ over 2 and $`d`$ (52 to 80 bits), its signs at the real places, the flags of $`\xi''`$ at 2 and at $`d`$ and $`q \bmod 8`$ (the 2-adic class of $`D`$). This is the identity $`(N_{F/L} g, a)_w = \prod_{W \mid w} (g, a)_W`$ (projection formula) with $`(\xi'', a)_w`$ being 0 or the symbol of the line of $`E^{(D)}(\mathbb Q_w)/2`$, and $`L(S_0, 2) \to \prod_w L_w^\times / \square`$ injective ([inert-h6.md](inert-h6.md), Step 2). So $`\zeta`$, hence $`u(\zeta)`$ and $`\Gamma`$, are functions of the Frobenius of $`\mathfrak Q_2'`$ in the ray class field of $`F`$ of conductor $`8 d \infty`$ and of the Frobenius of $`q`$ in the Kummer extension $`F(\sqrt{F(S_0, 2)})`$ (the bits $`\Phi_q(b_j)`$). The control, a shuffled non-constant coordinate of $`\zeta`$ on the same bits, has no solution.

## The fit at every $`d`$

By Theorem 1, part 3, for $`g' = \hat g\, u(\zeta)`$, where $`u(\zeta)`$ is the solution of $`N_{F/L}(u) \equiv \zeta`$ that the script's elimination returns (a fixed $`\mathbb F_2`$-linear function of the class of $`\zeta`$ on the image of the norm), $`\kappa = P_2 + [q \equiv 3 \bmod 4] + N_{3@1}(g') + N_{3@2}(g') + R_s(g') + R_2(g')`$, with the symbols $`N'_{3@j}`$ of $`g'`$. The script checks it at every eligible $`q`$ of the runs, with the control that dropping a term fails and that shuffled $`\kappa`$ has no solution on the same columns:

| $`d`$ | eligible $`q`$ | exact formula $`\kappa = [H \notin 2E] + \Phi_q(\hat g) + \Phi_q(u)`$, failures | affine fit with $`g'`$, failures | fit of [inert-kappa.md](inert-kappa.md) with $`\hat g`$ holds at | terms of the fit with $`\hat g`$ and the correction |
|---|---|---|---|---|---|
| 11 | 10,449 | 0 | 0 | 10,449 | none: $`\Gamma = 0`$ |
| 67 | 10,454 | 0 | 0 | 10,454 | none: $`\Gamma = 0`$ |
| 19 | 19,607 | 0 | 0 | 14,743 | $`[\zeta \text{ nonsquare at } \mathfrak q_1] + u_6 \Phi(b_6)`$ |
| 43 | 19,623 | 0 | 0 | 14,809 | $`u_4\Phi(b_4)`$ |
| 163 | 19,658 | 0 | 0 | 14,789 | $`[\zeta \text{ nonsquare at } \mathfrak q_1] + u_3\Phi(b_3) + u_4\Phi(b_4) + u_6\Phi(b_6) + u_7\Phi(b_7)`$ |

Here $`u_j`$ is the $`j`$-th coordinate of $`u(\zeta)`$ in the basis $`b_j`$ of $`F(S_0, 2)`$, and $`\Phi(b_j) = \Phi_q(b_j)`$ is a governed bit: a 2-adic symbol (a function of $`q \bmod 8`$), a sign, and the symbols of $`b_j`$ at $`\mathfrak Q_1`$, $`\mathfrak Q_2`$. The correction is a quadratic function of the ray class bits of $`\mathfrak Q_2'`$ (through $`\zeta`$ and $`u_j`$) and governed bits. The terms listed are those of the particular solution that the elimination found, with the other products dropped when the system stays solvable; at $`d = 43`$ they and the count of the fit with $`\hat g`$ depend on the units that `bnfinit` returns. [inert-kappa.md](inert-kappa.md) finds no fit at $`d = 19`$ because the columns it allows for $`\zeta`$ are $`R_d`$, $`R_s`$, $`R_2`$ and $`q \bmod 64`$, and its products are those of the symbols of $`F(S_0, 2)`$ at the primes over $`q`$ only. Controls at every $`d`$ (output): the formula without $`\Gamma`$ fails at 0 $`q`$ at $`d = 11, 67`$ and at 4,835, 4,899, 5,014 $`q`$ at $`d = 19, 43, 163`$; the affine fit with $`g'`$ with one term dropped fails at 20% to 75% of the $`q`$ ($`R_s(g')`$ is 0 at every $`q`$ at $`d = 19`$, so dropping it changes nothing there); shuffled $`\kappa`$ has no solution; $`[H \notin 2E]`$ is found as $`1 + P_2`$.

## What is proved and what is data

- **Proved**, from Corollary 4 of [inert-base.md](inert-base.md) and the facts it rests on (H1 to H6, (257), (261)): Theorem 1 at every eligible $`q`$ and every generator. Theorem 2 at every eligible $`q`$ at $`d = 11, 67`$, for every generator of every prime of degree 2, from the exact finite facts below.
- **Exact finite facts** (PARI, all exact: $`h(F)`$ and the units are certified by `bnfcertify`, which makes $`h^+(F)`$ exact too): $`h(F) = 1`$ at the five $`d`$; $`h^+(F) = 2`$ and $`\lvert \mathrm{disc}(FK) \rvert = \mathrm{disc}(F)^2`$ at $`d = 11, 19, 67`$; the norms of the units and of the basis of $`F(S_0, 2)`$ in $`L(S_0, 2)`$; the 32 classes of $`L(S_0, 2)`$ separated by Hilbert symbols; the set of classes that are positive and locally in $`\langle \xi_E \rangle`$ at 2 and $`d`$ ($`\{1, \xi_E\}`$ at $`d = 11, 67`$).
- **Data** (counts over the ranges above, not used in the proofs): that $`\zeta = 1`$ at every $`q`$ at $`d = 11, 67`$ (a theorem, checked); the distribution of $`\zeta`$ at $`d = 19, 43, 163`$; the 4,000-sample solves of the fits; the out-of-range test of [inert-kappa.md](inert-kappa.md).
- **Proved in [inert-kappa-3.md](inert-kappa-3.md)**: at $`d = 43, 163`$ the class $`\zeta`$ of a totally positive generator is $`1`$ or $`\xi_E`$ exactly where $`\xi''`$ has even valuation at $`d`$, and one of the two odd classes otherwise (Lemma 1, Theorem 3); at $`d = 19`$ the class is $`1`$ or $`c_8`$, and $`c_8`$ is $`N_{F/L}(\eta_0)`$ for a totally positive unit, with the bit $`(N_{F/L}(g), t - 4)_{w_2}`$ (Theorem 4); the normalized generator and the fit at every $`d`$ (Theorem 5).
- **Not proved**: the share $`\tfrac12`$ ([inert-kappa.md](inert-kappa.md)); a closed form of $`u(\zeta)`$ for the generator $`\hat g`$ of the script (the generator of [inert-kappa-3.md](inert-kappa-3.md) replaces it).

## Files

| file | usage | time |
|---|---|---|
| [inert_kappa_field.py](../laws/inert_kappa_field.py), `--part oor` | `--d 11 --qlo 10000000 --qhi 11500000 --workers 3` | 100 s to 135 s per 1.5 million |
| `--part defect` | `--d 19 --qlo 1 --qhi 1000000 --workers 3` | 234 s ($`d = 19`$), 332 s (43), 523 s (163), 244 s and 307 s (11 and 67 at $`5 \cdot 10^5`$) |
| `--part normal` | `--d 43 --qlo 1 --qhi 500000 --workers 3 --dump 'DUMP_{d}_a.json'` | 180 s to 1,449 s ([inert-kappa-3.md](inert-kappa-3.md)) |
| `--part share` | `--d 43 --dumps 'DUMP_{d}_a.json' 'DUMP_{d}_b.json'` | 33 s to 148 s |
| [inert_kappa_field.txt](../results/inert_kappa_field.txt) | one block per command | |

Continued in [inert-kappa-3.md](inert-kappa-3.md): the normalized generator at every $`d`$, its proof and the test of the share $`\tfrac12`$.
