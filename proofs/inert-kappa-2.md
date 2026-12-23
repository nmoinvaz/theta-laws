# The fit of κ(q) as the formula of (256) at a generator

[inert-kappa.md](inert-kappa.md) finds an exact affine fit of $`\kappa(q)`$ in the symbols of one normalized generator of a prime of $`F`$ at $`d = 11`$ and $`67`$, and none at $`d = 19`$, $`43`$, $`163`$. This page proves that the fit is the formula of that page with $`\alpha`$ replaced by the generator, in full at $`d = 11, 67`$, and finds the correction at the other $`d`$. It also says what is data. The scripts are the parts `oor` and `defect` of [inert_kappa_field.py](../laws/inert_kappa_field.py), with output in [inert_kappa_field.txt](../results/inert_kappa_field.txt). Notation of [inert-kappa.md](inert-kappa.md), [inert-base.md](inert-base.md) and [inert-h6.md](inert-h6.md).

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

**(a) The real signs of $`g`$ agree.** The script checks the following exact facts at both $`d`$: $`h(F) = 1`$, the narrow class number $`h^+(F) = 2`$ (`bnrinit`, under GRH), and $`\lvert \mathrm{disc}(FK) \rvert = \mathrm{disc}(F)^2`$, so $`FK / F`$ is unramified at the finite places and, being non-trivial, is the narrow Hilbert class field. A prime of degree 2 over $`q`$ has residue field $`\mathbb F_{q^2}`$ and completion containing $`\mathbb Q_{q^2} = K_q`$ ($`q`$ is inert in $`K`$), so it splits in $`FK`$, and is trivial in the narrow class group. So it has a totally positive generator. The norms of the units of $`F`$ are squares in $`L`$ (script, all four generators of the unit group), so every unit has equal signs at the two real places, and so does every generator of the prime. Hence $`N_{F/Q}(g) = q^2 \gt 0`$ and $`N_{F/L}(g) \gt 0`$ at the real place of $`L`$. The same data show the contrast: the primes of $`F`$ of degree 1 of prime norm $`p \lt 400`$ have generators with different signs exactly where $`(-d/p) = -1`$ (58 of 58 at $`d = 11`$, 60 of 60 at $`d = 67`$).

**(b) The local classes of $`\zeta`$ at 2 and $`d`$.** Let $`w \in \{2, d\}$ and $`P_w = H^1(\mathbb Q_w, V)`$, the classes of $`L \otimes \mathbb Q_w`$ with square norm. It has dimension 2 ($`h^1 = h^0 + h^2 + 2 [\mathbb Q_w : \mathbb Q_2]\delta_{w, 2}`$ by the Euler characteristic: at 2 it is 2 by H1, at $`d`$ it is $`1 + 1`$) and a non-degenerate pairing, the sum over $`w' \mid w`$ of the Hilbert symbols ([inert-h6.md](inert-h6.md), Step 3; [inert-base.md](inert-base.md), Step 4). $`(N_{F/L}g)_w`$ lies in $`P_w`$, as its norm to $`\mathbb Q`$ is $`N_{F/Q}(g) = q^2`$, and it is orthogonal to $`\xi_{E,w}`$ by the projection formula as above. $`\xi_{E,w} \ne 0`$ is isotropic (it is the class of a point of $`E(\mathbb Q_w)`$), and in a non-degenerate plane the orthogonal line of an isotropic vector is the line it spans: $`(N_{F/L}g)_w \in \{0, \xi_{E,w}\}`$. The class $`\xi''`$ lies in the image of $`E^{(D)}(\mathbb Q_w)/2`$, a line that holds $`\xi_{E,w}`$ (because $`\xi_E \in G_q`$), so $`\xi''_w \in \{0, \xi_{E,w}\}`$ too. So $`\zeta`$ is locally in $`\langle \xi_E \rangle`$ at $`2`$ and at $`d`$, and positive at $`\infty`$.

**(c) The finite check.** The script computes the 32 classes of $`L(S_0, 2)`$ and finds that those that are positive and locally in $`\langle \xi_E \rangle`$ at the primes over 2 and over $`d`$ are $`\{1, \xi_E\}`$, and that $`\xi_E`$ is not in $`N_{F/L} F(S_0, 2)`$ (the image has 8 elements, the norms of the 7 basis elements are in the output). So $`\zeta = 1`$. $`\square`$

## What differs at $`d = 19, 43, 163`$

The proof of Theorem 2 needs three things, and each fails at some $`d`$.

| $`d`$ | $`\xi_E`$ at 2 | $`\xi_E`$ at $`d`$ | $`h^+(F)`$ | rank $`N F(S_0, 2)`$ | rank $`N(\mathcal O_F^\times)`$ | what fails |
|---|---|---|---|---|---|---|
| 11 | nonzero | nonzero | 2 | 3 | 0 | nothing |
| 67 | nonzero | nonzero | 2 | 3 | 0 | nothing |
| 19 | trivial (type A) | nonzero | 2 | 4 | 1 | step (b) at 2 |
| 43 | nonzero | trivial | 1 | 5 | 2 | step (a), step (b) at $`d`$ |
| 163 | nonzero | trivial | 1 | 5 | 2 | step (a), step (b) at $`d`$ |

(Filled from the output below.)
