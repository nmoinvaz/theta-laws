# The generator normalized at every d

[inert-kappa-2.md](inert-kappa-2.md) proves that $`\kappa(q)`$ is the fit of the formula at a generator $`g`$ of $`\mathfrak Q_2'`$ whenever $`\zeta = N_{F/L}(g)\,\xi''`$ is a square (Theorem 1), and that this holds for every generator at $`d = 11, 67`$ (Theorem 2). This page proves a normalization of $`g`$ that makes the fit a theorem at $`d = 19, 43, 163`$ too, and states one theorem for the five $`d`$. The proofs use two things: $`\zeta`$ lies in a group of order 4 that a finite computation gives, and the valuation of $`\zeta`$ at the primes over $`d`$. The script is the part `normal` (and `share`) of [inert_kappa_field.py](../laws/inert_kappa_field.py), output in [inert_kappa_field.txt](../results/inert_kappa_field.txt). Notation of [inert-kappa-2.md](inert-kappa-2.md). $`L = \mathbb Q(t)`$ is the cubic field of the script, $`w_a, w_b`$ the primes of $`L`$ over $`d`$ with $`e = 2, 1`$, $`w_2`$ the prime over 2, and $`\mathfrak q_1, \mathfrak q_2`$ the primes over $`q`$ of degrees 1, 2.

## Statement

**Theorem 5.** Let $`d \in \{11, 19, 43, 67, 163\}`$, $`q`$ an eligible prime, $`\xi'' \in G_q \setminus \langle \xi_E \rangle`$ as in [inert-kappa-2.md](inert-kappa-2.md), and $`g`$ the totally positive element of $`F`$ given by the row of $`d`$:

| $`d`$ | $`h^+(F)`$ | rule for $`g`$ | proved in |
|---|---|---|---|
| 11, 67 | 2 | a totally positive generator of $`\mathfrak Q_2'`$ | Theorem 2 of [inert-kappa-2.md](inert-kappa-2.md) |
| 19 | 2 | a totally positive generator $`g_0`$ of $`\mathfrak Q_2'`$, times $`\eta_0`$ if $`(N_{F/L}(g_0), t - 4)_{w_2} = -1`$ | Theorem 4 |
| 43, 163 | 1 | a totally positive generator of $`\mathfrak Q_2'`$ if $`\nu(\xi'') = 0`$, of $`\mathfrak Q_2' \mathfrak W_a \mathfrak W_b`$ if $`\nu(\xi'') = 1`$; $`\nu(\xi'') = [\beta \text{ is a nonsquare at } \mathfrak q_2]`$ | Lemma 6, Theorem 3 |

Then $`(g) = \mathfrak Q_2'`$ times primes over $`d`$, $`g`$ is admissible for $`\xi''`$ (or for $`\xi_E \xi''`$ at $`d = 43, 163`$), and

```math
\kappa(q) = P_2 + [q \equiv 3 \bmod 4] + N_{3@1}(g) + N_{3@2}(g) + R_s(g) + R_2(g), \qquad R_s(g) = 0 .
```

$`\eta_0`$ is a totally positive unit of $`F`$ with $`N_{F/L}(\eta_0) \equiv c_8`$, $`\mathfrak W_a, \mathfrak W_b`$ are primes of $`F`$ of degree 1 over $`w_a, w_b`$ (any choice), and $`\beta \in L(S_0, 2)`$ is given in Lemma 6. All three are finite data of $`d`$; the proofs say which finite checks they need.

## The group $`Z_d`$

Let $`Z_d \subset L(S_0, 2)`$ be the classes that are positive at the real place of $`L`$ and have $`N_{L/\mathbb Q}`$ a square. It is a group. A uniformizer of $`w_a`$ and one of $`w_b`$ each have a norm of valuation 1 at $`d`$, so for a class of $`Z_d`$ the parities of the valuations at $`w_a`$ and $`w_b`$ agree. Let $`Z_d^{\mathrm{ev}}`$ be the classes with even valuation at both.

**Finite check** (exact: the 32 classes of $`L(S_0, 2)`$ are separated by Hilbert symbols, signs by `nfeltsign`, squares by `issquare`). $`\lvert Z_d \rvert = 4`$ and $`\lvert Z_d^{\mathrm{ev}} \rvert = 2`$ at every $`d`$. The labels are the bit masks of the script over its basis of $`L(S_0, 2)`$ and depend on PARI.

| $`d`$ | $`Z_d`$ | $`Z_d^{\mathrm{ev}}`$ | $`\xi_E`$ | $`\nu(\xi_E)`$ | $`\xi_E`$ at 2 |
|---|---|---|---|---|---|
| 11 | 0, 8, 22, 30 | 0, 8 | 22 | 1 | nonzero |
| 19 | 0, 6, 8, 14 | 0, 8 | 14 | 1 | trivial |
| 43 | 0, 6, 24, 30 | 0, 24 | 24 | 0 | nonzero |
| 67 | 0, 6, 8, 14 | 0, 8 | 6 | 1 | nonzero |
| 163 | 0, 6, 8, 14 | 0, 8 | 8 | 0 | nonzero |

So $`Z_d^{\mathrm{ev}} = \{1, c_8\}`$ with $`c_8`$ the class 8 at $`d = 11, 19, 67`$ (trivial at both primes over $`d`$, not a square at $`w_2`$), and $`Z_d^{\mathrm{ev}} = \{1, \xi_E\}`$ at $`d = 43, 163`$.

**Lemma 1.** Let $`g`$ be a totally positive generator of $`\mathfrak Q_2'`$ and $`\xi'' \in G_q \setminus \langle \xi_E \rangle`$. Then $`\zeta = N_{F/L}(g)\,\xi'' \in Z_d`$, and $`\zeta \in Z_d^{\mathrm{ev}}`$ exactly where $`\nu(\xi'') = 0`$. At $`d = 43, 163`$, if $`\pi`$ is a totally positive generator of $`\mathfrak W_a \mathfrak W_b`$, with $`\mathfrak W_a, \mathfrak W_b`$ primes of degree 1 over $`w_a, w_b`$, then $`N_{F/L}(\pi) \in Z_d \setminus Z_d^{\mathrm{ev}}`$.

*Proof.* $`\zeta \in L(S_0, 2)`$ by the valuation step of the proof of Theorem 1 of [inert-kappa-2.md](inert-kappa-2.md). At the real place of $`L`$, $`N_{F/L}(g)`$ is the product of the two real values of $`g`$, which are positive, and $`\xi'' \gt 0`$: a class of $`G_q`$ has trivial image at $`\infty`$, as $`E^{(D)}(\mathbb R)`$ is connected ([inert-h6.md](inert-h6.md), Step 3). $`N_{L/\mathbb Q}(N_{F/L}\, g) = N_{F/\mathbb Q}(g) = q^2`$, as $`g \gt 0`$ at the two real places of $`F`$ and $`\lvert N(\mathfrak Q_2') \rvert = q^2`$. $`N_{L/\mathbb Q}(\xi'')`$ is a square, as the classes of $`H^1(G_S, V)`$ are those of $`L(S, 2)`$ with square norm ([inert-h6.md](inert-h6.md)). So $`\zeta \in Z_d`$. $`g`$ is a unit at the primes over $`d`$, so $`v_w(\zeta) \equiv v_w(\xi'') \bmod 2`$ there, and the parity at $`w_b`$ is $`\nu(\xi'')`$ by definition. For $`\pi`$: $`F/L`$ splits at $`w_a, w_b`$ ($`\xi_E`$ is a square there), so $`N_{F/L}(\mathfrak W_a \mathfrak W_b) = w_a w_b`$ and $`N_{F/L}(\pi)`$ has valuation 1 at both, no other valuation, and lies in $`L(S_0, 2)`$; it is positive, and $`N_{L/\mathbb Q}\, N_{F/L}(\pi) = N_{F/\mathbb Q}(\pi) = d^2`$. $`\square`$

**Proposition 2 (Theorem 1, part 3, for the classes $`1, \xi_E`$).** Let $`g \in F`$ be totally positive with $`(g) = \mathfrak Q_2' \mathfrak a`$, $`\mathfrak a`$ supported on the primes over $`d`$, and $`\zeta = N_{F/L}(g)\,\xi'' \in \langle \xi_E \rangle`$. At $`d \ne 43, 163`$ this means $`\zeta = 1`$. Then $`g`$ is admissible for $`\xi''`$ (if $`\zeta = 1`$) or for $`\xi_E \xi''`$ (if $`\zeta = \xi_E`$), and $`\kappa(q) = P_2 + [q \equiv 3 \bmod 4] + N_{3@1}(g) + N_{3@2}(g) + R_s(g) + R_2(g)`$ with $`R_s(g) = 0`$.

*Proof.* At $`d = 43, 163`$, $`\nu(\xi_E) = 0`$, so by [inert-h6.md](inert-h6.md), Theorems 1 and 2, $`\alpha`$ exists for the pairs $`(\xi_E, \xi'')`$ and $`(\xi_E, \xi_E \xi'')`$, and Corollary 4 of [inert-base.md](inert-base.md) holds with $`\xi'`$ either class and every admissible $`\alpha`$. $`N_{F/L}(g) \equiv \zeta\xi''`$, which is $`\xi''`$ or $`\xi_E \xi''`$, so $`g`$ is admissible. The steps of the proof of Theorem 1 of [inert-kappa-2.md](inert-kappa-2.md) go through with $`\xi'`$ in place of $`\xi''`$. The two real places agree, as $`\alpha\,\sigma\alpha = N_{F/L}(\alpha) \gt 0`$ ($`\xi_E \gt 0`$, since $`F`$ has two real places). There is one prime of $`F`$ over 2 ($`\xi_E`$ is nonzero at 2), so the choice of the prime in $`R_2`$ is not an issue. $`P_E \in 2E(\mathbb F_q)`$ and $`E(\mathbb Q_q)/2 = E(\mathbb F_q)/2`$ (good reduction), so $`\xi_E`$ is trivial at $`q`$, in particular a square at $`\mathfrak q_1`$, and the symbol of $`\xi'`$ at $`\mathfrak q_1`$ is that of $`\xi''`$, $`[q \equiv 1 \bmod 4]`$ (Lemma Q of [inert-base.md](inert-base.md)). Hence $`N_{3@0}(g) = N_{3@1}(g) + [q \equiv 1 \bmod 4]`$, and part 2 of Theorem 1 gives the formula with $`\Gamma = 0`$. $`R_s(g) = 0`$ as $`g \gt 0`$. $`\square`$

## $`d = 43, 163`$

$`h^+(F) = h(F) = 1`$ ([inert-kappa-2.md](inert-kappa-2.md)), so every prime of $`F`$ has a totally positive generator, unique up to the totally positive units. $`\xi_E`$ is a square in $`L_w`$ at both $`w \mid d`$, so $`F/L`$ splits there and $`F`$ has four primes over $`d`$: $`\mathfrak W_a, \sigma\mathfrak W_a`$ over $`w_a`$ and $`\mathfrak W_b, \sigma \mathfrak W_b`$ over $`w_b`$, of degree 1 over them. $`\nu(\xi'')`$ is the same for $`\xi''`$ and $`\xi_E\xi''`$.

**Lemma 6 ($`\nu(\xi'')`$ is a Frobenius bit).** There is $`\beta \in L(S_0, 2)`$ with (i) $`(\lambda, \beta)_{w_2} = 1`$ for the class $`\lambda`$ that spans the image of $`E^{(D)}(\mathbb Q_2)/2`$ in $`L_{w_2}^\times/\square`$, for each of the four classes $`D = 1, 3, 5, 7`$ of $`-q`$ mod squares; (ii) $`(\lambda_d, \beta)_{w_a}(\lambda_d, \beta)_{w_b} = -1`$ for the class $`\lambda_d`$ that spans the image of $`E(\mathbb Q_d)/2`$. For such $`\beta`$ and every eligible $`q`$, $`\nu(\xi'') = [\beta \text{ is a nonsquare at } \mathfrak q_2]`$.

*Proof.* (i), (ii) are finite checks (script, `nu_beta`: the images are found by random points as in [inert_256_fit.py](../laws/inert_256_fit.py), and have order 2, [inert-h6.md](inert-h6.md), Step 3); 16 of the 32 classes satisfy both at each $`d`$, and the script takes the least. $`q`$ is inert in $`K`$, so $`(q/d) = (-d/q) = -1`$ ($`d \equiv 3 \bmod 4`$) and $`D = -q^*`$ is a square at $`d`$: $`\xi''_d`$ lies in the image of $`E(\mathbb Q_d)/2`$, which is $`\{0, \lambda_d\}`$, with $`\lambda_d`$ of odd valuation at $`w_a, w_b`$ (Step 3 of [inert-h6.md](inert-h6.md)), so $`\xi''_d = \lambda_d`$ exactly where $`\nu(\xi'') = 1`$. Apply Hilbert reciprocity in $`L`$ to $`\xi''`$ and $`\beta`$. At $`\infty`$ the symbol is 1 ($`\xi'' \gt 0`$). At $`\mathfrak q_1`$ both are units ($`\xi''`$ has even valuation there), at $`\mathfrak q_2`$ the symbol is $`[\beta \text{ nonsquare at } \mathfrak q_2]`$ ($`\xi''`$ has odd valuation, $`\beta`$ is a unit); at primes outside $`2, d, q, \infty`$ both are units. At $`w_2`$, $`\xi''_{w_2}`$ lies in the image of $`E^{(D)}(\mathbb Q_2)/2`$, so the symbol is 1 by (i). At $`d`$ the product of the two symbols is $`-1`$ exactly where $`\xi''_d = \lambda_d`$, by (ii). So $`\nu(\xi'') = [\beta \text{ nonsquare at } \mathfrak q_2]`$. $`\square`$

**Theorem 3.** Let $`d \in \{43, 163\}`$, $`q`$ eligible, $`\xi'' \in G_q \setminus \langle \xi_E \rangle`$, $`g`$ a totally positive generator of $`\mathfrak Q_2'`$.

1. If $`\nu(\xi'') = 0`$ then $`N_{F/L}(g)\,\xi'' \in \{1, \xi_E\}`$ and $`g`$ is admissible for $`\xi''`$ or for $`\xi_E\xi''`$. If $`\nu(\xi'') = 1`$ then $`N_{F/L}(g)\,\xi'' \in Z_d \setminus Z_d^{\mathrm{ev}}`$ and $`g`$ is admissible for neither class.
2. If $`\nu(\xi'') = 1`$ and $`g'`$ is a totally positive generator of $`\mathfrak Q_2' \mathfrak W_a \mathfrak W_b`$, then $`N_{F/L}(g')\,\xi'' \in \{1, \xi_E\}`$.
3. The generator $`g^\circ`$ ($`g`$ if $`\nu(\xi'') = 0`$, $`g'`$ if $`\nu(\xi'') = 1`$) satisfies Proposition 2, so $`\kappa(q) = P_2 + [q \equiv 3 \bmod 4] + N_{3@1}(g^\circ) + N_{3@2}(g^\circ) + R_2(g^\circ)`$.

*Proof.* Part 1 is Lemma 1 and the table ($`Z_d^{\mathrm{ev}} = \{1, \xi_E\}`$). Admissibility needs $`N_{F/L}(\alpha) \equiv \xi''`$ or $`\xi_E\xi''`$, which have odd valuation at $`w_b`$ when $`\nu = 1`$, while $`N_{F/L}(g)`$ is a unit there. Part 2: $`g' = g\pi`$ up to a totally positive unit, and $`N_{F/L}(g') \xi'' = N_{F/L}(g)\,\xi''\, N_{F/L}(\pi) \in Z_d`$ has even valuation by Lemma 1. Part 3 is Proposition 2. $`\square`$

**A totally positive generator of $`\mathfrak Q_2'`$ alone.** The local conditions at 2 and $`\infty`$ give $`Z_d`$, four classes, for a totally positive $`g`$. What removes two is the valuation at $`d`$, and it removes them for the $`q`$ with $`\nu(\xi'') = 0`$ only. $`g`$ is a unit at $`d`$, so $`\zeta`$ has the valuation of $`\xi''`$ there. At the $`q`$ with $`\nu(\xi'') = 1`$, about one half of them, $`\zeta`$ is one of the two odd classes for every totally positive generator, and the $`\alpha`$ has odd valuation at $`d`$. The factor $`\pi`$ repairs this; by Lemma 6 the case is a Frobenius condition on $`q`$.

## $`d = 19`$

$`F`$ has two primes $`W_1, W_2`$ over 2 ($`\xi_E`$ is trivial at 2, type A), and $`L`$ has one prime $`w_2`$ over 2, of degree 3, totally ramified. Finite checks at $`d = 19`$ (script): the norm classes of the units of $`F`$ are $`1, c_8`$, both positive, so every unit has equal real signs; there is a totally positive unit $`\eta_0`$ with $`N_{F/L}(\eta_0) \equiv c_8`$; with $`t^3 - 49248\,t + 4210704 = 0`$ and $`a_0 = t - 4`$, $`(c_8, a_0)_{w_2} = -1`$; and the image of $`E^{(D)}(\mathbb Q_2)/2`$ in $`L_{w_2}^\times/\square`$ is one class $`\lambda_D`$ for each of $`D = 1, 3, 5, 7`$, with $`(\lambda_D, a_0)_{w_2} = 1`$.

**Theorem 4.** Let $`d = 19`$, $`q`$ eligible, $`\xi''`$ the class of $`G_q \setminus \langle \xi_E \rangle`$ with $`\nu(\xi'') = 0`$, and $`g`$ a generator of $`\mathfrak Q_2'`$.

1. The real signs of $`g`$ agree; $`g`$ or $`-g`$ is totally positive, with the same $`\zeta = N_{F/L}(g)\,\xi''`$. $`\zeta \in \{1, c_8\}`$.
2. $`\zeta = c_8`$ exactly where $`b(g) = 1`$, with $`b(g) = [(N_{F/L}(g), a_0)_{w_2} = -1] = [(g, a_0)_{W_1} (g, a_0)_{W_2} = -1]`$.
3. For $`g`$ totally positive, $`g^\circ = g\,\eta_0^{\,b(g)}`$ is totally positive and admissible for $`\xi''`$, and $`\kappa(q) = P_2 + [q \equiv 3 \bmod 4] + N_{3@1}(g^\circ) + N_{3@2}(g^\circ) + R_2(g^\circ)`$.

*Proof.* (1) $`h^+(F) = 2`$ and $`FK/F`$ is unramified at the finite places ([inert-kappa-2.md](inert-kappa-2.md), step (a); the data are at $`d = 19`$ too). $`\mathfrak Q_2'`$ splits in $`FK`$, so it is trivial in the narrow class group and has a generator with equal signs. Every unit has equal signs (its norm class is positive at the real place of $`L`$), so every generator does, and $`g`$ or $`-g`$ is totally positive; $`N_{F/L}(-1) = 1`$. By Lemma 1, $`\zeta \in Z_{19}`$, and $`\zeta \in Z_{19}^{\mathrm{ev}} = \{1, c_8\}`$ as $`\nu(\xi'') = 0`$. (2) $`(1, a_0)_{w_2} = 1`$ and $`(c_8, a_0)_{w_2} = -1`$, so $`b = [(\zeta, a_0)_{w_2} = -1]`$, and $`(\zeta, a_0)_{w_2} = (N_{F/L}\, g, a_0)_{w_2}\,(\xi'', a_0)_{w_2}`$. $`\xi''_{w_2}`$ is in the image of $`E^{(D)}(\mathbb Q_2)/2`$, $`D = -q^*`$, which is $`\{0, \lambda_D\}`$, so the second factor is 1. The second equality of $`b`$ is the projection formula, $`F_{W_i} = L_{w_2}`$. (3) $`N_{F/L}(g\eta_0^b)\,\xi'' = \zeta\, c_8^b = 1`$ in $`L(S_0, 2)`$. $`\eta_0`$ is a unit and totally positive. Theorem 1, part 3 of [inert-kappa-2.md](inert-kappa-2.md) gives the formula; $`R_s = 0`$ for a totally positive element. $`\square`$

The bit $`b`$ has no term in $`q \bmod 8`$ and no flag of $`\xi''`$ because $`(\xi'', a_0)_{w_2} = 1`$ for the four lines at 2 (the check above).

## Theorem 5, the proof

The rows: $`d = 11, 67`$ is Theorem 2 of [inert-kappa-2.md](inert-kappa-2.md) for the totally positive generator ($`\nu(\xi'') = 0`$ by the choice of $`\xi''`$, and $`Z_d^{\mathrm{ev}} = \{1, c_8\}`$ with $`c_8`$ excluded there by the line at 2 of $`\xi_E`$, step (b) and (c) of that proof). $`d = 19`$ is Theorem 4, $`d = 43, 163`$ is Theorem 3, with $`\nu`$ from Lemma 6. $`\square`$

## The data

`--part normal`, 3 workers, one block of the output per command. Every eligible $`q`$ with $`q \le 5 \cdot 10^5`$ ($`d = 11, 67`$) or $`q \le 10^6`$. $`g_0`$ is the generator of PARI of $`\mathfrak Q_2'`$ times the unit that makes it totally positive; the script finds $`\zeta`$ by `lclass`, and admissibility by `nffactor` ($`N(\alpha) \equiv \xi''`$ or $`\xi_E \xi''`$) and `idealfactor` (even valuation outside $`S`$). The fundamental units that `bnfinit` returns, and so $`g_0`$, differ between machines; at $`d = 19`$ and $`43`$ this moves the split of the $`\zeta(g_0)`$ counts and the controls that drop $`N_{3@1}`$, $`N_{3@2}`$ or $`R_2`$, never a failure count of the fit.

| $`d`$ | eligible $`q`$ | $`\nu(\xi'') = 1`$ | $`\zeta(g_0)`$ counts | factor applied | admissible after | failures of the fit |
|---|---|---|---|---|---|---|
| 11 | 10,449 | 0 | 1: 10,449 | none | 10,449 | 0 |
| 67 | 10,454 | 0 | 1: 10,454 | none | 10,454 | 0 |
| 19 | 19,607 | 0 | 1: 9,875; $`c_8`$: 9,732 | $`\eta_0`$ at 9,732 | 19,607 | 0 |
| 43 | 19,623 | 9,713 | $`\nu = 0`$: 1: 9,863, $`\xi_E`$: 47; $`\nu = 1`$: $`c`$: 9,663, $`c\xi_E`$: 50 | $`\pi`$ at 9,713 | 19,623 | 0 |
| 163 | 19,658 | 9,912 | $`\nu = 0`$: 1: 9,741, $`\xi_E`$: 5; $`\nu = 1`$: $`c`$: 9,905, $`c\xi_E`$: 7 | $`\pi`$ at 9,912 | 19,658 | 0 |

Here $`c`$ is the class 6 of the script, of odd valuation at $`d`$. The check of Lemma 6 (the Frobenius bit equals $`\nu(\xi'')`$): 19,623 of 19,623 at $`d = 43`$ and 19,658 of 19,658 at $`d = 163`$. The generators $`g_0 \varepsilon`$ for $`\varepsilon`$ three non-square totally positive units (at every fourth $`q`$), normalized in the same way, are admissible with 0 failures of the fit: 7,737, 7,845, 14,691, 14,847, 14,643 generators at the five $`d`$. The four choices of the pair $`(\mathfrak W_a, \mathfrak W_b)`$ at every fourth $`q`$ with $`\nu(\xi'') = 1`$: 9,940 and 10,284 generators at $`d = 43, 163`$, admissible, 0 failures.

**Controls that fail** (failures of the fit, of the eligible $`q`$ of the row):

| control | 11 | 67 | 19 | 43 | 163 |
|---|---|---|---|---|---|
| drop $`P_2`$ | 7,824 | 7,820 | 14,755 | 14,647 | 14,799 |
| drop $`[q \equiv 3 \bmod 4]`$ | 5,219 | 5,249 | 9,776 | 9,833 | 9,834 |
| drop $`N_{3@1}`$ | 5,238 | 5,168 | 9,923 | 9,860 | 9,734 |
| drop $`N_{3@2}`$ | 5,256 | 5,276 | 9,741 | 9,752 | 9,830 |
| drop $`R_2`$ | 3,914 | 3,936 | 4,882 | 7,422 | 7,465 |
| totally positive $`g_0`$ without the factor (of the $`q`$ where one is applied) | | | 4,900 of 9,732 | 4,814 of 9,713 | 5,125 of 9,912 |
| a generator with unequal real signs ($`g_0`$ times a unit of signs $`(1, 0)`$) | | | | 7,316 of 19,623 | 12,118 of 19,658 |

At $`d = 19`$ the bit: $`b(g)`$ against $`(N_{F/L}(g), t + k)_{w_2}`$ for $`k = -4, \dots, 4`$ at 34,298 generators: 0 failures for $`k = -4, -3, -1, 1, 3`$ and 17,073 to 17,168 failures for $`k = -2, 0, 2, 4`$; against the symbol at $`W_1`$ alone: 17,034 to 17,149 failures for every $`k`$. Shuffled $`\kappa`$ on the columns $`1, P_2, [q \equiv 3 \bmod 4], N_{3@1}, N_{3@2}, R_2`$ has no solution at any $`d`$.

## The share $`\tfrac12`$ (data)

By Theorem 5, $`\kappa = G + N_{3@1}(g) + N_{3@2}(g)`$ with $`G = P_2 + [q \equiv 3 \bmod 4] + R_2(g)`$ ($`R_s = 0`$) a sum of governed bits: $`P_2`$ and $`q \bmod 4`$ are Frobenius bits of $`q`$, and $`R_2(g)`$ is a ray class bit of $`g`$ (the 2-adic symbol), with $`g`$ itself fixed by the governed bits $`b`$, $`\nu`$ of this page. So the share $`\tfrac12`$ of $`\kappa = 1`$ is the question whether $`N_{3@1}(g) + N_{3@2}(g)`$ is equidistributed jointly with $`G`$ and the Frobenius classes. `--part share` tests it on the dumps of `--part normal`, at every eligible $`q`$ of the runs above. The governed bits are: $`P_2, \dots, P_6`$; $`q \bmod 64`$; the quadratic symbols of a basis of $`L(S_0, 2)`$ at $`\mathfrak q_1, \mathfrak q_2`$ (10 bits); those of a basis of $`F(S_0, 2)`$ at the four primes of $`F`$ over $`q`$ (28 to 36 bits); and the ray class bits of $`g`$ ($`R_2`$ and the Hilbert symbols of $`g`$ with 14 elements of $`L`$ at the primes of $`F`$ over 2 and $`d`$, 57 to 71 bits). For each target and group of at most 12 bits the script computes the $`\chi^2`$ of one common share over the joint classes of the group (z of Wilson–Hilferty), and for every group the largest correlation with the parity of at most 3 bits, with the same for a shuffle of the target. It also computes, over the pool of the first four groups, the largest $`\chi^2`$ of a target against the joint value of at most 3 bits (any function, 7 degrees of freedom). Controls: $`G = \kappa + N_{3@1} + N_{3@2}`$, a governed target, must be detected; a shuffled target must not.

| $`d`$ | eligible $`q`$ | share of 1 (%): $`N_{3@1}`$, $`N_{3@2}`$, sum, $`\kappa`$ | $`\chi^2`$ of independence of the pair (df 1) | largest $`\lvert z \rvert`$ over the groups: $`\chi^2`$ of $`N_{3@1}`$, of the sum | largest parity $`\lvert z \rvert`$ of $`\le 3`$ bits: $`N_{3@1}`$, sum, $`\kappa`$ (largest of the three shuffles) | parity $`\lvert z \rvert`$ of $`N_{3@2}`$ with the bits of $`F(S_0, 2)`$ |
|---|---|---|---|---|---|---|
| 11 | 10,449 | 50.13, 50.30, 49.29, 49.72 | 2.12 | 1.0, 0.9 | 2.5, 2.4, 2.9 (2.8) | 51.1 |
| 67 | 10,454 | 49.44, 50.47, 50.47, 49.27 | 0.90 | 0.8, 2.2 | 1.9, 2.2, 4.0 (3.7) | 51.2 |
| 19 | 19,607 | 50.61, 49.68, 49.83, 49.60 | 0.24 | 1.1, 1.3 | 3.4, 3.0, 2.7 (3.9) | 70.6 |
| 43 | 19,623 | 50.25, 49.70, 49.39, 49.85 | 2.93 | 1.1, 1.6 | 3.0, 3.5, 3.2 (3.7) | 35.9 |
| 163 | 19,658 | 49.52, 50.01, 49.05, 50.30 | 7.12 | 1.7, 1.4 | 3.1, 3.0, 2.9 (3.1) | 35.4 |

$`N_{3@1}`$, $`N_{3@2}`$ and $`R_2`$ of $`g`$ each depend on the choice of the totally positive generator (a totally positive unit changes each by the symbol of the unit, and leaves their sum with $`\kappa`$ fixed); `bnfinit` makes that choice, so at $`d = 19`$ and $`43`$ the rows of the table, and the bases of the governed groups, move between machines. The conclusions below hold on both machines tested. The standard error of a share is 0.98% at $`d = 11, 67`$ and 0.71% at the others: every share is within 1.8 standard errors of 50% except the sum at $`d = 163`$, 49.05%, at 2.7 (one of 20 shares). Over the pool, the largest $`\chi^2`$ (df 7) of $`N_{3@1}`$ against the joint value of at most 3 governed bits is 16.1 to 24.1 (for a shuffle of it: 18.3 to 25.2), and of the sum 20.1 to 28.3 (shuffle 12.0 to 26.5), and of $`\kappa`$ 16.2 to 29.5 (shuffle 17.2 to 27.2). The control $`G`$ is detected at every $`d`$: largest $`\chi^2`$ 2,595 to 9,781, purity 0.63 to 0.75 of one triple, parity $`\lvert z \rvert`$ 24 to 71 in the groups of $`P_j`$ and of the ray class bits. The shuffled targets stay at the null.

- **$`N_{3@1}`$ and the sum are flat against the governed bits tested**, at all five $`d`$: no group has a $`\chi^2`$ $`z`$ above 2.2, and the parities of at most 3 bits stay at the level of a shuffle. $`\kappa`$ itself is flat too, with one exception: at $`d = 67`$ ($`q \le 5 \cdot 10^5`$) the parity of the bits 1 and 2 of $`q \bmod 8`$ has $`\lvert z \rvert = 4.0`$ against $`\kappa`$ (41 sets of at most 3 bits in that group); the scans of [inert-kappa.md](inert-kappa.md) up to $`3 \cdot 10^6`$ show no such split (largest $`\lvert z \rvert`$ 4.0 over about 100 bits, as for a shuffle), so this is read as a fluctuation of the smaller range, not a bias.
- **$`N_{3@2}`$ is not flat**: against the symbols of $`F(S_0, 2)`$ at the primes over $`q`$ the parity has $`\lvert z \rvert`$ 35 to 71 at every $`d`$, and three of those symbols give the joint classes with $`\chi^2`$ 4,900 to 9,800 and purity 0.75 (a function of three bits agrees with $`N_{3@2}`$ at 75% of the $`q`$). It is of involution type, as in [inert-kappa.md](inert-kappa.md) (FIMR, Proposition 12.1). It is not an exact function of at most 3 bits. At $`d = 43, 163`$ it also correlates with the ray class bits of $`g`$ ($`\lvert z \rvert`$ 10 and 11).
- **The pair**: $`(N_{3@1}, N_{3@2})`$ is independent in the data at $`d = 11, 67, 19, 43`$ ($`\chi^2`$ 0.24 to 2.9 on one degree of freedom). At $`d = 163`$ $`\chi^2 = 7.1`$ ($`p = 0.008`$; one of five tests), at the same $`d`$ as the largest deviation of a share. It is read as a weak dependence or a fluctuation; it was not chased with more data.

So the data are consistent with: $`\kappa`$ is the governed part $`G`$ plus $`N_{3@2}`$, a function of the Frobenius that is partly governed, plus $`N_{3@1}`$, which no tested governed group sees. This is no proof of the share $`\tfrac12`$: the missing step is a spin theorem for the symbol $`N_{3@1}`$ of [inert-kappa.md](inert-kappa.md) (item 5 of the list of what the sources give).

## What is proved and what is data

- **Proved**: Lemma 1, Proposition 2, Theorems 3, 4, 5 and Lemma 6, from the facts of Theorem 1 of [inert-kappa-2.md](inert-kappa-2.md), Corollary 4 and Lemma Q of [inert-base.md](inert-base.md) and Theorems 1, 2 of [inert-h6.md](inert-h6.md), and from the finite checks named in the proofs.
- **Finite checks** (PARI, exact): $`Z_d`$ and $`Z_d^{\mathrm{ev}}`$; the norm classes of the units at $`d = 19`$; $`\eta_0`$; the classes $`\beta`$ of Lemma 6 and the lines at 2 and $`d`$ (found by random points, whose number is the bound of the image); $`h^+(F)`$ ([inert-kappa-2.md](inert-kappa-2.md)).
- **Data**: the counts above, the controls, and the share. The proofs use none of them.
- **Not proved**: the share $`\tfrac12`$ of $`\kappa = 1`$; that $`N_{3@1}(g)`$ is equidistributed. The bits $`b`$ and $`\nu`$ are Frobenius or ray class bits, so the fit writes $`\kappa`$ as a sum of governed bits, of the symbols $`N_{3@1}, N_{3@2}`$ of one generator, and the generator is fixed by the governed bits $`b`$, $`\nu`$ and the signs.

## Lean

The files are in core Lean with no `sorry` and no `native_decide`. The rows are on [lean-ternary-2.md](../docs/lean-ternary-2.md). Each cited input enters as a named hypothesis of a structure, with a model in which all hypotheses hold and mutants that each break one.

- **Theorem 1 and Proposition 2.** [InertKappaFormula.lean](../lean/ThetaLaws/Ternary/InertKappaFormula.lean) applies `corollary4` of [InertBaseSum.lean](../lean/ThetaLaws/Ternary/InertBaseSum.lean) at $`\alpha = g u`$, with every term a character of $`\alpha`$, the reduction of the symbols of $`g`$ and $`[H \notin 2E] = 1 + P_2`$, and derives $`\kappa = P_2 + [q \equiv 3 \bmod 4] + N_{3@1}(g) + N_{3@2}(g) + R_s(g) + R_2(g) + \Gamma`$ (`theorem1`), the case $`\zeta = 1`$ (`theorem1_zero`, `theorem1_gu`), and Proposition 2 (`prop2`).
- **Theorem 2, steps (b) and (c).** [InertKappaPlane.lean](../lean/ThetaLaws/Ternary/InertKappaPlane.lean) proves that the orthogonal of an isotropic $`x \ne 0`$ in a nondegenerate plane over $`\mathbb F_2`$ is $`\{0, x\}`$ (`Plane.orth`), and from it and the finite check of step (c) that $`\zeta = 1`$ (`zeta_one`).
- **Lemma 1 and Theorem 3.** [InertKappaZd.lean](../lean/ThetaLaws/Ternary/InertKappaZd.lean) takes $`Z_d`$ and $`Z_d^{\mathrm{ev}}`$ as finite lists and proves Lemma 1 (`lemma1_Z`, `lemma1_v`, `lemma1_ev`, `lemma1_pi`) and parts 1 and 2 of Theorem 3 (`thm3_even`, `thm3_odd`, `thm3_notadm`, `thm3_g2`). The model has the data of $`d = 43`$.
- **Theorem 4.** [InertKappa19.lean](../lean/ThetaLaws/Ternary/InertKappa19.lean) proves the three parts (`thm4_1`, `thm4_2`, `thm4_3`), with $`\eta_0`$ and the symbol at $`w_2`$ as hypotheses.
- **Theorems 3 (part 3) and 5.** [InertKappaCases.lean](../lean/ThetaLaws/Ternary/InertKappaCases.lean) proves the fit at the generator of each row (`two_fit`, `split_fit`, `nineteen_fit`) and joins the rows in `theorem5`, with a model for each case.
- **Lemma 6.** [InertKappaSix.lean](../lean/ThetaLaws/Ternary/InertKappaSix.lean) proves $`\nu(\xi'') = [\beta \text{ nonsquare at } \mathfrak q_2]`$ from Hilbert reciprocity and the local values (`lemma6`).

Not proved in Lean: the inputs of Corollary 4 at $`\alpha`$ (the structure `C4`, from which `corollary4` gives the identity), the valuation step that puts $`\zeta`$ in $`L(S_0, 2)`$, Lemma Q, the projection formula, and the finite checks of PARI ($`Z_d`$, $`\eta_0`$, the classes $`\beta`$, the symbols at $`w_2`$, $`h^+(F)`$). They are the hypotheses of the structures.

## Files

| file | usage | time |
|---|---|---|
| [inert_kappa_field.py](../laws/inert_kappa_field.py), `--part normal` | `--d 19 --qlo 1 --qhi 1000000 --workers 3 --dump 'DUMP_{d}.json'` | 1,449 s ($`d = 19`$), 180 s and 299 s ($`d = 11, 67`$ at $`5 \cdot 10^5`$), 293 s to 435 s per $`5 \cdot 10^5`$ at $`d = 43, 163`$ |
| `--part share` | `--d 43 --dumps 'DUMP_{d}_a.json' 'DUMP_{d}_b.json'` | 33 s to 148 s |
| [inert_kappa_field.txt](../results/inert_kappa_field.txt) | one block per command | |
