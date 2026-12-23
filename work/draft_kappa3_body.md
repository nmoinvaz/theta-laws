## The group $`Z_d`$

Let $`Z_d \subset L(S_0, 2)`$ be the classes $`\zeta`$ that are positive at the real place of $`L`$ and have $`N_{L/\mathbb Q}(\zeta) \in \mathbb Q^{\times 2}`$. It is a group. Let $`Z_d^{\mathrm{ev}} \subset Z_d`$ be the classes of even valuation at both primes $`w_a, w_b`$ of $`L`$ over $`d`$ ($`w_a`$ with $`e = 2`$, $`w_b`$ with $`e = 1`$). The norm of a uniformizer of $`w_a`$ and of $`w_b`$ has valuation 1 at $`d`$, so for a class in $`Z_d`$ the parities of $`v_{w_a}`$ and $`v_{w_b}`$ agree, and $`Z_d^{\mathrm{ev}}`$ has index 1 or 2.

**Finite check** (script, exact: the 32 classes of $`L(S_0, 2)`$ are separated by Hilbert symbols, the sign is `nfeltsign`, the norm is tested with `issquare`). $`\lvert Z_d \rvert = 4`$ at every $`d`$ and $`Z_d^{\mathrm{ev}}`$ has order 2:

| $`d`$ | $`Z_d`$ (labels of the script) | $`Z_d^{\mathrm{ev}}`$ | $`\xi_E`$ | $`Z_d^{\mathrm{ev}} \ni`$ nonzero class locally at 2, at $`d`$ |
|---|---|---|---|---|
TODO

**Lemma 1.** Let $`g`$ be a totally positive generator of $`\mathfrak Q_2'`$ and $`\xi'' \in G_q \setminus \langle \xi_E \rangle`$. Then $`\zeta = N_{F/L}(g)\,\xi'' \in Z_d`$, and $`\zeta`$ has even valuation at both primes over $`d`$ exactly where $`\nu(\xi'') = 0`$. If $`\pi`$ is a totally positive generator of the ideal $`\mathfrak W_a \mathfrak W_b`$, with $`\mathfrak W_a, \mathfrak W_b`$ primes of $`F`$ of degree 1 over $`w_a, w_b`$ that split $`F/L`$, then $`\zeta\, N_{F/L}(\pi) \in Z_d`$ has valuation of the opposite parity.

*Proof.* $`\zeta \in L(S_0, 2)`$ by the valuation step of Theorem 1 of [inert-kappa-2.md](inert-kappa-2.md). At the real place of $`L`$, $`N_{F/L}(g)`$ is the product of the two real values of $`g`$, which are positive, and $`\xi'' \gt 0$: a class of $`G_q`$ has trivial image at $`\infty`$, as $`E^{(D)}(\mathbb R)`$ is connected ([inert-h6.md](inert-h6.md), Step 3). The norm: $`N_{L/\mathbb Q}(N_{F/L} g) = N_{F/\mathbb Q}(g) = q^2`$, as $`g \gt 0`$ at both real places and $`\lvert N(\mathfrak Q_2') \rvert = q^2`$; and $`N_{L/\mathbb Q}(\xi'')`$ is a square, because the classes of $`H^1(G_S, V)`$ are the classes of $`L(S, 2)`$ with square norm ([inert-h6.md](inert-h6.md)). So $`\zeta \in Z_d`$. $`g`$ is a unit at every prime over $`d`$, so $`v_w(\zeta) \equiv v_w(\xi'') \bmod 2`$ at $`w \mid d`$. The parities at $`w_a`$ and $`w_b`$ agree by the norm, and the parity at $`w_b`$ is $`\nu(\xi'')`$ by definition. For $`\pi`$: $`N_{F/L}(\mathfrak W_a \mathfrak W_b) = w_a w_b`$, so $`N_{F/L}(\pi)`$ is a unit times a generator of $`w_a w_b`$, in $`L(S_0, 2)`$ with valuation 1 at both primes; it is positive, and its norm to $`\mathbb Q`$ is $`N_{F/\mathbb Q}(\pi) = d^2`$. So $`N_{F/L}(\pi) \in Z_d`$ with odd valuations, and $`Z_d`$ is a group. $`\square`$

**Proposition 2 (Theorem 1, part 3, for the classes $`1, \xi_E`$).** Let $`d \in \{43, 163\}`$ and let $`g`$ be a totally positive element of $`F`$ with $`(g) = \mathfrak Q_2' \mathfrak a`$, $`\mathfrak a`$ supported on the primes over $`d`$, and $`\zeta = N_{F/L}(g)\,\xi'' \in \{1, \xi_E\}`$. Then $`g`$ is admissible for the class $`\xi''`$ (if $`\zeta = 1`$) or $`\xi_E \xi''`$ (if $`\zeta = \xi_E`$), both of which are classes of $`G_q \setminus \langle \xi_E \rangle`$ with an $`\alpha`$, and

```math
\kappa(q) = P_2 + [q \equiv 3 \bmod 4] + N_{3@1}(g) + N_{3@2}(g) + R_s(g) + R_2(g), \qquad R_s(g) = 0 .
```

*Proof.* $`\nu(\xi_E) = 0`$ at $`d = 43, 163`$, so by [inert-h6.md](inert-h6.md), Theorem 1 and 2, $`\alpha`$ exists for the pairs $`(\xi_E, \xi'')`$ and $`(\xi_E, \xi_E \xi'')`$, and Corollary 4 of [inert-base.md](inert-base.md) holds with $`\xi'`$ either class and every admissible $`\alpha`$. $`N_{F/L}(g) \equiv \zeta \xi''`$, which is $`\xi''`$ or $`\xi_E \xi''`$. The steps of the proof of Theorem 1 of [inert-kappa-2.md](inert-kappa-2.md) after the choice of $`\alpha = g`$ go through with $`\xi'`$ for $`\xi''`$: the two real places agree as $`\alpha \cdot \sigma\alpha = N_{F/L}(\alpha) \gt 0`$ ($`\xi_E \gt 0`$, as $`F`$ has two real places); there is one prime of $`F`$ over 2 ($`\xi_E`$ is nonzero at 2); and $`\xi_E`$ is a square at $`\mathfrak q_1`$ and trivial at $`q`$ (Lemma Q of [inert-base.md](inert-base.md)), so the symbol of $`\xi' `$ at $`\mathfrak q_1`$ is that of $`\xi''`$, $`[q \equiv 1 \bmod 4]`$. Hence $`N_{3@0}(g) = N_{3@1}(g) + [q \equiv 1 \bmod 4]`$ and the formula of Theorem 1, part 2 holds with $`\Gamma = 0`$. $`g`$ is totally positive, so $`R_s(g) = 0`$. $`\square`$

## $`d = 43, 163`$

$`h^+(F) = h(F) = 1`$ ([inert-kappa-2.md](inert-kappa-2.md)), so every prime of $`F`$ has a totally positive generator, unique up to the totally positive units. $`\xi_E`$ is a square in $`L_w`$ at both $`w \mid d`$, so $`F/L`$ splits at $`w_a`$ and $`w_b`$ and $`F`$ has four primes over $`d`$: $`\mathfrak W_a, \sigma \mathfrak W_a`$ over $`w_a`$ and $`\mathfrak W_b, \sigma \mathfrak W_b`$ over $`w_b`$, of degree 1 over them. $`\nu(\xi'')`$ is the same for $`\xi''`$ and $`\xi_E \xi''`$, and it is 1 at about half of the $`q`$ (data below).

**Theorem 3.** Let $`d \in \{43, 163\}`$, $`q`$ eligible, $`\xi'' \in G_q \setminus \langle \xi_E \rangle`$.

1. Let $`g`$ be a totally positive generator of $`\mathfrak Q_2'`$. If $`\nu(\xi'') = 0`$ then $`\zeta = N_{F/L}(g)\,\xi'' \in \{1, \xi_E\}`$, so $`g`$ is admissible for $`\xi''`$ or for $`\xi_E \xi''`$. If $`\nu(\xi'') = 1`$ then $`\zeta`$ is one of the two classes $`Z_d \setminus Z_d^{\mathrm{ev}}`$ and $`g`$ is not admissible for either class.
2. If $`\nu(\xi'') = 1`$, let $`g'`$ be a totally positive generator of $`\mathfrak Q_2' \mathfrak W_a \mathfrak W_b`$, with $`\mathfrak W_a, \mathfrak W_b`$ any primes of degree 1 over $`w_a, w_b`$. Then $`\zeta' = N_{F/L}(g')\,\xi'' \in \{1, \xi_E\}`$.
3. In both cases the generator $`g^\circ`$ ($`= g`$ if $`\nu(\xi'') = 0`$, $`= g'`$ if $`\nu(\xi'') = 1`$) satisfies Proposition 2:

```math
\kappa(q) = P_2 + [q \equiv 3 \bmod 4] + N_{3@1}(g^\circ) + N_{3@2}(g^\circ) + R_2(g^\circ) .
```

*Proof.* Part 1 is Lemma 1 and the table of $`Z_d`$: $`Z_d^{\mathrm{ev}} = \{1, \xi_E\}`$. In the odd case $`\zeta`$ has odd valuation at $`w_b`$ and a generator is admissible only if $`N_{F/L}(g) \equiv \xi''`$ or $`\xi_E \xi''`$, which have odd valuation at $`w_b`$ too, whereas $`N_{F/L}(g)`$ is a unit there. Part 2: $`g' = g \pi`$ up to a totally positive unit, with $`\pi`$ as in Lemma 1, and $`\zeta'`$ is in $`Z_d^{\mathrm{ev}}`$ by Lemma 1. Part 3 is Proposition 2, as $`(g^\circ)`$ is $`\mathfrak Q_2'`$ times primes over $`d`$ and $`g^\circ`$ is totally positive. $`\square`$

**The premise of the task, and where it fails.** Local conditions at $`d`$ alone allow the four classes of $`Z_d`$ for a totally positive $`g`$: at 2 the plane $`P_2`$ is cut down by $`\xi_E`$ to the four classes $`\{1, \xi_E, c, c\,\xi_E\}`$ with $`c`$ of odd valuation at $`d`$. What rules out $`c, c\,\xi_E`$ is the valuation at $`d`$: $`g`$ is a unit at $`d`$, so $`\zeta`$ has the valuation of $`\xi''`$ there. This is a statement about $`\xi''`$, not about $`g`$: the class $`\xi''`$ is nonzero at $`d`$ at one half of the $`q`$, and at those $`q`$ no totally positive generator of $`\mathfrak Q_2'`$ is admissible, by the valuation of $`N_{F/L}(\alpha)`$ at $`w_b`$. The $`\alpha`$ of those $`q`$ has odd valuation at $`d`$.

## $`d = 19`$

$`F`$ has two primes $`W_1, W_2`$ over 2 ($`\xi_E`$ is trivial at 2, type A), and $`L`$ has one prime $`w_2`$ over 2, totally ramified of degree 3. Let $`c_8`$ be the nonzero class of $`Z_{19}^{\mathrm{ev}}`$ (the label 8 of the script). The script finds that $`c_8`$ is trivial at both primes over 19, positive, and not a square at $`w_2`$ (the image of $`Z_{19}^{\mathrm{ev}}`$ in $`L_{w_2}^\times / \square`$ has order 2); that there is a totally positive unit $`\eta_0`$ of $`F`$ with $`N_{F/L}(\eta_0) \equiv c_8`$; and, with $`L = \mathbb Q(t)`$, $`t^3 - 49248\, t + 4210704 = 0`$, $`a_0 = t - 4`$, that $`(c_8, a_0)_{w_2} = -1` $ and that the image of $`E^{(D)}(\mathbb Q_2)/2`$ in $`L_{w_2}^\times/\square`$ is one class $`\lambda_D`$ for each of the four classes $`D = 1, 3, 5, 7`$ of $`-q`$ mod squares, with $`(\lambda_D, a_0)_{w_2} = 1`$.

**Theorem 4.** Let $`d = 19`$, $`q`$ eligible, $`\xi''`$ the class of $`G_q \setminus \langle \xi_E \rangle`$ with $`\nu(\xi'') = 0`$, and $`g`$ any generator of $`\mathfrak Q_2'`$ (or of $`\mathfrak Q_2`$ up to the roles of the primes; see below). Then:

1. The real signs of $`g`$ agree, and $`\zeta = N_{F/L}(g)\,\xi'' \in \{1, c_8\}$ for $`g`$ or $`-g`$ totally positive (the class of $`-g`$ is the same).
2. $`\zeta = c_8`$ exactly where $`b(g) = 1`$, with
   ```math
   b(g) = \bigl[ (N_{F/L}(g), a_0)_{w_2} = -1 \bigr] = \bigl[ (g, a_0)_{W_1}\,(g, a_0)_{W_2} = -1 \bigr] .
   ```
3. $`g^\circ = g\, \eta_0^{b(g)}`$ (with $`g`$ totally positive) is totally positive and admissible for $`\xi''`$, and
   ```math
   \kappa(q) = P_2 + [q \equiv 3 \bmod 4] + N_{3@1}(g^\circ) + N_{3@2}(g^\circ) + R_2(g^\circ) , \qquad R_s(g^\circ) = 0 .
   ```

*Proof.* (1) $`h^+(F) = 2`$ and $`FK/F`$ is the narrow Hilbert class field, unramified at the finite places ([inert-kappa-2.md](inert-kappa-2.md), step (a) of the proof of Theorem 2, whose data are at $`d = 19`$ too). $`\mathfrak Q_2'`$ splits in $`FK`$, so it is trivial in the narrow class group and has a generator with equal real signs, and every generator has equal signs (the unit group has image of order 2 in the signs: the totally negative units). So $`g`$ or $`-g`$ is totally positive. Lemma 1 gives $`\zeta \in Z_{19}`$, and $`\nu(\xi'') = 0`$ gives $`\zeta \in Z_{19}^{\mathrm{ev}} = \{1, c_8\}`$. (2) $`(1, a_0)_{w_2} = 1`$ and $`(c_8, a_0)_{w_2} = -1`$, so $`b = [(\zeta, a_0)_{w_2} = -1]`$. $`(\zeta, a_0)_{w_2} = (N_{F/L} g, a_0)_{w_2} (\xi'', a_0)_{w_2}`$, and $`\xi''_{w_2}`$ lies in the image of $`E^{(D)}(\mathbb Q_2)/2`$, $`D = -q^*`$, which is the line $`\lambda_D`$, orthogonal to $`a_0`$. The second equality is the projection formula, $`F_{W_i} = L_{w_2}`$. (3) $`N_{F/L}(g \eta_0) = N(g) c_8`$, so $`\zeta(g^\circ) = 1`$; $`\eta_0 \gt 0`$ and a unit at $`q`$; Theorem 1, part 3 of [inert-kappa-2.md](inert-kappa-2.md). $`\square`$

## One statement for the five $`d`$

**Theorem 5.** Let $`d \in \{11, 19, 43, 67, 163\}`$, $`q`$ an eligible prime, $`\xi'' \in G_q \setminus \langle \xi_E \rangle`$ as in [inert-kappa-2.md](inert-kappa-2.md), and $`g^\circ \in F^\times`$ the totally positive element given by the rule of the row of $`d`$. Then $`(g^\circ) = \mathfrak Q_2' \mathfrak a`$ with $`\mathfrak a`$ supported on the primes over $`d`$, $`N_{F/L}(g^\circ)\, \xi'' \in \langle \xi_E \rangle`$ (a square at $`d = 11, 19, 67`$), $`g^\circ`$ is admissible, and

```math
\kappa(q) = P_2 + [q \equiv 3 \bmod 4] + N_{3@1}(g^\circ) + N_{3@2}(g^\circ) + R_s(g^\circ) + R_2(g^\circ), \qquad R_s(g^\circ) = 0 .
```

| $`d`$ | $`h^+(F)`$ | rule for $`g^\circ`$ | proof |
|---|---|---|---|
| 11, 67 | 2 | a totally positive generator of $`\mathfrak Q_2'`$ (any generator of $`\mathfrak Q_2'`$ gives the fit with its own $`R_s`$) | Theorem 2 of [inert-kappa-2.md](inert-kappa-2.md) |
| 19 | 2 | a totally positive generator $`g`$ of $`\mathfrak Q_2'`$, times $`\eta_0`$ if $`(N_{F/L}(g), t - 4)_{w_2} = -1` $ | Theorem 4 |
| 43, 163 | 1 | a totally positive generator of $`\mathfrak Q_2'`$ if $`\nu(\xi'') = 0`$, of $`\mathfrak Q_2' \mathfrak W_a \mathfrak W_b`$ if $`\nu(\xi'') = 1`$ | Theorem 3 |

At $`d = 11, 67`$ a totally positive generator exists ($`g`$ or $`-g`$) by step (a) of Theorem 2.
