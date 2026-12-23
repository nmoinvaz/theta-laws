# Proof: law (256) at every eligible $`q`$, from local formulas

[inert-256.md](inert-256.md) proves (256) in its Cassels–Tate form at the 48 pairs $`(d, q)`$ with $`q \le 200`$ and takes the constant $`\kappa`$ and the set $`\mathcal S`$ from `ellrank` at three twists. [inert-base.md](inert-base.md) writes the pairing at every twist as a sum of local terms, and [inert-kappa-2.md](inert-kappa-2.md) and [inert-kappa-3.md](inert-kappa-3.md) give a generator $`g^\circ`$ of a prime of $`F`$ at every eligible $`q`$. This page joins them: for every eligible $`q`$ the pairing is nondegenerate exactly where $`\kappa(q) + n_{\mathcal S}(m)`$ is odd, with $`\kappa(q)`$ and $`\mathcal S`$ given by Hilbert symbols and quadratic symbols of $`g^\circ`$ in the fixed fields $`L`$ and $`F`$, and no `ellrank`. The finite steps are in [inert_256_every_q.py](../laws/inert_256_every_q.py), output in [inert_256_every_q.txt](../results/inert_256_every_q.txt). Notation of [inert-256.md](inert-256.md), [inert-base.md](inert-base.md) and [inert-kappa-3.md](inert-kappa-3.md).

## Statement

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`K = \mathbb Q(\sqrt{-d})`$, $`E`$, $`L`$, $`V = E[2]`$, $`\xi_E`$, $`F = L(\sqrt{\xi_E})`$ and $`\mathcal F_q`$ as in [inert-256.md](inert-256.md). An **eligible** $`q`$ is an odd prime inert in $`K`$ with $`P_E \in 2E(\mathbb F_q)`$. $`E(\mathbb F_q)`$ is cyclic of order $`q + 1`$, and $`P_2 = [P_E \in 4E(\mathbb F_q)]`$.

$`\xi_E`$ is trivial at $`q`$, so $`F/L`$ splits at the two primes of $`L`$ over $`q`$: $`F`$ has two primes $`\mathfrak Q_1, \mathfrak Q_1'`$ of degree 1 over $`q`$ and two primes $`\mathfrak Q_2, \mathfrak Q_2'`$ of degree 2, exchanged in pairs by the automorphism $`\sigma`$ of $`F/L`$. Let $`H \in E(\mathbb F_q)`$ with $`2H = P_E`$, taken in $`2E(\mathbb F_q)`$ where $`q \equiv 1 \bmod 4`$. $`\mathfrak Q_1, \mathfrak Q_2`$ are the primes **aligned with $`H`$**: the residues of $`\sqrt{\xi_E}`$ there are those of the descent map of $`H`$ ([inert-base.md](inert-base.md), Step 4). This is a computation in $`\mathbb F_q`$ and in the residue fields of $`F`$. $`N_{3@0}, N_{3@1}, N_{3@2}`$ of an element $`x`$ are the indicators that $`x`$ is a nonsquare mod $`\mathfrak Q_1, \mathfrak Q_1', \mathfrak Q_2`$. For $`D \in \mathbb Q_2^\times`$ and $`\alpha \in F`$ let $`\ell_2^\alpha(D) = [(\alpha, z_D)_{F_w} = -1]`$ be the symbol of [inert-base.md](inert-base.md), with $`w`$ the prime of $`L`$ over 2. It is a character of $`D`$ modulo squares.

$`g^\circ`$ is the generator of [inert-kappa-3.md](inert-kappa-3.md), Theorem 5, with $`\mathfrak Q_2'`$ the prime of degree 2 that is not aligned:

| $`d`$ | $`g^\circ`$ |
|---|---|
| 11, 67 | a totally positive generator of $`\mathfrak Q_2'`$ |
| 19 | a totally positive generator $`g_0`$ of $`\mathfrak Q_2'`$, times $`\eta_0`$ if $`(g_0, t - 4)_{W_1} (g_0, t - 4)_{W_2} = -1`$, with $`W_1, W_2`$ the primes of $`F`$ over 2 |
| 43, 163 | a totally positive generator of $`\mathfrak Q_2'`$ if $`\beta`$ is a square at the prime of $`L`$ of degree 2 over $`q`$, of $`\mathfrak Q_2' \mathfrak W_a \mathfrak W_b`$ if not |

$`\eta_0`$, $`\beta`$, $`\mathfrak W_a, \mathfrak W_b`$ are the finite data of $`d`$ of that page. Put

```math
\kappa(q) = P_2 + [q \equiv 3 \bmod 4] + N_{3@1}(g^\circ) + N_{3@2}(g^\circ) + \ell_2^{g^\circ}(-q) \pmod 2,
```

```math
b_1 = \ell_2^{g^\circ}(-1), \qquad b_2 = \ell_2^{g^\circ}(-d), \qquad \alpha^* = (-1)^{b_1} 2^{b_2}\, g^\circ ,
```

and $`\mathcal S_q`$ the set of cell primes $`p`$ at which $`\alpha^*`$ is a nonsquare mod a prime $`\mathfrak P_p`$ of $`F`$ of degree 3 over $`p`$. $`n_{\mathcal S}(m) = \#\{p \mid n : p \in \mathcal S_q\}`$.

**Theorem 1.** For every eligible $`q`$ at each $`d`$ and every $`D = -m \in \mathcal F_q`$, $`\mathrm{Sel}_2(E^{(D)}) = G_q \cong (\mathbb Z/2)^2`$ and the Cassels–Tate pairing on it is nondegenerate exactly where $`\kappa(q) + n_{\mathcal S}(m)`$ is odd. Here $`\kappa(q) = [s(q^*) = 2]`$, and $`\mathcal S_q`$ and $`\kappa(q)`$ do not depend on the choices that the formulas make: the generator $`g^\circ`$ (a totally positive unit, $`\eta_0`$, $`\mathfrak W_a, \mathfrak W_b`$), the class $`\beta`$, the prime over 2.

**Corollary 2.** At the same $`q`$ and $`m`$: where $`\kappa(q) + n_{\mathcal S}(m)`$ is odd, $`E^{(-m)}`$ has rank 0, $`Ш(E^{(-m)})[2^\infty] \cong (\mathbb Z/2)^2`$ and $`L(E^{(-m)}, 1) \ne 0`$. Elsewhere $`L(E^{(-m)}, 1) = 0`$ or $`16 \mid \#Ш`$. For every $`-m \in \mathcal F_q`$, $`\sqrt{dm}\, L(E^{(-m)}, 1)/\Omega = 4 \#Ш = 16 u`$ with $`u`$ odd where the sum is odd, and 0 or $`64 u`$ elsewhere.

$`\kappa(q)`$ costs one principal ideal test in $`F`$ (for $`\mathfrak Q_2'`$), a few symbols at the primes over $`q`$ and 2, and the point $`H`$ in $`E(\mathbb F_q)`$. $`\mathcal S_q`$ costs one quadratic symbol in $`F`$ per prime $`p`$ of $`n`$.

## The inputs of (256), at every eligible $`q`$

Every input is a statement about $`d`$ alone, about a prime $`p`$ of the cell, or about $`q`$ through its Frobenius and the primes of $`L`$ and $`F`$ over it. None is a computation with $`\mathrm{ellrank}`$, with a class group that depends on $`q`$, or with the three base twists. The finite computations are those of the five fields.

| input | at the 48 pairs | every eligible $`q`$ |
|---|---|---|
| $`E(\mathbb Q)[2] = 0`$, $`\mathrm{Gal}`$ acts on $`V`$ through $`S_3`$, $`V`$ twist invariant | arithmetic | yes: Step 1 of [inert-256.md](inert-256.md) |
| a prime $`p \mid n`$ is inert in $`L`$ (3000 cell primes tested) | data | yes: $`p`$ split in $`K`$ with $`a_p`$ odd means $`\#E(\mathbb F_p)`$ odd, so the cubic has no root mod $`p`$ ([inert-257.md](inert-257.md)) |
| $`D`$ is a square at $`d`$; the classes of $`D`$ at 2 and $`q`$ | arithmetic | yes: reciprocity, $`(q/d) = (-d/q) = -1`$ |
| $`h(L) = 1`$ certified; $`L(S, 2)`$ of rank 7 | script | yes: $`h(L) = 1`$ is per $`d`$; $`S = \{2, d, q, \infty\}`$ adds the two primes over $`q`$ |
| local images at $`2, d, q, \infty`$ of full dimension; $`G_q`$ the same three classes in all eight classes, with $`\xi_E`$ | script | yes: [inert-257.md](inert-257.md), Steps 1 to 4, at every inert $`q`$; rank 2 exactly where $`P_E \in 2E(\mathbb F_q)`$ |
| $`Ш^1_S(V) = Ш^1_S(\mathbb Z/2) = 0`$, so $`Ш^2_S = 0`$, also with primes of $`n`$ added | script | yes: Lemma 1 of [inert-262.md](inert-262.md), from $`S_0 = \{2, d\}`$ (per $`d`$) |
| the pairing is one bit; the twisting identity for $`D, D_0`$ in one class | Steps 2, 3 | yes: no use of $`q`$ beyond $`q \parallel m`$; $`M \cap \mathbb Q(\zeta_{8q}) = \mathbb Q`$ as the only quadratic subfield of $`M`$ is $`K`$, ramified at $`d \nmid 8q`$ |
| the transfer identity on $`\Gamma_0`$ (Steps 4, 5); $`b`$ unramified outside $`S`$; the two primes of degree 3 give one symbol | script, Lean | yes: $`q`$ does not enter $`\Gamma_0`$; admissible $`\alpha`$; $`F`$ splits at a cell prime as $`H^1(\mathbb Q_p, V) = 0`$ |
| an admissible $`\alpha`$ exists | Step 6, script | yes: [inert-h6.md](inert-h6.md), Theorem 3, at every set of primes; explicit: $`g^\circ`$, [inert-kappa-3.md](inert-kappa-3.md), Theorem 5 |
| support of $`(\alpha_q)`$ in $`\{2, d, q\}`$, conductors | script | not used; for $`g^\circ`$ the support is $`\mathfrak Q_2'`$ and primes over $`2, d`$ (Theorem 5) |
| H1, H2 | per $`d`$ | yes: $`d \equiv 3 \bmod 8`$, local at 2 and $`\infty`$ |
| H3, H4 | per pair | yes: H3 is the definition of eligible; H4 is $`-d \equiv 5 \bmod 8`$ and $`(-d/q) = -1`$ |
| base cases, $`\kappa_c`$ at the eight classes | `ellrank` | not needed: replaced by [inert-base.md](inert-base.md), Corollary 4, at every admissible $`\alpha`$ (Step 1 below) |
| Theorem K parts 1 to 3 | script | yes: Step 8 of [inert-256.md](inert-256.md) uses only H1 to H4 and the facts above; not used below |
| Theorem K part 4, $`A = \kappa`$, $`b_1`$, $`b_2`$ | `ellrank` at 3 twists | $`A`$ is $`\kappa(q)`$ of the display above (Step 4), $`b_1 = \ell_2(-1)`$ ([inert-base.md](inert-base.md), Theorem 1), $`b_2 = \ell_2(-d)`$ (Step 3) |
| Theorem K, $`b_3`$ | $`[v_{\mathfrak Q}(\alpha)\ \mathrm{odd}]`$ | yes, proved; it is 0 for $`g^\circ`$, as $`(g^\circ)`$ has no prime of degree 1 over $`q`$ |
| $`P_E`$ reduces to an affine point mod $`q`$ (the alignment of Step 4 of [inert-base.md](inert-base.md) divides by $`2Y_H`$ and uses $`X_{H}`$) | not stated | yes: $`x(P_E) = 5/4, 0, 41/4, 201/4, 850`$ at $`d = 11, 19, 43, 67, 163`$ in the minimal model, so the denominator is a power of 2. At $`q \equiv 3 \bmod 4`$ with $`P_E \bmod q`$ a 2-torsion point the residues do not decide and the alignment is not needed (below) |
| $`q = 3`$, where the short model is degenerate | not stated | not eligible at $`d = 19, 43, 67, 163`$ ($`E(\mathbb F_3) \cong \mathbb Z/4`$, $`P_E \notin 2E(\mathbb F_3)`$), split at 11 |
| $`h(F) = 1`$, $`h^+(F)`$, $`Z_d`$, $`\eta_0`$, $`\beta`$, the lines at 2 and $`d`$, the types at 2 | script | per $`d`$ ([inert-kappa-2.md](inert-kappa-2.md), [inert-kappa-3.md](inert-kappa-3.md), [inert-h6.md](inert-h6.md)); these are the only finite computations that stay |
| the real period and BSD terms of the corollary | per $`d`$ | yes: [inert-256.md](inert-256.md), "The corollary", does not use $`q`$ except $`c_q = 2`$ |
| Burungale and Tian | none | yes: Theorem 1.1 is for every CM curve over $`\mathbb Q`$ and every prime $`p`$ |

So nothing is missing: the theorem holds at every eligible $`q`$. Not covered, as in [inert-256.md](inert-256.md): $`8 \mid m`$, the family of $`q = 2`$, and the inert $`q`$ with $`P_E \notin 2E(\mathbb F_q)`$, where $`\mathrm{Sel}_2 = 0`$ by (257).

## Step 1: the pairing at every twist, at every admissible $`\alpha`$

Let $`\alpha`$ be admissible for a plane basis $`(\xi_E, \xi')`$, $`\xi' \in G_q \setminus \langle \xi_E \rangle`$. By [inert-base.md](inert-base.md), Theorems 2 and 3 (Step 2 of that page), with $`\lambda_q(\xi') = 1`$ and $`\Phi_2 = \ell_2`$ in all three types at 2 (Proposition 5 of [inert-base-2.md](inert-base-2.md) in type B2), and Steps 4 and 5 of (255) for the primes of $`n`$, for every $`D = -m \in \mathcal F_q`$

```math
t(D) = \sum_{p \mid n} S_\alpha(p) + B_\alpha(D), \qquad B_\alpha(D) = \ell_2^\alpha(D) + [\alpha \lt 0] + \bigl[(D, \alpha)_{\mathfrak Q_1} (D, \alpha)_{\mathfrak Q_2} = -1\bigr] + [H \notin 2E(\mathbb F_q)] .
```

Here $`t(D) = 1`$ where the pairing on $`G_q`$ is nondegenerate and $`S_\alpha(p) = [\mathfrak P_p \text{ inert in } F(\sqrt\alpha)] = [\alpha \text{ is a nonsquare mod } \mathfrak P_p]`$. At $`n = 1`$ the sum is empty and $`t(-q^*) = B_\alpha(-q^*)`$, which is Corollary 4 of that page. The hypotheses are those of Step 2 of that page and hold at every eligible $`q`$ by the table above. The term $`[H \notin 2E(\mathbb F_q)]`$ is $`1 + P_2`$: at $`q \equiv 1 \bmod 4`$, $`\#E(\mathbb F_q) = 2 \cdot \mathrm{odd}`$ and $`H`$ is the half in $`2E(\mathbb F_q) = 4E(\mathbb F_q)`$, so both sides are 0. At $`q \equiv 3 \bmod 4`$, $`T_1 \in 2E(\mathbb F_q)`$ and both halves differ by it, $`H \in 2E`$ exactly where $`P_E \in 4E`$.

## Step 2: how $`B_\alpha`$ depends on $`\alpha`$ and $`D`$

Let $`u \in \{-1, 2\}`$. $`\alpha u`$ is admissible, as $`N_{F/L}(u) = u^2`$ and $`(u)`$ lies over 2. Each term of $`B`$ moves:

- $`\ell_2^{\alpha u}(D) = \ell_2^\alpha(D) + [(u, D)_2 = -1]`$, as $`(u, z_D)_{F_w} = (u, N_{F_w/\mathbb Q_2} z_D)_{\mathbb Q_2} = (u, D^3)_2`$.
- $`[\alpha u \lt 0] = [\alpha \lt 0] + [u \lt 0]`$, and $`[u \lt 0] = [(u, D)_\infty = -1]`$ as $`D \lt 0`$.
- The symbol at $`\mathfrak Q_1`$ moves by $`(u, D)_q`$, and at $`\mathfrak Q_2`$ by $`(u, D)_{\mathbb Q_{q^2}} = (u, D)_q^2 = 1`$.
- $`S_{\alpha u}(p) = S_\alpha(p) + [(u/p) = -1]`$, as $`\mathbb F_{p^3}/\mathbb F_p`$ has odd degree.

By the product formula $`\sum_v (u, D)_v = 0`$, with $`(u, D)_d = 1`$ ($`D`$ is a square at $`d`$), $`(u, D)_p = (u/p)`$ at $`p \mid n`$ and 1 at every other place, the three local moves add to $`\sum_{p \mid n} [(u/p) = -1]`$. So $`t(D)`$ in Step 1 is the same at $`\alpha`$ and $`\alpha u`$. This is a consistency check; it is also the reason that $`\mathcal S_q`$ below does not depend on $`\alpha`$ up to the characters $`(u/p)`$.

For $`D = -m`$ the class of $`D`$ is $`(-q) \cdot n`$ up to squares at 2 and at $`q`$ ($`m = 4qn`$ gives $`-4qn \equiv -qn`$). The three terms of $`B`$ that depend on $`D`$ are characters of $`D`$:

```math
\ell_2^\alpha(D) = \ell_2^\alpha(-q) + [n \equiv 3 \bmod 4]\, \ell_2^\alpha(-1) + [n \equiv \pm 3 \bmod 8]\, \ell_2^\alpha(5) ,
```

as $`n \equiv 3, 5, 7 \bmod 8`$ are $`(-1) \cdot 5`$, $`5`$, $`-1`$ in $`\mathbb Q_2^\times / \square`$. And $`(D, \alpha)_{\mathfrak Q_1} (D, \alpha)_{\mathfrak Q_2} = (-q, \alpha)_{\mathfrak Q_1} (-q, \alpha)_{\mathfrak Q_2} \cdot (n, \alpha)_{\mathfrak Q_1} (n, \alpha)_{\mathfrak Q_2}$. $`n`$ is a unit of $`\mathbb Z_q`$, a square in $`\mathbb Q_{q^2}`$, so the second factor at $`\mathfrak Q_2`$ is 1, and at $`\mathfrak Q_1`$ it is $`(n/q)^{v_{\mathfrak Q_1}(\alpha)}`$.

## Step 3: the generator $`\alpha^*`$ and the constant

Take $`\alpha = g^\circ`$. It is admissible: Theorem 5 of [inert-kappa-3.md](inert-kappa-3.md) (Proposition 2 there for $`\xi'' `$ or $`\xi_E \xi''`$), at every eligible $`q`$. It is totally positive, and $`(g^\circ)`$ is $`\mathfrak Q_2'`$ times primes over 2 and $`d`$, so $`v_{\mathfrak Q_1}(g^\circ) = 0`$. This is $`b_3 = 0`$ of Theorem K. Then $`\alpha^* = g^\circ u^*`$, $`u^* = (-1)^{b_1} 2^{b_2}`$, is admissible with $`v_{\mathfrak Q_1}(\alpha^*) = 0`$, so by Step 2 the term $`(n, \alpha^*)`$ is 1.

The Hilbert symbols in $`\mathbb Q_2`$ are $`(-1, -1)_2 = -1`$, $`(2, -1)_2 = 1`$, $`(-1, 5)_2 = 1`$ and $`(2, 5)_2 = -1`$. As $`-d \equiv 5 \bmod 8`$ (H2), $`\ell_2^{g^\circ}(5) = \ell_2^{g^\circ}(-d) = b_2`$. By Step 2 with $`u = u^*`$:

```math
\ell_2^{\alpha^*}(-1) = b_1 + [(u^*, -1)_2 = -1] = b_1 + b_1 = 0, \qquad \ell_2^{\alpha^*}(5) = b_2 + [(u^*, 5)_2 = -1] = b_2 + b_2 = 0 .
```

So the terms of $`B_{\alpha^*}(D)`$ that depend on $`n`$ vanish, and for every $`D = -m \in \mathcal F_q`$

```math
B_{\alpha^*}(D) = \ell_2^{\alpha^*}(-q) + [\alpha^* \lt 0] + \bigl[(-q, \alpha^*)_{\mathfrak Q_1} (-q, \alpha^*)_{\mathfrak Q_2} = -1\bigr] + [H \notin 2E(\mathbb F_q)] =: \kappa .
```

By Step 1, $`t(D) = \kappa + n_{\mathcal S}(m)`$ with $`\mathcal S = \mathcal S_q`$, the set of $`p`$ with $`S_{\alpha^*}(p) = 1`$. At $`n = 1`$, $`m = q^*`$, $`t(-q^*) = \kappa`$. So $`\kappa = [s(q^*) = 2]`$, and the law holds on the whole of $`\mathcal F_q`$ with this $`\kappa`$.

**Local form of $`b_1`$ and $`b_2`$.** $`b_1 = \ell_2^{g^\circ}(-1)`$ is $`b_1`$ of Theorem K by Theorem 1 of [inert-base.md](inert-base.md), and $`b_2 = \ell_2^{g^\circ}(-d)`$ is $`a_2`$ of the section "The $`a_v`$ in this language" of that page. Step 3 above uses neither: it uses $`B_\alpha`$ and the characters of $`D`$. The agreement is a check that the script makes ($`\alpha^*`$ has $`\kappa_c = \kappa`$ at all twists).

## Step 4: $`\kappa`$ in terms of the symbols of $`g^\circ`$

At $`n = 1`$ the sum of Step 2 is empty, so $`B_{\alpha u}(-q^*) = B_\alpha(-q^*)`$ for $`u \in \{-1, 2\}`$ and $`\kappa = B_{g^\circ}(-q^*)`$ ($`D = -q^*`$ has the class of $`-q`$ at 2 and $`q`$):

```math
\kappa = \ell_2^{g^\circ}(-q) + 0 + \bigl[(-q, g^\circ)_{\mathfrak Q_1} (-q, g^\circ)_{\mathfrak Q_2} = -1\bigr] + 1 + P_2 .
```

$`g^\circ`$ is a unit at $`\mathfrak Q_1`$ and $`\mathfrak Q_2`$ and $`-q`$ is a uniformizer at both, so the symbols are the quadratic characters of $`g^\circ`$ in the residue fields $`\mathbb F_q`$ and $`\mathbb F_{q^2}`$: the bracket is $`N_{3@0}(g^\circ) + N_{3@2}(g^\circ)`$. $`\sigma`$ exchanges $`\mathfrak Q_1`$ and $`\mathfrak Q_1'`$, so $`N_{3@0}(g^\circ) + N_{3@1}(g^\circ)`$ is the quadratic character at $`\mathfrak q_1`$ of $`N_{F/L}(g^\circ) = \zeta\, \xi''`$ with $`\zeta \in \{1, \xi_E\}`$ ([inert-kappa-3.md](inert-kappa-3.md), Theorem 5). $`\xi_E`$ is a square at $`\mathfrak q_1`$, and $`\xi'' \in G_q \setminus \langle \xi_E \rangle`$ has symbol $`[q \equiv 1 \bmod 4]`$ there (Lemma Q of [inert-base.md](inert-base.md)). So $`N_{3@0} = N_{3@1} + [q \equiv 1 \bmod 4]`$ and, as $`1 + [q \equiv 1 \bmod 4] = [q \equiv 3 \bmod 4]`$,

```math
\kappa = P_2 + [q \equiv 3 \bmod 4] + N_{3@1}(g^\circ) + N_{3@2}(g^\circ) + \ell_2^{g^\circ}(-q) ,
```

which is Theorem 1 in the form of Theorem 5 of [inert-kappa-3.md](inert-kappa-3.md) (with $`R_s = 0`$). This page proves it from $`B`$ directly, so that the same formula gives $`\alpha^*`$.

**Alignment.** For an admissible $`\alpha`$ with $`N_{F/L}(\alpha) \equiv \xi'`$, $`(D, \alpha)_{\mathfrak Q_1} (D, \alpha)_{\mathfrak Q_1'} = (D, \xi')_{\mathfrak q_1}`$ and $`(D, \alpha)_{\mathfrak Q_2} (D, \alpha)_{\mathfrak Q_2'} = (D, \xi')_{\mathfrak q_2}`$, by the projection formula, and by Lemma Q of [inert-base.md](inert-base.md) both are $`-1`$ exactly where $`q \equiv 1 \bmod 4`$. So at $`q \equiv 3 \bmod 4`$ every pair of one prime of each degree gives the same $`B_\alpha`$ and the alignment is not needed, and at $`q \equiv 1 \bmod 4`$ exchanging one prime changes it and exchanging both does not. There $`P_E \bmod q`$ is not a 2-torsion point ($`T_1 \notin 2E(\mathbb F_q)`$), so the residues of $`H`$ decide the pair. Where it is not needed, $`\mathfrak Q_2'`$ of the table is either prime of degree 2: the proofs of Theorem 5 of [inert-kappa-3.md](inert-kappa-3.md) use only that $`\mathfrak Q_2'`$ has degree 2, and the labeling chooses the pair at which the symbols of $`g^\circ`$ are read.

## Step 5: $`\mathcal S_q`$ and $`\kappa`$ do not depend on the choices

Let $`p`$ be a cell prime, $`p \ne q`$. The twist with $`n = p`$ is in $`\mathcal F_q`$. By Theorem 1, $`p \in \mathcal S_q`$ exactly where $`t(-m_p) \ne t(-q^*)`$, with $`m_p = qp`$ or $`4qp`$. So $`\mathcal S_q`$ is determined by the pairing, whichever admissible $`\alpha`$ with constant $`B`$ is used, and likewise $`\kappa`$. In particular they are the same for $`g^\circ`$ replaced by $`g^\circ \varepsilon`$ with $`\varepsilon`$ a totally positive unit, for another $`\eta_0`$, $`\beta`$ or $`\mathfrak W_a, \mathfrak W_b`$ that satisfies the conditions of [inert-kappa-3.md](inert-kappa-3.md), and for the other prime over 2 in type A. What does change: $`g^\circ`$, $`N_{3@1}`$, $`N_{3@2}`$, $`\ell_2^{g^\circ}(-q)`$, $`b_1`$, $`b_2`$, each by the symbol of the factor. $`\square`$

## The corollary

Where $`t(D) = 1`$ the pairing is nondegenerate, and the argument of [inert-255.md](inert-255.md#the-corollary) gives rank 0 and $`Ш[2^\infty] \cong (\mathbb Z/2)^2`$. So $`\mathrm{Sel}_{2^\infty}(E^{(-m)})`$ is finite and [Burungale and Tian](https://arxiv.org/abs/2506.03465), Theorem 1.1 (Section 1; for $`E`$ over $`K`$ with CM by an order of $`K`$ and every prime $`p`$, and over $`\mathbb Q`$ when $`E`$ descends), give $`L(E^{(-m)}, 1) \ne 0`$. The rest is the corollary of [inert-256.md](inert-256.md), which uses $`q`$ only through $`c_q = 2`$.

## The check

[inert_256_every_q.py](../laws/inert_256_every_q.py) computes $`\kappa(q)`$, $`g^\circ`$, $`\alpha^*`$ and $`\mathcal S_q`$ from the formulas above, with no `ellrank`, no Selmer group and no class group that depends on $`q`$. The pieces are those of [inert_kappa_field.py](../laws/inert_kappa_field.py) (`nwinit`, `totpos`, `p_bits`, `ell2_bit`) and [inert_base.py](../laws/inert_base.py) (`align_data`, `ell2`). It then runs `ellrank` at every twist of $`\mathcal F_q`$ with $`n \le`$ NMAX and $`m \le`$ MMAX, and checks $`r_2 + s = 2`$ and $`[s = 2] \equiv \kappa + n_{\mathcal S}(m)`$.

Each run is one block of [inert_256_every_q.txt](../results/inert_256_every_q.txt). "Eligible $`q`$" are those of the range, $`\mathcal F_q`$ is cut at $`n \le`$ NMAX and $`m \le`$ MMAX, and every twist is run with `ellrank`; $`r_2 + s = 2`$ holds at every one and the direct call after the PARI 2.19.1 error was needed at none.

| range of $`q`$ | $`d`$ | eligible $`q`$ | twists | $`s = 2`$ | failures of the law |
|---|---|---|---|---|---|
| the 48 pairs, $`q \le 200`$, $`m \le 5 \cdot 10^5`$ | 11 | 9 | 5,907 | 2,971 | 0 |
| | 19 | 9 | 4,418 | 2,212 | 0 |
| | 43 | 10 | 2,875 | 1,481 | 0 |
| | 67 | 7 | 2,871 | 1,496 | 0 |
| | 163 | 13 | 5,805 | 2,907 | 0 |
| first 30 eligible $`q \gt 200`$ and 10 from $`10^4`$, $`n \le 300`$, $`m \le 2 \cdot 10^6`$ | 11 | 40 | 1,150 | 587 | 0 |
| | 19 | 40 | 1,041 | 529 | 0 |
| | 43 | 40 | 1,002 | 491 | 0 |
| | 67 | 40 | 876 | 431 | 0 |
| | 163 | 40 | 599 | 292 | 0 |
| 6 from $`10^5`$, $`n \le 12`$, $`m \le 1.5 \cdot 10^6`$ | 11, 19, 43, 67, 163 | 30 | 35 (16 not computed) | 13 | 0 |
| 10 from $`10^6`$, local prediction only | each | 50 | 0 | | |

The first block reproduces the 21,876 twists and the 11,067 with $`s = 2`$ of [inert-256.md](inert-256.md) with $`\kappa`$ and $`\mathcal S`$ from the formulas, so the three base twists per pair are no longer data. At $`10^5`$ the twists with $`m`$ above about $10^6$ overflow the 2 GB PARI stack, twice in a row, and are not computed (16 of 51); at $`10^6`$ no twist fits. The 10 values of $`q`$ near $10^6$ per $`d`$ are predicted but not compared.

**Time.** The prediction ($`\kappa`$, $`g^\circ`$, $`\alpha^*`$) takes 0.009 to 0.033 s per $`q`$ on average (at most 0.073 s), from $`q = 5`$ to $`q \approx 10^6`$. `ellrank` takes 0.02 to 0.03 s per twist for $`m \le 5 \cdot 10^5`$, 0.33 to 0.43 s on average with a maximum of 34 s for $`m \le 2 \cdot 10^6`$, and 9 to 39 s near $`10^5`$.

**Controls** (failures of the twists, all of them in the table; they must fail):

| control | $`q \le 200`$ (21,876) | first 30 + 10 (4,668) |
|---|---|---|
| $`\alpha = g^\circ`$ in place of $`\alpha^*`$ | 7,733 | 1,701 |
| $`1 - \kappa`$ | 21,876 | 4,668 |
| $`\kappa`$ and $`\mathcal S`$ of the next $`q`$ | 11,... | 2,348 |

Replace: see below.

**Choices.** At every block $`g_0`$ was also multiplied by random totally positive units (not squares), $`\eta_0`$ by another unit of the same norm class, $`\mathfrak W_a \mathfrak W_b`$ by another pair and $`\beta`$ by every class with its two properties, then normalized by the rule: 80 generators per $`d`$ in the 40 pairs, 9 to 13 in the 48 pairs and 20 per $`d`$ at $`10^6`$. $`\kappa`$ and $`\mathcal S_q`$ are unchanged at every one, while $`g^\circ`$ changes at nearly all and some of $`b_1, b_2, N_{3@1}, N_{3@2}, \ell_2`$ at 48 to 80 of 80. So the counts of $`b_1 = 1`$, of the terms of $`\kappa`$ and of $`q`$ with $`\mathcal S(g^\circ) \ne \mathcal S(\alpha^*)`$ depend on the generator that `bnfinit` returns; $`\kappa`$, $`\mathcal S_q`$ and every failure count do not. The alignment was undecided at one pair, $`(43, 71)`$, where $`P_E`$ reduces to a 2-torsion point ($`71 \equiv 3 \bmod 4`$), and the law holds there.


## What the proof rests on

- [inert-base.md](inert-base.md), Theorems 2 and 3 and Corollary 4 (the pairing as local terms for every admissible $`\alpha`$), with Theorem 1 and Proposition 5 of [inert-base-2.md](inert-base-2.md) for the term at 2 in types B1 and B2, [inert-local2.md](inert-local2.md) for type A, and Lemma Q. All of them hold at every eligible $`q`$.
- [inert-kappa-3.md](inert-kappa-3.md), Theorem 5 and Lemma 6: $`g^\circ`$ is admissible. Its finite inputs per $`d`$ are $`h(F) = 1`$ (certified), the group $`Z_d`$, $`\eta_0`$, $`\beta`$ and the lines at 2 and $`d`$.
- [inert-257.md](inert-257.md) for $`G_q`$ and the eligible $`q`$, [inert-h6.md](inert-h6.md) for the norm equation, and Lemma 1 of [inert-262.md](inert-262.md) for $`Ш^2_{S'} = 0`$.
- The Weil pairing definition of the Cassels–Tate pairing (Poonen and Stoll, §12.2 and Proposition 34), Hilbert reciprocity, the product formula, and Theorem 1.1 of Burungale and Tian.
- No Lean is new. The Lean files of [inert-256.md](inert-256.md) and [inert-base.md](inert-base.md) check the assembly of the steps above from their hypotheses.

**Data, with their ranges:** the table of the check. Nothing in the proof uses them.

**Not covered:** $`8 \mid m`$, the family of $`q = 2`$, $`q`$ with $`P_E \notin 2E(\mathbb F_q)`$ (there $`\mathrm{Sel}_2 = 0`$), and the share $`\tfrac12`$ of $`\kappa = 1`$ ([inert-kappa-3.md](inert-kappa-3.md)).
