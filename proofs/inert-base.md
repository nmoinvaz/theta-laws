# Proof: the base matrix of (256), (259) and (262) from local data

The laws (256), (259) and (262) write each entry of the Cassels–Tate matrix as $`M_c(i, j) = A + b_1 x_1 + b_2 x_2 + \sum_t a_{q_t} x_{2+t}`$. The coefficients $`a_{q_t}`$ and $`b_2`$ are local ([inert-262.md](inert-262.md), [inert-local2.md](inert-local2.md)). The constant $`A`$ and $`b_1`$ were fitted from `ellrank` at the base classes. This page proves that $`b_1`$ is a Hilbert symbol at 2 in all three types at 2 (Proposition 5 removes the last bit), and writes the whole entry, constant included, as a sum of local terms (at 2, at the $`q_t`$, at $`\infty`$, and at $`d`$ for even $`k`$) for every entry whose plane holds the class $`\xi_E`$ of the rational point of $`E`$. It proves the symbol at $`\mathfrak q_1`$ that the alignment at $`q`$ needs (Lemma Q) and finds the term at $`d`$ (Theorem 6, Step 6). [inert-kappa.md](inert-kappa.md) evaluates the formula of (256) at scale. It also shows that the sum over $`S \cup \{\infty\}`$ of the local invariants of $`M^*`$ is 0, so that sum is not $`A`$ (Theorem 0). The finite steps are in [inert_base.py](../laws/inert_base.py), output in [inert_base.txt](../results/inert_base.txt). Notation of [inert-262.md](inert-262.md), [inert-local2.md](inert-local2.md), [inert-h6.md](inert-h6.md), [inert-256.md](inert-256.md) and [inert-255.md](inert-255.md). PS is Poonen and Stoll, [arXiv:math/9911267](https://arxiv.org/abs/math/9911267), §12.2 and Proposition 34.

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`K = \mathbb Q(\sqrt{-d})`$, $`E`$ the curve of conductor $`d^2`$, $`L = \mathbb Q(\theta)`$ with $`\theta`$ a root of $`f(t) = t^3 + A_4 t + A_6`$, $`A_4 = -27 c_4`$, $`A_6 = -54 c_6`$, $`V = E[2]`$, $`T`$ a set of $`k`$ primes inert in $`K`$, $`S = \{2, d\} \cup T`$, $`G_T = \mathrm{Sel}_2(E^{(D)})`$ the group of the family $`D = -m`$. An entry $`(i, j)`$ has a basis $`(\xi, \xi')`$ of its plane and $`\alpha \in F(S, 2)`$, $`F = L(\sqrt\xi)`$, $`N_{F/L}(\alpha) = \xi'`$. The cochains are those of Step 5 of (255): $`b`$ with $`db = \xi \cup \xi'`$, and for $`D`$ in the family with character $`\psi = \psi_D`$ and $`c`$ with $`dc = \psi \cup \xi`$,

```math
M = \psi \cup b + c \cup \xi', \qquad t(D) = \langle \xi, \xi' \rangle_D, \qquad M_c(i, j) = t(D) + \sum_{p \mid n} N_p(i, j) .
```

**Local symbols.** $`w`$ is the prime of $`L`$ over 2, $`F_w = F \otimes_L L_w`$. For $`D \in \mathbb Q_2^\times`$ let $`z_D \in F_w^\times`$ with $`N(z_D) = D`$ exactly in $`L_w`$, $`z_D = (D, 1)`$ where $`F_w = L_w \times L_w`$ (type A of [inert-local2.md](inert-local2.md)), and

```math
\ell_2(D) = \bigl[(\alpha, z_D)_{F_w} = -1\bigr] .
```

In types B1 and B2 the symbol does not depend on $`z_D`$ ([inert-local2.md](inert-local2.md), "The symbol form" and Step 5), and it depends on $`D`$ through its class in $`\mathbb Q_2^\times / \square`$: for $`s \in \mathbb Q_2^\times`$, $`(\alpha, s)_{F_w} = (\xi', s)_{L_w} = (N\xi', s)_{\mathbb Q_2} = 1`$, as $`N_{L/\mathbb Q}(\xi')`$ is a square.

## Statement

**Theorem 0 (the sum of the $`a_v`$ is 0).** For every entry and every $`\alpha`$, $`M^* = \psi_K \cup b + c^* \cup \xi'`$ is a 2-cocycle on $`G_S`$, so $`\sum_{v \in S \cup \{\infty\}} a_v = 0`$ with $`a_v = \mathrm{inv}_v(M^*_v) = \Phi_v(D, D^*)`$. So $`A`$ is not the sum of the $`a_v`$ over $`2, d, \infty, q_t`$.

**Theorem 1 ($`b_1`$).** For every entry with a basis and an $`\alpha`$, $`b_1 = \ell_2(-1)`$, in types A, B1 and B2. In type B2 the proof has a bit $`\epsilon(D)`$ of the local data at 2, and Proposition 5 (Step 5) proves $`\epsilon \equiv 0`$ by a global argument. In type A, $`b_1 = [(-1, \alpha)_{\mathfrak P} = -1]`$ at either prime $`\mathfrak P \mid 2`$ of $`F`$; in type B1, $`b_1 = [(-1, \mathrm{Tr}\,\alpha + 2\eta)_{L_w} = -1]`$ with $`\eta^2 = N(\alpha)`$.

**Theorem 2 (reduction to local terms).** Let $`k`$ be odd (so $`D`$ is a square at $`d`$) and $`\xi_E \in G_T`$, which holds exactly where $`P_E \in 2E(\mathbb F_q)`$ for every $`q \in T`$. Let the plane of the entry hold $`\xi_E`$, with $`\xi = \xi_E`$ and $`\xi'`$ the other vector of a basis of the plane that has an $`\alpha`$ (it exists, by [inert-h6.md](inert-h6.md): $`\nu(\xi_E)\,\nu(\xi') = 0`$ for one of the two choices). Then for every $`D = -m`$ of the family

```math
M_c(i, j) = \Phi_2(D) + \Phi_\infty(D) + \sum_{q \in T} \Phi_q(D), \qquad \Phi_v(D) := T_v(D) + \mathrm{inv}_v M_v ,
```

where $`T_v(D) = \langle \tau_v, \xi' \rangle_v`$ is the local term of the Weil pairing definition for the lift $`\rho_D = \rho_1 + c`$, $`\rho_1 = \delta_4(P_E)`$. Each $`\Phi_v`$ depends on the data at $`v`$ and on $`\alpha`$, not on the representatives $`s_i`$ (Lemma G).

**Theorem 3 (the terms).** With the hypotheses of Theorem 2:

1. $`\Phi_\infty(D) = [\alpha \lt 0]`$ at a real place of $`F`$ (both agree).
2. For $`q \in T`$ let $`H \in E(\mathbb F_q)`$ with $`2H = P_E`$, $`\mathfrak q_1, \mathfrak q_2`$ the primes of $`L`$ of degrees 1, 2 over $`q`$, $`\mathfrak Q_i`$ the prime of $`F`$ over $`\mathfrak q_i`$ aligned with $`H`$ (Step 4), and $`\lambda_q(\xi') = [\xi' \text{ nonzero at } q]`$. Then
   $`\Phi_q(D) = [(D, \alpha)_{\mathfrak Q_1} (D, \alpha)_{\mathfrak Q_2} = -1] + \lambda_q(\xi')\,[H \notin 2E(\mathbb F_q)]`$, for either $`H`$.
3. $`\Phi_2(D) = \ell_2(D)`$ in all three types (type B2 by Proposition 5).

**Corollary 4.** For $`\xi = \xi_E`$ and every $`D`$ of the family

```math
M_c(i, j) = \ell_2(D) + [\alpha \lt 0] + \sum_{q \in T} \Bigl( [(D, \alpha)_{\mathfrak Q_{q,1}} (D, \alpha)_{\mathfrak Q_{q,2}} = -1] + \lambda_q(\xi')\,[H_q \notin 2E(\mathbb F_q)] \Bigr) .
```

So $`A`$, $`b_1`$, $`b_2`$, $`a_{q_t}`$ are the values and differences of this function on the 2-adic class and the classes at the $`q_t`$ of $`D`$, and $`s(D) = \mathrm{rank}(M_c + \sum_{p \mid n} N_p)`$ is predicted from $`\alpha`$ and $`P_E`$ alone. For (256), $`k = 1`$, $`D_0 = -q^*`$, $`n = 1`$:

```math
\kappa(q) = [s(q^*) = 2] = \ell_2(-q) + [\alpha \lt 0] + [(-q, \alpha)_{\mathfrak Q_1} (-q, \alpha)_{\mathfrak Q_2} = -1] + [H \notin 2E(\mathbb F_q)] .
```

The factor $`\lambda_q(\xi')`$ of Theorem 3 is 1 here: where $`P_E \in 2E(\mathbb F_q)`$, $`G_q`$ has rank 2 and its image at $`q`$ is a line ([inert-257.md](inert-257.md), Step 4), so every $`\xi' \in G_q \setminus \langle \xi_E \rangle`$ is nonzero at $`q`$. For $`q \equiv 3 \bmod 4`$ both halves $`H`$ give the same value and the last term is $`[P_E \notin 4E(\mathbb F_q)]`$. The five terms are, in this order, the term at 2, at $`\infty`$, the two terms of the symbol at $`q`$ and the term of the point $`H`$. There is no term at $`d`$: $`D`$ is a square there.

**Theorem 6 (even $`k`$).** Let $`k`$ be even and $`\xi_E \in G_T`$, so that $`D`$ is a nonsquare unit at $`d`$ for every $`D`$ of the family. Then $`\xi_E`$ is trivial at $`d`$ ($`d = 43, 163`$), $`P_E \in 2E(\mathbb Q_d)`$, and $`E(\mathbb Q_d)/2 = \langle T_1 \rangle`$ with $`T_1 \notin 2E(\mathbb Q_d)`$. Let $`\mathfrak P_1, \mathfrak P_2`$ be primes of $`F`$ over the two primes of $`L`$ over $`d`$, of ramification index $`e = 1`$ and $`e = 2`$ ($`L_w = \mathbb Q_d`$, $`K_d`$), aligned with a point $`H \in E(\mathbb Q_d)`$ with $`2H = P_E`$ as at $`q`$ (Step 6), and $`\lambda_d(\xi') = [\xi' \text{ nonzero at } d]`$. For every entry whose plane holds $`\xi_E`$ and every $`D`$ of the family

```math
M_c(i, j) = \ell_2(D) + [\alpha \lt 0] + \sum_{q \in T} \Phi_q(D) + \Phi_d(D), \qquad \Phi_d(D) = [(D, \alpha)_{\mathfrak P_1} (D, \alpha)_{\mathfrak P_2} = -1] + \lambda_d(\xi')\,[H \notin 2E(\mathbb Q_d)] ,
```

with $`(D, \alpha)_{\mathfrak P} = (-1)^{v_{\mathfrak P}(\alpha)}`$ and the value independent of the choice of $`H`$ (the two halves differ by $`T_1`$, which flips $`[H \notin 2E(\mathbb Q_d)]`$ and exchanges one of the two primes). Data: $`\Phi_d(D) = 0`$ at every entry and class tested (Step 6, [The check](#the-check)).

**Scope.** Theorems 2, 3 and Corollary 4 hold for the entries whose plane holds $`\xi_E`$ at odd $`k`$: all 206 inert $`q \le 1000`$ of (256), the six sets of (262) with $`\xi_E \in G_T`$ and $`r = 2`$, and the 45 entries $`(\xi_E, \cdot)`$ of the fifteen sets with $`r = 4`$ of local2. Where the plane does not hold $`\xi_E`$ (every set of (262) with $`v = 1`$), $`A`$ stays data. The reference $`D = 1`$ needs a class $`\xi`$ with a global exact lift $`\rho_1`$ and local points for which every $`T_v(1)`$ is 0, and only the Kummer class of a rational point of $`E`$ gives one. For another class the same argument holds with the constant $`\tilde t(1) = \sum_v T_v(1)`$, the pairing of $`E`$ on $`\xi, \xi'`$, which is not a sum of known local symbols; and if $`\xi`$ is nonzero at some $`q`$ the class $`\psi \cup \xi`$ has the local obstruction $`(D, a)_q`$ at $`q`$ (the pairing with $`e_1`$), so $`c`$ may not exist at all. For $`k`$ even (the sets of (259)) $`D`$ is a nonsquare at $`d`$ and the term $`\Phi_d`$ of Theorem 6 appears; Theorem 6 covers the entries whose plane holds $`\xi_E`$, which exist at $`d = 43, 163`$ only. Theorem 1 holds at every entry of the three laws.

## Step 0: Theorem 0

$`d(\psi_K \cup b) = \psi_K \cup \xi \cup \xi'`$ and $`d(c^* \cup \xi') = dc^* \cup \xi' = \psi_K \cup \xi \cup \xi'`$ ([inert-262.md](inert-262.md), Step 2: $`dc^* = \psi_K \cup \xi`$ exactly), so $`dM^* = 0`$. $`\psi_K`$ is unramified outside $`d`$ and $`b`$ is a cochain of $`G_S`$, so $`M^*`$ is a cocycle on $`G_S`$ whose restriction to $`G_v`$ is inflated from the unramified quotient for $`v \notin S`$, where $`H^2 = 0`$. The invariants of a class of $`H^2(\mathbb Q, \mu_2)`$ add to 0. $`\square`$

The data of the script agree with the mechanism: under $`\alpha \mapsto \alpha u`$, $`u \in \{-1, 2, q^*\}`$, $`a_2`$, $`a_q`$, $`a_\infty`$ move by $`(u, -d)_v`$ and their sum by $`(u, -d)_d = [(u/d) = -1]`$, so $`a_d`$ moves by the same bit (step `sweep256`).

## Step 1: the representatives do not matter (Lemma G)

Take two systems of representatives $`s_i`$ and $`s'_i = s_i \gamma_i`$, $`\gamma_i \in G_L`$, with $`\xi, \xi', b`$ built from them and the same $`\alpha`$ ($`b'_L`$ is a function of $`G_L`$ and $`\alpha`$ only). Put $`v = (y_1(\gamma_i))_i`$ and $`v' = (y_2(\gamma_i))_i`$ in $`\mathbb F_2^3`$, with $`e`$ the dot product.

**Lemma G.** $`\tilde\xi = \xi + dv`$, $`\tilde\xi' = \xi' + dv'`$, and $`\tilde b = b + \beta`$ with $`\beta = v \cup \xi' + \xi \cup v' + v \cup dv'`$, exactly. With $`\kappa(g) = \psi(g)\, gv`$, $`\tilde c = c + \kappa`$ solves $`d\tilde c = \psi \cup \tilde\xi`$, and $`\tilde M = M + d\mu`$ with $`\mu = c \cup v' + \kappa \cup v'`$. For $`\tilde\rho_1 = \rho_1 + d_1 w`$, $`2w = v`$, one has $`\tilde\rho_D = \rho_D + d_D w`$. So $`T_v`$ and $`\mathrm{inv}_v M_v`$ do not change at any $`v`$, and neither does $`\Phi_v`$.

*Proof.* $`h'_i(g) = \gamma_{g(i)}^{-1} h_i(g) \gamma_i`$, and $`y_k`$ are characters of $`G_L`$, so $`\tilde\xi_k(g)_j = \xi_k(g)_j + v_{k,g^{-1}j} + v_{k,j}`$, which is $`(dv_k)(g)_j`$. From $`db'_L = y_1 \cup y_2`$: $`b'_L(xy) = b'_L(x) + b'_L(y) + y_1(x) y_2(y)`$ and $`b'_L(x) + b'_L(x^{-1}) = y_1(x) y_2(x)`$. Expanding $`b'_L(\gamma_{g(i)}^{-1} h_i \gamma_i)`$ and summing over $`i`$ (the $`\gamma_{g(i)}^{-1}`$ terms re-index, as $`g`$ permutes $`i`$):

```math
\tilde b(g) - b(g) = \sum_i \bigl[ y_1(h_i) y_2(\gamma_i) + y_1(\gamma_{g(i)}) y_2(h_i) + y_1(\gamma_{g(i)}) y_2(\gamma_i) + y_1(\gamma_i) y_2(\gamma_i) \bigr] ,
```

and with $`y_k(h_i(g)) = \xi_k(g)_{g(i)}`$ the four sums are $`e(\xi(g), gv')`$, $`e(v, \xi'(g))`$, $`e(v, gv')`$, $`e(v, v')`$, which is $`\beta(g)`$. (Replacing $`v, v'`$ by their projections to the sum-zero vectors changes nothing, as $`e((1,1,1), \xi(g)) = 0`$.) Next, $`\psi \cup dv = d\kappa`$ (the check is $`\kappa(g) + g\kappa(h) - \kappa(gh) = \psi(g)(gv - ghv)`$). Then, mod 2,

```math
\tilde M - M = \psi \cup \beta + \kappa \cup \xi' + c \cup dv' + \kappa \cup dv' ,
```

and $`c \cup dv' = d(c \cup v') + (\psi \cup \xi) \cup v'`$, $`\kappa \cup dv' = d(\kappa \cup v') + (\psi \cup dv) \cup v'`$. The terms pair off: $`\kappa \cup \xi' = \psi \cup (v \cup \xi')`$, $`\psi \cup (\xi \cup v') = (\psi \cup \xi) \cup v'`$ and $`\psi \cup (v \cup dv') = (\psi \cup dv) \cup v'`$, each by the invariance of $`e`$. What is left is $`d(c \cup v' + \kappa \cup v')`$. The identities used are checked on $`S_3 \times \mathbb Z/2`$ with random cochains in step `algebra`, with a control that fails. Finally $`d_D w = d_1 w + \psi(g)\, g(2w) = d_1 w + \kappa`$, so $`\tilde\rho_D = \rho_1 + d_1 w + c + \kappa = \rho_D + d_D w`$ is cohomologous to $`\rho_D`$, $`\tau_v`$ is the same class and $`T_v`$ does not change. $`\tilde M - M`$ is a global coboundary, so every local invariant is the same. $`\square`$

So each $`\Phi_v`$ may be computed with representatives adapted to $`v`$, separately for each $`v`$.

## Step 2: Theorem 2

As $`E(\mathbb Q)[2] = 0`$ (Step 1 of (256)), $`V^{G_{\mathbb Q}} = 0`$, so the cochain $`\xi`$ of (255), cohomologous to the Kummer cocycle $`g \mapsto gH_0 - H_0`$ of a half of $`P = P_E`$ ($`2H_0 = P`$), equals it for exactly one $`H_0 \in E(\bar{\mathbb Q})`$ ($`\kappa_{H_0 + v} = \kappa_{H_0} + dv`$). Take $`R_0`$ with $`2R_0 = H_0`$ and $`\rho_1(g) = gR_0 - R_0`$. Then $`2\rho_1 = \xi`$ exactly, and $`\rho_1`$ is the Kummer cocycle $`\delta_4(P)`$ of the rational point $`P`$.

For $`D`$ in the family, $`\psi_D`$ is unramified outside $`2, \infty, q \in T`$ and $`p \mid n`$ ($`D`$ is a square at $`d`$, as $`k`$ is odd). Put $`S' = S \cup \{p \mid n\}`$. The class of $`\psi \cup \xi`$ in $`H^2(\mathbb Q_v, V)`$ is 0 at $`2`$, $`\infty`$ and $`p \mid n`$ ($`H^2 = 0`$, H1), at $`d`$ ($`\psi_d = 0`$) and at $`q \in T`$ (it is $`\psi_q \cup [\xi_q]`$ and $`[\xi_q] = 0`$, as $`\xi_E \in G_T`$ is trivial at $`q`$). By Lemma 1 of (262), $`Ш^2_{S'}(V) = 0`$, so $`c`$ exists on $`G_{S'}`$, and $`\rho_D = \rho_1 + c`$ is an exact lift for $`E^{(D)}`$ ([inert-262.md](inert-262.md), Step 1). Take local points $`P^D_v \in E^{(D)}(\mathbb Q_v)`$ with class $`\xi_v`$, and $`P^D_v = P`$ where $`\psi_v = 0`$ ($`E^{(D)} \cong E`$ over $`\mathbb Q_v`$). By PS §12.2 with $`\bar\varepsilon = 0`$, $`t(D) = \sum_v T_v(D)`$, $`T_v = \langle \tau_v, \xi' \rangle_v`$ with $`\iota(\tau_v) = \rho_{D,v} - \delta_4^D(P^D_v)`$.

- Where $`\psi_v = 0`$: $`\rho_{D,v} - \delta_4(P) = c_v`$, so $`\tau_v = [c_v]`$, $`T_v(D) = \mathrm{inv}_v(c_v \cup \xi') = \mathrm{inv}_v M_v`$.
- At $`p \mid n`$: $`T_p = 0`$ ($`H^1(\mathbb Q_p, V) = 0`$) and $`\mathrm{inv}_p M_p = N_p`$ (Steps 4 and 5 of (255): they use only that $`\psi`$ is ramified at $`p`$).
- At $`v \notin S' \cup \{\infty\}`$ everything is unramified and both terms are 0.

$`M`$ is a 2-cocycle on $`G_{S'}`$ ($`dM = \psi \cup \xi \cup \xi' + \psi \cup \xi \cup \xi' = 0`$), so $`\sum_v \mathrm{inv}_v M_v = 0`$. Adding $`\sum_{\psi_v = 0} (T_v + \mathrm{inv}_v M_v) = 0`$ (as $`T_v = \mathrm{inv}_v M_v`$ there, mod 2) gives $`t(D) = \sum_{p \mid n} N_p + \sum_{v \in \{2, \infty\} \cup T} (T_v + \mathrm{inv}_v M_v)`$. $`\Phi_v`$ does not depend on the local choice of $`c_v`$ (a change $`z`$ moves both terms by $`\langle z, \xi' \rangle_v`$) and not on the representatives (Lemma G). $`\square`$

## Step 3: the term at $`\infty`$

$`H^1(\mathbb R, V) = 0`$, so $`T_\infty = 0`$. $`\psi(\varsigma) = 1`$ for complex conjugation $`\varsigma`$, as $`D \lt 0`$. $`\varsigma`$ fixes one coset $`i_0`$ and swaps $`i_1, i_2`$. $`\xi_E \gt 0`$ at the real place of $`L`$ gives $`y_1(h_{i_0}(\varsigma)) = 0`$, and $`h_{i_2}(\varsigma) = h_{i_1}(\varsigma)^{-1}`$, so $`\xi(\varsigma) = (0, y, y)`$ and $`\xi'(\varsigma) = (0, y', y')`$ with $`y = y_1(h)`$, $`y' = y_2(h)`$, $`h = h_{i_1}(\varsigma)`$ (the coordinates are ordered $`i_0, i_1, i_2`$). From $`dc = \psi \cup \xi`$ at $`(\varsigma, \varsigma)`$: $`(1 + \varsigma)\, c(\varsigma) = \varsigma\,\xi(\varsigma) = (0, y, y)`$, so $`c(\varsigma) = (y, x_2, x_2 + y)`$ (sum zero), and $`e(c(\varsigma), \varsigma\,\xi'(\varsigma)) = y y'`$. For $`b`$: $`y_1 y_2(h_{i_0}) = 0`$, the two terms $`y_1 y_2(h_{i_1})`$ and $`y_1 y_2(h_{i_2})`$ cancel, and $`b_L(h) + b_L(h^{-1}) = y_2(h) y_1(h) = y y'`$ ($`db_L = y_2 \cup y_1`$). So

```math
M_\infty(\varsigma, \varsigma) = b(\varsigma) + e(c(\varsigma), \varsigma\,\xi'(\varsigma)) = b_L(h_{i_0}(\varsigma)) + y y' + y y' = b_L(h_{i_0}(\varsigma)) .
```

$`h_{i_0}(\varsigma)`$ generates the decomposition group at the real place of $`L`$, fixes $`\sqrt\xi`$, and $`b_L(h_{i_0}(\varsigma)) = [\alpha \lt 0]`$ at the real place of $`F`$ over the real place of $`L`$. The two real places of $`F`$ agree: $`\alpha \cdot \sigma\alpha = \xi' \gt 0`$. This holds for any representatives. $`\square`$

## Step 4: the term at $`q \in T`$

Take $`\bar P`$ over $`q`$ with $`\bar P \cap L = \mathfrak q_1`$, $`s_1 = 1`$, $`s_3 = \tilde\varphi s_2`$ with $`\tilde\varphi \in G_q`$ a Frobenius (adapted representatives, as in Step 8 (e) of (256)). Then $`s_2^{-1}\bar P = s_3^{-1}\bar P`$ and $`h_i(g)`$ lies in the decomposition group of $`s_i^{-1}\bar P`$ for $`g \in G_q`$. $`\xi_E`$ is a square in $`L_{\mathfrak q_1}`$ and $`L_{\mathfrak q_2}`$, so $`y_1`$ vanishes there and $`\xi|_{G_q} = 0`$ as a cochain. Take $`c_q = 0`$. $`M_q = \psi \cup b_q`$ with $`b_q`$ a character.

**The symbol.** $`b'_L = b_L`$ on these groups, a character, the Kummer character of $`\alpha`$ at $`\mathfrak Q_1 = \bar P \cap F`$ (for $`i = 1`$) and at $`\mathfrak Q_2 = s_2^{-1}\bar P \cap F`$. The Lemma (transfer of a Kummer character) of [inert-local2.md](inert-local2.md), Step 3, applies to the pair $`\{2, 3\}`$: $`b_q = \kappa_{\beta_q}`$ with $`\beta_q = \alpha_{\mathfrak Q_1} N_{\mathbb Q_{q^2}/\mathbb Q_q}(\alpha_{\mathfrak Q_2})`$. So $`\mathrm{inv}_q M_q = (D, \beta_q)_q = (D, \alpha)_{F_{\mathfrak Q_1}} (D, \alpha)_{F_{\mathfrak Q_2}}`$ by the projection formula.

**The term $`T_q`$.** Take $`P^D_q = O`$ (class $`\xi_q = 0`$). $`\xi|_{G_q} = 0`$ gives $`gH_0 = H_0`$ for $`g \in G_q`$: $`H_0 \in E(\mathbb Q_q)`$, and $`\rho_1|_{G_q}`$ is the $`V`$-valued cocycle $`\delta_2(H_0)`$ ($`2R_0 = H_0`$). So $`\tau_q = [\delta_2(H_0)]`$ and $`T_q = \langle \delta_2(H_0), \xi'_q \rangle_q`$. Let $`U`$ be the image of $`E(\mathbb Q_q)/2`$ and $`\Lambda`$ the line of $`E^{(D)}`$ at $`q`$. Both are isotropic lines in the 2-dimensional space $`H^1(\mathbb Q_q, V)`$ (nondegenerate pairing), and they differ ($`U`$ is unramified, $`\Lambda`$ has odd valuation at $`\mathfrak q_2`$, Step 3 of (261)). A class of $`G_T`$ is 0 or the generator $`\lambda`$ of $`\Lambda`$ at $`q`$, the same for both classes of $`D`$ at $`q`$. So $`\langle u, \lambda \rangle = 1`$ for $`u \ne 0`$ in $`U`$, and $`T_q = \lambda_q(\xi')\,[\delta_2(H_0) \ne 0] = \lambda_q(\xi')\,[H_0 \notin 2E(\mathbb Q_q)]`$, and $`E(\mathbb Q_q)/2 = E(\mathbb F_q)/2`$ (good reduction).

**The alignment.** $`\xi`$ equals the Kummer cocycle of $`H_0`$. In the coordinates, with $`u_i = s_i(\sqrt\xi)`$ ($`u_i^2 = s_i(\xi)`$) and $`\xi(g)_{g(i)} = y(s_{g(i)}^{-1} g s_i) = g(u_i)/u_{g(i)}`$ as signs. The Kummer cocycle of $`H_0`$ is $`g(W_i)/W_{g(i)}`$ with $`W_i = \sqrt{X_P - \theta_i}`$, $`\theta_i = s_i(\theta)`$ ([inert-255.md](inert-255.md), Step 5 for the $`\theta`$-coordinate, and the classical description of the 2-descent map by the Weil pairing, used without a reference and checked in the script). By the duplication formula (step `algebra`)

```math
W_i = \pm \frac{(X_{H_0} - \theta_i)^2 - f'(\theta_i)}{2 Y_{H_0}}, \qquad W_i^2 = X_P - \theta_i ,
```

in the model $`Y^2 = f(X)`$, $`X = 36x + 3b_2`$. Write $`\xi = \mathrm{den}(X_P)(X_P - \theta)\, w^2`$, $`w \in L^\times`$, and $`r^2 = \mathrm{den}(X_P)`$ ($`\mathrm{den}`$ of a rational point is a square). Then $`u_i = \varepsilon_i\, r\, s_i(w)\, W_i`$ with $`\varepsilon_i = \pm 1`$, and the equality of the two cocycles gives $`\varepsilon_i = \varepsilon_{g(i)}`$ for all $`g`$: one sign $`\varepsilon`$ for $`i = 1, 2, 3`$. The residue of $`\sqrt\xi`$ at $`\mathfrak Q_i = s_i^{-1}\bar P \cap F`$ is the residue of $`u_i`$ at $`\bar P`$. So $`\mathfrak Q_i`$ is the prime of $`F`$ over $`\mathfrak q_i`$ at which $`\sqrt\xi / w`$ reduces to $`\varepsilon\, r\, s_i(H)`$, $`s_i(H) = ((X_H - \bar t_i)^2 - f'(\bar t_i)) / (2 Y_H)`$, $`H = H_0 \bmod \bar P`$. This is the definition of "aligned with $`H`$". A change of $`\varepsilon`$ replaces $`(\mathfrak Q_1, \mathfrak Q_2)`$ by $`(\sigma\mathfrak Q_1, \sigma\mathfrak Q_2)`$, which moves the product of the two symbols by $`(D, \xi')_{\mathfrak q_1} (D, \xi')_{\mathfrak q_2} = (D, N\xi')_q = 1`$. Both rational halves $`H`$ occur: $`G_{\mathbb Q}`$ acts transitively on the four halves of $`P`$ ($`V \rtimes S_3`$ acts on the torsor), so replacing $`\bar P`$ by $`g\bar P`$ changes $`H_0 \bmod \bar P`$ to $`g^{-1}H_0 \bmod \bar P`$, any half of $`P \bmod q`$, and adapted representatives exist for $`g\bar P`$. $`\Phi_q`$ is independent of the choice (Lemma G), so the formula holds for either $`H`$. $`\square`$

**Lemma Q (the symbol at $`\mathfrak q_1`$).** Let $`q \in T`$ be inert in $`K`$ with $`P_E \in 2E(\mathbb F_q)`$, $`D`$ of the family (so $`v_q(D) = 1`$) and $`\xi' \in G_T`$. Then $`(D, \xi')_{\mathfrak q_1} = (D, \xi')_{\mathfrak q_2}`$, and this is $`-1`$ exactly where $`\lambda_q(\xi') = 1`$ and $`q \equiv 1 \bmod 4`$.

*Proof.* (i) $`q`$ is inert in $`K`$, so $`E`$ has supersingular reduction at $`q`$, $`a_q = 0`$ and $`\#E(\mathbb F_q) = q + 1`$. $`\mathrm{Frob}_q`$ is a transposition on $`V`$, so $`E(\mathbb F_q)[2] = \langle T_1 \rangle`$ has order 2 and $`E(\mathbb F_q)`$ is cyclic. So $`T_1 \in 2E(\mathbb F_q)`$ exactly where $`4 \mid q + 1`$. (ii) Over any field the 2-descent map $`E(k)/2 \to (k[\theta]^\times / \square)`$ is injective, and it sends $`T_1 = (\theta_1, 0)`$ to $`(f'(\theta_1), \theta_1 - \theta_2) \in \mathbb F_q^\times / \square \times \mathbb F_{q^2}^\times / \square`$, with $`f'(\theta_1) = (\theta_1 - \theta_2)(\theta_1 - \theta_3) = N_{\mathbb F_{q^2}/\mathbb F_q}(\theta_1 - \theta_2)`$ ($`\theta_1 - \theta_2`$ is a unit as $`q \nmid \mathrm{disc}`$). A norm from $`\mathbb F_{q^2}^\times`$ is a square exactly when its argument is, so $`f'(\theta_1)`$ is a square mod $`q`$ iff $`T_1 \in 2E(\mathbb F_q)`$ iff $`q \equiv 3 \bmod 4`$. (iii) By Step 1 of (262) and Step 3 of (261) a class of $`G_T`$ at $`q`$ is 0 or the class $`\lambda`$ of $`T_1^{(D)} = (D\theta_1, 0)`$ of $`E^{(D)}`$, which is $`(f'(\theta_1), D(\theta_1 - \theta_2))`$ (the factor $`D^2`$ of $`f_D'`$ is a square), nonzero as $`D(\theta_1 - \theta_2)`$ has odd valuation at $`\mathfrak q_2`$. Its component at $`\mathfrak q_1`$ is the unit $`f'(\theta_1)`$. (iv) For a unit $`a`$ and $`v_q(D) = 1`$, $`(D, a)_q = (a/q)`$. So $`(D, \xi')_{\mathfrak q_1} = (f'(\theta_1)/q) = -1`$ iff $`q \equiv 1 \bmod 4`$, when $`\lambda_q(\xi') = 1`$, and $`+1`$ when $`\xi'`$ is a square at $`\mathfrak q_1`$. At $`\mathfrak q_2`$ the symbol is $`(D, b')_{\mathbb Q_{q^2}} = (D, N b')_q = (D, a)_q`$ with $`a N(b')`$ a square. $`\square`$

The script `identity` of [inert_kappa.py](../laws/inert_kappa.py) checks (i) to (iv) at every inert $`q`$ of a range ([inert-kappa.md](inert-kappa.md)).

**Remarks.** (1) At $`q \equiv 3 \bmod 4`$ the two primes over $`\mathfrak q_1`$ give the same value ($`(D, \xi')_{\mathfrak q_1} = 1`$ by Lemma Q), so the alignment is not needed there, and both halves $`H`$ differ by $`e_1 \in 2E(\mathbb F_q)`$ ($`4 \mid q + 1`$) so $`[H \notin 2E(\mathbb F_q)] = [P_E \notin 4E(\mathbb F_q)]`$. At $`q \equiv 1 \bmod 4`$, $`(D, \xi')_{\mathfrak q_1} = -1`$ (Lemma Q below) and the alignment and the term of $`H`$ flip together. (2) $`P_E`$ reduces to a 2-torsion point at one prime of the sweep ($`d = 43`$, $`q = 71`$, $`q \equiv 3 \bmod 4`$); there the residues do not fix the alignment and it is not needed.

## Step 5: the term at 2 and $`b_1`$

Representatives in $`G_2 = \mathrm{Gal}(\bar{\mathbb Q}_2 / \mathbb Q_2)`$ (possible: the cubic is irreducible over $`\mathbb Q_2`$), as in Step 2 of [inert-local2.md](inert-local2.md). The image of $`E(\mathbb Q_2)/2`$ in $`H^1(\mathbb Q_2, V)`$ is the line $`\langle\lambda\rangle`$ of every class of $`D`$ at 2.

**Type A** ($`\xi`$ trivial at 2). $`\xi|_{G_2} = 0`$, $`c_2 = 0`$, $`M_2 = \psi \cup b_2`$, $`b_2 = \kappa_{N\alpha_{\mathfrak P}}`$ (Step 3 of local2). $`\rho_1|_{G_2}`$ is $`\delta_2(H_0)`$ with $`H_0 \in E(\mathbb Q_2)`$, in the line $`\langle\lambda\rangle`$, which holds $`\xi'_2`$ and is isotropic: $`T_2 = 0`$. So $`\Phi_2(D) = (D, N\alpha_{\mathfrak P})_{\mathbb Q_2} = (D, \alpha)_{\mathfrak P} = \ell_2(D)`$.

**Type B1** ($`\xi'`$ trivial at 2, $`\xi`$ not). $`\xi'|_{G_2} = 0`$, so $`T_2 = \langle \tau, 0 \rangle = 0`$ and $`c_2 \cup \xi' = 0`$, $`M_2 = \psi \cup b_2`$ with $`b_2 = \kappa_\beta`$, $`\beta = \mathrm{Tr}\,\alpha + 2\eta`$ (Step 4 of local2). $`\Phi_2(D) = (D, \beta)_{L_w} = (\alpha, z_D)_{F_{\mathfrak P}}`$ ("The symbol form" of local2, valid for every $`D \in \mathbb Q_2^\times`$: $`D`$ is a norm from $`F_{\mathfrak P}`$ as $`(\xi, D)_{L_w} = (N\xi, D)_{\mathbb Q_2} = 1`$).

**Type B2.** Steps 5 (a) to (d) of local2 hold with $`D`$ in place of $`-d`$: $`M_2 = \psi \cup \tilde b + R_D`$ and $`\mathrm{inv}_2(\psi \cup \tilde b) = [(\alpha, z_D)_{F_{\mathfrak P}} = -1]`$ ($`\mathrm{rec}_{L_w}(N z_D) = \mathrm{rec}_{F_{\mathfrak P}}(z_D)`$ and $`c|_H = 2\kappa_\alpha`$). So $`\Phi_2(D) = \ell_2(D) + \epsilon(D)`$ with $`\epsilon(D) = T_2(D) + \mathrm{inv}_2 R_D`$ depending only on the local data at 2. Here $`\Phi_2(D)`$ is $`\Phi_2(1, D)`$ of the cocycle property below. For $`D_0'`$ of the family that is a square at 2, $`\Phi_2(1, D_0') = 0`$ (equal local classes), so $`\Phi_2(1, D) = \Phi_2(D_0', D)`$, the term of Step 1 of (262). The function $`D \mapsto \Phi_2(1, D)`$ is $`f(1) + f(D)`$ for the function $`f`$ of Step 3 of (262), which is affine on $`\{1, 3, 5, 7\} \cong (\mathbb Z/2)^2`$ (Φ is a cocycle: $`\Phi(c_0, c_2) = \Phi(c_0, c_1) + \Phi(c_1, c_2)`$, and $`\Phi = 0`$ for equal classes). So $`\Phi_2(1, \cdot)`$ and $`\epsilon`$ are homomorphisms on $`\mathbb Z_2^\times / \square`$. Step 6 of local2 proves $`\epsilon(5) = 0`$ ($`-d \equiv 5`$) by a class of $`L(\{2, d\}, 2)`$ and reciprocity. The next proposition proves $`\epsilon(D) = 0`$ for every $`D`$, so also $`\epsilon_{-1} := \epsilon(-1) = 0`$, with no such class (so also at $`d = 19`$) and no choice of $`\Omega`$.

**Proposition 5 ($`\epsilon \equiv 0`$).** In type B2, $`\Phi_2(D_0, D) = \ell_2(D/D_0)`$ for $`D_0, D`$ of the family with equal classes at every $`q \in T`$, both negative and in one class at $`d`$. So $`\epsilon(D_0, D) = 0`$.

*Proof.* Let $`(\xi, \xi', \alpha)`$ be the basis of the entry, $`\psi = \psi_{D/D_0}`$ and $`c`$ with $`dc = \psi \cup \xi`$ (Step 1 of (262), for $`\xi \in G_T`$). Let $`q_\xi(v) = \tfrac12 \sum_j v_j`$ be the quadratic form on $`V`$ of Step 5(c) of local2, $`S_3`$-invariant with polar form $`e`$. For a cocycle $`\xi`$, $`(q_\xi \circ \xi)(gh) = q_\xi(\xi(g) + g\xi(h)) = (q_\xi \circ \xi)(g) + (q_\xi \circ \xi)(h) + e(\xi(g), g\xi(h))`$, so $`d(q_\xi \circ \xi) = \xi \cup \xi`$. Put

```math
b'' = q_\xi \circ \xi, \qquad M'' = \psi \cup b'' + c \cup \xi ,
```

a 2-cocycle on $`G_{S'}`$: $`dM'' = \psi \cup \xi \cup \xi + (\psi \cup \xi) \cup \xi = 0`$. It is the entry $`(\xi, \xi)`$ with the cochain $`b''`$ in place of one built from an $`\alpha`$. Step 1 of (262) holds for it: with the same $`T_v`$ ($`T_v = \langle \tau_v, \xi \rangle_v`$) and reciprocity for $`M''`$,

```math
\langle \xi, \xi \rangle_D + \langle \xi, \xi \rangle_{D_0} = \sum_{p \mid D'} \mathrm{inv}_p M''_p + \Phi''_2 + \sum_{q \in T} \Phi''_q + \Phi''_\infty + \Phi''_d, \qquad \Phi''_v = T_v(D) + T_v(D_0) + \mathrm{inv}_v M''_v .
```

The left side is 0: the pairing is alternating (PS, Introduction, after Cassels). $`\Phi''_q = \Phi''_\infty = \Phi''_d = 0`$ because the classes of $`D_0, D`$ agree there ($`\psi_v = 0`$, $`E^{(D)} \cong E^{(D_0)}`$ over $`\mathbb Q_v`$, $`T_v(D) + T_v(D_0) = \langle c_v, \xi \rangle_v = \mathrm{inv}_v M''_v`$ for $`b''`$ too). At $`p \mid D'`$ ($`p`$ a cell prime, $`H^1(\mathbb Q_p, V) = 0`$) the class $`\xi`$ is trivial at $`p`$. Take representatives adapted to $`p`$: $`s_i = \tilde\varphi^{i-1}`$ for a Frobenius $`\tilde\varphi \in G_p`$, so that $`s_j^{-1} g s_{g^{-1}j} \in G_{L_{\mathfrak p}}`$ for $`g \in G_p`$, where the character $`y`$ of $`\xi`$ is trivial. Then $`\xi|_{G_p} = 0`$ as a cochain, $`M''_p = 0`$. The change of representatives is allowed: with $`\xi' = \xi`$, $`v' = v`$, the identity $`q_\xi(\xi + dv) = q_\xi(\xi) + \beta`$, $`\beta(g) = e(\xi(g), gv + v) + e(v, gv)`$, is the $`\beta`$ of Lemma G, so $`b''`$ transforms as $`b`$ does, and $`M''`$ changes by the coboundary of Lemma G. So $`\mathrm{inv}_p M''_p = 0`$. Hence $`\Phi''_2(D_0, D) = T_2(D) + T_2(D_0) + \mathrm{inv}_2 M''_2 = 0`$.

At 2 the entry and $`(\xi, \xi)`$ share every ingredient but $`b`$: $`\xi'|_{G_2} = \xi|_{G_2}`$ as cochains and $`\xi'_2 = \xi_2`$ as classes (Step 5(a) of local2), so $`T_2`$ and $`c_2 \cup \xi'`$ are the same, and $`b|_{G_2} + b''|_{G_2} = b|_{G_2} + q_\xi \circ \xi = \tilde b`$ is a character (Step 5(c) of local2). So $`M_2 = M''_2 + \psi \cup \tilde b`$, $`\Phi_2(D_0, D) = \Phi''_2(D_0, D) + \mathrm{inv}_2(\psi \cup \tilde b) = [(\alpha, z_{D/D_0})_{F_{\mathfrak P}} = -1]`$ by Step 5(d). $`\square`$

Pairs $`D_0, D`$ of the family with every class at 2 of $`D/D_0`$ and equal classes elsewhere exist ($`n`$ runs over all four classes mod 8 with the same signs $`(-n/q_t)`$). So $`\epsilon(D_0, D) = 0`$ for $`D/D_0 \equiv 3, 5, 7`$ at 2, and $`\Phi_2(1, D) = \ell_2(D)`$.

**Theorem 1.** Take $`D_0, D`$ in the family with $`D/D_0 \equiv -1`$ at 2, equal classes at every $`q \in T`$, both negative, squares at $`d`$ (for example $`n \equiv 7`$ and $`n_0 \equiv 1 \bmod 8`$ with the same signs $`(-n/q_t)`$). By Step 1 of (262), $`t(D) + t(D_0) = \sum_{p \mid D/D_0} N_p + \Phi_2(c_0, c)`$ with $`\Phi_q = 0`$ for equal classes. Take $`n`$ and $`n_0`$ coprime: then each $`N_p`$ also occurs in $`M_c(D)`$ or $`M_{c'}(D_0)`$ and cancels, so $`b_1 = M_c(D) + M_{c'}(D_0) = \Phi_2(c_0, c)`$, which is the local computation above with $`D/D_0`$ for $`D`$ (types A and B1 need no reference to $`E`$: $`c_2 = 0`$ in A, $`\xi'_2 = 0`$ in B1, and $`T_2(D) = T_2(D_0)`$ resp. both 0). So $`b_1 = \ell_2(-1)`$ in types A and B1, and in type B2 by Proposition 5. $`\square`$

By the same computation the dependence of $`M_c`$ on the class $`u`$ of $`D`$ at 2 is the character $`u \mapsto \ell_2(u)`$: $`b_1 = \ell_2(-1)`$, $`b_2 = \ell_2(5) = \ell_2(-d)`$, which is the formula of local2.

## Step 6: the term at $`d`$ for even $`k`$

Let $`L \otimes \mathbb Q_d = \mathbb Q_d \times K_d`$, $`K_d = \mathbb Q_d(\sqrt{-d})`$, with primes $`w_b`$ ($`e = 1`$) and $`w_a`$ ($`e = 2`$); $`\mathrm{Frob}`$ and inertia act on $`V`$ through a transposition, so $`E(\mathbb Q_d)[2] = \langle T_1 \rangle`$, $`T_1 = (\theta_1, 0)`$ with $`\theta_1 \in \mathbb Q_d`$. $`U_d`$ and $`\Lambda_d`$ are the images of $`E(\mathbb Q_d)/2`$ and $`E^{(D)}(\mathbb Q_d)/2`$ in $`H^1(\mathbb Q_d, V)`$, isotropic lines of the plane $`H^1(\mathbb Q_d, V)`$.

**(a) The lines differ, and $`\xi_E`$ is trivial at $`d`$.** $`E_0(\mathbb Q_d)/E_1 \cong \mathbb F_d^+`$ and $`E_1`$ is pro-$`d`$, so $`E_0(\mathbb Q_d)`$ has no 2-torsion. The component group has order $`c_d = 2`$ ([inert-254.md](inert-254.md), Step 4, checked by PARI at every class of $`-m`$ at $`d`$), so $`2E(\mathbb Q_d) \subset E_0`$ and $`T_1 \notin 2E(\mathbb Q_d)`$; the same holds for $`E^{(D)}`$. So $`U_d`$ is spanned by the class of $`T_1`$, which is $`(f'(\theta_1), \beta)`$ with $`\beta = \theta_1 - \theta_2 \in K_d`$, and $`\Lambda_d`$ by $`(f'(\theta_1), D\beta)`$. A unit nonsquare of $`\mathbb Q_d`$ stays a nonsquare in the totally ramified $`K_d`$, so $`U_d \ne \Lambda_d`$. A class of $`G_T`$ lies in $`\Lambda_d`$, and $`\xi_E`$ in $`U_d`$: if $`\xi_E \in G_T`$ then $`\xi_E`$ is trivial at $`d`$, and $`P_E \in 2E(\mathbb Q_d)`$. By (261) this happens at $`d = 43, 163`$ only (data: at $`d = 11, 19, 67`$, $`\xi_E`$ is not trivial at $`d`$).

**(b) The lift.** $`\xi_E`$ is trivial at $`d`$ and at every $`q \in T`$, so $`\psi \cup \xi`$ is 0 in $`H^2(\mathbb Q_v, V)`$ at $`v = 2, \infty, p \mid n, q, d`$ (at $`d`$ the class $`\xi_d`$ is a coboundary $`dv`$ and $`\psi \cup dv = d\kappa`$, as in Lemma G). By Lemma 1 of (262) $`c`$ exists, and Theorem 2 holds as written with $`T_d`$ in place of the missing term: $`t(D) = \sum_{p \mid n} N_p + \sum_{v \in \{2, \infty, d\} \cup T} \Phi_v(D)`$, with $`\Phi_d(D) = T_d(D) + \mathrm{inv}_d M_d`$ and $`P_d^D = O`$ (class $`\xi_d = 0`$).

**(c) The term $`T_d`$.** Take representatives adapted to $`d`$ ($`s_1`$ in the coset fixed by $`G_d`$, $`s_2, s_3`$ swapped, as at $`q`$). As at $`q`$, $`\xi|_{G_d} = 0`$ as a cochain, $`H_0 \in E(\mathbb Q_d)`$, $`c_d = 0`$, $`\rho_1|_{G_d} = \delta_2(H_0)`$ and $`T_d = \langle \delta_2(H_0), \xi'_d \rangle_d`$. Since $`U_d \ne \Lambda_d`$ are isotropic lines of a nondegenerate plane, $`\langle u, \lambda \rangle = 1`$ for nonzero $`u \in U_d`$, $`\lambda \in \Lambda_d`$: $`T_d = \lambda_d(\xi')\,[H_0 \notin 2E(\mathbb Q_d)]`$.

**(d) The symbol.** $`M_d = \psi \cup b_d`$ with $`b_d`$ a character, the Kummer character of $`\alpha_{\mathfrak P_1}\, N_{K_d/\mathbb Q_d}(\alpha_{\mathfrak P_2})`$ (the transfer lemma of local2, Step 3, for the pair $`\{2, 3\}`$ of cosets swapped by the decomposition group). $`\psi = \psi_D`$ is the unramified character of the nonsquare unit $`D`$, so $`\mathrm{inv}_d M_d = (D, \alpha_{\mathfrak P_1}\, N\alpha_{\mathfrak P_2})_{\mathbb Q_d} = (D, \alpha)_{\mathfrak P_1} (D, \alpha)_{\mathfrak P_2}`$ by the projection formula, and $`(D, x)_{F_{\mathfrak P}} = (-1)^{v_{\mathfrak P}(x)}`$ ($`F_{\mathfrak P} = \mathbb Q_d`$ or $`K_d`$ with residue field $`\mathbb F_d`$, and $`D`$ a nonsquare unit). $`\mathfrak P_i = s_i^{-1}\bar P \cap F`$.

**(e) The alignment.** As in Step 4: $`\xi`$ is the Kummer cocycle of $`H_0`$, $`\sqrt\xi / (r w) = \varepsilon\, W_i`$ at $`\mathfrak P_i`$ with $`W_i = ((X_{H_0} - \theta_i)^2 - f'(\theta_i)) / (2Y_{H_0})`$, one sign $`\varepsilon`$ for all $`i`$, now an identity in $`F_{\mathfrak P_i}`$. It fixes the pair $`(\mathfrak P_1, \mathfrak P_2)`$ up to $`\varepsilon`$, and $`\varepsilon`$ exchanges both primes, which changes the product of the two symbols by $`(D, \xi')_{w_b} (D, \xi')_{w_a} = (D, N\xi')_d = 1`$. The other half $`H_0 + T_1`$ is the gauge $`v = T_1`$ of Lemma G: it flips $`[H_0 \notin 2E(\mathbb Q_d)]`$ ($`T_1 \notin 2E(\mathbb Q_d)`$) and exchanges the prime over $`w_a`$ only, which changes the symbol by $`(D, \xi')_{w_a} = -1`$ exactly where $`\lambda_d(\xi') = 1`$ (the class of $`\Lambda_d`$ has odd valuation at $`w_a`$, data of the script). So $`\Phi_d(D)`$ is the same for both halves. $`\square`$

The value of the two terms is the data: with the aligned primes, $`[(D, \alpha)_{\mathfrak P_1}(D, \alpha)_{\mathfrak P_2} = -1] = \lambda_d(\xi')[H \notin 2E(\mathbb Q_d)]`$ at every entry and class tested, so $`\Phi_d \equiv 0`$ and the formula of Corollary 4 holds at even $`k`$ unchanged. This is not explained here: it says that the aligned primes have even valuation of $`\alpha`$ where $`H \in 2E(\mathbb Q_d)`$.

## Proof of Corollary 4 and of the scope

Theorems 2 and 3 give the formula for every $`D`$ of the family, and the law follows from Theorem A of (262). At $`n = 1`$, $`M_c = t(D_0)`$, which is $`\kappa(q)`$ for $`k = 1`$.

**The $`a_v`$ in this language.** The local computations of Steps 3 to 5 hold for every $`D \in \mathbb Q_v^\times`$, in particular for $`D^* = -dD \gt 0`$. By the cocycle property $`a_v = \Phi_v(D, D^*) = \Phi_v(1, D^*) + \Phi_v(1, D)`$, and the terms $`T_v`$ (the point $`H`$) cancel, as they do not depend on $`D`$. So $`a_2 = \ell_2(-d)`$, $`a_q = [(-d, \alpha)_{\mathfrak Q_1} (-d, \alpha)_{\mathfrak Q_2} = -1] = [v_{\mathfrak Q_1}(\alpha) \text{ odd}]`$ ($`-d`$ is a nonresidue at $`\mathfrak q_1`$ and a square at $`\mathfrak q_2`$), $`a_\infty = [\alpha \lt 0]`$ ($`\Phi_\infty(1, D^*) = 0`$ as $`D^* \gt 0`$), and by Theorem 0 $`a_d = a_2 + \sum_{q \in T} a_q + a_\infty`$. The terms $`a_2, a_q`$ are those of Proposition C and of local2 for $`\xi`$ trivial at $`q`$, and $`a_\infty`$ and $`a_d`$ do not enter the affine form, as the class of $`D`$ at $`d`$ and at $`\infty`$ is fixed on the family.

**The term at $`d`$.** Where $`\xi_E`$ is trivial at $`d`$ ($`d = 43, 163`$), $`a_d`$ is a symbol directly. With representatives adapted to $`d`$ (as at $`q`$), $`\xi|_{G_d} = 0`$ as a cochain, $`M^*_d = \psi_K \cup b_d`$ with $`b_d`$ a character, the Kummer character of $`\alpha_{\mathfrak P_a} \cdot N(\alpha_{\mathfrak P_b})`$ at primes $`\mathfrak P_a, \mathfrak P_b`$ of $`F`$ over the two primes $`w_a, w_b`$ of $`L`$ over $`d`$ ($`(e, f) = (2, 1)`$ and $`(1, 1)`$), by the transfer lemma. Then $`a_d = (-d, \alpha)_{\mathfrak P_a} (-d, \alpha)_{\mathfrak P_b}`$. $`L_{w_a}`$ is the quadratic subfield $`K_d = \mathbb Q_d(\sqrt{-d})`$ of the local Galois closure (its group is the decomposition group of order 2, as $`K`$ is ramified at $`d`$), so $`-d`$ is a square in $`L_{w_a}`$ and $`a_d = [(-d, \alpha)_{\mathfrak P_b} = -1]`$. The sum rule of Theorem 0 then says $`a_2 + \sum_q a_q + a_\infty = [(-d, \alpha)_{\mathfrak P_b} = -1]`$, which the script checks at every solution $`\alpha`$ (step `sweep256`: the control, the same symbol at the primes with $`e = 2`$, fails at half of them). Where $`\xi_E`$ is not trivial at $`d`$ ($`d = 11, 19, 67`$), $`a_d`$ is given by Theorem 0.

**The change under $`\alpha \mapsto \alpha u`$**, $`u \in \langle -1, 2, q_t^* \rangle`$ ($`\alpha u`$ is admissible: $`N(\alpha u) = \xi' u^2`$). $`\Phi_v(D)`$ moves by $`(u, D)_v`$ at $`v = 2, q, \infty`$ ($`(u, D)_{F_{\mathfrak Q_2}} = 0`$ as $`[\mathbb Q_{q^2} : \mathbb Q_q] = 2`$, and $`(\alpha, s)_{F_w} = 0`$ for $`s \in \mathbb Q_2`$). By the product formula $`\sum_v (u, D)_v = 0`$ over all $`v`$, with $`(u, D)_d = 0`$ ($`D`$ is a square at $`d`$) and $`(u, D)_p = (u/p)`$ at $`p \mid n`$. At $`n = 1`$ the three changes add to 0 and $`A`$ does not move, as Theorem B of (262) says. For $`n \gt 1`$ they add to $`\sum_{p \mid n} (u/p)`$, which is the change of $`\sum N_p`$. The $`a_v = \Phi_v(1, -d)`$ move by $`(u, -d)_v`$, the known change, and their sum by $`(u, -d)_d`$ as in Theorem 0.

## The check

[inert_base.py](../laws/inert_base.py), output [inert_base.txt](../results/inert_base.txt) (each block headed by its command). Run as `uv run --with numpy --with sympy --with cypari2 python laws/inert_base.py --part algebra | sweep256 [--Q 1000] | classes --k 1 --Q 200 | classes --k 2 --Q 300 --nmax 4000 --nmax4 8000 --ntw4 12 | classes --k 3 --Q 60 --r4 3 --ntw4 12 | b1 --k 1 --Q 200 --stretch | b1 --k 2 --stretch | b1 --k 3 --Q 60 --r4 3 --stretch`.

The steps, each with controls (mutants that must fail):

| step | what it checks | controls (fail) |
|---|---|---|
| `algebra` | the duplication formula of Step 4 (symbolic), the five cochain identities of Lemma G on $`S_3 \times \mathbb Z/2`$ at 40 random $`v, v', \xi, \xi', c`$ and all 144 pairs, and the two identities of Proposition 5, $`d(q_\xi \circ \xi) = \xi \cup \xi`$ and $`q_\xi(\xi + dv) = q_\xi(\xi) + \beta`$, at 40 random cocycles $`\xi = dv_0`$ and $`v`$ | $`d(c \cup v') = c \cup dv'`$ fails at 2,552, $`d(q_\xi \circ \xi) = 0`$ at 864, $`\beta`$ without $`e(v, gv)`$ at 208 |
| `sweep256` | $`k = 1`$, all inert $`q \le 1000`$ with $`P_E \in 2E(\mathbb F_q)`$: the Engine and the criterion of (256) give the same $`q`$; the four terms of $`S`$ are the same at all 64 solutions $`\alpha`$; $`\kappa(q) = S + [H \notin 2E(\mathbb F_q)]`$ for both halves $`H`$; $`\alpha \mapsto \alpha u`$ moves each term by $`(u, D)_v`$ and $`\sum a_v`$ by $`[(u/d) = -1]`$; $`a_q`$ and $`a_2`$ are the parities of valuations; at $`d = 43, 163`$, $`a_2 + \sum a_q + a_\infty = [(-d, \alpha)_{\mathfrak P_b} = -1]`$ | each term dropped, $`D = -1`$ for $`D = -q`$, $`2\alpha`$ in the 2-adic term only, one prime of the pair exchanged, the term of the other half |
| `classes` | $`M_c(\xi_E, \xi')`$ of every class from `ellrank`, against the formula at two twists of the class, every choice of halves and, at $`r = 2`$, three further solutions $`\alpha`$ (refitted); at $`r = 2`$ the law $`s(D) = \mathrm{rank}(M_c + \sum N_p)`$ at every twist from the formula alone; at $`r = 4`$, for each class a completion of the other three entries fits all twists | the same mutants and $`M + 1`$; at $`r = 4`$ a flipped entry |
| `b1` | $`b_1`$ from `ellrank` at $`x = 0, e_1`$ against $`\ell_2(-1)`$ at every entry of local2 and, at $`r = 2`$, at every ordered basis with an $`\alpha`$ | $`\ell_2(-d)`$, $`\ell_2(-1) + 1`$, $`z t_0`$ with $`(\xi, t_0)_{L_w} = -1`$; $`-\alpha`$ moves $`b_1`$ |

**`sweep256`.** 206 pairs $`(d, q)`$, 412 pairs $`(q, H)`$, 64 solutions $`\alpha`$ at each pair, failures 0; $`\mathrm{ellrank}(F)`$ was needed at no twist. The sum rule $`a_d = a_2 + \sum a_q + a_\infty = [(-d, \alpha)_{\mathfrak P_b} = -1]`$ holds at all 2,496 and 2,880 pairs $`(q, \alpha)`$ of $`d = 43`$ and $`163`$ (the primes with $`e = 2`$ give another value at half of them).

| $`d`$ | inert $`q \le 1000`$, $`P_E \in 2E(\mathbb F_q)`$ | $`\kappa = 1`$ / $`0`$ | $`\xi_E`$ at 2 | $`q`$ with $`P_E`$ a 2-torsion point mod $`q`$ |
|---|---|---|---|---|
| 11 | 42 | 19 / 23 | not trivial | 0 |
| 19 | 44 | 23 / 21 | trivial (type A) | 0 |
| 43 | 39 | 22 / 17 | not trivial | 1 ($`q = 71`$) |
| 67 | 36 | 17 / 19 | not trivial | 0 |
| 163 | 45 | 22 / 23 | not trivial | 0 |

The controls fail at (of 412 pairs $`(q, H)`$): no term at $`\infty`$ 198; no 2-adic term 146; no term at $`q`$ 194; no term of $`H`$ 202; $`D = -1`$ in place of $`D = -q`$ 226; $`2\alpha`$ in the 2-adic term only 202; one prime of the pair exchanged 212; the term of the other half 212. The last two are the ones that need the alignment: they differ from the formula exactly at the $`q \equiv 1 \bmod 4`$. At every $`q`$, $`S`$ takes one value at the 64 $`\alpha`$ and, for $`q \equiv 3 \bmod 4`$, the same value at the two aligned pairs; for $`q \equiv 1 \bmod 4`$ the two values differ.

**`classes`.** Every class of the family, with at least 6 twists each (12 at $`r = 4`$):

| $`k`$ | sets with $`\xi_E \in G_T`$ | entries $`(\xi_E, \xi')`$ | classes | twists | law without `ellrank` at | failures |
|---|---|---|---|---|---|---|
| 1 | 48 ($`q \le 200`$, $`r = 2`$) | 48 | 384 | 2,304 | 2,304 | 0 |
| 2 | 15 of 47 ($`d = 43`$: 8, $`d = 163`$: 7; 5 with $`r = 2`$, 10 with $`r = 4`$) | 35 | 240 | 2,400 | 480 | 0 |
| 3 | 6 with $`r = 2`$ | 6 | 192 | 1,152 | 1,152 | 0 |
| 3 | 15 with $`r = 4`$ | 45 | 480 | 5,760 | | 0 |

At $`k = 1`$ the formula was also tested at 192 further solutions $`\alpha`$ (refitted: 1,536 pairs ($`\alpha`$, class), with 384 at $`-\alpha`$, where dropping the term at $`\infty`$ fails at 240), at $`k = 2`$ at 20 (320 pairs, 80 at $`-\alpha`$, the term at $`\infty`$ fails at 80), and at $`k = 3`$, $`r = 2`$, at 24 (768 pairs, 192 at $`-\alpha`$, 64). The mutants fail at (of 1,536 triples (class, twist, half)): no term at $`\infty`$ 576, no 2-adic term 512, no term at $`q`$ 704, no term of $`H`$ 736, $`D = -1`$ 784, $`2\alpha`$ in the 2-adic term 768, pair exchanged 832, $`M + 1`$ 1,536. At $`k = 3`$, $`r = 2`$ (of 3,072): 2,048, 1,024, 1,792, 1,792, 1,536, 1,536, 1,024 and 3,072. At $`r = 4`$ the 480 classes each have a completion that fits all twists, and a flipped predicted entry still fits at 2 of 1,440 (so 1,438 are detected). The six sets of $`k = 3`$ with $`r = 2`$ have types A (1), B1 (2), B2 (3) at 2. The $`r = 4`$ sets give the 3 entries $`(\xi_E, \cdot)`$ of each: the other three entries of the $`4 \times 4`$ matrix are not predicted.

**Even $`k`$ (Theorem 6).** The 47 pairs of (259), by `LL.pick_pairs259`: $`\xi_E \in G_T`$ at 15 (8 at $`d = 43`$, 7 at $`d = 163`$) and at none of the 21 pairs of $`d = 11, 19, 67`$ (data: $`\xi_E`$ is not trivial at $`d`$ there). Of the 97 entries of (259), 35 hold $`\xi_E`$ in the plane (5 sets with $`r = 2`$, one entry each; 10 sets with $`r = 4`$, three entries each); the other 62 are not covered: the 32 sets without $`\xi_E`$ in $`G_T`$ (all with $`r = 2`$, one entry each) and 3 of the 6 entries at each of the 10 sets with $`r = 4`$. At the 35 entries, 240 classes, 2,400 twists: $`M_c(\xi_E, \xi')`$ from `ellrank` equals the formula of Corollary 4 with the term $`\Phi_d`$ of Theorem 6, at every class and for both halves $`H \in E(\mathbb Q_d)`$, failures 0, and the law without `ellrank` at the 480 twists of the sets with $`r = 2`$. $`\lambda_d(\xi') = 1`$ exactly where $`\xi'`$ has odd valuation at both primes of $`L`$ over $`d`$ (asserted at every entry). The mutants fail at (of 1,280 triples (entry, class, half)): no 2-adic term 640, no term at $`q`$ 640, no term of $`H`$ at $`q`$ 384, $`D = -1`$ 640, $`2\alpha`$ in the 2-adic term 640, pair at $`q`$ exchanged 256, $`M + 1`$ 1,280; at $`d`$: the two symbols dropped 512, the term $`\lambda_d [H \notin 2E(\mathbb Q_d)]`$ dropped 512, one prime of the pair at $`d`$ exchanged 1,024. **The whole term $`\Phi_d`$ dropped fails at 0**: the symbols and the term of $`H`$ are each 1 at 512 triples and cancel at every one. So the formula of Corollary 4 holds at even $`k`$ with no term at $`d`$ (data), and the term of Theorem 6 is a sum of two parts that are tested separately and agree. Dropping the term at $`\infty`$ fails at none of the 1,280 triples at the stored $`\alpha`$ ($`[\alpha \lt 0] = 0`$ there) and at all 80 pairs at $`-\alpha`$. At $`r = 4`$ the 160 classes each have a completion that fits all twists, and a flipped predicted entry still fits at 3 of 480.

**`b1`.** $`b_1`$ against $`\ell_2(-1)`$, failures 0; the entries are those of [inert-local2.md](inert-local2.md) and the bases are all its bases of the three types.

| $`k`$ | sets | entries (bases of local2, $`\xi`$ trivial at 2) | $`b_1 = 1`$ | stretch: bases A / B1 / B2 | $`b_1 = 1`$ at A / B1 / B2 | $`\ell_2(-1) + 1`$ fails at | $`z t_0`$ fails at B1 / B2 |
|---|---|---|---|---|---|---|---|
| 1 | 48 | 48 | 19 | 67 / 59 / 86 | 29 / 31 / 51 | all | 0 / 86 |
| 2 | 47 | 97 | 46 | 59 / 39 / 52 | 28 / 20 / 28 | all | 0 / 52 |
| 3 | 219 | 294 | 137 | 396 / 220 / 246 | 185 / 100 / 132 | all | 0 / 246 |

At $`r = 2`$ the formula was also tested, after a refit, at up to 16 solutions $`\alpha`$ of each entry: 768, 592 and 3,264 of them at $`k = 1, 2, 3`$ (4,624 in all, $`b_1 = 1`$ at 2,304). At the 318 bases of type B1, $`b_1 = [(-1, \mathrm{Tr}\,\alpha + 2\eta)_{L_w} = -1]`$ as well. In all, 522, 318 and 384 bases of types A, B1, B2, as in local2, and 439 entries. $`\ell_2(-d)`$ in place of $`\ell_2(-1)`$ fails at 202 of the 439 entries, those with $`b_1 = 1`$ (at the stored $`\alpha`$, $`v_{\mathfrak P}(\alpha)`$ is even and $`(-d, \alpha)_{\mathfrak P} = 1`$, as local2 notes). $`-\alpha`$ moves $`b_1`$ at every set tried (314 sets). In type B2, $`\epsilon_{-1} = 0`$ at all 384 bases ($`\ell_2(-1) + 1`$ fails at all), at all five $`d`$; this is the data behind $`\epsilon_{-1} = 0`$.

The counts of $`b_1 = 1`$ and of failing controls depend on the solutions $`\alpha`$ that `bnfinit` returns, which can differ between machines. A rerun on another machine gave other counts there, for example $`b_1 = 1`$ at 18 rather than 14 of the 35 entries at $`d = 11`$, $`k = 3`$, with the same sets, entries, bases and twists and no failure at any step.

## What the proof rests on

- The Weil pairing definition of the Cassels–Tate pairing (PS, §12.2, with Proposition 34), Hilbert reciprocity, $`Ш^2_{S'}(V) = 0`$ (Lemma 1 of (262)), H1 to H4 of (262), and Steps 3 to 5 of (255) for the cochains. The classical description of the 2-descent map by the Weil pairing (Step 4), used without a reference.
- Local class field theory, as in [inert-local2.md](inert-local2.md): the cup product of Kummer characters is the Hilbert symbol, the transfer is the inclusion, the projection formula for Hilbert symbols.
- Local2: the types A, B1, B2 at 2 and the transfer lemma. $`\epsilon \equiv 0`$ is Proposition 5, which uses the alternation of the pairing and not Step 6 of local2.
- The facts at $`q`$ of (261) (the line $`\Lambda`$ at $`q`$ is ramified, a class of $`G_T`$ is 0 or $`\lambda`$) and of (257) ($`\xi_E \in G_T`$ where $`P_E \in 2E(\mathbb F_q)`$); Lemma Q for the symbol at $`\mathfrak q_1`$.
- Step 6 (even $`k`$): $`c_d = 2`$ ([inert-254.md](inert-254.md), Step 4, PARI), and that $`\xi_E`$ is trivial at $`d`$ at $`d = 43, 163`$ only (data of (261)).
- Data, labeled as such: $`\kappa(q)`$ and the matrices $`M_c`$ from `ellrank`, to which the formula is compared; $`\alpha`$ from the norm equation (H6, [inert-h6.md](inert-h6.md)); the value $`\Phi_d \equiv 0`$ of Theorem 6.
- Lemma G, in core Lean for every group acting on $`\{0, 1, 2\}`$ ([InertBaseG.lean](../lean/ThetaLaws/Ternary/InertBaseG.lean)): the five cochain identities, $`\tilde M - M = d(c \cup v' + \kappa \cup v')`$ (with $`d(\kappa \cup v') = 0`$) and $`\tilde b - b = \beta`$ from the relations of $`b'_L`$. The `algebra` step tests the same identities on $`S_3 \times \mathbb Z/2`$. The Lean statements fix the conventions $`(dc)(g, h) = c(g) + g\, c(h) + c(gh)`$ and $`(a \cup b)(g, h) = e(a(g), g\, b(h))`$.
- The assembly of Theorems 0, 1 and 2 and Corollary 4, mod 2 over any finite set of places, in core Lean ([InertBaseSum.lean](../lean/ThetaLaws/Ternary/InertBaseSum.lean)): the sum of the $`a_v`$ over $`S \cup \{\infty\}`$ from reciprocity, $`t(D) = \sum_{p \mid n} N_p + \sum_{v \in \{2, \infty\} \cup T} \Phi_v(D)`$ from reciprocity, the PS formula and the local values of Step 2, $`\kappa(q)`$ as the sum of its five terms at $`k = 1`$ from the terms of Theorem 3, and $`b_1 = \Phi_2(c_0, c)`$ (and $`\ell_2(-1) + \epsilon_{-1}`$ in type B2) from the identity of Step 1 of (262). The remark of Step 4 that both halves $`H`$ give the same bit at $`q \equiv 3 \bmod 4`$ is proved for every finite abelian group of order divisible by 4 with one element of order 2 ([InertBaseHalves.lean](../lean/ThetaLaws/Ternary/InertBaseHalves.lean)). The Lean statement of Corollary 4 carries $`\lambda_q(\xi') = 1`$ as a hypothesis; the formula above has no factor $`\lambda_q`$ in the term of $`H`$. The cochain step $`dM^* = 0`$ is not formalized.
- Not proved: $`A`$ at entries whose plane does not hold $`\xi_E`$; why $`\Phi_d \equiv 0`$.
