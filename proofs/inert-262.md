# Proof: the 4-part of Ш over the $`(q_1, q_2, q_3)`$-family, law (262)

The finite steps are in [inert_262.py](../laws/inert_262.py), output in [inert_262.txt](../results/inert_262.txt). Notation of [inert-259.md](inert-259.md), [inert-261.md](inert-261.md) and [inert-255.md](inert-255.md). PS is Poonen and Stoll, [arXiv:math/9911267](https://arxiv.org/abs/math/9911267). BT is Burungale and Tian, [arXiv:2506.03465](https://arxiv.org/abs/2506.03465). BF is Burungale and Flach, [arXiv:2206.09874](https://arxiv.org/abs/2206.09874).

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`K = \mathbb Q(\sqrt{-d})`$, $`L = \mathbb Q(E[2])`$, $`V = E[2]`$, and $`T = \{q_1, q_2, q_3\}`$ three distinct odd primes inert in $`K`$, $`S = \{2, d, q_1, q_2, q_3\}`$. The family is $`D = -m`$, $`m = q_1 q_2 q_3\, n`$ or $`4 q_1 q_2 q_3\, n`$, $`n`$ odd and squarefree with every prime inert in $`L`$, and $`D`$ fundamental. For $`k = 3`$ and $`\epsilon = -1`$, (261) has $`s = \epsilon (-1)^k = 1`$: $`D`$ is a square at $`d`$, $`a = a_+ = 1`$ and $`A_+ = \langle \xi_E \rangle`$. So $`\mathrm{Sel}_2(E^{(D)}) = G_T`$ is one group for the whole family, of dimension $`r = 1 - v + 3 - \mathrm{rank}\, \mathcal M`$, with $`v = \mathrm{rank}\, \varphi \in \{0, 1\}`$ and $`r`$ even. Let $`w`$ be the number of $`q_t`$ with $`\varphi_{q_t}(\xi_E) = 1`$, so $`v = [w \gt 0]`$.

- $`v = 0`$: $`\xi_E \in G_T`$, and $`G_T = \langle \xi_E \rangle \oplus \langle x_y : y \in \ker C \rangle`$ with $`C`$ the alternating $`3 \times 3`$ matrix of (261). So $`r = 1 + \mathrm{corank}\, C`$, which is 2 or 4, and $`r = 4`$ exactly where $`C = 0`$.
- $`v = 1`$: $`\xi_E \notin G_T`$. $`Y = \varphi(\xi_E)^\perp \subset \mathbb F_2^3`$ is a plane and $`\lambda = (\lambda_q) \colon G_T \to Y`$ is injective, as its kernel is $`G_T \cap A_+ = 0`$. It is onto $`Y`$ where the alternating form $`C_Y`$ on $`Y`$ is 0, and then $`r = 2`$. Where $`C_Y \ne 0`$, $`r = 0`$.

A class of $`G_T`$ has $`u_q = 0`$, so its component at $`q`$ is $`\lambda_q e_q`$: it is **zero at $`q`$** if $`\lambda_q = 0`$, and equal to the class $`\lambda`$ of the 2-torsion point there if $`\lambda_q = 1`$, which has odd valuation at the prime of degree 2 (Step 3 of (261)).

Take $`r \in \{2, 4\}`$ and a basis $`\xi_1, \dots, \xi_r`$ of $`G_T`$. $`M(D)`$ is the matrix $`\langle \xi_i, \xi_j \rangle_D`$ of the Cassels–Tate pairing. It is alternating, and its rank is the $`s`$ of `ellrank`, as in (259). The family has 32 classes: $`n \bmod 8`$ (this fixes the class of $`D`$ at 2: $`-q_1 q_2 q_3 n \bmod 8`$ for $`m = q_1q_2q_3n`$ and $`4 q_1 q_2 q_3 n`$ alike) and the three signs $`(-n/q_t)`$. The coordinates are

```math
x(c) = (x_1, \dots, x_5) = \bigl([n \equiv 3 \ (4)],\ [n \equiv \pm 3 \ (8)],\ [(-n/q_1) = -1],\ [(-n/q_2) = -1],\ [(-n/q_3) = -1]\bigr) .
```

The notation $`F_i`$, $`\alpha_{ij}`$, $`\mathfrak P_p`$, $`N_p(i, j)`$ is that of (259).

## Statement

**Theorem A (within a class).** For $`D, D_0`$ in the same class, $`M(D) + M(D_0) = \sum_{p \mid n,\ p \nmid n_0} N_p + \sum_{p \mid n_0,\ p \nmid n} N_p`$. So $`M_c := M(D) + \sum_{p \mid n} N_p`$ depends on the class $`c`$ only, and $`s(D) = \mathrm{rank}(M_c + \sum_{p \mid n} N_p)`$.

**Theorem B (affine form).** For every entry $`(i, j)`$ there are bits $`A, b_1, \dots, b_5`$ with $`M_c(i, j) = A + \sum_{k=1}^5 b_k x_k(c)`$ for all 32 classes. The six matrices at $`x = 0, e_1, \dots, e_5`$ fix all 32. Moving the linear part into $`N_p`$, with $`M = M(1)`$ and $`N'_p = N_p + \sum_k b_k (x_k(p) + x_k(1))`$,

```math
s(n) = \mathrm{rank}\Bigl(M + \sum_{p \mid n} N'_p\Bigr) \quad \text{for all } n \text{ of the family.}
```

**Proposition C.** $`b_{2+t} = a_{q_t} = [v_{\mathfrak Q}(\alpha) \text{ odd}] + \tau_t`$, for the $`\alpha`$ of the entry, $`\mathfrak Q`$ a prime of $`F_\xi`$ over the prime of degree 1 of $`L`$ over $`q_t`$, and $`\tau_t = 1`$ exactly where neither $`\xi`$ nor $`\xi'`$ is zero at $`q_t`$ and $`F_\xi`$ is inert at that prime. So three base matrices, at $`x = 0, e_1, e_2`$, fix all 32 $`M_c`$.

**Law (262).** For every set $`T`$ of three primes inert in $`K`$ with $`r \ge 2`$, and every $`D`$ of the family, $`s(D) = \mathrm{rank}(M_c + \sum_{p \mid n} N_p)`$ with $`M_c`$ affine in the five coordinates of the class, its coefficients at $`x_3, x_4, x_5`$ given by Proposition C. The remaining data are $`A`$ and $`b_1`$ for each entry. $`b_2`$ is local, by [inert-local2.md](inert-local2.md) with a basis trivial at 2 from [inert-h6.md](inert-h6.md).

**Corollary (the central value).** Let $`E' = E^{(-m)}`$ with $`-m`$ in the family, $`\Omega`$ the real period of $`E`$, and $`s = s(m)`$.

1. If $`s = r`$: $`E'`$ has rank 0, $`Ш(E')[2^\infty] \cong (\mathbb Z/2)^r`$, $`L(E', 1) \ne 0`$, and $`v_2(\sqrt{dm}\, L(E', 1)/\Omega) = 4 + r`$ exactly.
2. If $`s \lt r`$: either $`L(E', 1) = 0`$, or $`v_2(\sqrt{dm}\, L(E', 1)/\Omega) \ge 4 + 2r - s`$.

**Hypotheses.** H1 to H4 are those of (259) with the third prime. H5 is Lemma 1 below. H6: for each entry $`(i, j)`$ a basis $`(\xi, \xi')`$ of the plane $`\langle \xi_i, \xi_j \rangle`$ and $`\alpha \in F_\xi(S, 2)`$ with $`N_{F_\xi/L}(\alpha) \equiv \xi'`$ in $`L^\times / L^{\times 2}`$. H6 holds at every set, by [inert-h6.md](inert-h6.md), and the script checks it at each set.

## What changes with the third prime

No argument of Theorem A, Theorem B or Proposition C of (259) changes. Each is a sum of terms local at one place: 2, one $`q_t`$, or one $`p \mid D'`$. Nothing in them uses that $`T`$ has two elements. Three inputs change.

1. **H5 holds for every set $`T`$.** Lemma 1 below proves the vanishing of $`Ш^1_{S'}`$ and $`Ш^2_{S'}`$ from the check at $`S_0 = \{2, d\}`$ alone: a class trivial at $`q \in T`$ is unramified there.
2. **The sign.** With $`k = 3`$, $`s = +1`$: $`D`$ is a square at $`d`$, $`a = 1`$ and $`G_T`$ is built on the class $`\xi_E`$ of the rational point. At $`v = 1`$, which is the common case, $`G_T`$ has no class unramified everywhere. All its nonzero classes are ramified at some $`q_t`$. In (259), $`s = -1`$ and $`a \in \{0, 2\}`$.
3. **Case B2 of Proposition C is forced.** In case B2 both classes of the basis are nonzero at the same $`q`$, and $`\tau`$ can be 1. For $`k \le 2`$ and $`r = 2`$ a basis of $`G_T`$ exists with no prime of case B2 (Lemma 2). For $`k = 3`$ none exists exactly where $`v = 1`$ and $`w = 3`$, that is where $`P_E \notin 2E(\mathbb F_q)`$ at all three $`q_t`$. The reason: $`\lambda(G_T) = Y = \varphi(\xi_E)^\perp`$, and the three nonzero vectors of $`Y`$ are $`110, 011, 101`$, any two of which overlap. So at such a set every entry needs the finite computation of case B2, in a group of order 32, and the constant $`a_q`$ there is $`[v_{\mathfrak Q}(\alpha) \text{ odd}] + \tau`$ with $`\tau = 1`$ at the prime where the two classes meet and $`F_\xi`$ is inert.

The count changes too: four local terms $`\Phi_2, \Phi_{q_1}, \Phi_{q_2}, \Phi_{q_3}`$, five coordinates, 32 classes, six base matrices in Theorem B and three in Proposition C. The shift of the isogeny is $`(0, 1, 1, 1, 1)`$, which moves all three $`q`$-coordinates at once. The constants $`a_{q_1}, a_{q_2}, a_{q_3}`$ stay separate because $`\Phi_v(D, D^*)`$ is local at $`v`$ (Step 2 below), as for two primes.

## Hypotheses

**H1** (as in (259)). The cubic of $`L`$ has no root in $`\mathbb Q_2`$, so $`V^{G_2} = 0`$ and $`H^2(\mathbb Q_2, V) = 0`$. $`L`$ has one real place, so $`H^2(\mathbb R, V) = 0`$. For a cell prime $`p`$, $`V^{G_p} = 0`$ and $`H^i(\mathbb Q_p, V) = 0`$.

**H2.** $`d \equiv 3 \pmod 8`$: $`d = 11, 19, 43, 67, 163`$. $`V`$ is a line over $`\mathbb F_4 = \mathcal O_K/2`$ and $`-d \equiv 5 \pmod 8`$.

**H3.** $`(-d/q_t) = -1`$, so every class of $`H^1(G_S, V)`$ has even valuation at the prime of degree 1 of $`L`$ over $`q_t`$: the norm of a class is a square, and $`v_q(N x) = v_{\mathfrak q_1}(x) + 2 v_{\mathfrak q_2}(x)`$.

**H4.** $`n \mapsto -dn`$ adds $`(0, 1, 1, 1, 1)`$ to $`x`$. Indeed $`-d \equiv 1 \pmod 4`$ and $`-d \equiv 5 \pmod 8`$, so $`x_1`$ is fixed and $`x_2`$ flips. $`(dn/q_t) = (-d/q_t)(-n/q_t) = -(-n/q_t)`$.

**Lemma 1 (H5).** For every finite set $`S' \supset \{2, d\}`$ of primes, $`Ш^1_{S'}(V) = Ш^1_{S'}(\mathbb Z/2) = 0`$, and so $`Ш^2_{S'}(V) = Ш^2_{S'}(\mathbb Z/2) = 0`$.

*Proof.* $`V`$ is unramified outside $`\{2, d\}`$. Let $`x \in Ш^1_{S'}(V)`$ and $`q \in S' \setminus \{2, d\}`$. $`x|_{G_q}`$ is a coboundary $`g \mapsto (g - 1) z`$, and inertia acts trivially on $`V`$, so $`x`$ is trivial on inertia at $`q`$: $`x`$ is unramified at $`q`$. The same holds at every conjugate of the inertia group, and the normal closure $`N`$ of these acts trivially on $`V`$, so $`x`$ vanishes on $`N`$. Doing this for each $`q \in S' \setminus S_0`$, $`x`$ comes from $`H^1(G_{S_0}, V)`$, $`S_0 = \{2, d\}`$, and is trivial at $`2, d, \infty`$. The script finds that no nonzero class of $`H^1(G_{S_0}, V)`$ is, at all five $`d`$ (Step 1 of (255) at 43 and 163). The same argument with the quadratic characters gives $`Ш^1_{S'}(\mathbb Z/2) = 0`$ from the absence of $`u \ne 1`$ in $`\langle -1, 2, d \rangle`$ with $`\mathbb Q(\sqrt u)`$ split at $`2, d, \infty`$. Poitou–Tate duality gives $`Ш^2_{S'}(V) \cong Ш^1_{S'}(V^\vee)^\vee`$ with $`V^\vee \cong V`$ by the Weil pairing, and $`Ш^2_{S'}(\mathbb Z/2) \cong Ш^1_{S'}(\mu_2)^\vee`$. $`\square`$

The script also checks the statement at each set $`T`$ with the places of $`T`$ included, and that the same test without the places of $`T`$ and $`\infty`$ finds classes.

**Lemma 2 (case B2).** Let $`r = 2`$. Call a basis $`(\xi, \xi')`$ of $`G_T`$ *free* if no $`q_t`$ has both $`\xi`$ and $`\xi'`$ nonzero.

1. If $`k \le 2`$ a free basis exists.
2. If $`k = 3`$, a free basis exists exactly where $`v = 0`$ or $`w \le 2`$.

*Proof.* A class of $`G_T`$ is nonzero at $`q_t`$ exactly where $`\lambda_{q_t} = 1`$. At $`v = 0`$, $`\xi_E`$ is zero at every $`q_t`$ and $`(\xi_E, \xi')`$ is free. At $`v = 1`$, $`\lambda`$ is injective onto $`Y`$, and a free basis is a pair of independent vectors of $`Y`$ with disjoint supports. For $`w = 3`$, $`Y = \{110, 011, 101\}`$ has none. For $`w = 2`$, say $`\varphi(\xi_E) = 110`$, $`Y \ni 001, 110`$. For $`w = 1`$, $`\varphi(\xi_E) = 100`$, $`Y \ni 010, 001`$. For $`k \le 2`$, $`\lambda(G_T) \subset \mathbb F_2^k`$ has dimension 0, 1 or 2: if its dimension is less than 2, some nonzero class of $`G_T`$ has $`\lambda = 0`$ and is zero at every $`q_t`$, and pairs with any other class; if it is 2, it is $`\mathbb F_2^2`$ and $`10, 01`$ work. $`\square`$

Nothing is claimed for $`r = 4`$, and Proposition C does not need a free basis: case B2 is handled by the finite computation.

## Proof of Theorem A

As in (259). By Step 1 of (261) the local conditions at $`v \in S`$ depend on the class of $`D`$ only. $`D' = D/D_0 \sim n n_0`$ is a square at 2, at $`d`$ (both are squares, as $`s = 1`$), at each $`q_t`$ (the same signs) and at $`\infty`$ (both negative). Steps 3 to 5 of (255) are statements about two classes $`\xi_i, \xi_j`$ of $`G_T`$ and the entry $`\langle \xi_i, \xi_j \rangle`$. They use $`\dim G = 2`$ only in Step 2, to make the pairing one bit. So for each pair $`(i, j)`$ and each $`\alpha \in F_i`$ with $`N_{F_i/L}(\alpha) = \xi_j`$ in $`L^\times/L^{\times 2}`$ and $`F_i(\sqrt\alpha)/F_i`$ unramified outside $`S`$,

```math
\langle \xi_i, \xi_j \rangle_D + \langle \xi_i, \xi_j \rangle_{D_0} = \#\{p \mid D' : \mathfrak P_p \text{ inert in } F_i(\sqrt\alpha)\} \bmod 2 .
```

The pairing is alternating (PS, Introduction, after Cassels), so $`\xi_j`$ may be replaced by $`\xi_i \xi_j`$. The primes $`p \mid D'`$ are those dividing exactly one of $`n, n_0`$. Summing over the entries gives Theorem A. $`\square`$

The argument holds for every such $`\alpha`$, so two choices give $`N_p`$ that differ by a function whose sum over $`p \mid D'`$ is 0 inside a class: a character of the class. The script checks this at every set: a second solution of the norm equation gives symbols that differ by a $`\mathbb F_2`$-linear function of $`x(p) + x(1)`$ at every cell prime of the data, and the same fit works.

## Proof of Theorem B

Fix an entry, a basis $`(\xi, \xi')`$ of its plane and $`\alpha \in F_\xi(S, 2)`$ with $`N_{F_\xi/L}(\alpha) \equiv \xi'`$. Let $`\xi \cup \xi' = db`$ with $`b = \mathrm{Cor}\, b'_L`$ the cochain of Step 5 of (255) on $`G_S`$, and $`t(D) = \langle \xi, \xi' \rangle_D = \sum_v T_v(D)`$ by the Weil pairing definition (PS, §12.2, equal to the Cassels–Tate pairing by PS, Proposition 34), with a global cocycle $`\rho_D`$, $`2\rho_D = \xi`$ exactly, so that $`\bar\varepsilon = 0`$, and $`T_v(D) = \langle \tau_v, \xi' \rangle_v`$ with $`\iota(\tau_v) = \rho_v - \delta_4(P_v)`$. $`T_v`$ does not depend on the choice of $`\tau_v`$, as the local image is isotropic and holds $`\xi'`$.

**Step 1: two classes.** A cocycle $`\rho_{D_0}`$ with $`2\rho_{D_0} = \xi`$ exists on $`G_{S_0}`$, $`S_0 = S \cup \{p \mid D_0\}`$: for a cochain lift $`\tilde\rho`$ the cocycle $`d\tilde\rho`$ has the Bockstein of $`\xi`$ as its class, which is 0 at each $`v \in S_0`$ ($`\xi_v = 2\delta_4(P_v)`$), so it lies in $`Ш^2_{S_0}(V) = 0`$ (Lemma 1). Let $`D, D_0`$ be in the family, $`D' = D/D_0`$, $`\psi`$ its character, $`S' = S \cup \{p \mid D'\}`$. As sets $`E^{(D)}[4] = E^{(D_0)}[4]`$ and $`\sigma \cdot_D x = \sigma \cdot_{D_0} x + \psi(\sigma)\, \sigma(2x)`$, so $`\rho_{D_0} + c`$ is a cocycle for $`D`$ exactly when $`dc = \psi \cup \xi`$. Such a $`c`$ exists on $`G_{S'}`$ by Lemma 1, since $`\psi \cup \xi`$ vanishes at every place of $`S' \cup \{\infty\}`$:

- at 2, $`\infty`$ and $`p \mid D'`$, $`H^2(\mathbb Q_v, V) = 0`$ (H1);
- at $`d`$ and $`\infty`$, $`\psi_v = 0`$: $`D`$ and $`D_0`$ are squares at $`d`$ and negative;
- at $`q_t`$, $`\psi`$ is unramified. $`H^2(\mathbb Q_q, V) \cong \mathbb Z/2`$ is dual to $`V^{G_q} = \{0, e_1\}`$, and $`\psi \cup \xi`$ pairs with $`e_1`$ to $`(D', a)_q = (-1)^{v_q(a)} = 1`$, with $`a`$ the component of $`\xi`$ at the degree-1 prime, by H3.

Put $`M = \psi \cup b + c \cup \xi'`$, a 2-cocycle on $`G_{S'}`$. Where $`\psi_v = 0`$, $`E^{(D)} \cong E^{(D_0)}`$ over $`\mathbb Q_v`$, and keeping $`P_v`$ gives $`T_v(D) + T_v(D_0) = \langle c_v, \xi' \rangle_v = \mathrm{inv}_v M_v`$. At $`p \mid DD_0`$, $`T_p = 0`$ for both curves ($`H^1(\mathbb Q_p, V) = 0`$). For $`v \in \{2, q_1, q_2, q_3\}`$ put $`\Phi_v(D_0, D) = T_v(D) + T_v(D_0) + \mathrm{inv}_v M_v`$. Reciprocity for $`M`$ and Steps 4 and 5 of (255) at $`p \mid D'`$ (which use only that $`\psi`$ is ramified at $`p`$ and $`\xi, \xi'`$ are trivial there) give

```math
t(D) + t(D_0) = \sum_{p \mid D'} N_p(i, j) + \Phi_2 + \Phi_{q_1} + \Phi_{q_2} + \Phi_{q_3} .
```

**$`\Phi_v`$ depends on the classes of $`D_0, D`$ at $`v`$ only.** With exact lifts, two local choices for the same local modules differ by $`\rho_{0,v} \mapsto \rho_{0,v} + \iota(z')`$ and $`c_v \mapsto c_v + z`$ with $`z, z' \in Z^1(G_v, V)`$. The first changes $`T_v(D)`$ and $`T_v(D_0)`$ by $`\langle z', \xi' \rangle_v`$ each, the second changes $`T_v(D)`$ and $`\mathrm{inv}_v M_v`$ by $`\langle z, \xi' \rangle_v`$ each. $`\Phi_v`$ does not change. Two pairs with the same classes at $`v`$ have isomorphic local data: $`(x, y) \mapsto (w^2 x, w^3 y)`$ is an isomorphism $`E^{(D)} \to E^{(Dw^2)}`$ over $`\mathbb Q_v`$, the identity on $`V`$, compatible with $`2`$, $`\iota`$, $`e`$, and $`\psi_v`$, $`b_v`$ are the same. If both classes agree, $`\psi_v = 0`$ and $`\Phi_v = 0`$. So for classes $`c, c'`$, with $`M_c(i, j) = t(D) + \sum_{p \mid n} N_p(i, j)`$,

```math
M_c(i, j) + M_{c'}(i, j) = \Phi_2(c_2, c'_2) + \sum_{t=1}^3 \Phi_{q_t}(c_{q_t}, c'_{q_t}), \qquad M_c(i, j) = f(c_2) + g_1(c_{q_1}) + g_2(c_{q_2}) + g_3(c_{q_3}) + \mathrm{const} .
```

Every one of the 32 classes contains a twist: the cell primes are those with Frobenius a 3-cycle in the $`S_3`$-extension cut out by $`L`$, whose only quadratic subfield $`K`$ is ramified at $`d \nmid 8 q_1 q_2 q_3`$, so a cell prime $`n = p`$ lies in each class mod $`8 q_1 q_2 q_3`$. The class at 2 of $`D`$ is $`-q_1 q_2 q_3\, n \bmod 8`$, so $`(x_1, x_2)`$ differ from it by a translation of $`(\mathbb Z/8)^\times`$, which preserves affine functions.

**Step 2: the CM isogeny.** $`[\sqrt{-d}] \in \mathcal O_K`$ gives $`\varphi \colon E^{(D)} \to E^{(D^*)}`$ over $`\mathbb Q`$ of odd degree $`d`$, $`D^* = -dD`$. $`D^*`$ is outside the family, which is not used: only $`\psi_{D^*} = \psi_D \psi_K`$ and $`G_T \subset \mathrm{Sel}_2(E^{(D^*)})`$. With $`c^* = (1 + \omega)\xi`$, $`\rho^* = \varphi \rho_D = \rho_D + c^*`$ is a lift for $`D^*`$, $`dc^* = \psi_K \cup \xi`$ exactly, $`\varphi(P_v)`$ has the class $`\xi_v`$, and $`T_v(D^*) = T_v(D)`$ at every $`v`$ separately. So with $`M^* = \psi_K \cup b + c^* \cup \xi'`$, which does not depend on $`D`$,

```math
\Phi_v(D, D^*) = \mathrm{inv}_v(M^*_v) =: a_v \qquad (v = 2, q_1, q_2, q_3) .
```

By H2 to H4, $`D \mapsto D^*`$ multiplies the class at 2 by 5 and the class at each $`q_t`$ by a nonsquare unit. By locality $`\Phi_2(u, 5u) = a_2`$ for all $`u \in \{1, 3, 5, 7\}`$, and $`\Phi_{q_t}(e, \varepsilon e) = a_{q_t}`$ for both classes $`e`$ at $`q_t`$. The three constants $`a_{q_t}`$ are separate: the isogeny moves the three coordinates at once, but each $`\Phi_{q_t}(D, D^*)`$ is a function of the classes at $`q_t`$ only.

**Step 3: affine.** From Step 1, $`f(5u) + f(u) = a_2`$ for every $`u`$, so $`f(1) + f(5) = f(3) + f(7)`$, and a function on $`\{1, 3, 5, 7\} \cong (\mathbb Z/2)^2`$ with this property is affine. $`g_t`$ is on two points, with $`g_t(\varepsilon e) + g_t(e) = a_{q_t}`$. Multiplying $`n`$ by 5 mod 8 flips $`x_2`$ and fixes $`x_1`$. Hence $`M_c(i, j) = A + b_1 x_1 + a_2 x_2 + \sum_t a_{q_t} x_{2+t}`$. Replacing $`\alpha`$ by $`\alpha u`$, $`u \in \langle -1, 2, q_1^*, q_2^*, q_3^* \rangle`$, adds $`\psi_K \cup \psi_u`$ to $`M^*`$ and $`(-d, u)_v`$ to $`a_v`$: the characters $`x_2, x_3, x_4, x_5`$ for $`u = 2, q_1^*, q_2^*, q_3^*`$, nothing for $`-1`$ except $`b_1`$. Moving the linear part into $`N_p`$ gives the form with $`M = M(1)`$, since $`x(n) = x(1) + \sum_{p \mid n} (x(p) + x(1))`$ for each coordinate. $`\square`$

## Proof of Proposition C

The proof of Proposition C of (259) is local at one prime $`q = q_t`$ and uses nothing else: it applies to each $`t`$ separately. Let $`\mathfrak q_1, \mathfrak q_2`$ be the primes of $`L`$ over $`q`$ of degrees 1, 2, and $`\mathfrak Q`$ a prime of $`F_\xi`$ over $`\mathfrak q_1`$. By Step 3 of (261), a class of $`G_T`$ is zero at $`q`$ or equal to $`\lambda`$ there, with $`\mathrm{ord}_{\mathfrak q_2}`$ odd. The primes of $`F_\xi`$ over $`\mathfrak q_1`$ have one parity of $`v(\alpha)`$, as their sum is that of $`N(\alpha) \equiv \xi'`$ at $`\mathfrak q_1`$, which is even by H3. Take representatives of $`G_{\mathbb Q}/G_L`$ adapted to $`q`$, as in Step 8 (e) of [inert-256.md](inert-256.md): $`\tilde\varphi`$ a Frobenius, $`t`$ tame inertia, $`s_1`$ in the fixed coset, $`s_2`$ in a swapped one, $`s_3 = \tilde\varphi s_2`$. A class zero at $`q`$ is 0 on $`G_q`$ as a cochain, and a class equal to $`\lambda`$ is given by characters $`y_1`$ of $`G_q`$ and $`y_2`$ of $`G_{L_{\mathfrak q_2}}`$.

- Cases A ($`\xi`$ zero at $`q`$) and B1 ($`\xi'`$ zero, $`\xi`$ not). $`c^* \cup \xi'|_{G_q} = 0`$ and $`db|_{G_q} = 0`$, so $`M^*_q = \psi_K \cup b_q`$ with $`b_q`$ a character, and $`a_q = b_q(t) = \sum_j b'_L(s_j^{-1} t s_j)`$. At $`j = 1`$ this is $`b'_L(t_1) = [v_{\mathfrak Q}(\alpha) \text{ odd}]`$. At $`\mathfrak q_2`$ one of $`y_1, y_2`$ vanishes, so $`b'_L = b_L`$ is a character there and $`j = 2, 3`$ cancel.
- Case B2 (both nonzero at $`q`$). $`b'_L(t_2^2) = (y_1 \cup y_2)(t_2, t_2) = 1`$, so $`t`$ has order 4 on $`\sqrt\alpha`$ and the cancellation fails. The cochains on $`G_q`$ are inflated from $`\mathrm{Gal}(K'/\mathbb Q_q)`$, a quotient of $`\Gamma = \langle \varphi, t \mid t^4, \varphi^8, \varphi t \varphi^{-1} = t^q \rangle`$ of order 32. The invariant of $`M^*_q`$ is the value $`\epsilon`$ of the relation word in the central extension it defines. `tame_check` of [inert_259_kappa.py](../laws/inert_259_kappa.py), run again by `--tame`, solves $`db'_L = y_1 \cup y_2`$ on $`\Gamma`$ and on $`\langle \varphi^2, t \rangle`$ for all $`b'_L`$, forms $`b = \mathrm{Cor}\, b'_L`$ and checks $`db = \xi \cup \xi'`$, $`dM^* = 0`$, and that $`\epsilon = b'_1(t) + \tau`$ for $`q \bmod 8 = 1, 3, 5, 7`$ and both values of $`u`$ in all three cases: 24 runs. This part is a finite computation.

So $`a_q = [v_{\mathfrak Q}(\alpha) \text{ odd}] + \tau`$. $`\square`$

**Local formula at 2.** Proved in [inert-local2.md](inert-local2.md). If $`\xi`$ is a square in $`L_w`$, $`w \mid 2`$, then $`b_2 = a_2 = [(-d, \alpha)_{\mathfrak P} = -1] = [v_{\mathfrak P}(\alpha) \text{ odd}]`$ at either prime $`\mathfrak P \mid 2`$ of $`F_\xi`$. A basis of the plane with $`\xi`$ trivial at 2 exists for every entry: $`G_T`$ maps to a line in $`H^1(\mathbb Q_2, V)`$, so the kernel on a plane is nonzero. The script uses such a basis wherever the norm equation has a solution. Its comparison of $`b_2`$ with the Hilbert symbol is weak: at the $`\alpha`$ it takes, $`v_{\mathfrak P}(\alpha)`$ is even and $`b_2 = 0`$ at every entry. [inert_local2.py](../laws/inert_local2.py) repeats it with $`2\alpha`$ and, at $`k = 1`$, with all solutions $`\alpha`$. For a basis of any type at 2 with an $`\alpha`$, $`b_2 = [(\alpha, z_0)_{F_w} = -1]`$ with $`N(z_0) = -d`$ (part 6 of [inert-local2.md](inert-local2.md)).

## Proof of the law, and of the corollary

**Law (262).** By Theorem A, $`s(D) = \mathrm{rank}(M_c + \sum_{p \mid n} N_p)`$. By Theorem B and Proposition C, $`M_c(i, j) = A + b_1 x_1 + a_2 x_2 + \sum_t a_{q_t} x_{2+t}`$, with $`a_{q_t}`$ from the valuations of $`\alpha`$. The matrices $`M_c`$ at $`x = 0, e_1, e_2`$ are data: one value of $`s`$ in the class, for $`r = 2`$; the unique alternating matrix with the rank law at all twists of the class, for $`r = 4`$ (6 entries, 64 candidates). $`\square`$

**Corollary.** Let $`E' = E^{(-m)}`$.

1. $`s = r`$: the pairing on $`G_T = \mathrm{Sel}_2(E')`$ is nondegenerate. The classes of points lie in its kernel, so $`E'(\mathbb Q)/2 = 0`$, and with $`E'(\mathbb Q)[2] = 0`$ the rank is 0. Then $`Ш[2] = \mathrm{Sel}_2 \cong (\mathbb Z/2)^r`$, and $`2Ш[4]`$ lies in the kernel, as $`\langle 2y, z \rangle = \langle y, 2z \rangle = 0`$ for $`z \in Ш[2]`$, so $`Ш[4] = Ш[2]`$ and $`Ш[2^\infty] = Ш[2]`$. So $`\mathrm{Sel}_{2^\infty}(E')`$ is finite, and BT, Theorem 1.1, with $`p = 2`$ and $`E'`$ over $`\mathbb Q`$, gives $`L(E', 1) \ne 0`$.
2. $`L(E', 1) \ne 0`$ (either case). By BF, Corollary 2 (every CM curve over $`\mathbb Q`$ with $`L \ne 0`$; its period $`\Omega(E^+)`$ is not defined in BF for $`F^+ = \mathbb Q`$ and is read as the real period of the minimal model, as in (254), which PARI's integral quotient $`L/\mathrm{bsd}`$ at every twist of the check supports), $`E'(\mathbb Q)`$ and $`Ш(E')`$ are finite and $`L(E', 1)/\Omega(E') = \#Ш \prod_p c_p / \#E'(\mathbb Q)^2`$. By Step 10 of (261), whose steps 1 to 4 do not use $`\mathrm{Sel}_2 = 0`$: no torsion (254, Step 2) and $`c_{q_t} = 2`$, $`c_p = 1`$ at $`p \mid n`$ (254, Step 3), proved; $`R = 1`$, $`c_2 = 1`$, $`c_d = 2`$ (254, Step 4), checked by PARI in every class of $`-m`$ at 2 and at $`d`$, not proved. So $`\sqrt{dm}\, L/\Omega = 2^{k+1} \#Ш = 16 \#Ш`$ and $`v_2 = 4 + v_2(\#Ш)`$.
3. For $`s = r`$, $`Ш[2^\infty] \cong (\mathbb Z/2)^r`$ gives $`v_2(\#Ш) = r`$.
4. For $`s \lt r`$ and $`L \ne 0`$: $`E'(\mathbb Q)`$ and $`Ш`$ are finite, by BF, Corollary 2. $`\mathrm{Sel}_2 = Ш[2]`$ has dimension $`r`$. The pairing on the finite $`Ш`$ is alternating and nondegenerate (PS, Introduction), so the kernel of its restriction to $`Ш[2]`$ is $`Ш[2] \cap 2Ш = 2Ш[4]`$, and $`s = r - \#\{i : e_i \ge 2\}`$ for $`Ш[2^\infty] \cong \bigoplus_{i=1}^r \mathbb Z/2^{e_i}`$. So $`s`$ summands have $`e_i = 1`$ and $`r - s`$ have $`e_i \ge 2`$, and $`v_2(\#Ш) = \sum e_i \ge s + 2(r - s) = 2r - s`$. $`\square`$

## Every $`k`$

**Theorem ($`k`$).** Let $`k \ge 1`$, $`T`$ a set of $`k`$ primes inert in $`K`$, $`\epsilon = -1`$, $`s = (-1)^{k+1}`$, $`a = a_s`$, $`G_T = \mathrm{Sel}_2(E^{(D)})`$ of (261), and $`r = \dim G_T \ge 2`$. The classes are $`(n \bmod 8, (-n/q_1), \dots, (-n/q_k))`$, and $`2^{k+2}`$ classes, with coordinates $`x \in \mathbb F_2^{2+k}`$. As H6 holds at every set ([inert-h6.md](inert-h6.md)), Theorems A and B and Proposition C hold with $`\Phi_2, \Phi_{q_1}, \dots, \Phi_{q_k}`$, $`M_c(i, j) = A + b_1 x_1 + a_2 x_2 + \sum_{t=1}^k a_{q_t} x_{2+t}`$ and $`a_{q_t} = [v_{\mathfrak Q}(\alpha) \text{ odd}] + \tau_t`$. So $`3`$ base matrices fix all $`2^{k+2}`$ classes, at every $`k`$.

*Proof.* H1, H2 do not involve $`T`$. H3 holds for each $`q_t`$. H4: $`n \mapsto -dn`$ adds $`(0, 1, 1, \dots, 1)`$. Lemma 1 holds for every $`S'`$. At $`d`$, $`(D/d) = s`$ is the same for all $`D`$ of the family, so $`\psi_d = 0`$ in Step 1, whichever the parity of $`k`$. Step 1 of Theorem B has one term $`\Phi_{q_t}`$ for each $`t`$, and its vanishing condition at $`q_t`$ is H3. Steps 2 and 3 and Proposition C are local at $`2`$ or at one $`q_t`$. $`\square`$

The corollary has the same proof for every $`k`$: Step 10 of (261) gives $`2^{k+1}`$, so $`v_2 = k + 1 + r`$ where $`s = r`$ and $`v_2 \ge k + 1 + 2r - s`$ or $`L = 0`$ elsewhere. This is checked at 7 twists for $`k = 4`$ (below).

What this does not prove: the constants $`A, b_1`$, and the law for $`r = 0`$ (nothing to prove). The step $`D \mapsto D^*`$ uses that $`d`$ is prime and $`d \equiv 3 \pmod 8`$.

## The data

Sets of three primes inert in $`K`$. At each $`d`$: all sets with every $`q_t \le 60`$ and $`r \ge 2`$ (204 sets, all with $`r = 2`$), and the three sets of least product with $`r = 4`$ among the primes up to 400 (15 sets; $`r = 4`$ needs $`v = 0`$ and $`C = 0`$). Family: $`n \le 8000`$ at $`r = 2`$ and $`n \le 16000`$ at $`r = 4`$, so $`m \le 3.9 \cdot 10^{10}`$. The first table lists the sets by $`d`$ and $`r`$: for $`r = 2`$, those with $`v = 0`$ and those with $`v = 1`$ by $`w`$.

| $`d`$ | sets $`r=2`$: $`v=0`$ / $`v=1`$ ($`w=1,2,3`$) | sets $`r=4`$ | twists | $`n`$ bound | least twists per class | $`s`$ at $`r=2`$: 0 / 2 | $`s`$ at $`r=4`$: 0 / 2 / 4 | `ellrank(F)` fallbacks | law failures |
|---|---|---|---|---|---|---|---|---|---|
| 11 | 17: 4 / 13 (6, 6, 1) | 3 | 14,986 | 8000, 16000 | 10 | 5,573 / 5,630 | 59 / 2,074 / 1,650 | 0 | 0 |
| 19 | 26: 1 / 25 (5, 16, 4) | 3 | 18,932 | 8000, 16000 | 9 | 7,709 / 7,761 | 52 / 1,861 / 1,549 | 0 | 0 |
| 43 | 10: 0 / 10 (4, 4, 2) | 3 | 8,083 | 8000, 16000 | 8 | 2,498 / 2,672 | 48 / 1,570 / 1,295 | 0 | 0 |
| 67 | 42: 0 / 42 (0, 22, 20) | 3 | 22,344 | 8000, 16000 | 7 | 9,915 / 9,741 | 45 / 1,498 / 1,145 | 0 | 0 |
| 163 | 109: 1 / 108 (18, 50, 40) | 3 | 44,346 | 8000, 16000 | 4 | 21,122 / 21,061 | 27 / 1,175 / 961 | 0 | 0 |

At all 219 sets: $`r_2 + s = r`$ at every twist (108,691 twists); every one of the 32 classes has at least 4 twists; each class has exactly one $`M_c`$ with the rank law at all its twists; every entry is separable and affine in $`x`$; the law of Theorem B holds at every twist, failures 0; H6 holds at every entry (an $`\alpha`$ with the properties of the `alpha` step was found at each, and a second solution gives the same law). At $`r = 2`$, $`s = 0`$ and $`s = 2`$ occur at 46,817 and 46,865 twists. At $`r = 4`$, $`s = 0, 2, 4`$ occur at 1.5%, 54.5%, 44.0% of 15,009 twists (a random alternating $`4 \times 4`$ matrix over $`\mathbb F_2`$ has rank 0, 2, 4 with probability 1.6%, 54.7%, 43.8%, as in (259)).

The constants of Proposition C, by case at each prime $`q_t`$ of each entry (882 constants), with the number at which each mutant of the `val` step differs from the fitted value:

| $`d`$ | constants | A split / inert | B1 split / inert | B2 split / inert | no $`\tau`$ fails at | degree-2 parity fails at | $`b_2`$ = Hilbert | sets with $`r=2`$ and B2 forced | rule $`w \ge 2`$ wrong at |
|---|---|---|---|---|---|---|---|---|---|
| 11 | 105 | 44 / 0 | 12 / 17 | 9 / 23 | 23 | 34 | 35 of 35 | 1 of 17 | 6 |
| 19 | 132 | 60 / 0 | 7 / 34 | 6 / 25 | 25 | 52 | 44 of 44 | 4 of 26 | 16 |
| 43 | 84 | 36 / 0 | 15 / 9 | 10 / 14 | 14 | 28 | 28 of 28 | 2 of 10 | 4 |
| 67 | 180 | 75 / 0 | 31 / 19 | 31 / 24 | 24 | 87 | 60 of 60 | 20 of 42 | 22 |
| 163 | 381 | 135 / 0 | 66 / 53 | 68 / 59 | 59 | 164 | 127 of 127 | 40 of 109 | 50 |

At every set the three base matrices predict the other 29 classes and the law holds at their 98,452 twists (failures 0), and flipping one base matrix breaks it. $`b_2`$ equals the Hilbert symbol at all 294 entries, with the value 0 at each (see the local formula at 2). The B2 constants of the table come mostly from the script's preference for a basis with $`\xi`$ trivial at 2, which is often not free; "B2 forced" counts the sets with no free basis. At every set with $`r = 2`$, $`v = 1`$, a free basis exists exactly where $`w \le 2`$: the least number of primes of case B2 is 1 at the 67 sets with $`w = 3`$ (1, 4, 2, 20, 40 at $`d = 11, 19, 43, 67, 163`$; the column "B2 forced") and 0 at the other 137, so the rule $`w \ge 2`$ is wrong at the sets with $`w = 2`$.

| Step | Control | Fails |
|---|---|---|
| `hyp` | the six changed inputs | each, at all 219 sets |
| `group` | $`Ш^1`$ test without the places of $`T`$ and $`\infty`$ | finds classes, at all 219 sets |
| `data` | $`r + 2`$ for $`r`$ | at every twist |
| `alpha` | $`\alpha p`$, $`p \notin S`$ | not of even valuation, at all 219 sets |
| `fit` | one data bit flipped; $`M`$ flipped; $`N_p`$ dropped; one class value flipped; $`f(1)`$ flipped | each, at all 219 sets |
| `val` | $`\tau`$ dropped; the parity at the primes of degree 2; one base matrix flipped | at 145 and 365 of the 882 constants; at all 219 sets |
| `case` | the rule $`w \ge 2`$ | at the sets of the last column above |
| `tame` | $`\omega`$ dropped; $`\varphi`$ trivial on $`V`$; $`t^{-1}`$ for $`t^{-q}`$ | change the result or break the cocycle in 6, 4, 12 of 24 runs |

`ellrank([ellrankinit(E), F])` replaced by `ellrank(F)` after a PARI error at no twist of the 108,691: 0 fallbacks. The twists are in the output file, with one line per set.

### The central value

At the twists with $`m \le 2.8 \cdot 10^6/d`$ of the sets above, from PARI's `ellL1`, `ellbsd` and the local terms of the minimal model. $`E'(\mathbb Q)`$ has no torsion at any of them. Where $`s = r`$: $`L \ne 0`$, $`L/\mathrm{bsd}`$ is an integer, equal to $`2^r`$ times an odd number, $`\sqrt{dm}\, L/\Omega = 16\, L/\mathrm{bsd}`$ and $`v_2 = 4 + r`$. Where $`s \lt r`$ and $`L \ne 0`$: $`v_2 \ge 4 + 2r - s`$, with equality at most of them.

| $`d`$ | twists | $`s=r`$: exact $`v_2 = k+1+r`$ | control $`k+1`$ fails | $`s \lt r`$, $`L \ne 0`$: $`\ge`$ holds | equality | control $`k+1+r`$ fails | $`s \lt r`$, $`L = 0`$ |
|---|---|---|---|---|---|---|---|
| 11 | 66 | 35 | 35 | 15 | 12 | 15 | 16 |
| 19 | 75 | 41 | 41 | 22 | 15 | 22 | 12 |
| 43 | 87 | 41 | 41 | 28 | 20 | 28 | 18 |
| 67 | 97 | 40 | 40 | 37 | 26 | 37 | 20 |
| 163 | 83 | 36 | 36 | 39 | 23 | 39 | 8 |

The control $`v_2 = 4`$ (no factor $`Ш`$) fails at every twist of $`s = r`$, and the control $`v_2 = 4 + r`$ fails at every twist with $`s \lt r`$ and $`L \ne 0`$.

## Every $`k`$: the check at $`k = 4`$

At $`k = 4`$, $`\epsilon = -1`$ gives $`s = -1`$: $`a = 0`$ at $`d = 11, 19, 67`$ and $`a = 2`$ at $`d = 43, 163`$, and there are $`2^6 = 64`$ classes. The script runs unchanged with `--k 4`. At each $`d`$, a random sample of five sets of inert $`q \le 60`$ with $`r \ge 2`$ (fewer where fewer exist) and the two sets with $`r = 4`$ of least product with $`q \le 400`$; $`n \le 32000`$, $`m \le 5.6 \cdot 10^{11}`$. The columns $`v`$ are $`v = 0`$ at $`d = 11, 19, 67`$ for both $`r`$, and $`v = 2`$ ($`r = 2`$), $`v = 1`$ ($`r = 4`$) at $`d = 43, 163`$.

| $`d`$ | sets $`r=2`$ | sets $`r=4`$ | twists | $`n`$ bound | least twists per class | $`s`$ at $`r=2`$: 0 / 2 | $`s`$ at $`r=4`$: 0 / 2 / 4 | `ellrank(F)` fallbacks | law failures |
|---|---|---|---|---|---|---|---|---|---|
| 11 | 5 | 2 | 16,702 | 32000 | 22 | 5,958 / 5,972 | 77 / 2,575 / 2,120 | 0 | 0 |
| 19 | 5 | 2 | 15,358 | 32000 | 18 | 5,514 / 5,456 | 64 / 2,407 / 1,917 | 0 | 0 |
| 43 | 4 | 2 | 11,112 | 32000 | 15 | 3,733 / 3,675 | 55 / 1,987 / 1,662 | 0 | 0 |
| 67 | 5 | 2 | 11,998 | 32000 | 12 | 4,227 / 4,343 | 58 / 1,848 / 1,522 | 0 | 0 |
| 163 | 4 | 3 | 9,583 | 32000 | 12 | 2,799 / 2,677 | 75 / 2,218 / 1,814 | 0 | 0 |

All 34 sets pass every step: one $`M_c`$ per class (64 classes, at least 12 twists each), separable and affine in the six coordinates, the law at 64,753 twists with failures 0, 0 fallbacks, and the three base matrices predict the other 61 classes (61,602 twists, failures 0). Constants (356):

| $`d`$ | constants | A split / inert | B1 split / inert | B2 split / inert | no $`\tau`$ fails at | degree-2 parity fails at | $`b_2`$ = Hilbert | sets with $`r=2`$ and B2 forced | rule $`w \ge 2`$ wrong at |
|---|---|---|---|---|---|---|---|---|---|
| 11 | 68 | 34 / 0 | 17 / 5 | 2 / 10 | 10 | 19 | 17 of 17 | 3 of 5 | 3 |
| 19 | 68 | 28 / 0 | 10 / 15 | 2 / 13 | 13 | 19 | 17 of 17 | 3 of 5 | 3 |
| 43 | 64 | 24 / 0 | 12 / 11 | 7 / 10 | 10 | 21 | 16 of 16 | 2 of 4 | 2 |
| 67 | 68 | 34 / 0 | 10 / 7 | 7 / 10 | 10 | 23 | 17 of 17 | 4 of 5 | 4 |
| 163 | 88 | 44 / 0 | 8 / 13 | 7 / 16 | 16 | 31 | 22 of 22 | 2 of 4 | 2 |

The counts of the two mutants depend on $`\alpha`$, so on the basis of $`F_\xi(S, 2)`$ that `bnfinit` returns, which can differ between machines: a rerun gave 24 for 23 at $`d = 67`$. Every other number of the output was reproduced.

B2 is forced (no free basis) at 14 of the 23 sets with $`r = 2`$. $`a_q = [v_{\mathfrak Q}(\alpha) \text{ odd}] + \tau`$ and the local formula at 2 hold at all 356 and 89 entries. The corollary was checked at 7 twists ($`m \le 2.8 \cdot 10^6/d`$ leaves few at $`k = 4`$): $`v_2 = 5 + r`$ at the 4 twists with $`s = r`$ and $`v_2 \ge 5 + 2r - s`$ at the 2 with $`s \lt r`$ and $`L \ne 0`$, $`L = 0`$ at 1.

## The check

[inert_262.py](../laws/inert_262.py), output [inert_262.txt](../results/inert_262.txt), run as `uv run --with numpy --with sympy --with cypari2 python laws/inert_262.py [--d ...] [--k 3] [--Q 60] [--r4 N] [--nmax 8000] [--nmax4 16000] [--bsd] [--tame] [--sample N] [--skip N] [--limit N] [--workers 3]`. Each block of the output file is headed by its command. Each step has a control, a mutant that must fail.

| step | what it checks | control (fails) |
|---|---|---|
| `hyp` | H1 to H4 at each set | a cubic with a root in $`\mathbb Q_2`$; a cubic with three real roots; $`d = 7`$; $`q`$ split in $`K`$; a class of odd valuation at $`\mathfrak q_1`$; $`n \mapsto dn`$ for $`n \mapsto -dn`$ |
| `group` | $`G_T`$ from the Engine of (261) at $`s = 1`$; $`r`$, $`v`$, $`w`$; $`Ш^1_S(V) = Ш^1_S(\mathbb Z/2) = 0`$ at each $`T`$ and at $`S_0 = \{2, d\}`$ | the same test without the places of $`T`$ and $`\infty`$ finds classes |
| `data` | `ellrank` at every twist with $`n \le`$ bound; $`r_2 + s = r`$ at all; `ellrank(F)` after a PARI error, counted | $`r + 2`$ in place of $`r`$ |
| `alpha` | each entry: a basis $`(\xi, \xi')`$ and $`\alpha`$, by linear algebra over $`\mathbb F_2`$ on the classes of norms in $`L(S, 2)`$; $`N(\alpha) \equiv \xi'`$ by `nffactor`; $`v_{\mathfrak P}(\alpha)`$ even outside $`S`$; symbols by `nfislocalpower` | $`\alpha p`$ for a prime $`p \notin S`$; a second solution of the norm equation gives the same law with symbols that differ by a function of $`x(p) + x(1)`$ |
| `fit` | one $`M_c`$ per class; separable $`f + g_1 + g_2 + g_3`$ (claim 1); affine (claim 2); the law with $`M`$ and $`N'_p`$ at every twist | one data bit flipped; $`M`$ flipped; $`N_p`$ dropped; one class value flipped; $`f(1)`$ flipped |
| `val` | Proposition C: $`a_{q_t} = [v_{\mathfrak Q}(\alpha) \text{ odd}] + \tau`$ equals the fitted $`b_{2+t}`$; the three base matrices predict all 32 classes and the law holds at the twists of the other 29; $`b_2`$ against the Hilbert symbol where $`\xi`$ is trivial at 2; $`\ell_q`$ ramified | $`\tau`$ dropped; the parity at the primes of degree 2; one base matrix flipped |
| `case` | the least number of primes of case B2 over the bases of the plane is 1 exactly where $`v = 1`$, $`w = 3`$ ($`r = 2`$) | the rule $`w \ge 2`$ |
| `tame` | the 24 runs of the case B2 computation of Proposition C | $`\omega`$ dropped; $`\varphi`$ trivial on $`V`$; $`t^{-1}`$ for $`t^{-q}`$ |
| `bsd` | the corollary against PARI's $`L`$, `ellbsd` and the local terms | $`k + 1`$ in place of $`k + 1 + r`$; $`k + 1 + r`$ at $`s \lt r`$ |

`ellrank([ellrankinit(E), F])` is called first and `ellrank(F)` after a PARI error ([bug 2738](https://pari.math.u-bordeaux.fr/cgi-bin/bugreport.cgi?bug=2738)); no twist is skipped.

## What the proof rests on

- The Weil pairing definition of the Cassels–Tate pairing (PS, §12.2, with Proposition 34), its alternation (Cassels, recalled in the Introduction of PS), Poitou–Tate duality and Hilbert reciprocity. Theorems A and B and Lemmas 1 and 2 are proved from these, from H1 to H4 (proved above for every set) and from H6 (a finite check at each entry).
- Steps 3 to 5 of [inert-255.md](inert-255.md) for each entry (read there; the transfer identity on $`\Gamma_0`$ was not redone), Steps 1 to 3 of [inert-261.md](inert-261.md) for $`G_T`$ and the lines at $`q_t`$, and Step 8 (e) of [inert-256.md](inert-256.md) for the tame representatives.
- Proposition C: cases A and B1 are proved on the page; case B2 is the finite computation `tame_check`, run by `--tame` (24 runs).
- The corollary: BT, Theorem 1.1; BF, Corollary 2, for the finiteness of $`E'(\mathbb Q)`$ and $`Ш`$; BF, Corollary 2, and the local terms, as in Step 10 of [inert-261.md](inert-261.md); the structure of $`Ш[2^\infty]`$ from the alternating nondegenerate pairing (PS, Introduction).
- Data: the class group and units of $`L`$ (certified, in (261)); the class group and units of the fields $`F_\xi`$ by `bnfinit` without certification, used only to produce $`\alpha`$, which the script then checks without them (`nffactor` for $`N(\alpha)`$, `idealfactor` for the valuations); `ellrank`; the matrices $`M_c`$ at the three base classes ($`A`$, $`b_1`$, and $`b_2`$ where $`\xi`$ is not trivial at 2), each fixed by `ellrank`'s $`s`$ in its class, or, where the plane holds $`\xi_E`$, by the local symbols of [inert-base.md](inert-base.md); the local formula at 2 (proved in [inert-local2.md](inert-local2.md); tested there at every entry).
- H6 at every set: [inert-h6.md](inert-h6.md), from the Hilbert symbols of $`\xi, \xi'`$ and the trivial class group of $`L`$.
- Lean: Step 3 of Theorem B, the three base classes of Proposition C and the shift $`(0, 1, \dots, 1)`$ at every $`k`$, from the identity of Step 1, the constants of Step 2 and the base matrices as hypotheses, in [Inert262Affine.lean](../lean/ThetaLaws/Ternary/Inert262Affine.lean); Lemma 2, part 2, at $`k = 3`$ in [Inert262Lemma2.lean](../lean/ThetaLaws/Ternary/Inert262Lemma2.lean) and, as a family of $`k - 1`$ vectors with disjoint supports, for every $`k`$ in [Inert262Lemma2Gen.lean](../lean/ThetaLaws/Ternary/Inert262Lemma2Gen.lean). The bordered matrix behind $`r`$ is in [Inert261Gen.lean](../lean/ThetaLaws/Ternary/Inert261Gen.lean).
- Lemma 2, part 2, as a basis, for every $`k`$: nonzero vectors with pairwise disjoint supports are linearly independent, $`\varphi^\perp`$ has $`2^{k-1}`$ elements for $`\varphi \ne 0`$, so the $`k - 1`$ vectors of the family are a basis of $`\varphi^\perp`$, in [Inert262Lemma2Basis.lean](../lean/ThetaLaws/Ternary/Inert262Lemma2Basis.lean).
- Not done: one base matrix per set ($`A`$ and $`b_1`$ from local data); a closed form for $`\alpha`$ in $`T`$.
