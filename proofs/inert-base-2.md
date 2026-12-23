# Proof: the term at 2 of the base matrix, $`b_1`$ and $`\epsilon \equiv 0`$

Step 5 of [inert-base.md](inert-base.md), where the statement, the notation and the other steps are. Lemma G, Theorems 2 and 3 and Steps 1 to 4 below are those of that page. The finite steps are in [inert_base.py](../laws/inert_base.py), output in [inert_base.txt](../results/inert_base.txt).

## The term at 2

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

## Lean

[InertBaseEps.lean](../lean/ThetaLaws/Ternary/InertBaseEps.lean) checks the assembly of Proposition 5 and of Theorem 1 in core Lean. The cochains, cups and $`d`$ are those of [InertBaseG.lean](../lean/ThetaLaws/Ternary/InertBaseG.lean), for every group acting on $`\{0, 1, 2\}`$.

- $`q_\xi(v) = v_0 v_1 + v_0 v_2 + v_1 v_2`$ is $`\tfrac12 \sum_j v_j`$ on the sum-zero vectors, is $`S_3`$-invariant and has polar form $`e`$ there. For a cocycle $`\xi`$ with sum-zero values, $`d(q_\xi \circ \xi) = \xi \cup \xi`$. For sum-zero $`v`$, $`q_\xi(\xi + dv) = q_\xi(\xi) + \beta`$ with $`\beta(g) = e(\xi(g), gv + v) + e(v, gv)`$, which is the $`\beta`$ of Lemma G.
- $`dM'' = 0`$ for $`M'' = \psi \cup b'' + c \cup \xi`$. Under the change of representatives of Lemma G, $`M''`$ moves by the coboundary $`d(c \cup v)`$. Where $`\xi = 0`$ as a cochain, $`M'' = 0`$. Where $`\xi' = \xi`$ and $`\tilde b = b + b''`$ is a character, $`M = M'' + \psi \cup \tilde b`$ and $`\psi \cup \tilde b`$ is a cocycle.
- The sums are mod 2 over a finite list of places, as in [InertBaseSum.lean](../lean/ThetaLaws/Ternary/InertBaseSum.lean). From reciprocity for $`M''`$, the alternation of the pairing, the PS formulas for $`D`$ and $`D_0`$, $`\Phi''_v = 0`$ at $`q`$, $`\infty`$ and $`d`$, and $`\mathrm{inv}_p M''_p = 0`$ at the cell primes (from $`\xi \rvert_{G_p} = 0`$ as a cochain), Lean proves $`\Phi''_2 = 0`$, then $`\Phi_2(D_0, D) = \mathrm{inv}_2(\psi \cup \tilde b)`$, so $`\epsilon(D_0, D) = 0`$ given Step 5(d) of [inert-local2.md](inert-local2.md).
- With $`\Phi_2(c_0, c) = \ell_2(c_0 + c)`$ at every pair of classes, `theorem1` and `theorem1_B2` give $`b_1 = \ell_2(-1)`$ in type B2 with no $`\epsilon`$.
- Hypotheses: reciprocity for $`H^2(\mathbb Q, \mu_2)`$ as a law on local invariants (with locality and additivity), the alternation of the pairing, the PS formula, $`T_v(D) + T_v(D_0) = \mathrm{inv}_v(c \cup \xi)`$ where $`\psi_v = 0`$ (so $`M'' = c \cup \xi`$ there for any $`b''`$), and Steps 5(a), (c), (d) of local2. They hold together on $`\mathbb Z/4 \times \mathbb Z/2`$ with $`\Phi_2 = 1`$. Thirteen mutants fail.
