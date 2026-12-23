## What changes with the third prime

No argument of Theorem A, Theorem B or Proposition C of (259) changes. Each is a sum of terms local at one place: 2, one $`q_t`$, or one $`p \mid D'`$. Nothing in them uses that $`T`$ has two elements. Three inputs change.

1. **H5 is now proved, for every set $`T`$.** In (259) the vanishing of $`Ш^1_S`$ and $`Ш^2_{S'}`$ was a finite check at each pair. Lemma 1 below proves it from the check at $`S_0 = \{2, d\}$ alone: a class trivial at $`q \in T`$ is unramified there.
2. **The sign.** With $`k = 3`$, $`s = +1`$: $`D`$ is a square at $`d`$, $`a = 1`$ and $`G_T`$ is built on the class $`\xi_E`$ of the rational point. At $`v = 1`$, which is the common case, $`G_T`$ has no class unramified everywhere. All its nonzero classes are ramified at some $`q_t`$. In (259), $`s = -1`$ and $`a \in \{0, 2\}`$.
3. **Case B2 of Proposition C is forced.** In case B2 both classes of the basis are nonzero at the same $`q`$, and $`\tau`$ can be 1. For $`k \le 2`$ and $`r = 2`$ a basis of $`G_T`$ exists with no prime of case B2 (Lemma 2). For $`k = 3`$ none exists exactly where $`v = 1`$ and $`w = 3`$, that is where $`P_E \notin 2E(\mathbb F_q)`$ at all three $`q_t`$. The reason: $`\lambda(G_T) = Y = \varphi(\xi_E)^\perp`$, and the three nonzero vectors of $`Y`$ are $`110, 011, 101`$, any two of which overlap. So at such a set every entry needs the finite computation of case B2, in a group of order 32, and the constant $`a_q`$ there is $`[v_{\mathfrak Q}(\alpha) \text{ odd}] + \tau`$ with $`\tau = 1`$ at the prime where the two classes meet and $`F_\xi`$ is inert.

The count changes too: four local terms $`\Phi_2, \Phi_{q_1}, \Phi_{q_2}, \Phi_{q_3}`$, five coordinates, 32 classes, six base matrices in Theorem B and three in Proposition C. The shift of the isogeny is $`(0, 1, 1, 1, 1)`$, which moves all three $`q`$-coordinates at once. The constants $`a_{q_1}, a_{q_2}, a_{q_3}`$ stay separate because $`\Phi_v(D, D^*)`$ is local at $`v`$ (Step 2 below), as for two primes.

## Hypotheses

**H1** (as in (259)). The cubic of $`L`$ has no root in $`\mathbb Q_2`$, so $`V^{G_2} = 0`$ and $`H^2(\mathbb Q_2, V) = 0`$. $`L`$ has one real place, so $`H^2(\mathbb R, V) = 0`$. For a cell prime $`p`$, $`V^{G_p} = 0`$ and $`H^i(\mathbb Q_p, V) = 0`$.

**H2.** $`d \equiv 3 \pmod 8`$: $`d = 11, 19, 43, 67, 163`$. $`V`$ is a line over $`\mathbb F_4 = \mathcal O_K/2`$ and $`-d \equiv 5 \pmod 8`$.

**H3.** $`(-d/q_t) = -1`$, so every class of $`H^1(G_S, V)`$ has even valuation at the prime of degree 1 of $`L`$ over $`q_t`$: the norm of a class is a square, and $`v_q(N x) = v_{\mathfrak q_1}(x) + 2 v_{\mathfrak q_2}(x)`$.

**H4.** $`n \mapsto -dn`$ adds $`(0, 1, 1, 1, 1)`$ to $`x`$. Indeed $`-d \equiv 1 \pmod 4`$ and $`-d \equiv 5 \pmod 8`$, so $`x_1`$ is fixed and $`x_2`$ flips. $`(dn/q_t) = (-d/q_t)(-n/q_t) = -(-n/q_t)`$.

**Lemma 1 (H5).** For every finite set $`S' \supset \{2, d\}`$ of primes, $`Ш^1_{S'}(V) = Ш^1_{S'}(\mathbb Z/2) = 0`$, and so $`Ш^2_{S'}(V) = Ш^2_{S'}(\mathbb Z/2) = 0`$.

*Proof.* $`V`$ is unramified outside $`\{2, d\}`$. Let $`x \in Ш^1_{S'}(V)`$ and $`q \in S' \setminus \{2, d\}`$. $`x|_{G_q}`$ is a coboundary $`g \mapsto (g - 1) z`$, and inertia acts trivially on $`V`$, so $`x`$ is trivial on inertia at $`q`$: $`x`$ is unramified at $`q`$. So $`x`$ comes from $`H^1(G_{S_0}, V)`$, $`S_0 = \{2, d\}`$, and is trivial at $`2, d, \infty`$. The script finds that no nonzero class of $`H^1(G_{S_0}, V)`$ is, at all five $`d`$ (Step 1 of (255) at 43 and 163). The same argument with the quadratic characters gives $`Ш^1_{S'}(\mathbb Z/2) = 0`$ from the absence of $`u \ne 1`$ in $`\langle -1, 2, d \rangle`$ with $`\mathbb Q(\sqrt u)`$ split at $`2, d, \infty`$. Poitou–Tate duality gives $`Ш^2_{S'}(V) \cong Ш^1_{S'}(V^\vee)^\vee`$ with $`V^\vee \cong V`$ by the Weil pairing, and $`Ш^2_{S'}(\mathbb Z/2) \cong Ш^1_{S'}(\mu_2)^\vee`$. $`\square`$

The script also checks the statement at each set $`T`$ with the places of $`T`$ included, and that the same test without the places of $`T`$ and $`\infty`$ finds classes.

**Lemma 2 (case B2).** Let $`r = 2`$. Call a basis $`(\xi, \xi')`$ of $`G_T`$ *free* if no $`q_t`$ has both $`\xi`$ and $`\xi'`$ nonzero.

1. If $`k \le 2`$ a free basis exists.
2. If $`k = 3`$, a free basis exists exactly where $`v = 0`$ or $`w \le 2`$.

*Proof.* A class of $`G_T`$ is nonzero at $`q_t`$ exactly where $`\lambda_{q_t} = 1`$. At $`v = 0`$, $`\xi_E`$ is zero at every $`q_t`$ and $`(\xi_E, \xi')`$ is free. At $`v = 1`$, $`\lambda`$ is injective onto $`Y`$, and a free basis is a pair of independent vectors of $`Y`$ with disjoint supports. For $`w = 3`$, $`Y = \{110, 011, 101\}`$ has none. For $`w = 2`$, say $`\varphi(\xi_E) = 110`$, $`Y \ni 001, 110`$. For $`w = 1`$, $`\varphi(\xi_E) = 100`$, $`Y \ni 010, 001`$. For $`k \le 2`$, $`\lambda(G_T) \subset \mathbb F_2^k`$ has dimension 0, 1 or 2: if its dimension is less than 2, some nonzero class of $`G_T`$ has $`\lambda = 0`$ and is zero at every $`q_t`$, and pairs with any other class; if it is 2, it is $`\mathbb F_2^2`$ and $`10, 01`$ work. $`\square`$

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
t(D) + t(D_0) = \sum_{p \mid D'} N_p(i, j) + \Phi_2 + \Phi_{q_1} + \Phi_{q_2} + \Phi_{q_3} . \tag{$\star$}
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

**Local formula at 2.** If $`\xi`$ is a square in $`L_w`$ for $`w \mid 2`$, then $`a_2 = [(-d, \alpha_{\mathfrak P})_{L_w} = -1]`$ at a prime $`\mathfrak P \mid 2`$ of $`F_\xi`$ (Step 8 of (256), a local computation that uses only $`\xi|_{G_2} = 0`$). A basis of the plane with $`\xi`$ trivial at 2 exists for every entry: $`G_T \to \lambda_2`$ goes to a line, so its kernel on a plane is nonzero. The script uses such a basis wherever the norm equation has a solution, and compares $`b_2`$ with the Hilbert symbol. This is data, not a proof.

## Proof of the law, and of the corollary

**Law (262).** By Theorem A, $`s(D) = \mathrm{rank}(M_c + \sum_{p \mid n} N_p)`$. By Theorem B and Proposition C, $`M_c(i, j) = A + b_1 x_1 + a_2 x_2 + \sum_t a_{q_t} x_{2+t}`$, with $`a_{q_t}`$ from the valuations of $`\alpha`$. The matrices $`M_c`$ at $`x = 0, e_1, e_2`$ are data: one value of $`s`$ in the class, for $`r = 2`$; the unique alternating matrix with the rank law at all twists of the class, for $`r = 4`$ (6 entries, 64 candidates). $`\square`$

**Corollary.** Let $`E' = E^{(-m)}`$.

1. $`s = r`$: the pairing on $`G_T = \mathrm{Sel}_2(E')`$ is nondegenerate. The classes of points lie in its kernel, so $`E'(\mathbb Q)/2 = 0`$, and with $`E'(\mathbb Q)[2] = 0`$ the rank is 0. Then $`Ш[2] = \mathrm{Sel}_2 \cong (\mathbb Z/2)^r`$, and $`2Ш[4]`$ lies in the kernel, as $`\langle 2y, z \rangle = \langle y, 2z \rangle = 0`$ for $`z \in Ш[2]`$, so $`Ш[4] = Ш[2]`$ and $`Ш[2^\infty] = Ш[2]`$. So $`\mathrm{Sel}_{2^\infty}(E')`$ is finite, and BT, Theorem 1.1, with $`p = 2`$ and $`E'`$ over $`\mathbb Q`$, gives $`L(E', 1) \ne 0`$.
2. $`L(E', 1) \ne 0`$ (either case). By Step 10 of (261), whose steps 1 to 4 do not use $`\mathrm{Sel}_2 = 0`$, with BF, Corollary 2: $`\sqrt{dm}\, L/\Omega = 2^{k+1} \#Ш \cdot 1 = 16 \#Ш`$, the local terms being $`R = 1`$, $`c_2 = 1`$, $`c_d = 2`$, $`c_{q_t} = 2`$, $`c_p = 1`$ at $`p \mid n`$, no torsion. So $`v_2 = 4 + v_2(\#Ш)`$.
3. For $`s = r`$, $`Ш[2^\infty] \cong (\mathbb Z/2)^r`$ gives $`v_2(\#Ш) = r`$.
4. For $`s \lt r`$ and $`L \ne 0`$: $`E'(\mathbb Q)`$ is finite (Coates–Wiles) and $`Ш`$ finite (Rubin), as in [inert-255.md](inert-255.md). $`\mathrm{Sel}_2 = Ш[2]`$ has dimension $`r`$. The pairing on the finite $`Ш`$ is alternating and nondegenerate (PS, Introduction), so the kernel of its restriction to $`Ш[2]`$ is $`Ш[2] \cap 2Ш = 2Ш[4]`$, and $`s = r - \#\{i : e_i \ge 2\}`$ for $`Ш[2^\infty] \cong \bigoplus_{i=1}^r \mathbb Z/2^{e_i}`$. So $`s`$ summands have $`e_i = 1`$ and $`r - s`$ have $`e_i \ge 2`$, and $`v_2(\#Ш) = \sum e_i \ge s + 2(r - s) = 2r - s`$. $`\square`$

## Every $`k`$

**Theorem ($`k`$).** Let $`k \ge 1`$, $`T`$ a set of $`k`$ primes inert in $`K`$, $`\epsilon = -1`$, $`s = (-1)^{k+1}`$, $`a = a_s`$, $`G_T = \mathrm{Sel}_2(E^{(D)})`$ of (261), and $`r = \dim G_T \ge 2`$. The classes are $`(n \bmod 8, (-n/q_1), \dots, (-n/q_k))`$, and $`2^{k+2}`$ classes, with coordinates $`x \in \mathbb F_2^{2+k}`$. If H6 holds at the entries, then Theorems A and B and Proposition C hold with $`\Phi_2, \Phi_{q_1}, \dots, \Phi_{q_k}`$, $`M_c(i, j) = A + b_1 x_1 + a_2 x_2 + \sum_{t=1}^k a_{q_t} x_{2+t}`$ and $`a_{q_t} = [v_{\mathfrak Q}(\alpha) \text{ odd}] + \tau_t`$. So $`3`$ base matrices fix all $`2^{k+2}`$ classes, at every $`k`$.

*Proof.* H1, H2 do not involve $`T`$. H3 holds for each $`q_t`$. H4: $`n \mapsto -dn`$ adds $`(0, 1, 1, \dots, 1)`$. Lemma 1 holds for every $`S'`$. At $`d`$, $`(D/d) = s`$ is the same for all $`D`$ of the family, so $`\psi_d = 0`$ in Step 1, whichever the parity of $`k`$. Step 1 of Theorem B has one term $`\Phi_{q_t}`$ for each $`t`$, and its vanishing condition at $`q_t`$ is H3. Steps 2 and 3 and Proposition C are local at $`2`$ or at one $`q_t`$. $`\square`$

What this does not prove: H6 at a given $`T`$ (the existence of $`\alpha`$), the constants $`A, b_1`$ and $`a_2`$ where $`\xi`$ is not trivial at 2, and the law for $`r = 0`$ (nothing to prove). The step $`D \mapsto D^*`$ uses that $`d`$ is prime and $`d \equiv 3 \pmod 8`$.
