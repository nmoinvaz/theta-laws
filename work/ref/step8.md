## Step 8: why the eight $`\kappa_c`$ agree

Fix a pair $`(d, q)`$ and an admissible $`\alpha`$, with $`\xi = \xi_E`$, $`\xi' = \xi_2`$ and $`b`$ the cochain of Step 5, $`db = \xi \cup \xi'`$. Write $`x(c) = (x_1, x_2, x_3) = ([n \equiv 3 \bmod 4], [n \equiv \pm 3 \bmod 8], [(n/q) = -1])`$ for the class $`c`$ of the eight, and $`q^* = \pm q \equiv 1 \pmod 4`$. $`\xi_E`$ is a square at the prime $`\mathfrak q_1`$ of $`L`$ of degree 1 over $`q`$, so $`F`$ splits there. Let $`\mathfrak Q`$ be a prime of $`F`$ over $`\mathfrak q_1`$. The two have the same parity of $`v_{\mathfrak Q}(\alpha)`$: the valuations add to that of $`N_{F/L}(\alpha) \equiv \xi'`$ at $`\mathfrak q_1`$, which is even, since a class with square norm has even valuation at $`\mathfrak q_1`$ ($`v_q(N x) = v_{\mathfrak q_1}(x) + 2 v_{\mathfrak q_2}(x)`$).

**Theorem K.** At each of the 48 pairs, for every admissible $`\alpha`$:

1. $`\kappa_c(\alpha) = A + b_1 x_1 + b_2 x_2 + b_3 x_3`$ at the eight classes, with $`A = \kappa = [s(q^*) = 2]`$.
2. $`b_3 = [v_{\mathfrak Q}(\alpha) \text{ odd}]`$.
3. For $`u \in \langle -1, 2, q^* \rangle`$, $`\alpha u`$ is admissible, and $`b`$ changes by the coordinates of the character of $`u`$: $`b_1, b_2, b_3`$ for $`u = -1, 2, q^*`$. So $`\alpha^* = \alpha u^*`$ with $`u^* = (-1)^{b_1} 2^{b_2} (q^*)^{b_3}`$ has $`\kappa_c(\alpha^*) = \kappa`$ at all eight classes.
4. $`A, b_1, b_2`$ are the values of $`\kappa_c(\alpha)`$ at $`x = 0, e_1, e_2`$, that is $`(n \bmod 8, (n/q)) = (1, +), (7, +), (5, +)`$. Three base cases fix $`\kappa_c(\alpha)`$ at all eight classes, for every $`\alpha`$.

The proof uses the facts of Step 1 and these four, each checked at the 48 pairs by [inert_256_kappa.py](../laws/inert_256_kappa.py). Let $`V = E[2]`$.

- **H1.** The cubic of $`L`$ has no root in $`\mathbb Q_2`$, so $`V^{G_2} = 0`$, and $`H^2(\mathbb Q_2, V) = 0$ by local duality, $`V`$ being self-dual. $`L`$ has one real place, so complex conjugation $`c`$ is a transposition on $`V`$. Then $`V^c`$ has order 2 and $`H^2(\mathbb R, V) = \hat H^0(\mathbb R, V) = V^c/(1 + c)V = 0`$. (It is not that $`V^{G_\infty} = 0`$: $`E(\mathbb R)[2]`$ has order 2.) At a cell prime $`p`$, $`\mathrm{Frob}_p`$ is a 3-cycle, so $`H^i(\mathbb Q_p, V) = 0`$ for all $`i`$.
- **H2.** $`d \equiv 3 \pmod 8`$. So 2 is inert in $`K`$, $`\mathcal O_K/2 = \mathbb F_4`$, $`V`$ is an $`\mathbb F_4`$-line and $`-d \equiv 5 \pmod 8`$. Let $`\omega = (1 + \sqrt{-d})/2`$, so $`\omega + \bar\omega = 1`$ in $`\mathbb F_4`$.
- **H3.** $`q`$ is inert in $`K`$: $`(-d/q) = -1`$.
- **H4.** $`n \mapsto -dn`$ adds $`(0, 1, 1)`$ to $`x`$: $`-d \equiv 1 \pmod 4`$, $`-d \equiv 5 \pmod 8`$ and $`(-d/q) = -1`$.

**(a) The identity for two classes.** Let $`D_0, D \in \mathcal F_q`$ be in any two classes, $`D' = D/D_0`$, $`\psi`$ its character and $`S' = S \cup \{p \mid D'\}`$. $`D'`$ is a unit at $`q`$ and a square at $`d`$ and $`\infty`$.

- A global cocycle $`\rho_0`$ with $`2\rho_0 = \xi`$ exactly exists for $`E^{(D_0)}`$. Its obstruction, the Bockstein of $`\xi`$ in $`H^2(G_{S_0}, V)`$ with $`S_0 = S \cup \{p \mid D_0\}`$, is zero at every $`v \in S_0`$, as $`\xi_v`$ is the Kummer class of a point. So it lies in $`Ш^2_{S_0}(V) \cong Ш^1_{S_0}(V)^\vee = 0`$, by Step 1 and Poitou–Tate duality as recalled in the proof of Lemma 3.2 of [Mazur and Rubin](https://arxiv.org/abs/0904.3709).
- As in Step 3, $`\rho_0 + c`$ is an exact lift for $`E^{(D)}`$ exactly when $`c \in C^1(G_{S'}, V)`$ has $`dc = \psi \cup \xi`$. The class of $`\psi \cup \xi`$ in $`H^2(\mathbb Q_v, V)`$ is zero at 2, $`\infty`$ and $`p \mid D'`$ by H1, and at $`d`$ as $`\psi_d = 0`$. At $`q`$, $`H^2(\mathbb Q_q, V) \cong \mathbb Z/2`$ is dual to $`V^{G_q} = \{0, e_1\}`$. Write $`H^1(\mathbb Q_q, V) = \{(a, b') : a \equiv N(b')\}`$ with $`a \in \mathbb Q_q^\times/\square`$ and $`b' \in \mathbb Q_{q^2}^\times/\square`$. Then $`v_q(a)`$ is even, and the pairing of $`\psi \cup \xi`$ with $`e_1`$ is $`(D', a)_q = 1`$, as $`D'`$ is a unit. So $`\psi \cup \xi`$ lies in $`Ш^2_{S'}(V) = 0`$ and $`c`$ exists.
- $`M = \psi \cup b + c \cup \xi'`$ is a 2-cocycle on $`G_{S'}`$: $`d(\psi \cup b) = \psi \cup \xi \cup \xi' = d(c) \cup \xi'`$, as $`e`$ is Galois invariant.
- By the Weil pairing definition of Poonen and Stoll (§12.2, equal to the Cassels–Tate pairing by Proposition 34), with $`\rho = \rho_0 + c`$, $`t(D) = \sum_v T_v(D)`$ with $`T_v = \langle \tau_v, \xi' \rangle_v`$, $`\iota(\tau_v) = \rho_v - \delta_4(P_v)`$ and $`\delta_2(P_v) = \xi_v`$. $`\tau_v`$ is fixed up to the local image, which is isotropic and holds $`\xi'`$. $`T_p = 0`$ at $`p \mid DD_0`$ as $`H^1(\mathbb Q_p, V) = 0`$, and at the other places outside $`S`$, where every class is unramified. At $`v = d, \infty`$, $`\psi_v = 0`$ and $`E^{(D)} \cong E^{(D_0)}`$ over $`\mathbb Q_v`$, so with the same $`P_v`$, $`T_v(D) + T_v(D_0) = \langle c_v, \xi' \rangle_v = \mathrm{inv}_v M_v`$. At $`v = 2, q`$ put $`\Phi_v(D_0, D) = T_v(D) + T_v(D_0) + \mathrm{inv}_v M_v`$.
- At $`p \mid D'`$, $`\mathrm{inv}_p M = S(p) = [\mathfrak P_p \text{ inert in } F(\sqrt\alpha)]`$ by Steps 4 and 5, which use only that $`\psi`$ is ramified at $`p`$. Reciprocity for $`M`$ gives

```math
t(D) + t(D_0) = \sum_{p \mid D'} S(p) + \Phi_2(D_0, D) + \Phi_q(D_0, D) .
```

**(b) $`\Phi_v`$ depends on the classes of $`D_0, D`$ at $`v`$ only, and on $`\alpha`$.** Two local choices $`(\rho_{0,v}, c_v)`$ and $`(\rho'_{0,v}, c'_v)`$ for the same modules, both exact, differ by $`\rho'_{0,v} = \rho_{0,v} + \iota(z')`$ and $`c'_v = c_v + z`$ with $`z, z' \in Z^1(G_v, V)`$. Then $`T_v(D_0)`$ changes by $`\langle z', \xi' \rangle_v`$, $`T_v(D)`$ by $`\langle z' + z, \xi' \rangle_v`$ and $`\mathrm{inv}_v M_v`$ by $`\langle z, \xi' \rangle_v`$, so $`\Phi_v`$ does not change. $`E^{(D)}[4]`$ is $`E[4]`$ with the action $`\sigma \cdot_D x = \psi_D(\sigma) \sigma x`$. If $`D`$ and $`\tilde D = D w^2`$ have the same class at $`v`$, these modules over $`G_v`$ are equal, and $`(x, y) \mapsto (w^2 x, w^3 y)`$ is an isomorphism $`E^{(D)} \to E^{(\tilde D)}`$ over $`\mathbb Q_v`$ that induces the identity on them. It commutes with $`2`$, $`\iota`$ and $`e`$. The global $`\xi`$, $`\xi'`$ and $`b`$, and $`\psi_v`$, are the same for two pairs with the same classes at $`v`$. So $`\Phi_v`$ is the same. If the two classes are equal, $`\psi_v = 0`$, $`T_v(D) = T_v(D_0) + \langle c_v, \xi' \rangle_v`$ and $`\Phi_v = 0`$.

By (a) and (b), for $`D_0, D`$ in classes $`c_0, c`$ the primes dividing both $`n`$ and $`n_0`$ cancel, and

```math
\kappa_{c_0}(\alpha) + \kappa_c(\alpha) = \Phi_2(c_{0,2}, c_2) + \Phi_q(c_{0,q}, c_q) .
```

Every class of the eight contains a twist. The cell primes are those with Frobenius a 3-cycle in the $`S_3`$-extension of $`\mathbb Q`$ cut out by $`L`$, whose only quadratic subfield is $`K`$, ramified at $`d \nmid 8q`$. It is linearly disjoint from $`\mathbb Q(\zeta_{8q})`$, so a prime $`n = p`$ of the cell lies in each class mod $`8q`$. Changing one of $`c_2, c_q`$ at a time shows that $`\Phi_2`$ and $`\Phi_q`$ are additive, and $`\kappa_c(\alpha) = f(c_2) + g(c_q) + \mathrm{const}`$.

**(c) The isogeny.** $`\sigma [\sqrt{-d}] \sigma^{-1} = \psi_K(\sigma) [\sqrt{-d}]`$, so $`\varphi : E^{(D)} \to E^{(D^*)}`$, $`D^* = -dD`$, is defined over $`\mathbb Q`$, of odd degree $`d`$. It is the identity on $`V`$, as $`[\sqrt{-d}] = 2\omega - 1`$, and $`\varphi(\sigma \cdot_D x) = \sigma \cdot_{D^*} \varphi(x)`$ on the set $`E[4]`$, as $`\psi_{D^*} = \psi_D \psi_K`$. For $`y \in E[4]`$, $`\varphi(y) = y + (1 + \omega)\, 2y`$. So $`\varphi \rho = \rho + c^*`$ with $`c^* = (1 + \omega)\xi`$ is an exact lift for $`D^*`$, and $`\varphi(P_v)`$ has the class $`\xi_v`$. Then $`T_v(D^*) = T_v(D)`$ for every $`v`$. $`dc^* = \psi_K \cup \xi`$ exactly, as $`G_{\mathbb Q}`$ acts on the $`\mathbb F_4`$-line $`V`$ semilinearly through $`\psi_K`$ and $`\omega + \bar\omega = 1`$. So (a) holds for $`(D, D^*)`$ with $`c = c^*`$ and the same $`b`$; $`D^*`$ need not be in the family. $`M^* = \psi_K \cup b + c^* \cup \xi'`$ does not depend on $`D`$. With $`a_v = \mathrm{inv}_v M^*_v`$, for every $`v \in S`$

```math
\Phi_v(D, D^*) = T_v(D) + T_v(D^*) + \mathrm{inv}_v M^*_v = a_v .
```

By (b) and H2 to H4, $`\Phi_2(u, 5u) = a_2`$ for every class $`u`$ at 2, and $`\Phi_q(e, \varepsilon e) = a_q`$ for both classes $`e`$ at $`q`$. Replacing $`\omega`$ by $`\bar\omega`$ changes $`c^*`$ by $`\xi`$ and $`M^*`$ by $`\xi \cup \xi' = db`$, which does not change its class.

**(d) Affine.** Multiplying $`n`$ by 5 mod 8 flips $`x_2`$ and fixes $`x_1`$, and $`\varepsilon`$ flips $`x_3`$. By (b) and (c), $`f(5u) + f(u) = a_2`$ for the four $`u`$, so $`f(1) + f(5) = f(3) + f(7)`$ and $`f`$ is affine on $`\{1, 3, 5, 7\} \cong (\mathbb Z/2)^2`$. Also $`g(\varepsilon e) + g(e) = a_q`$. So $`\kappa_c(\alpha) = A + b_1 x_1 + b_2 x_2 + b_3 x_3`$ with $`b_2 = a_2`$ and $`b_3 = a_q`$. At $`x = 0`$ the least $`m`$ is $`q^*`$, with $`n = 1`$ and no prime to count, so $`A = [s(q^*) = 2]`$. This is part 1.

**(e) The valuation at $`q`$.** Take representatives of $`G_{\mathbb Q}/G_L`$ adapted to $`q`$: $`\tilde\varphi \in G_q`$ a Frobenius, $`t \in G_q`$ a generator of tame inertia, $`s_1`$ in the coset fixed by $`G_q`$ (that of $`\mathfrak q_1`$), $`s_2`$ in one of the two swapped and $`s_3 = \tilde\varphi s_2`$. Steps 4 and 5 hold for any representatives, and $`b_3`$ is a difference of values of $`\kappa_c(\alpha)`$, so it does not depend on the choice. In $`\xi(g)_j = y(s_j^{-1} g s_{g^{-1}(j)})`$ the arguments of $`y`$, for $`g \in G_q`$, lie in the decomposition groups of the primes of $`L`$ over $`q`$, where $`y`$ is trivial as $`\xi_E`$ is a square at both. So $`\xi|_{G_q} = 0`$ as a cochain, $`c^*|_{G_q} = 0`$, and $`db|_{G_q} = 0`$ makes $`b_q = b|_{G_q}`$ a character with $`M^*_q = \psi_K \cup b_q`$. $`\psi_K|_{G_q}`$ is the unramified nontrivial character, so $`a_q = (\psi_K, b_q)_q = b_q(t)`$. As $`t`$ fixes every coset, $`b_q(t) = \sum_{j=1}^3 b'_L(s_j^{-1} t s_j)`$, with $`b'_L = b_L`$ there, as $`y_1`$ vanishes.

- $`j = 1`$: $`s_1^{-1} t s_1`$ is inertia at a prime of $`F`$ over $`\mathfrak q_1`$, where $`b_L`$ is the Kummer character of $`\alpha`$, which on inertia is $`[v_{\mathfrak Q}(\alpha) \text{ odd}]`$ as $`q`$ is odd.
- $`j = 2, 3`$: $`s_3^{-1} t s_3 = s_2^{-1}(\tilde\varphi^{-1} t \tilde\varphi) s_2`$ and $`\tilde\varphi^{-1} t \tilde\varphi = t^{q^{-1}} w`$ with $`w`$ wild. $`b_L`$ is a character on the decomposition group at $`\mathfrak q_2`$, trivial on $`w`$, and $`q`$ is odd, so the two terms are equal and cancel.

So $`a_q = [v_{\mathfrak Q}(\alpha) \text{ odd}]`$. This is part 2.

**(f) The rest.** For $`u \in \langle -1, 2, q^* \rangle`$, $`N_{F/L}(u) = u^2`$ and $`(u)`$ is supported over 2 and $`q`$, so $`\alpha u`$ is admissible. $`\mathbb F_{p^3}/\mathbb F_p`$ has odd degree, so the symbol of $`u`$ at $`\mathfrak P_p`$ is $`(u/p)`$, and $`\kappa_c`$ changes by $`\sum_{p \mid n} (u/p) = [(u/n) = -1]`$, which is $`x_1, x_2, x_3`$ for $`u = -1, 2, q^*`$. With part 1 this gives $`\kappa_c(\alpha^*) = A`$ at all eight classes, which is part 3. Parts 1 and 2 leave $`A, b_1, b_2`$ unknown, and these are the values at $`x = 0, e_1, e_2`$, which is part 4. $`\square`$

**Local check at 2.** Where $`\xi_E`$ is a square in $`L_w`$, $`w \mid 2`$, the constant $`a_2 = b_2`$ is computed from local cochains. $`G_2`$ is transitive on the three cosets, as the cubic is irreducible over $`\mathbb Q_2`$, so take all $`s_j \in G_2`$. As in (e), $`\xi|_{G_2} = 0`$ and $`c^*|_{G_2} = 0`$, and $`b_2 = b|_{G_2}`$ is a character: the transfer of $`b_L|_{G_{L_w}}`$, which is the Kummer character of $`\alpha_{\mathfrak P} \in F_{\mathfrak P} = L_w`$ at a prime $`\mathfrak P \mid 2`$ of $`F`$. The transfer of a Kummer character is the Kummer character of the norm, so by the projection formula

```math
a_2 = (-d, N_{L_w/\mathbb Q_2}\, \alpha_{\mathfrak P})_{\mathbb Q_2} = (-d, \alpha_{\mathfrak P})_{L_w} .
```

The two primes of $`F`$ over 2 give the same symbol: $`(-d, N_{F/L}\alpha)_{L_w} = (-d, \xi')_{L_w} = (-d, N_{L_w/\mathbb Q_2}\xi')_{\mathbb Q_2} = 1`$. The script computes the symbol with `nfhilbert` at both primes and compares it with the $`b_2`$ of the base cases at all 64 $`\alpha`$, at every pair where $`\xi_E`$ is trivial at 2. The right side is local arithmetic and the left side is the isogeny constant, so this tests (a) to (c) at the place 2. The projection formula for Hilbert symbols is used without a reference. Where $`\xi_E`$ is not trivial at 2, $`c^*|_{G_2} \ne 0`$, $`a_2`$ is not computed, and $`b_2`$ comes from the base case.

**What is data.** `ellrank`'s $`s`$ at three twists per pair, the finite checks of Steps 1 and 6, and H1 to H4 at the 48 pairs. Parts 1 to 4 are proved from these. The check that the three base cases predict the other five classes, at all 64 solutions at every pair, tests the proof and is not an input.
