# Proof: the 4-part of Ш over the $`(q_1, q_2)`$-family, law (259)

The finite steps are in [inert_259.py](../laws/inert_259.py), output in [inert_259.txt](../results/inert_259.txt); those of Theorem B are in [inert_259_kappa.py](../laws/inert_259_kappa.py), output in [inert_259_kappa.txt](../results/inert_259_kappa.txt). Notation of [inert-258.md](inert-258.md) and of [inert-255.md](inert-255.md). PS is Poonen and Stoll, [arXiv:math/9911267](https://arxiv.org/abs/math/9911267).

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`q_1 \ne q_2`$ odd primes inert in $`K`$, and $`D = -m`$, $`m = q_1 q_2 n`$ or $`4 q_1 q_2 n`$, $`n`$ odd squarefree with every prime inert in $`L`$. By (258) $`\mathrm{Sel}_2(E^{(D)})`$ is one group $`G`$ for the whole family, of dimension $`r \in \{0, 2, 4\}`$. Take $`r \in \{2, 4\}`$ and a basis $`\xi_1, \dots, \xi_r`$ of $`G`$. Let $`M(D)`$ be the matrix $`\langle \xi_i, \xi_j \rangle_D`$ of the Cassels–Tate pairing on $`G`$. It is alternating, and its rank is the $`s`$ of `ellrank`: $`Ш[2]/2Ш[4]`$ is $`G`$ modulo the kernel of the pairing, and the image of $`E(\mathbb Q)/2`$ is in the kernel.

The family has 16 classes: the class of $`n`$ mod 8 (this fixes the class of $`m`$ at 2) and the signs $`(-n/q_1)`$, $`(-n/q_2)`$. For indices $`i`$ below $`j`$ let $`F_i = L(\sqrt{\xi_i})`$ and $`\alpha_{ij} \in F_i(S, 2)`$, $`S = \{2, d, q_1, q_2\}`$, with $`N_{F_i/L}(\alpha_{ij}) \equiv \xi_j`$ or $`\xi_i \xi_j`$ in $`L^\times / L^{\times 2}`$. For a prime $`p`$ of the cell let $`\mathfrak P_p`$ be a prime of $`F_i`$ of degree 3 over $`p`$, and

```math
N_p(i, j) = \bigl[\alpha_{ij} \text{ is a nonsquare at } \mathfrak P_p\bigr], \qquad N_p(j, i) = N_p(i, j), \qquad N_p(i, i) = 0 .
```

## Statement

**Theorem A (within a class).** For $`D, D_0`$ in the same class, with $`n, n_0`$,

```math
M(D) + M(D_0) = \sum_{p \mid n,\ p \nmid n_0} N_p + \sum_{p \mid n_0,\ p \nmid n} N_p .
```

So $`M_c := M(D) + \sum_{p \mid n} N_p`$ depends on the class $`c`$ of $`D`$ only, and $`s(D) = \mathrm{rank}\bigl(M_c + \sum_{p \mid n} N_p\bigr)`$.

**Theorem B (affine form, at the 47 pairs below).** Write the classes in the coordinates $`x(c) = (x_1, x_2, x_3, x_4) = ([n \equiv 3 \pmod 4], [n \equiv \pm 3 \pmod 8], [(-n/q_1) = -1], [(-n/q_2) = -1])`$. For every entry $`(i, j)`$ there are bits $`A, b_1, \dots, b_4`$ with $`M_c(i, j) = A + \sum_k b_k x_k(c)`$ for all 16 classes. So the five matrices $`M_c`$ at $`x = 0, e_1, e_2, e_3, e_4`$ fix all sixteen. The linear part can be moved into $`N_p`$ as a sum of the characters $`(-1/p), (2/p), (q_1^*/p), (q_2^*/p)`$, $`q^* = \pm q \equiv 1 \pmod 4`$, and with $`M = M(1)`$ and the corrected $`N'_p`$

```math
s(n) = \mathrm{rank}\Bigl(M + \sum_{p \mid n} N'_p\Bigr) \quad \text{for all } n \text{ of the family.}
```

The affine form, with five unknown bits per entry (three, by Proposition C below), is proved below from the hypotheses (H) that the script checks at each pair. The base matrices $`M_c`$ come from `ellrank`: at $`r = 2`$ the value of $`s`$ at one twist of the class, at $`r = 4`$ the unique alternating matrix with $`\mathrm{rank}(M_c + \sum N_p) = s`$ at all twists of the class in the range of the table (6 entries, 64 candidates). The form of the law is the (256) form at $`r = 2`$ and a matrix rank at $`r = 4`$, as in the next paragraphs.

For $`r = 2`$ this is the (256) form: $`[s = 2] \equiv \kappa + \#\{p \mid n : p \in \mathcal S\} \pmod 2`$ with $`\kappa = [s(1) = 2]`$ and $`\mathcal S = \{p : \alpha'_{12} \text{ is a nonsquare at } \mathfrak P_p\}`$, $`\alpha'_{12} = \alpha_{12} u`$, $`u \in \langle -1, 2, q_1^*, q_2^* \rangle`$. $`\mathcal S`$ is cut out by a polynomial: $`F_1(\sqrt{\alpha'_{12}}) \cong \mathbb Q[y]/(P)`$ with $`P`$ of degree 12, and $`P \bmod p`$ is two sextics for $`p \in \mathcal S`$ and four cubics otherwise (checked at 179 to 185 primes at each of 37 pairs).

For $`r = 4`$ there is no set $`\mathcal S`$: neither $`[s = 4]`$ nor $`s/2 \bmod 2`$ is a constant plus a count of primes. The law is the rank of a matrix, with six symbols per prime.

## Proof of Theorem A

By (258) Step 1, the local conditions at $`v \in S`$ are the same for $`D`$ and $`D_0`$ in a class. $`D' = D/D_0 \sim n n_0`$ is a square at 2 (same $`n`$ mod 8), at $`d`$ (both nonsquare units), at $`q_1, q_2`$ (the same signs) and at $`\infty`$ (both negative). This is the change in Step 3 of [inert-256.md](inert-256.md), with $`S`$ now holding $`q_1, q_2`$.

Steps 3 to 5 of [inert-255.md](inert-255.md) are statements about two classes $`\xi_1, \xi_2`$ of the Selmer group and the matrix entry $`\langle \xi_1, \xi_2 \rangle`$. They use $`\dim G = 2`$ only in Step 2, to make the alternating pairing one bit. So they hold for each pair $`(\xi_i, \xi_j)`$: for any $`\alpha \in F_i`$ with $`N_{F_i/L}(\alpha) = \xi_j`$ and $`F_i(\sqrt\alpha)/F_i`$ unramified outside $`S`$,

```math
\langle \xi_i, \xi_j \rangle_D + \langle \xi_i, \xi_j \rangle_{D_0} = \#\{p \mid D' : \mathfrak P_p \text{ inert in } F_i(\sqrt\alpha)\} \bmod 2 .
```

The pairing is alternating, so $`\langle \xi_i, \xi_j \rangle = \langle \xi_i, \xi_i \xi_j \rangle`$, and $`\xi_i \xi_j`$ serves as well as $`\xi_j`$. The primes $`p \mid D'`$ are those dividing exactly one of $`n, n_0`$. Summing over the entries gives Theorem A. $`\square`$

The argument holds for every such $`\alpha`$, so different $`\alpha`$ give the same count within a class. Data, at $`d = 19`$, $`(q_1, q_2) = (3, 37)`$: the 256 solutions of the norm equation have 16 symbol vectors at the primes of the data, and they differ by the four characters $`(-1/p), (2/p), (q_1^*/p), (q_2^*/p)`$ (and $`(d/p) = (-1/p)`$ on the cell). These are characters of the class of $`n`$, which is why the vectors agree within a class and the 16 matrices $`M_c`$ differ by an affine function of $`c`$ once one vector is fixed.

What each pair needs, and the script checks (finite): $`G`$ from the local images; no nonzero class of $`L(S, 2)`$ with square norm trivial on $`S \cup \{\infty\}`$ and no $`u \ne 1`$ of $`\langle -1, 2, d, q_1, q_2 \rangle`$ split there ($`Ш^1_S(V) = Ш^1_S(\mathbb Z/2) = 0`$, used by Step 1 of (255)); and for each $`(i, j)`$ a solution $`\alpha_{ij}`$ of the norm equation, found at all 97 entries of the 47 pairs (95 with $`N \equiv \xi_j`$, 2 only with $`\xi_i \xi_j`$).

## Proof of Theorem B

Fix a pair and an entry $`(i, j)`$. Write $`\xi = \xi_i`$, $`\xi' = \xi_j`$ (or $`\xi_i \xi_j`$, where $`\alpha_{ij}`$ needed it; the pairing is alternating), $`\alpha = \alpha_{ij}`$, $`V = E[2]`$, $`\xi \cup \xi' = db`$ with $`b = \mathrm{Cor}\, b'_L`$ the cochain of Step 5 of (255) on $`G_S`$, and $`t(D) = \langle \xi, \xi' \rangle_D`$. The Weil pairing definition of PS, §12.2 (equal to the Cassels–Tate pairing by PS, Proposition 34), with a global cocycle $`\rho_D`$ in place of $`\sigma`$, so that $`\bar\varepsilon = 0`$, gives $`t(D) = \sum_v T_v(D)`$ with $`T_v(D) = \langle \tau_v, \xi' \rangle_v`$, $`\iota(\tau_v) = \rho_v - \delta_4(P_v)`$, $`2\rho_D = \xi`$ exactly, $`P_v \in E^{(D)}(\mathbb Q_v)`$ with $`\delta_2(P_v) = \xi_v`$. $`\tau_v`$ is fixed modulo the local image, which is isotropic and holds $`\xi'`$, so $`T_v`$ is well defined.

**Hypotheses (H), checked by the script at each pair.**

- H1. The cubic of $`L`$ has no root in $`\mathbb Q_2`$ (2 is totally ramified in $`L`$), so $`V^{G_2} = 0`$ and $`H^2(\mathbb Q_2, V) = 0`$ by local duality. $`L`$ has one real place, so complex conjugation $`c`$ is a transposition on $`V`$: $`V^c`$ has order 2 ($`E(\mathbb R)[2] \ne 0`$), and $`H^2(\mathbb R, V) = \hat H^0(\mathbb R, V) = V^c/(1 + c)V = 0`$. For a cell prime $`p`$, $`V^{G_p} = 0`$ as $`p`$ is inert in $`L`$, so $`H^i(\mathbb Q_p, V) = 0`$.
- H2. $`d \equiv 3 \pmod 8`$: $`V`$ is a line over $`\mathbb F_4 = \mathcal O_K/2`$ and $`-d \equiv 5 \pmod 8`$.
- H3. $`q_1, q_2`$ are inert in $`K`$: $`(-d/q_k) = -1`$. Every $`\xi_i`$ has even valuation at the degree-1 prime of $`L`$ over $`q_k`$; this needs no check, as $`v_q(N x) = v_{\mathfrak q_1}(x) + 2v_{\mathfrak q_2}(x)`$ is even for a class with square norm.
- H4. $`n \mapsto -dn`$ changes $`x`$ by $`(0, 1, 1, 1)`$.
- H5. $`Ш^1_S(V) = Ш^1_S(\mathbb Z/2) = 0`$ and the group $`G`$ (above). With any cell primes added to $`S`$ the same holds, as a class trivial at such a prime is unramified there. For the same reason $`Ш^1_S(V)`$ and $`Ш^1_S(\mathbb Z/2)`$ lie in their values at $`\{2, d\}`$, which are 0 ([inert_sha1.py](../laws/inert_sha1.py)), so this part of H5 holds at every pair. By Poitou–Tate, $`Ш^2_{S'}(V) = Ш^2_{S'}(\mathbb Z/2) = 0`$ for every $`S' = S \cup \{p \mid D'\}`$.

**Step 1: the identity between two classes.** A cocycle $`\rho_{D_0}`$ with $`2\rho_{D_0} = \xi`$ exactly exists on $`G_{S_0}`$, $`S_0 = S \cup \{p \mid D_0\}`$. For a cochain lift $`\tilde\rho`$, $`d\tilde\rho`$ is a cocycle with values in $`V`$ whose class, the Bockstein of $`\xi`$, is zero at every $`v \in S_0`$, as $`\xi_v = 2\delta_4(P_v)`$. So it lies in $`Ш^2_{S_0}(V) = 0`$, $`d\tilde\rho = du`$ with $`u \in C^1(G_{S_0}, V)`$, and $`\rho = \tilde\rho - u`$ is a cocycle with $`2\rho = \xi`$. Let $`D_0, D`$ be in the family, $`D' = D/D_0`$, $`\psi`$ the character of $`D'`$, $`S' = S \cup \{p \mid D'\}`$. As sets $`E^{(D)}[4] = E^{(D_0)}[4]`$ and $`\sigma \cdot_D x = \sigma \cdot_{D_0} x + \psi(\sigma) \sigma(2x)`$, so for $`c`$ with values in $`V`$, $`\rho_{D_0} + c`$ is a cocycle for $`D`$ exactly when $`dc = \psi \cup \xi`$. Such a $`c`$ exists on $`G_{S'}`$ by H5 and the vanishing of $`\psi \cup \xi`$ at each place of $`S' \cup \{\infty\}`$:

- at $`2`$, $`\infty`$ and $`p \mid D'`$, $`H^2(\mathbb Q_v, V) = 0`$ (H1);
- at $`d`$ and $`\infty`$, $`\psi_v = 0`$ (both $`D`$, $`D_0`$ are nonsquare units at $`d`$ and negative);
- at $`q_k`$, $`D'`$ is a unit, so $`\psi_{q_k}`$ is unramified. $`H^2(\mathbb Q_q, V) \cong \mathbb Z/2`$ is dual to $`V^{G_q} = \{0, e_1\}`$, and $`H^1(\mathbb Q_q, V) = \{(a, b) : a \equiv N(b)\}`$ with $`a \in \mathbb Q_q^\times/\square`$ the component at the degree-1 prime. $`\psi \cup \xi`$ pairs with $`e_1`$ to the Hilbert symbol $`(D', a)_q = (-1)^{v_q(a)} = 1`$ by H3. This holds for every class $`\xi`$, not only for $`\xi_q = 0`$.

Put $`M = \psi \cup b + c \cup \xi'`$, a 2-cocycle on $`G_{S'}`$ ($`dM = \psi \cup \xi \cup \xi' + (\psi \cup \xi) \cup \xi' = 0`$). Where $`\psi_v = 0`$, $`E^{(D)} \cong E^{(D_0)}`$ over $`\mathbb Q_v`$ and keeping $`P_v`$, $`T_v(D) + T_v(D_0) = \langle c_v, \xi' \rangle_v = \mathrm{inv}_v M_v`$. At $`p \mid DD_0`$, $`T_p = 0`$ for both curves, as $`H^1(\mathbb Q_p, V) = 0`$. For $`v = 2, q_1, q_2`$ put $`\Phi_v(D_0, D) = T_v(D) + T_v(D_0) + \mathrm{inv}_v M_v`$. Reciprocity for $`M`$ and Steps 4 and 5 of (255) at $`p \mid D'`$ (which use only that $`\psi`$ is ramified at $`p`$) give

```math
t(D) + t(D_0) = \sum_{p \mid D'} N_p(i, j) + \Phi_2 + \Phi_{q_1} + \Phi_{q_2} .
```

**$`\Phi_v`$ depends on the local classes of $`D_0, D`$ at $`v`$ only (and on $`b_v`$, so on $`\alpha`$).** With exact lifts ($`2\rho_{D_0} = \xi`$ and $`dc = \psi \cup \xi`$ as cochains), two local choices for the same local modules differ by $`\rho_{0,v} \mapsto \rho_{0,v} + \iota(z')`$ and $`c_v \mapsto c_v + z`$, $`z, z' \in Z^1(G_v, V)`$. The first changes $`T_v(D)`$ and $`T_v(D_0)`$ by $`\langle z', \xi' \rangle_v`$ each. The second changes $`T_v(D)`$ and $`\mathrm{inv}_v M_v`$ by $`\langle z, \xi' \rangle_v`$ each. $`\Phi_v`$ does not change. Two pairs with the same classes at $`v`$ have isomorphic local data: $`(x, y) \mapsto (w^2 x, w^3 y)`$ is an isomorphism $`E^{(D)} \to E^{(Dw^2)}`$ over $`\mathbb Q_v`$, the identity on $`V`$, compatible with $`2`$, $`\iota`$, $`e`$, and $`\psi_v`$ and $`b_v`$ are the same. If both classes agree, $`\psi_v = 0`$ and $`\Phi_v = 0`$. So for classes $`c, c'`$, with $`M_c(i, j) = t(D) + \sum_{p \mid n} N_p(i, j)`$,

```math
M_c(i, j) + M_{c'}(i, j) = \Phi_2(c_2, c'_2) + \Phi_{q_1}(c_{q_1}, c'_{q_1}) + \Phi_{q_2}(c_{q_2}, c'_{q_2}) , \qquad M_c(i, j) = f(c_2) + g_1(c_{q_1}) + g_2(c_{q_2}) + \mathrm{const} .
```

Every class of the 16 contains a twist: the cell primes are those with Frobenius a 3-cycle in the $`S_3`$-extension cut out by $`L`$, whose only quadratic subfield $`K`$ is ramified at $`d \nmid 8q_1q_2`$, so a cell prime $`n = p`$ lies in each class mod $`8q_1q_2`$. The class of $`D`$ at 2 is $`-q_1q_2n \bmod 8`$ for $`m = q_1q_2n`$ and $`4q_1q_2n`$ alike, so the class at 2 and $`(x_1, x_2)`$ differ by a translation of $`(\mathbb Z/8)^\times`$, which preserves affine functions. This makes $`\Phi_v`$ additive in each coordinate and the separation into $`f + g_1 + g_2`$ well defined.

**Step 2: the CM isogeny.** $`[\sqrt{-d}] \in \mathcal O_K`$ and $`\sigma [\sqrt{-d}] \sigma^{-1} = \psi_K(\sigma) [\sqrt{-d}]`$, so $`\varphi : E^{(D)} \to E^{(D^*)}`$, $`D^* = -dD`$, is defined over $`\mathbb Q`$, of odd degree $`d`$. $`D^*`$ is divisible by $`d`$ and outside the family; this is not used, only $`\psi_{D^*} = \psi_D \psi_K`$ and $`G \subset \mathrm{Sel}_2(E^{(D^*)})`$ (the map $`\varphi_*`$ is the identity on $`H^1(\mathbb Q, V)`$ and respects Kummer images; as $`\hat\varphi\varphi = [d]`$ it is an isomorphism of the 2-Selmer groups). $`[\sqrt{-d}] = 2\omega - 1`$ is $`1`$ on $`V`$, and on the set $`E[4]`$, $`\varphi(\sigma \cdot_D x) = \sigma \cdot_{D^*} \varphi(x)`$. So $`\rho^* = \varphi \rho_D = \rho_D + c^*`$ with $`c^* = (1 + \omega) \xi`$ is a lift for $`D^*`$, $`\varphi(P_v)`$ has the class $`\xi_v`$, and $`T_v(D^*) = T_v(D)`$ for every $`v`$. $`dc^* = \psi_K \cup \xi`$ exactly, as $`V`$ is an $`\mathbb F_4`$-line, Galois acts semilinearly and $`\omega + \bar\omega = 1`$; so $`c^*`$ is a $`c`$ for $`D' = -d`$ without the existence argument (at $`d`$, $`\psi_d \ne 0`$). With $`M^* = \psi_K \cup b + c^* \cup \xi'`$, which does not depend on $`D`$, for each $`v \in S`$

```math
\Phi_v(D, D^*) = \mathrm{inv}_v(M^*_v) =: a_v , \qquad \sum_{v \in S} a_v = 0 .
```

$`-d \equiv 5 \pmod 8`$ and $`(-d/q_k) = -1`$ (H2, H3, H4) say that $`D \mapsto D^*`$ multiplies the class at 2 by 5 and at each $`q_k`$ by a nonsquare unit. By locality, $`\Phi_2(u, 5u) = a_2`$ for all $`u \in \{1, 3, 5, 7\}`$ and $`\Phi_{q_k}(e, \varepsilon e) = a_{q_k}`$ for both $`e`$. The three constants are separate: $`T_v(D^*) = T_v(D)`$ holds at each $`v`$ alone.

**Step 3: affine.** From Step 1, $`f(5u) + f(u) = a_2`$ for every $`u`$, so $`f(1) + f(5) = f(3) + f(7)`$, and a function on $`\{1, 3, 5, 7\} \cong (\mathbb Z/2)^2`$ with this property is affine. $`g_k(\varepsilon e) + g_k(e) = a_{q_k}`$. Multiplying $`n`$ by 5 mod 8 flips $`x_2`$ and fixes $`x_1`$. Hence $`M_c(i, j) = A + b_1 x_1 + a_2 x_2 + a_{q_1} x_3 + a_{q_2} x_4`$. $`\square`$

Replacing $`\alpha`$ by $`\alpha u`$, $`u \in \langle -1, 2, q_1^*, q_2^* \rangle`$, adds $`\psi_K \cup \psi_u`$ to $`M^*`$ and $`(-d, u)_v`$ to $`a_v`$: $`(1, 0, 0)`$ at $`(2, q_1, q_2)`$ for $`u = 2`$, $`(0, 1, 0)`$ for $`q_1^*`$, $`(0, 0, 1)`$ for $`q_2^*`$, 0 for $`-1`$. These are the characters $`x_2, x_3, x_4`$ that $`u`$ adds to $`M_c`$, and $`-1`$ moves only $`b_1`$, which $`M^*`$ does not constrain (no isogeny relates $`D`$ and $`-D`$).

**Step 4: what the script checks, per pair.** The finite hypotheses H1 to H4 (and H5, with $`G`$, in [inert_259.py](../laws/inert_259.py)); one $`M_c`$ per class with the rank law at all twists of the class (unique); every entry of the 16 matrices a sum $`f + g_1 + g_2`$ (Step 1) and affine (Step 3); the five matrices at $`x = 0, e_1, \dots, e_4`$ fix $`A, b`$, and the other eleven $`M_c`$ so predicted equal the fitted ones; the rank law with the predicted $`M_c`$ at every twist of those eleven classes; the law of Theorem B with $`M`$ and $`N'_p`$ at every twist.

## The constants at $`q_k`$ and at 2

For an entry take any basis $`(\xi, \xi')`$ of the plane $`\langle \xi_i, \xi_j \rangle`$ and $`\alpha \in F_\xi(S, 2)`$ with $`N_{F_\xi/L}(\alpha) \equiv \xi'`$, $`F_\xi = L(\sqrt\xi)`$. Theorem A holds for each such choice, and the entry $`\langle \xi_i, \xi_j \rangle`$ does not depend on the basis, as the pairing is alternating. Theorem B and its proof hold for each choice, with its own $`b`$ and constants. Below, $`(\xi, \xi', \alpha)`$ is the choice of the entry, for example $`\xi = \xi_i`$ and $`\alpha = \alpha_{ij}`$.

Let $`q = q_k`$, $`\mathfrak q_1`$ and $`\mathfrak q_2`$ the primes of $`L`$ over $`q`$ of degree 1 and 2, and $`\mathfrak Q`$ a prime of $`F_\xi`$ over $`\mathfrak q_1`$. A class of $`H^1(G_S, V)`$ has the components $`(a, b')`$ of Step 1 at $`q`$, with $`a \equiv N(b')`$ of even valuation. The classes of $`\mathrm{Sel}_2`$ lie in the Kummer image of $`E^{(D)}(\mathbb Q_q)/2`$, a line $`\ell_q`$ spanned by the class $`\lambda`$ of the 2-torsion point $`T_1`$ over $`\mathfrak q_1`$. For $`T_1 = (D\theta_1, 0)`$ the class is $`(f'(\theta_1), D(\theta_1 - \theta_2))`$ up to squares, and $`D(\theta_1 - \theta_2)`$ has odd valuation at $`\mathfrak q_2`$, as $`q \parallel D`$ and $`\theta_1 - \theta_2`$ is a unit times a square. So $`\ell_q`$ is a ramified line: a class is either **zero at $`q`$** (a square in both completions of $`L`$ over $`q`$), or equal to $`\lambda`$ there, with odd valuation at $`\mathfrak q_2`$ (the script checks this at every class).

**Proposition C.** Put $`\tau = 1`$ if neither $`\xi`$ nor $`\xi'`$ is zero at $`q`$ and $`F_\xi`$ is inert at $`\mathfrak q_1`$ (there is one prime $`\mathfrak Q`$, of degree 2), and $`\tau = 0`$ otherwise. Then

```math
a_q = [v_{\mathfrak Q}(\alpha) \text{ odd}] + \tau .
```

The primes of $`F_\xi`$ over $`\mathfrak q_1`$ have one parity, as the valuations add to that of $`N_{F_\xi/L}(\alpha) \equiv \xi'`$ at $`\mathfrak q_1`$, which is even.

*Proof.* Take representatives of $`G_{\mathbb Q}/G_L`$ adapted to $`q`$ as in Step 8 (e) of [inert-256.md](inert-256.md): $`\tilde\varphi`$ a Frobenius, $`t`$ tame inertia, $`s_1`$ in the fixed coset, $`s_2`$ in a swapped one, $`s_3 = \tilde\varphi s_2`$. For $`g \in G_q`$ the arguments of $`y_\eta`$ in $`\eta(g)_j = y_\eta(s_j^{-1} g s_{g^{-1}(j)})`$ lie in decomposition groups of $`L`$ over $`q`$. So a class that is zero at $`q`$ is 0 on $`G_q`$ as a cochain, and a class equal to $`\lambda`$ is given by the characters $`y_1`$ of $`G_q`$ and $`y_2`$ of $`G_{L_{\mathfrak q_2}}`$, $`y_1(t) = 0`$, $`y_1(\tilde\varphi) = u`$, $`y_2(t) = 1`$, $`y_2(\tilde\varphi^2) = u`$, where $`u = 1`$ exactly where $`F_\xi`$ is inert at $`\mathfrak q_1`$ (the value of $`y_2`$ is forced by the square norm).

- Cases A ($`\xi`$ zero at $`q`$) and B1 ($`\xi'`$ zero, $`\xi`$ not). $`c^* \cup \xi'|_{G_q} = 0`$ and $`db|_{G_q} = \xi \cup \xi'|_{G_q} = 0`$ in both. So $`M^*_q = \psi_K \cup b_q`$ with $`b_q`$ a character, and $`a_q = b_q(t) = \sum_j b'_L(s_j^{-1} t s_j)`$. At $`j = 1`$, $`y_1(t_1) = y_2(t_1) = 0`$ and $`b'_L(t_1) = [v_{\mathfrak Q}(\alpha) \text{ odd}]`$. On the decomposition group at $`\mathfrak q_2`$ one of $`y_1, y_2`$ vanishes, so $`b'_L = b_L`$ is a character there, $`s_3^{-1} t s_3 = t_2^{q^{-1}} w`$ with $`w`$ wild, and $`j = 2, 3`$ cancel. This is Proposition 1 of the previous reading, extended from $`\xi`$ to $`\xi'`$.
- Case B2 ($`\xi|_q = \xi'|_q = \lambda`$, both with $`y_2(t) = 1`$). Then $`b'_L(t_2^2) = (y_1 \cup y_2)(t_2, t_2) = 1`$, so $`t`$ has order 4 on $`\sqrt\alpha`$ and the cancellation of $`j = 2, 3`$ fails. The cochains $`\xi, \xi', b`$ and $`M^*`$ on $`G_q`$ are inflated from $`\mathrm{Gal}(K'/\mathbb Q_q)`$, with $`K'`$ over $`M = \mathbb Q_{q^2}(\sqrt\xi)`$ generated by square roots of elements of $`M`$. $`M^\times/\square`$ has order 4, so $`[K' : M] \le 4`$, $`[K' : \mathbb Q_q] \le 16`$ and $`e \mid 4`$. A cyclic group of order 16 is not a quotient: the abelianization of the tame group is the direct product of inertia and a Frobenius. So $`\varphi^8 = 1`$, and the Galois group is a quotient of $`\Gamma = \langle \varphi, t \mid t^4, \varphi^8, \varphi t\varphi^{-1} = t^q \rangle`$, of order 32. The invariant of the inflated class is the value $`\epsilon \in \mathbb F_2`$ of the relation word $`\tilde\varphi\tilde t\tilde\varphi^{-1}\tilde t^{-q}`$ in the central extension defined by $`M^*_q`$. It does not depend on the lifts, as $`q`$ is odd, and the extension splits exactly where $`\epsilon = 0`$. `tame_check` in [inert_259_kappa.py](../laws/inert_259_kappa.py) solves $`db'_L = y_1 \cup y_2`$ on $`\Gamma`$ and on $`\langle \varphi^2, t \rangle`$ for all $`b'_L`$, forms $`b = \mathrm{Cor}\, b'_L`$, checks $`db = \xi \cup \xi'`$ and $`dM^* = 0`$, and computes $`\epsilon`$ for $`q \bmod 8 = 1, 3, 5, 7`$ and $`u = 0, 1`$ in cases A, B1 and B2. In all 24 cases and for all $`b'_L`$, $`\epsilon = b'_1(t) + \tau`$ with $`b'_1(t) = [v_{\mathfrak Q}(\alpha) \text{ odd}]`$. This part of the proof is a finite computation. $`\square`$

**Data.** [inert_259_kappa.py](../laws/inert_259_kappa.py), at the 47 pairs and 97 entries, 194 constants, with the $`\alpha_{ij}`$ of the proof. By case: A 124 (all split), B1 46 (29 inert, 17 split), B2 24 (13 split, 11 inert). $`a_q = [v_{\mathfrak Q}(\alpha) \text{ odd}] + \tau`$ equals the fitted $`b_3, b_4`$ at all 194. Without $`\tau`$ the formula fails at the 11 constants of B2 with $`F`$ inert, and with the parity at the primes of degree 2 at 75. Every class that is nonzero at some $`q_k`$ has odd valuation at the prime of degree 2, at all pairs. The three base matrices at $`x = 0, e_1, e_2`$ predict all 16 $`M_c`$ at all 47 pairs, and the rank law holds at all 12,024 twists of the other 13 classes (flipping one base matrix breaks it at 47 of 47 pairs). A second fit with, for each entry, a basis $`(\xi, \xi')`$ of its plane with $`\xi`$ trivial at 2 (possible at all 97 entries) gives other $`M_c`$, the same three-matrix prediction (12,024 twists, 0 failures) and constants with $`\tau = 1`$ at 32 of 194.

**Local formula at 2.** If $`\xi`$ is a square in $`L_w`$, $`w \mid 2`$, then $`a_2 = [(-d, \alpha_{\mathfrak P})_{L_w} = -1]`$ at a prime $`\mathfrak P \mid 2`$ of $`F_\xi`$ (proved in [inert-local2.md](inert-local2.md), Step 3, which also tests both values of $`b_2`$ at these 97 entries). It is an independent computation of $`a_2`$ from local cocycles: $`b_2`$, the $`x_2`$-coefficient fitted from `ellrank`, equals the Hilbert symbol at all 97 entries of the second fit, 47 pairs.

**Consequence.** By Theorem B and Proposition C each entry is $`M_c(i, j) = A + b_1 x_1 + a_2 x_2 + a_{q_1} x_3 + a_{q_2} x_4`$ with $`a_{q_k}`$ read from $`\alpha`$. So three base matrices, at $`x = 0, e_1, e_2`$, fix all sixteen $`M_c`$ of a pair, in place of five. $`A, b_1, a_2`$ remain data, except $`a_2`$ where $`\xi`$ is trivial at 2.

## The data

Pairs: at each $`d`$, the first four pairs of rank 2 by $`q_1 q_2`$ (and the first three of rank 4 at $`d = 43, 163`$) were explored first. The fresh pairs, run by the same code without change, are three rank-2 pairs with $`q_1 \ge 100`$ (and one with $`v = 0`$, $`c = 1`$ at $`d = 43, 163`$), and two of rank 4. Family: $`n \le 4000`$ at $`r = 2`$ and $`n \le 8000`$ at $`r = 4`$.

| $`d`$ | rank-2 pairs | rank-4 pairs | twists ($`r = 2`$ / $`r = 4`$) | $`s`$ at $`r = 2`$: 0 / 2 | $`s`$ at $`r = 4`$: 0 / 2 / 4 (%) | law failures |
|---|---|---|---|---|---|---|
| 11 | 7 | 0 | 2,422 / 0 | 1,196 / 1,226 | | 0 |
| 19 | 7 | 0 | 2,233 / 0 | 1,108 / 1,125 | | 0 |
| 43 | 8 | 5 | 2,232 / 2,585 | 1,127 / 1,105 | 1.5 / 55.3 / 43.1 | 0 |
| 67 | 7 | 0 | 1,750 / 0 | 850 / 900 | | 0 |
| 163 | 8 | 5 | 1,592 / 1,935 | 800 / 792 | 1.6 / 56.1 / 42.3 | 0 |

At all 47 pairs: $`r_2 + s = r`$ at every twist, $`s`$ is constant on none of the 16 classes (of 10 or more twists), each class has exactly one $`M_c \in \mathrm{Alt}_r(\mathbb F_2)`$ with $`\mathrm{rank}(M_c + \sum N_p) = s`$ at all its twists (17 to 41 twists per class on average; 2 candidates at $`r = 2`$, 64 at $`r = 4`$), the entries of $`M_c`$ are affine in the class (1 of 1 at $`r = 2`$, 6 of 6 at $`r = 4`$), and the law holds at all 14,749 twists. At $`r = 4`$ the distribution of $`s`$ is that of a random alternating $`4 \times 4`$ matrix over $`\mathbb F_2`$ (1.6, 54.7, 43.8 %).

| Control | fails at |
|---|---|
| additive law, $`[s = r]`$ or $`s/2 \bmod 2`$, at $`r = 4`$ | all 10 pairs (no solution of the linear system) |
| $`M`$ with every entry flipped | all twists at $`r = 2`$, 2,233 of 4,520 at $`r = 4`$; every pair |
| $`N_p`$ dropped | 5,111 of 10,229 ($`r = 2`$), 2,188 of 4,520 ($`r = 4`$); every pair |
| one entry of $`N_p`$ changed at the primes $`p \equiv 1 \pmod 3`$ | 5,058 of 10,229, 1,204 of 4,520; every pair |
| $`N_p`$ of the previous pair | 4,445 of 8,836, 1,780 of 3,616; every pair |

Theorem B, from [inert_259_kappa.py](../laws/inert_259_kappa.py), at the same 47 pairs and twists:

| $`d`$ | pairs | entries | twists | twists in the eleven predicted classes | failures (separable, affine, predicted $`M_c`$, law) |
|---|---|---|---|---|---|
| 11 | 7 | 7 | 2,422 | 1,707 | 0 |
| 19 | 7 | 7 | 2,233 | 1,541 | 0 |
| 43 | 13 | 38 | 4,817 | 3,355 | 0 |
| 67 | 7 | 7 | 1,750 | 1,226 | 0 |
| 163 | 13 | 38 | 3,527 | 2,445 | 0 |
| all | 47 | 97 | 14,749 | 10,274 | 0 |

At every entry (97 of 97) the 16 values of $`M_c(i, j)`$ are a sum $`f(n \bmod 8) + g_1 + g_2`$ and affine in $`x`$. The five base matrices predict the other eleven at all 47 pairs, and the rank law with the predicted $`M_c`$ holds at all 10,274 twists of those classes. Each step has a changed input that fails it at all 47 pairs:

| Step | Control | Fails |
|---|---|---|
| H1 to H4 | a cubic with a root in $`\mathbb Q_2`$; a cubic with three real roots; $`d = 7`$; $`q`$ split in $`K`$; a class of odd valuation at $`\mathfrak q_1`$; $`n \mapsto dn`$ in place of $`-dn`$ | each, at every pair |
| Step 1 | one of the 16 values of an entry flipped | not a sum $`f + g_1 + g_2`$, 47 of 47 |
| Step 3 | $`f(1)`$ flipped (still a sum $`f + g_1 + g_2`$) | not affine, 47 of 47 |
| five base classes | one base matrix flipped in one entry | the law fails at some twist of the eleven predicted classes, 47 of 47 |
| law | $`M`$ with every entry flipped; $`N_p`$ dropped | fails at some twist, 47 of 47 |
| Proposition C | $`\tau`$ dropped; the parity at the primes of degree 2; one of the three base matrices flipped | fails at 11 and 32 of 194 constants (two fits); at 75 and 51 constants; at 47 of 47 pairs |
| Proposition C, case B2 | $`\omega`$ dropped; $`\varphi`$ trivial on $`V`$; $`t^{-1}`$ for $`t^{-q}`$ in the relation word | change the result or break the cocycle in 6, 4, 12 of 24 runs |

`ellrank(F)` replaced `ellrank([ellrankinit(E), F])` after an error of the latter ([PARI bug 2738](https://pari.math.u-bordeaux.fr/cgi-bin/bugreport.cgi?bug=2738)) at no twist of the pair families: 0 fallbacks of 14,749.

## What the proof rests on

- Steps 3 to 5 of (255) applied to each entry (read in [inert-255.md](inert-255.md); the transfer identity on $`\Gamma_0`$ was not redone). Theorem A is proved given them and the finite checks per pair.
- The Weil pairing definition of the Cassels–Tate pairing (PS, §12.2, with its compatibility, Proposition 34), its alternation (Cassels, recalled in the Introduction of PS), Poitou–Tate duality and Hilbert reciprocity. Theorem B is proved from these and H1 to H5. The cochain-level locality of $`\Phi_v`$ is argued on this page, and tested at 2 against `ellrank` by the local formula for $`a_2`$ below.
- The base matrices of Theorem B come from `ellrank` at the twists of their classes in the ranges above: at $`r = 2`$ from one twist, at $`r = 4`$ as the one alternating matrix of 64 that fits every twist of the class. The law within a class gives some $`M_c`$, which fits every twist, so it is that one. Three of them, at $`x = 0, e_1, e_2`$, fix the other thirteen by Proposition C.
- `ellrank`'s $`s`$ is the rank of $`Ш[2]/2Ш[4]`$, as on [inert-255.md](inert-255.md), which is the rank of the pairing on $`G`$. The values are consistent with this at all 14,749 twists.
- Core Lean, in [Inert259B.lean](../lean/ThetaLaws/Ternary/Inert259B.lean) and [Inert259Tame.lean](../lean/ThetaLaws/Ternary/Inert259Tame.lean): the affine lemma of Step 3 in the four coordinates, and that three base matrices fix all 16 once $`a_{q_1}, a_{q_2}`$ are given (the identity of Step 1, the constants of Step 2, Proposition C's $`a_q`$ and the base matrices are hypotheses); and Case B2 of Proposition C, the tame quotient of order 32 at $`q \bmod 8 = 1, 3, 5, 7`$ in the 24 cases, as a theorem by `decide`, for every solution $`b'_L`$.
- Not done: one base matrix per pair ($`A, b_1`$ are not computed from local data; $`a_{q_1}, a_{q_2}`$ are, by Proposition C, and $`a_2`$ is, with a basis trivial at 2, by [inert-local2.md](inert-local2.md)); a closed form for $`\alpha_{ij}`$ in $`(q_1, q_2)`$, which exists for a basis of each plane at every pair by [inert-h6.md](inert-h6.md); the group $`G`$ of H5 for a general $`(q_1, q_2)`$.
