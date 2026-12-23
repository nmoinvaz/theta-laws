# Second reading of Theorem B of `proofs/inert-259.md`

Referee's report. Each step of the proof was re-derived. `work/ref/review_kappa.md` had been read beforehand, and the points where the two overlap (F1 to F4) were re-derived, not copied. Each step has a verdict: **holds** (with the reason), **holds with a fix** (the fix is given and made on the page), or **fails** (the gap, and a counterexample where there is one).

Sources read: Poonen and Stoll (PS), arXiv:math/9911267, Introduction, §12.2 and Proposition 34 (`~/dl/ps16`); Mazur and Rubin (MR), arXiv:0904.3709, Lemmas 2.2, 2.9, 2.10 and the proof of Lemma 3.2 (`~/dl/mr16`). Numeric tests: `laws/inert_256_kappa.py` (local check at 2), `laws/inert_259_kappa.py` (valuation step).

## Verdicts

| # | Step | Verdict |
|---|---|---|
| 0 | Statement: coordinates, all 16 classes occur | holds with fix R3 |
| 1 | H1: $`H^2(\mathbb Q_2, V) = H^2(\mathbb R, V) = 0`$ | **text fails** (R1), conclusion holds |
| 2 | H2, H3, H4 | hold; the second half of H3 is automatic (R4) |
| 3 | H5: $`Ш^1_S(V) = Ш^1_S(\mathbb Z/2) = 0`$, then for $`S'`$ | holds |
| 4 | Exact global lift $`\rho_{D_0}`$, $`2\rho = \xi`$ as cochains | holds with fix R2 (not argued on the page) |
| 5 | Existence of $`c`$ on $`G_{S'}`$ with two inert primes | holds |
| 6 | $`M`$ is a cocycle; reciprocity; $`T_v`$ at $`d`$, $`\infty`$, $`p \mid DD_0`$ | holds |
| 7 | $`\Phi_v`$ depends on the local classes only | holds |
| 8 | $`\Phi_v(x, x) = 0`$ and separability $`f + g_1 + g_2`$ | holds with fix R3 |
| 9 | CM isogeny: $`\varphi`$ over $`\mathbb Q`$, transport, $`c^* = (1 + \omega)\xi`$ | holds |
| 10 | The three constants are separate | holds |
| 11 | Affine in the four coordinates | holds |
| 12 | The dictionary for $`\alpha \mapsto \alpha u`$ | holds |
| 13 | Step 4 of the proof, the data tables | holds; counts agree |

No step fails in substance. R1 is a false sentence with a true conclusion.

## Step 1: H1 fails as written (R1)

The page says: "$`V^{G_2} = V^{G_\infty} = 0`$, so $`H^2(\mathbb Q_2, V) = H^2(\mathbb R, V) = 0`$". At 2 this is right: $`V`$ is self-dual, so $`H^2(\mathbb Q_2, V) \cong (V^{G_2})^\vee`$, and $`V^{G_2} = 0`$ as the cubic has no root in $`\mathbb Q_2`$.

At $`\infty`$ it is false. $`L`$ has one real place, so the cubic has one real root and $`E(\mathbb R)[2]`$ has order 2: $`V^{G_\infty} = \{0, T_{\mathrm{real}}\} \ne 0`$ at all 47 pairs (the discriminant of the cubic is negative, checked by the script). The duality at the real place is for Tate groups, and $`H^2(\mathbb R, V) = \hat H^0(\mathbb R, V) = V^c/(1 + c)V`$ is dual to itself, not to $`V^{G_\infty}`$. Here $`c`$ swaps $`T_2, T_3`$ and fixes $`T_1 = T_2 + T_3`$, so $`(1 + c)V = \langle T_1 \rangle = V^c`$ and $`\hat H^0 = 0`$. The conclusion holds because $`V \cong \mathbb F_2[\langle c \rangle]`$ is free. The mutant "three real roots" ($`c`$ trivial on $`V`$, $`\hat H^0 = V \ne 0`$) is the case the hypothesis excludes. Fixed on the page.

## Step 4: the exact lift (R2)

The proof needs a cocycle $`\rho_{D_0} \in Z^1(G_{S_0}, E^{(D_0)}[4])`$ with $`2\rho_{D_0} = \xi`$ exactly, so that PS's $`\bar\varepsilon = 0`$. The page asserts it ("$`2\rho_D = \xi`$ exactly") and does not argue its existence. (255), Step 3, says "lift $`\xi_1`$ to $`\rho \in H^1`$" in the same way.

It exists. Take a cochain lift $`\tilde\rho`$ with $`2\tilde\rho = \xi`$. $`d\tilde\rho`$ is a cocycle with values in $`V`$, and its class is the Bockstein of $`\xi`$ in $`H^2(G_{S_0}, V)`$. At each $`v \in S_0`$ it is zero, as $`\xi_v = \delta_2(P_v) = 2\delta_4(P_v)`$. So it lies in $`Ш^2_{S_0}(V) \cong Ш^1_{S_0}(V)^\vee = 0`$ (H5, Poitou–Tate duality as recalled in the proof of Lemma 3.2 of MR). Then $`d\tilde\rho = du`$ for some $`u \in C^1(G_{S_0}, V)`$, and $`\rho = \tilde\rho - u`$ is a cocycle with $`2\rho = \xi - 2u = \xi`$, as $`2V = 0`$. Added to the page.

## Step 5: existence of $`c`$ with two inert primes

$`dc = \psi \cup \xi`$ has a solution on $`G_{S'}`$ exactly when the class of $`\psi \cup \xi`$ in $`H^2(G_{S'}, V)`$ is zero. By Poitou–Tate duality ($`V`$ self-dual) $`Ш^2_{S'}(V) \cong Ш^1_{S'}(V)^\vee`$, and $`Ш^1_{S'}(V) = 0`$: a class in it is trivial at each cell prime $`p \in S' \setminus S`$, so trivial on inertia there, hence in the image of $`H^1(G_S, V)`$ (inertia at $`p`$ acts trivially on $`V`$, so the restriction to the normal closure of the inertia groups is a $`G_S`$-equivariant homomorphism that vanishes on each, and on their conjugates), and then in $`Ш^1_S(V) = 0`$. It remains to show the local classes vanish at $`v \in S'`$:

- $`v = 2`$, $`\infty`$, $`p \mid D'`$: $`H^2 = 0`$ (H1, with R1; Euler characteristic at $`p`$).
- $`v = d`$: $`\psi_d = 0`$, as $`D`$ and $`D_0`$ are both nonsquare units: $`(-q_1 q_2 n/d) = (-1/d)(q_1/d)(q_2/d)(n/d) = (-1)^3 = -1`$, using $`(q/d) = (-d/q) = -1`$ and $`(n/d) = (-d/n) = 1`$.
- $`v = q_k`$: $`H^2(\mathbb Q_q, V) \cong \mathbb Z/2`$ is dual to $`V^{G_q} = \{0, e_1\}`$, and $`\psi \cup \xi`$ pairs with $`e_1`$ to the class $`\psi \cup (e(\xi, e_1))`$. $`e(\cdot, e_1)`$ is the projection of $`H^1(\mathbb Q_q, V) = \ker(N : \mathbb Q_q^\times/\square \times \mathbb Q_{q^2}^\times/\square \to \mathbb Q_q^\times/\square)`$ to the first factor $`a`$. The pairing is $`(D', a)_q`$. $`a \equiv N(b)`$ has even valuation, and $`D'`$ is a unit, so the symbol is 1. This holds for every class, not only for $`\xi_{i,q} = 0`$, which is needed in (259). **Holds.**

This is the argument of `review_kappa.md` F2. Re-derived without it, with the same result.

## Steps 6 and 7: the cocycle, reciprocity, locality

**Step 6.** $`dM = 0`$ with $`M = \psi \cup b + c \cup \xi'`$: $`d(\psi \cup b) = \psi \cup \xi \cup \xi'`$ (as $`db = \xi \cup \xi'`$, $`d\psi = 0`$, char 2) and $`d(c \cup \xi') = (\psi \cup \xi) \cup \xi'`$. These agree, because $`e(\psi(\rho)\rho\xi(\sigma), \rho\sigma\xi'(\tau)) = \psi(\rho)\, e(\xi(\sigma), \sigma\xi'(\tau))`$ ($`e`$ is Galois invariant). Holds. Reciprocity: $`M`$ inflates to $`G_{S'}`$, $`S' \ni 2, \infty`$, and the sum of local invariants of a class of $`H^2(G_{S'}, \mu_2)`$ is zero (Poitou–Tate sequence). The common primes of $`n, n_0`$ are not in $`S'`$ and $`T_p = 0`$ there ($`H^1(\mathbb Q_p, V) = 0`$), so only $`S'`$ counts. At $`v = \infty`$ the terms are 0 ($`H^1(\mathbb R, V) = 0`$, $`V`$ free). At $`d`$ and $`\infty`$, $`\psi_v = 0`$, $`E^{(D)} \cong E^{(D_0)}`$ over $`\mathbb Q_v`$, same $`P_v`$: $`T_v(D) + T_v(D_0) = \langle c_v, \xi' \rangle_v = \mathrm{inv}_v M_v`$. Holds.

**Step 4 of (255) at $`p \mid D'`$** (Step 5, the transfer identity, was read and not redone): $`\xi = de_1`$ on $`G_p`$, $`u = c + \psi \cdot \sigma e_1`$ is a cocycle, hence a coboundary ($`H^1 = 0`$), so $`M \sim \psi \cup \beta_p`$ with $`\beta_p = b + h`$, $`h = e(e_1, \xi'(\cdot))`$, $`d\beta_p = 0`$ ($`dh = \xi \cup \xi'`$ by Galois invariance), $`\beta_p`$ unramified, $`\mathrm{inv}_p M = \beta_p(\varphi) = \beta_p(\varphi^3) = b(\varphi^3)`$ as $`h(\varphi^3) = 0`$. Checked by hand. Holds.

**$`\Phi_v`$ is local.** With exact lifts, two local choices differ by $`(z', z) \in Z^1(G_v, V)^2`$: $`\rho'_{0,v} - \rho_{0,v}`$ is killed by 2, so it takes values in $`E[4][2] = V`$, and is a cocycle for the same action of $`G_v`$ on $`V`$. $`T_v(D_0)`$, $`T_v(D)`$ and $`\mathrm{inv}_v M_v`$ change by $`\langle z', \xi' \rangle`$, $`\langle z' + z, \xi' \rangle`$, $`\langle z, \xi' \rangle`$, so $`\Phi_v`$ is unchanged. Two pairs with the same classes at $`v`$ have equal local modules ($`E^{(D)}[4] = E[4]`$ with action $`\psi_D(\sigma)\sigma`$), the isomorphism $`(w^2 x, w^3 y)`$ over $`\mathbb Q_v`$ is the identity on them, and $`\xi_v, \xi'_v, b_v, \psi_v`$ are the same global objects. So $`\Phi_v`$ is the same. This is the point the page called argued "on this page and with no second reader". **Holds**, with the one dependence beyond the classes: $`b_v`$, so $`\alpha`$.

## Step 8: separability needs all 16 classes (R3)

$`M_c + M_{c'} = \Phi_2 + \Phi_{q_1} + \Phi_{q_2}`$ gives $`M_c = f(c_2) + g_1(c_{q_1}) + g_2(c_{q_2}) + \mathrm{const}`$ only if every class of the 16 contains a twist, and $`\Phi_v`$ is additive in each variable only if the three coordinates move independently. The page says nothing; the data show all 16. It follows from Chebotarev: cell primes are those with Frobenius a 3-cycle in the $`S_3`$-extension cut out by $`L`$, whose only quadratic subfield is $`K`$, ramified at $`d \nmid 8 q_1 q_2`$. So the extension is linearly disjoint from $`\mathbb Q(\zeta_{8 q_1 q_2})`$ and a cell prime $`n = p`$ lies in each class mod $`8 q_1 q_2`$. The class of $`D`$ at 2 is $`-q_1 q_2 n \bmod 8`$ in all cases ($`m = q_1q_2n`$ or $`4q_1q_2n`$), so the coordinates $`(x_1, x_2)`$ of $`n`$ and the class at 2 differ by a translation of $`(\mathbb Z/8)^\times`$, which preserves affine functions. Added to the page.

## Step 9: the isogeny

$`\varphi_D = \iota_{D^*} [\sqrt{-d}] \iota_D^{-1}`$, with $`\iota_D`$ the twist isomorphism over $`\mathbb Q(\sqrt D)`$: $`\sigma(\varphi_D) = \psi_{D^*}\psi_K\psi_D\, \varphi_D = \varphi_D`$ as $`\psi_{D^*} = \psi_K\psi_D`$. Degree $`N(\sqrt{-d}) = d`$, odd. On $`E[4]`$: $`[\sqrt{-d}] = 2\omega - 1`$, $`-y = y + 2y`$, so $`\varphi(y) = y + (1 + \omega)\, 2y`$, with $`\omega`$ acting on $`2y \in V`$ through $`\mathcal O_K/2 = \mathbb F_4`$ (H2). $`\varphi(\sigma \cdot_D x) = \sigma \cdot_{D^*} \varphi(x)`$. So $`\varphi \rho = \rho + (1 + \omega)\xi`$ with $`2\varphi\rho = \xi`$. For $`dc^*`$: $`\sigma c^*(\tau) - c^*(\sigma\tau) + c^*(\sigma) = (\sigma(1 + \omega)\sigma^{-1} - (1 + \omega))\,\sigma\xi(\tau) = \psi_K(\sigma)(\bar\omega - \omega)\,\sigma\xi(\tau) = \psi_K(\sigma)\sigma\xi(\tau)$, since $`\bar\omega - \omega = 1 - 2\omega = 1`$ in $`\mathbb F_4`$. Exact, no existence argument needed, which matters at $`d`$ where $`\psi_d \ne 0`$. $`T_v(D^*) = T_v(D)`$: $`\varphi P_v`$ has the class $`\xi_v`$ ($`\varphi|_V = \mathrm{id}`$) and $`\iota(\tau_v^*) = \varphi_*\iota(\tau_v) = \iota(\tau_v)`$. $`D^*`$ outside the family is harmless. $`\omega \leftrightarrow \bar\omega`$ changes $`c^*`$ by $`\xi`$, so $`M^*`$ by $`\xi \cup \xi' = db`$, a coboundary. **Holds.** Numeric: $`s`$ and the 2-Selmer dimension of $`E^{(-m)}`$ and $`E^{(dm)}`$ agree at 60 of 60 twists at each of five pairs (`review_kappa.md`, T4).

## Steps 10 and 11: three constants, affine

$`M^* = \psi_K \cup b + c^* \cup \xi'`$ is one cocycle on $`G_S`$ and does not depend on $`D`$. For each $`v \in S`$, $`\Phi_v(D, D^*) = T_v(D) + T_v(D^*) + \mathrm{inv}_v M^*_v = a_v`$ with $`T_v(D^*) = T_v(D)`$ at each $`v`$ alone. So the three constants are separate, and no relation among $`a_2, a_{q_1}, a_{q_2}`$ is assumed (only $`a_d + a_\infty`$ absorbs the reciprocity sum, which is not used). By locality (Step 7) $`\Phi_2(u, 5u) = a_2`$ for each $`u`$ and $`\Phi_{q_k}(e, \varepsilon e) = a_{q_k}`$ for each $`e`$. The family pair $`(D_0, \tilde D)`$ with classes $`(u, 5u)`$ at 2 has $`\psi_2 = \psi_{K,2}`$, the same local data. Then $`f(5u) + f(u) = a_2`$ for the four $`u`$, so $`f(1) + f(5) = f(3) + f(7)`$, and a function on $`(\mathbb Z/2)^2`$ with this property is affine (the sum of its four values is 0). $`g_k(\varepsilon e) + g_k(e) = a_{q_k}`$. Multiplying $`n`$ by 5 flips $`x_2`$ only, $`\varepsilon`$ flips $`x_{2+k}`$. So $`M_c(i, j) = A + b_1 x_1 + a_2 x_2 + a_{q_1}x_3 + a_{q_2}x_4`$. **Holds.** $`b_1`$ and $`A`$ are unconstrained (no isogeny relates $`D`$ and $`-D`$).

## Step 12: the dictionary

$`\alpha \mapsto \alpha u`$, $`b \mapsto b + \psi_u`$, $`M^* \mapsto M^* + \psi_K \cup \psi_u`$, $`a_v \mapsto a_v + (-d, u)_v`$: $`(-d, 2)_2 = (5, 2)_2 = -1`$, $`(-d, q_1^*)_{q_1} = (-d/q_1) = -1`$, $`(5, q^*)_2 = 1`$ for $`q^* \equiv 1 \bmod 4`$, $`(-d, -1)_v = 0`$ at $`2, q_k`$. Holds. As `review_kappa.md` notes, it is an identity of the construction.

## The explicit computation of $`\Phi_2`$ from local cocycles (open question 5)

$`\Phi_2(D, D^*) = a_2 = \mathrm{inv}_2 M^*_2`$ needs no points and no $`E[4]`$, only $`\xi, \xi', b`$ at 2. Take the coset representatives of $`G_{\mathbb Q}/G_L`$ in $`G_2`$, which acts transitively on the three roots (the cubic is irreducible over $`\mathbb Q_2`$). If $`\xi = \xi_i`$ is a square in $`L_w`$, $`w \mid 2`$, then $`\xi|_{G_2} = 0`$ as a cochain, $`c^*|_{G_2} = 0`$, and $`db|_{G_2} = 0`$. So $`b_2 = b|_{G_2}`$ is a character, the transfer of $`b_L|_{G_{L_w}}`$, which is the Kummer character of $`\alpha_{\mathfrak P} \in F_{\mathfrak P} = L_w`$ at a prime $`\mathfrak P \mid 2`$ of $`F_i`$. The transfer of a Kummer character is that of the norm, $`\psi_K`$ is unramified, and by the projection formula

```math
a_2 = (-d, N_{L_w/\mathbb Q_2}\alpha_{\mathfrak P})_{\mathbb Q_2} = (-d, \alpha_{\mathfrak P})_{L_w} .
```

This is a computation with explicit local cocycles. Its value is compared with $`b_2`$, the $`x_2`$-coefficient of the fitted matrices from `ellrank`, which involves no cochain. The comparison is exact at every solution tested:

| Data | $`\alpha`$ or entries | pairs | agree |
|---|---|---|---|
| (256), $`d = 19`$, all 64 solutions of the norm condition | 576 | 9 | 576 of 576 |
| (256), mutant $`(-1, \alpha)_{\mathfrak P}`$ | 576 | 9 | 288 of 576 |
| (259), 97 entries refit with a basis $`\xi`$ trivial at 2 (all entries have one) | 97 | 47 | 97 of 97 |

Here $`\xi_E`$ is trivial at 2 at the 9 pairs with $`d = 19`$ only, of the 48 pairs of (256). The projection formula for Hilbert symbols is used without a reference. A failure would have shown a sign error in $`c^*`$, in $`M^*`$ or in the transport. None occurs.

## What was changed on the page

- H1: $`H^2(\mathbb R, V) = \hat H^0 = 0`$ instead of $`V^{G_\infty} = 0`$ (R1).
- Existence of exact global lifts, with the Bockstein argument (R2).
- All 16 classes occur, with the class at 2 (R3).
- H3: the even valuation at the degree-1 prime is automatic from the square norm (R4); the script check stays, and it is the base of the mutant "odd valuation".
- The remark that locality "has no second reader" is replaced by this review, and the open constants are stated.
- Proposition C (the constants at $`q_k`$ by valuations, with the correction $`\tau`$) and the local formula at 2, with data (`work/stretch_259.md`).

## Not covered by this reading

The finite inputs (H5, the groups $`G`$, the solutions $`\alpha_{ij}`$) at the pairs, which are data; the five base matrices; Steps 4 and 5 of (255) beyond the hand check above; the transfer identity on $`\Gamma_0`$ (`inert_255_proof.py`, Lean).
