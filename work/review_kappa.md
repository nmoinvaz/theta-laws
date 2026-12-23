# Second reading of `kappa_256.md`

Referee's report on claims 1 to 4 of task 13's draft. Verdicts: **holds** (with the reason), **holds with a fix** (the fix is given), **fails**. Numeric tests are in `work/review_tests.py` (output `work/review_tests.txt`) and `work/review_t7.py`, run at the pairs $`(d, q) = (11, 13), (19, 13), (43, 19), (67, 11), (163, 5)`$, one per $`d`$.

Sources read: Poonen and Stoll, arXiv:math/9911267 (`~/dl/ps`), Introduction and §12.2, Proposition 34; Mazur and Rubin, arXiv:0904.3709 (`~/dl/mr`), Theorem 2.7 and §3 only (not used below).

## Verdicts

| Item | Verdict |
|---|---|
| Claim 1, twisting identity | holds with fixes F1 to F4 |
| Claim 1, $`c`$ exists on $`G_{S'}`$ | holds with fixes F1, F2 |
| Claim 1, $`\Phi_v`$ depends on the local classes only | holds with fix F4 |
| Claim 2, $`\varphi = [\sqrt{-d}]`$ over $`\mathbb Q`$, transport | holds |
| Claim 2, constants $`a_2, a_q`$ and affinity | holds with remark R1 |
| Claim 3, $`\alpha \mapsto \alpha u`$ | holds |
| Claim 4, four base cases | holds |
| Cited section of Poonen–Stoll | right section, two remarks (P1, P2) |
| "One base case per pair" | not proved by claims 1 to 4 (the draft says so) |

No claim fails. No statement of the draft yielded a counterexample. The draft has gaps in the existence of $`c`$ and in the locality of $`\Phi_v`$, listed below, and its argument for $`H^2(\mathbb Q_v, V) = 0`$ at 2 needs a different reason than the one a reader would guess.

## Claim 1

**Setup, $`\rho = \rho_0 + c`$.** Holds. With $`\sigma \cdot_D x = \psi_D(\sigma) \sigma x`$ and $`-y = y + 2y`$ on $`E[4]`$, $`\sigma \cdot_D x = \sigma \cdot_{D_0} x + \psi(\sigma) \sigma(2x)`$ for $`\psi = \psi_D \psi_{D_0}`$. For a cochain $`\rho_0`$ with $`2\rho_0 = \xi_E`$ and $`c`$ with values in $`V`$, $`d(\rho_0 + c) = 0`$ for the $`D`$-action iff $`dc = \psi \cup \xi_E`$, with $`(\psi \cup \xi)(\sigma, \tau) = \psi(\sigma) \sigma \xi(\tau)`$. The lifts must be exact ($`2\rho_0 = \xi_E`$ as cochains). A cocycle lifting the class exists if the Bockstein of $`\xi_E`$ in $`H^2(G_S, V)`$ vanishes; it does, as it is locally $`2_* \delta_4(P_v) = \delta_2(P_v)`$ and $`Ш^2_S(V) = 0`$.

**Existence of $`c`$ on $`G_{S'}`$.** Holds with fixes. The class of $`\psi \cup \xi_E`$ in $`H^2(G_{S'}, V)`$ is zero iff it is zero in $`H^2(\mathbb Q_v, V)`$ for $`v \in S' \cup \{\infty\}`$, as $`Ш^2_{S'}(V) \cong Ш^1_{S'}(V)^\vee = 0`$ by Poitou–Tate (the script's check for $`S`$ extends to $`S'`$: a class locally trivial at $`p \in S' \setminus S`$ is unramified there, so it is in $`Ш^1_S(V)`$). Place by place:

- $`v = p \mid D'`$ (a cell prime): $`\mathrm{Frob}_p`$ is a 3-cycle, $`V^{G_p} = 0`$, so $`H^2 = 0`$ by local duality ($`V`$ self-dual).
- $`v = \infty`$: complex conjugation is a transposition of $`V`$ ($`L`$ has one real place), $`\hat H^0(\mathbb R, V) = V^c / (1 + c)V = 0`$.
- **F1, $`v = 2`$.** $`H^2(\mathbb Q_2, V) = 0`$ holds, but not because 2 is inert in $`L`$: 2 is totally ramified in $`L`$ ($`e = 3`$, checked at the five $`d`$). The reason is $`V^{G_2} = 0`$: the cubic has no root in $`\mathbb Q_2`$ (`factorpadic`: one factor of degree 3). The script `inert_259_kappa.py` checks this and fails on $`t^3 + t`$.
- **F2, $`v = q`$.** $`H^2(\mathbb Q_q, V) \cong \mathbb Z/2 \ne 0`$, dual to $`V^{G_q} = \{0, e_1\}`$. The draft kills $`\psi_q \cup \xi_E`$ with $`\xi_{E,q} = 0`$. That is right for (256) and false as a reason in (259), where $`\xi_{i,q} \ne 0`$ for most $`i`$. A general reason: $`D'`$ is a unit at $`q`$, so $`\psi_q`$ is unramified. Write $`H^1(\mathbb Q_q, V) = \{(a, b) : a \equiv N(b)\}`$, $`a \in \mathbb Q_q^\times / \square`$, $`b \in \mathbb Q_{q^2}^\times / \square`$. The pairing of $`\psi \cup \xi`$ with $`e_1`$ is the Hilbert symbol $`(D', a)_q`$, and $`v_q(a) = v_q(N b)`$ is even. For $`\psi_q`$ unramified, $`(D', a)_q = (-1)^{v_q(a)} = 1`$. So $`\psi_q \cup \xi = 0`$ for every $`\xi \in H^1(\mathbb Q_q, V)`$. The finite form: $`v_{\mathfrak q_1}(\xi)`$ is even for every Selmer class (follows from the square norm; checked in the script, with a failing mutant).
- $`v = d`$: for $`D_0, D`$ in the family, $`\psi_d = 0`$ (both nonsquare units in (259), both squares in (256)). For $`D' = -d`$, $`\psi_d \ne 0`$ and the setup does not apply, but $`c^* = (1 + \omega) \xi_E`$ is explicit. The draft's "Setup" and "Consequence" should say so.

**Local terms and reciprocity.** Holds. $`T_v(D) + T_v(D_0) = \langle c_v, \xi_2 \rangle_v = \mathrm{inv}_v(M_v)`$ where $`\psi_v = 0`$, as $`E^{(D)} \cong E^{(D_0)}`$ over $`\mathbb Q_v`$ with the same $`P_v`$. At $`p \mid DD_0`$, $`T_p = 0`$ for both curves since $`H^1(\mathbb Q_p, V) = 0`$. $`M`$ is a 2-cocycle on $`G_{S'}`$ ($`dM = \psi \cup \xi_E \cup \xi_2 + (\psi \cup \xi_E) \cup \xi_2 = 0`$, using $`e(\sigma x, \sigma y) = e(x, y)`$). $`\sum_{v \in S'} \mathrm{inv}_v(M_v) = 0`$. At $`p \mid D'`$, $`\mathrm{inv}_p M = S(p)`$ by Steps 4 and 5, which use only $`p`$ and $`\psi`$ ramified at $`p`$, so they hold for any class of $`D_0`$.

**F3, which $`T_v`$.** The draft writes $`\iota(\tau_v) = \rho_v - \delta_4(P_v)`$. $`\tau_v`$ is defined modulo $`\ker \iota = \delta(V^{G_v})`$, in the local image (Kummer classes of 2-torsion points). Changing $`P_v`$ by $`P' \in 2E(\mathbb Q_v)`$ (the only change keeping $`\delta_2(P_v) = \xi_{E,v}`$) changes $`\tau_v`$ by $`\delta_2(P'/2)`$, in the local image. The image is isotropic and holds $`\xi_2`$, so $`T_v`$ is well defined. The draft says this; it should say that $`P_v`$ is fixed by $`\delta_2(P_v) = \xi_{E,v}`$.

**$`\Phi_v`$ depends on the local classes only.** Holds, with fix F4. The two invariances in the draft (replace $`c_v`$ by $`c_v + z`$; replace $`\rho_{0,v}`$ by $`\rho_{0,v} + \iota(z')`$, $`z, z' \in Z^1(G_v, V)`$) are right, and sufficient for this reason: with exact lifts ($`2\rho_0 = \xi_E`$, $`dc = \psi \cup \xi_E`$ as cochains), any two local choices for the same local modules differ by exactly such $`(z', z)`$. What the draft omits (F4):

- Two pairs $`(D_0, D)`$ and $`(\tilde D_0, \tilde D)`$ with the same classes at $`v`$ have isomorphic local situations: $`(x, y) \mapsto (w^2 x, w^3 y)`$ is an isomorphism $`E^{(D)} \to E^{(Dw^2)}`$ over $`\mathbb Q_v`$, the identity on $`V = E[2]`$ (the $`x`$-coordinates of 2-torsion points are divided by $`D`$). It commutes with 2, $`\iota`$ and the Weil pairing, and carries $`\rho_{0,v}`$ to an exact lift. $`\psi_v`$ is the same character, and $`b_v`$ is the same cochain ($`b`$ is global and fixed).
- $`\Phi_v`$ depends on $`b_v`$, hence on $`\alpha`$ through its class at the primes over $`v`$. The draft says "(and $`\alpha`$)"; it should say that this is the only dependence beyond the classes.
- $`\Phi_v(x, x) = 0`$ holds: $`\psi_v = 0`$ then.

Numeric test of the locality (T1, `review_tests.py`; all 2016 pairs of the 64 solutions $`\alpha`$, $`b`$ the coefficients of the affine form of $`\kappa_c(\alpha)`$):

| $`(d, q)`$ | $`b_2`$ equal when $`\alpha/\alpha'`$ is a local square over 2: pairs, violations | $`b_3`$ over $`q`$ | control: $`b_2`$ over $`q`$ | control: $`b_3`$ over 2 |
|---|---|---|---|---|
| (11, 13) | 96, 0 | 96, 0 | 96, 64 | 96, 64 |
| (163, 5) | 224, 0 | 224, 0 | 224, 128 | 224, 128 |
| (43, 19) | 224, 0 | 96, 0 | 96, 64 | 224, 128 |
| (19, 13) | 96, 0 | 224, 0 | 224, 128 | 96, 64 |
| (67, 11) | 96, 0 | 96, 0 | 96, 64 | 96, 64 |

The $`b_1`$ test (equal $`b_1`$ when $`\alpha/\alpha'`$ is a local square over 2 and $`d`$ and at $`\infty`$) has no pair at these five pairs, so it tests nothing here.

## Claim 2

**$`\varphi`$ is defined over $`\mathbb Q`$.** Holds. $`\iota_D : E \to E^{(D)}`$ with $`\sigma(\iota_D) = \psi_D(\sigma) \iota_D`$, $`\sigma([\sqrt{-d}]) = \psi_K(\sigma)[\sqrt{-d}]`$, so $`\varphi_D = \iota_{D^*} [\sqrt{-d}] \iota_D^{-1}`$ has $`\sigma(\varphi_D) = \psi_{D^*} \psi_K \psi_D \varphi_D = \varphi_D`$. $`\sqrt{-d} \in \mathcal O_K`$ as $`d \equiv 3 \pmod 4`$. $`D^* = -dD`$ need not be fundamental or in $`\mathcal F_q`$: the model $`y^2 = x^3 + a_4 D^{*2} x + a_6 D^{*3}`$ is the twist. The draft's worry (that $`D^*`$ is divisible by $`d`$ and so outside the family) is harmless: the proof uses only $`\psi_{D^*} = \psi_D \psi_K`$ and $`G \subset \mathrm{Sel}_2(E^{(D^*)})`$. The latter holds as $`\varphi_*`$ maps Kummer images to Kummer images and is the identity on $`H^1(\mathbb Q, V)`$. As $`\deg \varphi = d`$ is odd, $`\varphi_*`$ is even an isomorphism of 2-Selmer groups ($`\hat\varphi \varphi = [d]`$). Numeric (T4): $`s`$ and the 2-Selmer dimension of $`E^{(-m)}`$ and $`E^{(dm)}`$ agree at 60 of 60 twists at each of the five pairs (`ellrank`).

**Transport.** Holds. On the set $`E[4]`$, $`\varphi(\sigma \cdot_D x) = \sigma \cdot_{D^*} \varphi(x)`$. $`\varphi|_V = \mathrm{id}`$ as $`[\sqrt{-d}] = 2\omega - 1`$. $`\rho^* = \varphi \rho = -\rho + \omega \xi_E = \rho + (1 + \omega) \xi_E`$. $`2\rho^* = \xi_E`$ exactly. $`T_v(D^*) = T_v(D)`$ for every $`v`$: $`\varphi(P_v)`$ has the Kummer class $`\xi_{E,v}`$, $`\delta_4(\varphi P_v) = \varphi_* \delta_4(P_v)`$, so $`\iota(\tau_v^*) = \varphi_* \iota(\tau_v) = \iota(\tau_v)`$.

**$`c^*`$ is a valid $`c`$ for $`\psi_K`$.** Holds. $`V`$ is an $`\mathbb F_4 = \mathcal O_K / 2`$-line ($`d \equiv 3 \pmod 8`$) and $`G_\mathbb Q`$ acts semilinearly. $`dc^*(\sigma, \tau) = ((1 + \omega) - (1 + \omega)^\sigma) \sigma \xi_E(\tau) = \psi_K(\sigma) \sigma \xi_E(\tau)`$, as $`\omega + \bar\omega = 1`$. This is exact, so no existence argument is needed for $`c^*`$, at $`d`$ in particular.

**$`a_2, a_q`$ and affinity.** Holds. $`M^* = \psi_K \cup b + c^* \cup \xi_2`$ does not depend on $`D`$. $`\Phi_v(D, D^*) = T_v(D) + T_v(D^*) + \mathrm{inv}_v(M^*_v) = \mathrm{inv}_v(M^*_v) =: a_v`$ for each $`v \in S`$ separately, including $`v = d, \infty`$, where $`\psi_K \ne 0`$ and the formula $`T_v(D) + T_v(D_0) = \mathrm{inv}_v(M_v)`$ is replaced by the definition of $`\Phi_v`$. Reciprocity: $`\sum_{v \in S} a_v = 0`$. Locality (F4) applies to $`(D, D^*)`$: the pairs $`(c_2(D), 5c_2(D))`$ and $`(c_q(D), \varepsilon c_q(D))`$ are of the same local type as pairs inside the family. So $`\Phi_2(u, 5u) = a_2`$ for each $`u \in \{1, 3, 5, 7\}`$ and $`\Phi_q(e, \varepsilon e) = a_q`$. From claim 1, $`\kappa(c_2, c_q) = f(c_2) + g(c_q) + \mathrm{const}`$ and $`f(5u) + f(u) = a_2`$, so $`f(1) + f(5) = f(3) + f(7)`$, which says $`f`$ is affine on $`\{1, 3, 5, 7\} \cong (\mathbb Z/2)^2`$ (a function on $`(\mathbb Z/2)^2`$ is affine iff the sum of its four values is 0). $`g`$ lives on two points. So $`\kappa = A + b \cdot x`$, $`b_2 = a_2`$, $`b_3 = a_q`$. Each class of the family occurs (checked in the data).

**R1 (remark).** $`a_d`$ and $`a_\infty`$ depend on the global cochain $`b`$ and are not separately visible in $`\kappa`$; $`a_2`$ and $`a_q`$ are intrinsic (they are $`b_2, b_3`$). This matters in the stretch (see `stretch_aq.md`).

**Extension to two primes.** $`D \mapsto D^*`$ flips $`c_2 \mapsto 5c_2`$, $`c_{q_1} \mapsto \varepsilon c_{q_1}`$, $`c_{q_2} \mapsto \varepsilon c_{q_2}`$ at once, but $`T_v(D^*) = T_v(D)`$ holds at each $`v`$ separately, so the three constants are separate. The same $`c^* = (1 + \omega) \xi_i`$ serves entry $`(i, j)`$. The only new point is F2 at $`q_1, q_2`$.

**T7, reciprocity (a test of $`a_2 + a_q + a_d + a_\infty = 0`$).** Reciprocity plus locality at $`d`$ predicts that $`a_d`$ is a function of the class of $`\alpha`$ at the primes of $`F`$ over $`d`$. With the intrinsic $`a_2 = b_2`$, $`a_q = b_3`$ and $`a_\infty = [\alpha \lt 0 \text{ at the real places of } F]`$ (derived in `stretch_aq.md`, with coset representatives adapted to $`\infty`$), the sum $`b_2 + b_3 + [\alpha \lt 0]`$ must depend on the $`d`$-adic class of $`\alpha`$ only. Over all pairs $`(\alpha, \alpha')`$ of the 64 solutions with $`\alpha/\alpha'`$ a square at every prime over $`d`$:

| $`(d, q)`$ | pairs | violations of $`b_2 + b_3 + [\alpha \lt 0]`$ | control: $`b_2 + b_3`$ | control: $`b_2 + [\alpha \lt 0]`$ | control: $`b_3 + [\alpha \lt 0]`$ |
|---|---|---|---|---|---|
| (11, 13) | 480 | 0 | 256 | 256 | 256 |
| (163, 5) | 224 | 0 | 128 | 128 | 128 |
| (43, 19) | 96 | 0 | 64 | 64 | 64 |
| (19, 13) | 480 | 0 | 256 | 256 | 256 |
| (67, 11) | 480 | 0 | 256 | 256 | 256 |

A first run of this test failed at all pairs. The cause was in the test (`nfeltsign` returns $`-1, 1`$, not $`0, 1`$), not in the claim. The test uses $`a_\infty`$ from coset representatives adapted to $`\infty`$ and $`a_d`$ local in $`\alpha`$. It passes, so it is evidence for the reciprocity relation, for the locality at $`d`$ and for $`a_\infty`$.

## Claims 3 and 4

**Claim 3.** Holds. For $`u \in \langle -1, 2, q^* \rangle`$, $`\alpha u`$ is admissible ($`N_{F/L}(u) = u^2`$; the support is over $`2, d, q`$). The symbol at $`\mathfrak P_p`$ changes by $`(u/p)`$, as $`\mathbb F_{p^3} / \mathbb F_p`$ has odd degree, so $`\kappa_c`$ changes by $`\sum_{p \mid n}(u/p) = [(u/n) = -1]`$, which is $`x_1, x_2, x_3`$ for $`u = -1, 2, q^*`$. Dictionary table: the Hilbert symbols $`(-d, u)_v`$ are right ($`-d \equiv 5 \pmod 8`$, $`(5, 2)_2 = -1`$, $`(5, -1)_2 = (5, q^*)_2 = 1`$; at $`q`$, $`(-d, q^*)_q = (-d/q) = -1`$, $`(-d, -1)_q = (-d, 2)_q = 1`$). Note the table is an identity of the construction, not a test of it: $`b_2`$ is defined by the shift of $`\kappa`$ under $`x_2`$ and moves under $`u = 2`$ by definition. The draft calls it "consistency check"; it is right to.

**Claim 4.** Holds (linear algebra).

## Cited sections (Poonen–Stoll)

- §12.2 is the Weil pairing definition. It has $`t \in H^1(A[m])`$ lifting the class $`a`$, $`\sigma \in C^1(A[m^2])`$ with $`m\sigma = \tau`$, $`\bar\varepsilon`$ with $`d\bar\varepsilon = d\sigma \vee \tau'`$, local terms $`\bar\gamma_v = (\sigma_v - \rho_v) \vee \tau'_v - \bar\varepsilon_v`$ and $`\sum_v \mathrm{inv}_v(\bar c_v)`$. With $`\sigma`$ a cocycle, $`\bar\varepsilon = 0`$, as the draft says. Right section.
- **P1.** The definition is for $`Ш(A) \times Ш(A^\vee)`$ and an elliptic curve is identified with its dual by the canonical polarization; the sign is irrelevant mod 2. PS footnote 21 notes their $`e_m`$ is the inverse of Lang's; irrelevant here.
- **P2.** That this pairing is the Cassels–Tate pairing is Proposition 34 of §12.3 (equal to the Albanese–Albanese definition, which is the pairing of the main text). The draft and (255) cite §12.2 only, and should cite Proposition 34 as well. "Alternating for elliptic curves" is Cassels, recalled in the Introduction of PS (not proved there for the elliptic case).

## What is not covered by the draft, or by this review

- The finite inputs ($`Ш^1_S(V) = 0`$, local images) are checked at the pairs only; no proof for general $`q`$.
- Whether $`\mathrm{rank}\, M(D)`$ is the $`s`$ of `ellrank` (the page asserts it; consistent with all data).
- One base case per pair: see `stretch_aq.md`.
