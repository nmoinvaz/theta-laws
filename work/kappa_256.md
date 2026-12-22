# Why the eight base cases of (256) give one $`\kappa`$: draft

Draft, not checked by a second reader. Notation of [inert-256.md](../proofs/inert-256.md). The finite checks are in [inert_256_kappa.py](../laws/inert_256_kappa.py), output [inert_256_kappa.txt](../results/inert_256_kappa.txt). Each claim is labeled **proved** (from the stated facts), **data** (with its range) or **open**.

## Result

Fix a pair $`(d, q)`$ and an admissible $`\alpha`$ (Step 6 of the page), with $`S(p) = [\mathfrak P_p \text{ inert in } F(\sqrt\alpha)]`$ and $`b`$ the cochain of Step 5, $`db = \xi_E \cup \xi_2`$. For a twist $`D \in \mathcal F_q`$ let $`c_2(D) \in \{1, 3, 5, 7\}`$ be the unit class of $`D`$ in $`\mathbb Q_2^\times/\square`$ and $`c_q(D)`$ its class in $`\mathbb Q_q^\times/\square`$ (two ramified classes, $`\varepsilon`$ the nonsquare unit). The class of the eight is $`c = (c_2, c_q)`$, equivalently $`(n \bmod 8, (n/q))`$, as $`c_2 \equiv -qn \pmod 8`$. Let $`\kappa_c = t(D) + \sum_{p \mid n} S(p)`$ for $`D`$ in class $`c`$.

1. **Proved.** For $`D_0, D \in \mathcal F_q`$ with $`D' = D/D_0`$,
   ```math
   t(D) + t(D_0) = \sum_{p \mid D'} S(p) + \Phi_2\bigl(c_2(D_0), c_2(D)\bigr) + \Phi_q\bigl(c_q(D_0), c_q(D)\bigr),
   ```
   with $`\Phi_v`$ a local function of the two classes at $`v`$, and $`\Phi_v(x, x) = 0`$. So $`\kappa_c + \kappa_{c'} = \Phi_2(c_2, c_2') + \Phi_q(c_q, c_q')`$: **$`\kappa_c`$ is a sum of a function of $`c_2`$ and a function of $`c_q`$.**
2. **Proved.** The CM isogeny of degree $`d`$ gives $`\Phi_2(u, 5u) = a_2`$ and $`\Phi_q(e, \varepsilon e) = a_q`$, with $`a_2, a_q`$ independent of $`u, e`$ (the local invariants at 2 and $`q`$ of one global cocycle $`M^*`$ depending on $`\alpha`$ only), and $`a_2 + a_q + a_d + a_\infty = 0`$ by Hilbert reciprocity. So **$`\kappa_c = A + b_1 x_1 + b_2 x_2 + b_3 x_3`$ is affine in the class**, with
   ```math
   x_1 = [n \equiv 3 \bmod 4], \quad x_2 = [n \equiv \pm 3 \bmod 8], \quad x_3 = [(n/q) = -1], \quad b_2 = a_2, \quad b_3 = a_q .
   ```
3. **Proved.** $`\alpha \mapsto \alpha u`$ with $`u \in \langle -1, 2, q^* \rangle`$, $`q^* = \pm q \equiv 1 \pmod 4`$, is admissible and adds the character of $`u`$ to $`\kappa`$: $`x_1, x_2, x_3`$ for $`u = -1, 2, q^*`$. So some $`\alpha^* = \alpha u^*`$ has $`\kappa_c(\alpha^*) = A`$ in all eight classes, and $`A = \kappa`$, the value at $`n = 1`$. This is why $`\alpha_q`$ exists.
4. **Proved from 1 and 2.** Four base cases, $`(n \bmod 8, (n/q)) = (1, +), (7, +), (5, +), (1, -)`$, determine $`A, b_1, b_2, b_3`$, hence $`u^*`$. The other four base cases are predicted. So the eight base cases of the page reduce to four, and four are checks.
5. **Data.** At the 48 pairs and for all 64 solutions $`\alpha`$ of the norm equation at each, $`\kappa_c(\alpha)`$ is affine in the class; the vectors $`b`$ occur 8 times each; $`b_3`$ is the parity of the valuation of $`\alpha`$ at the primes of degree 1 over $`q`$; and the four base cases predict the other four. Claims 1 to 4 predict the first; the locality test below tests claim 1.
6. **Open.** The values of $`A`$, $`b_1`$, $`a_2`$ and $`a_q`$ from local theory. With them one base case would suffice; without them four are needed. $`A = \kappa(q)`$ is the bit of item 3 of the task.

One base case per pair is therefore **not proved**. The script uses four and checks the other four.

## Proof of 1: the twisting identity for any two classes

Poonen and Stoll's Weil pairing definition (§12.2), as in Step 3 of [inert-255.md](../proofs/inert-255.md): for a global cocycle $`\rho`$ lifting $`\xi_E`$ to $`H^1(\mathbb Q, E^{(D)}[4])`$ and local points $`P_v \in E^{(D)}(\mathbb Q_v)` $ with Kummer class $`\xi_{E,v}`$,

```math
t(D) = \sum_v T_v(D), \qquad T_v(D) = \langle \tau_v, \xi_2 \rangle_v, \qquad \iota(\tau_v) = \rho_v - \delta_4(P_v) .
```

$`\tau_v`$ is defined modulo the local image, which is isotropic and holds $`\xi_2`$, so $`T_v`$ does not depend on $`P_v`$.

**Setup.** Let $`D, D_0 \in \mathcal F_q`$, $`\psi`$ the character of $`D' = D/D_0`$, $`\rho_0`$ a global lift for $`D_0`$ and $`c`$ a cochain with $`dc = \psi \cup \xi_E`$ on $`G_{S'}`$, $`S' = S \cup \{p \mid D'\}`$. Then $`\rho = \rho_0 + c`$ is a lift for $`D`$ (Step 3 of (255)). $`c`$ exists: $`H^2(G_{S'}, V) \to \oplus_{v \in S'} H^2(\mathbb Q_v, V)`$ is injective as $`Ш^2_{S'}(V) = 0`$, and $`\psi \cup \xi_E`$ is zero at each $`v`$. At $`v = 2`$, $`\infty`$ and $`p \mid D'`$, $`H^2(\mathbb Q_v, V) = 0`$. At $`q`$, $`\xi_{E,q} = 0`$ since $`P_E \in 2E(\mathbb Q_q)`$. At $`d`$, $`\psi_d = 0`$. Let $`M = \psi \cup b + c \cup \xi_2`$, a 2-cocycle on $`G_{S'}`$ since $`d(\psi \cup b) = \psi \cup \xi_E \cup \xi_2 = d(c) \cup \xi_2`$.

**Local terms.** For $`v \in \{2, q\}`$ put
```math
\Phi_v(D_0, D) = T_v(D) + T_v(D_0) + \mathrm{inv}_v(M_v) .
```
For $`v \in \{d, \infty\}`$, $`\psi_v = 0`$, $`E^{(D)} \cong E^{(D_0)}`$ over $`\mathbb Q_v`$, and $`T_v(D) + T_v(D_0) = \langle c_v, \xi_2 \rangle_v = \mathrm{inv}_v(M_v)`$. At $`p \mid D_0 D`$ and at places outside $`S'`$ the terms are 0. So
```math
t(D) + t(D_0) = \sum_{v \in S} \mathrm{inv}_v(M_v) + \sum_{v = 2, q} \Phi_v = \sum_{p \mid D'} \mathrm{inv}_p(M) + \sum_{v = 2, q} \Phi_v ,
```
by reciprocity for $`M`$, and $`\mathrm{inv}_p(M) = S(p)`$ by Steps 4 and 5.

**$`\Phi_v`$ is local.** $`\Phi_v`$ does not change if $`c_v`$ is replaced by $`c_v + z`$, $`z \in Z^1(G_v, V)`$: $`T_v(D)`$ and $`\mathrm{inv}_v(M_v)`$ both change by $`\langle z, \xi_2 \rangle_v`$. It does not change with $`\rho_{0,v} \mapsto \rho_{0,v} + \iota(z')`$: $`T_v(D)`$ and $`T_v(D_0)`$ both change by $`\langle z', \xi_2 \rangle_v`$. It does not depend on the points. So $`\Phi_v`$ is a function of the modules $`E^{(D_0)}[4]`$, $`E^{(D)}[4]`$ over $`\mathbb Q_v`$, the local classes $`\xi_{E,v}, \xi_{2,v}`$ and the cochain $`b_v`$: of the classes of $`D_0`$ and $`D`$ at $`v`$ (and $`\alpha`$). If both classes are equal, $`\psi_v = 0`$ and $`\Phi_v = 0`$ as for $`d`$. $`\square`$

For classes $`c, c'`$, take $`D_0, D`$ in them. The terms $`\sum_{p \mid D'} S(p) = \sum_{p \mid n} S(p) + \sum_{p \mid n_0} S(p)`$ after cancelling the common primes, so $`\kappa_c + \kappa_{c'} = \Phi_2 + \Phi_q`$.

## Proof of 2: the CM isogeny

$`[\sqrt{-d}]`$ is an endomorphism of $`E`$ over $`K`$ with $`\sigma [\sqrt{-d}] \sigma^{-1} = -[\sqrt{-d}]`$ for $`\sigma \notin G_K`$. So $`\varphi: E^{(D)} \to E^{(D^*)}`$, $`D^* = -dD`$, is defined over $`\mathbb Q`$, of degree $`d`$. Write $`[\sqrt{-d}] = 2[\omega] - 1`$ with $`\omega = (1 + \sqrt{-d})/2`$, so $`\varphi`$ is $`-1`$ on $`V`$, which is $`1`$: $`\varphi|_V = \mathrm{id}`$. On the set $`E[4]`$, with $`\sigma \cdot_D x = \psi_D(\sigma) \sigma x`$, $`\varphi(\sigma \cdot_D x) = \psi_K(\sigma)\psi_D(\sigma)\sigma\varphi(x) = \sigma \cdot_{D^*} \varphi(x)`$, as $`\psi_{D^*} = \psi_D\psi_K`$.

**Transport.** $`\rho^* = \varphi \circ \rho`$ is a lift of $`\xi_E`$ for $`D^*`$. For $`\rho(\sigma) \in E[4]`$, $`2\rho(\sigma) = \xi_E(\sigma)`$, so
```math
\rho^*(\sigma) = -\rho(\sigma) + 2\omega\rho(\sigma) = \rho(\sigma) + (1 + \omega)\xi_E(\sigma) .
```
So $`c^* = (1 + \omega)\xi_E`$ is a valid $`c`$ for $`D' = -d`$: $`dc^* = \psi_K \cup \xi_E`$, as $`\sigma\omega = \bar\omega`$ for $`\sigma \notin G_K`$ and $`\bar\omega + \omega = 1`$ in $`\mathrm{End}(V) = \mathbb F_4`$. The points $`\varphi(P_v)`$ have the same Kummer class, and $`\delta_4(\varphi P) = \varphi_*\delta_4(P)`$. As $`\varphi_*\iota = \iota`$, $`T_v(D^*) = T_v(D)`$ at every $`v`$, and $`t(D^*) = t(D)`$.

**Consequence.** Part 1 holds for the pair $`(D, D^*)`$ with $`D'=-d`$, the same $`b`$, and $`M^* = \psi_K \cup b + (1 + \omega)\xi_E \cup \xi_2`$ (a cocycle on $`G_S`$, unramified outside $`S`$). The extra places $`d`$ and $`\infty`$, where $`\psi_K \ne 0`$, add $`\mathrm{inv}_v(M^*_v)`$ in the same way, and no prime $`p \mid D'`$ occurs. As $`T_v(D) + T_v(D^*) = 0`$, $`\Phi_v(D, D^*) = \mathrm{inv}_v(M^*_v)`$ for every $`v \in S`$, and **$`M^*`$ does not depend on $`D`$**. With $`a_v = \mathrm{inv}_v(M^*_v)`$, reciprocity gives $`\sum_{v \in S} a_v = 0`$. As $`c_2(D^*) = 5c_2(D)`$ ($`-d \equiv 5 \bmod 8`$ for the five $`d`$, all $`\equiv 3 \bmod 8`$) and $`c_q(D^*) = \varepsilon c_q(D)`$ ($`(-d/q) = -1`$), $`\Phi_2(u, 5u) = a_2`$ for every $`u`$ and $`\Phi_q(e, \varepsilon e) = a_q`$ for every $`e`$. With part 1, for every class $`c`$:
```math
\kappa(5c_2, c_q) = \kappa(c_2, c_q) + a_2, \qquad \kappa(c_2, \varepsilon c_q) = \kappa(c_2, c_q) + a_q .
```
Multiplying $`n`$ by 5 mod 8 flips $`x_2`$ and fixes $`x_1`$; $`\varepsilon`$ flips $`x_3`$. By part 1, $`\kappa = f(c_2) + g(c_q) + \mathrm{const}`$, so $`f(5u) + f(u) = a_2`$ for all $`u`$. Hence $`f(1) + f(5) = f(3) + f(7)`$, $`f`$ is affine on $`\{1, 3, 5, 7\} \cong (\mathbb Z/2)^2`$, and $`g`$ is affine on two points. So $`\kappa = A + b \cdot x`$. $`\square`$

**Dictionary check (proved, by hand, and data).** Replace $`\alpha`$ by $`\alpha u`$: $`b`$ changes by $`\psi_u`$, so $`M^*`$ by $`\psi_K \cup \psi_u`$ and $`a_v`$ by the Hilbert symbol $`(-d, u)_v`$. For $`u = -1, 2, q^*, d`$:

| $`u`$ | $`(-d, u)_2`$ | $`(-d, u)_q`$ | change of $`(b_2, b_3)`$ by claim 2 | change from $`\omega_u`$ |
|---|---|---|---|---|
| $`-1`$ | 0 | 0 | $`(0, 0)`$ | $`x_1`$: $`(0, 0)`$ |
| 2 | 1 | 0 | $`(1, 0)`$ | $`x_2`$: $`(1, 0)`$ |
| $`q^*`$ | 0 | 1 | $`(0, 1)`$ | $`x_3`$: $`(0, 1)`$ |
| $`d`$ | 0 | 0 | $`(0, 0)`$ | $`x_1`$: $`(0, 0)`$ |

with $`(5, 2)_2 = -1`$, $`(5, -1)_2 = (5, q^*)_2 = 1`$ and $`(-d, q^*)_q = (-d/q) = -1`$. Claim 2 and the direct computation, $`(u/\mathfrak P_p) = (u/p)`$ for $`u \in \mathbb Q`$ as $`\mathbb F_{p^3}/\mathbb F_p`$ has odd degree, agree in all four rows. $`b_1`$ is moved by $`-1`$ and $`d`$ and is not constrained by $`M^*`$: twisting by $`-1`$ has no isogeny.

## The valuation of $`\alpha`$ at $`q`$ (proved), and its data

$`b|_{G_q} = \sum_{w \mid q} \mathrm{Cor}_{L_w/\mathbb Q_q}\, b'_L|_w`$. As $`\xi_{E,q} = 0`$, $`y_1`$ vanishes on $`G_{L_w}`$ and $`b'_L|_w`$ is the character of $`\alpha`$ at the primes of $`F`$ over $`w`$. For $`w = \mathfrak q_2`$, $`L_w = \mathbb Q_{q^2}`$ and the corestriction of the character of $`x`$ is that of $`N(x)`$, with even valuation: unramified. For $`w = \mathfrak q_1`$, $`L_w = \mathbb Q_q`$: the character of $`\alpha`$ at a prime of degree 1 of $`F`$, ramified exactly where the valuation of $`\alpha`$ is odd (equal at the two, as $`\xi_2`$ is unramified at $`\mathfrak q_1`$). So **$`b|_{G_q}`$ is ramified exactly when $`v_{\mathfrak Q_1}(\alpha)`$ is odd.**

By claim 2, $`b_3 = a_q = \mathrm{inv}_q(\psi_\varepsilon \cup b_q + c^* \cup \xi_2) = [v_{\mathfrak Q_1}(\alpha) \text{ odd}] + a_q^{(0)}`$, with $`a_q^{(0)}`$ a constant of the local data at $`q`$, not of $`\alpha`$. Data: $`b_3 = [v_{\mathfrak Q_1}(\alpha) \text{ odd}]`$ for all 64 solutions at all 48 pairs, so $`a_q^{(0)} = 0`$ there. It is **open** to show $`a_q^{(0)} = 0`$ for every $`q`$ (a computation in $`H^2(\mathbb Q_q, \mathbb F_2)`$ with $`E[4]`$ unramified over $`\mathbb Q_q`$ and $`\mathrm{Frob}_q`$ of trace 0).

## Locality test (data, a test of claim 1)

If claim 1 holds, $`b_2`$ depends on $`\alpha`$ only through its class in $`F_w^\times/\square`$ for the primes $`w \mid 2`$, $`b_3`$ through its classes at the primes over $`q`$, and $`b_1`$ through the classes over 2 and $`d`$ and the signs at the real places. At $`(d, q) = (11, 13), (163, 5), (43, 19)`$ and all 2016 pairs of the 64 solutions, $`\alpha/\alpha'`$ a local square at the prime(s) over 2 gives equal $`b_2`$ (96, 224, 224 such pairs, no violation); a local square at the primes over $`q`$ gives equal $`b_3`$ (96, 224, 96 pairs, none); a local square at the primes over 2 and $`d`$ and at $`\infty`$ gives equal $`b_1`$ (32, 32, 0 pairs, none). The classes over $`d`$ and $`\infty`$ alone do not fix $`b_1`$ (128 and 32 violations at 11 and 43). So $`b_1`$ depends on the 2-adic class too. The script is `work/explore4.py`. $`b_2`$ is not a linear function of the valuations at the primes over $`2`$, $`d`$, $`q`$ and the signs ($`d = 11`$): 2 is totally ramified in $`F`$ ($`e = 6`$) and $`F_w/L_w`$ is ramified, so the dictionary at 2 is not the valuation.

## The same argument for (259)

In (259), $`D = -q_1q_2n`$ and the classes are $`(c_2, c_{q_1}, c_{q_2})`$. Each entry $`\langle \xi_i, \xi_j \rangle`$ is covered by claim 1 with $`\Phi_2, \Phi_{q_1}, \Phi_{q_2}`$ (the lifts need not be explicit). $`D \mapsto -dD`$ multiplies $`c_2`$ by 5 and flips both signs, and the same $`M^*`$ argument (with $`c^* = (1 + \omega)\xi_i`$ for the entry $`i`$) gives separate constants. So each entry of $`M_c`$ is affine in the class, which is Theorem B of `law_259.md` (data at 47 pairs), with 5 unknown bits per entry in place of 16 base cases. Not checked here.

## What is not done

- A proof that $`A`$, $`b_1`$, $`a_2`$, $`a_q`$ (equivalently the three characters in $`b`$) are zero for a normalized $`\alpha`$, which would give one base case per pair. The local invariants at 2 and $`q`$ of $`M^*`$ and the twist by $`-1`$ at 2 are not computed.
- A check of the sign conventions in $`M`$ and $`M^*`$ by an independent computation of $`a_2`$ or $`a_q`$ from local cochains. The dictionary table and the locality test are consistency checks, not that.
