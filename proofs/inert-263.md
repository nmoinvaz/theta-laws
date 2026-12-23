# The base bit of (256): reduction to three local terms, and the status of (263)

The notation is that of [inert-256.md](inert-256.md) and [inert-257.md](inert-257.md). The finite steps are in [inert_263.py](../laws/inert_263.py), with output in [inert_263.txt](../results/inert_263.txt).

(256) gives $`[s(m) = 2] \equiv \kappa(q) + \#\{p \mid n : p \in \mathcal S_{d,q}\}`$ with the base bit $`\kappa(q) = [s(q^*) = 2]`$, and leaves a rule for $`\kappa(q)`$ open. **This page does not give one.** No Galois extension $`M_d / \mathbb Q`$ with $`\kappa(q)`$ a function of $`\mathrm{Frob}_q`$ was found, so (263) is not stated. What the page has:

- the data of $`\kappa(q)`$ at all 850 pairs $`(d, q)`$ with $`q \le 5000`$;
- Step 1: $`Ш^1_S(V) = 0`$ at all 850 pairs, which is the input of Step 8 of (256) for 850 pairs instead of 48;
- Steps 2 and 3, proved: $`\kappa(q)`$ is a sum of three local terms of the Poonen–Stoll pairing at $`2`$, $`d`$ and $`q`$, and the term at $`q`$ is the vanishing of the class of the global lift $`\rho`$ in $`H^1(\mathbb Q_q, E^{(D)}[4])`$;
- Step 5: the candidate laws that fail, by leave-one-out error and hold-out accuracy.

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`q \nmid 2d`$ inert in $`K`$ with $`P_E \in 2E(\mathbb F_q)`$, $`D = -q^*`$, $`\psi`$ the quadratic character of $`\mathbb Q(\sqrt D)`$, $`S = \{2, d, q, \infty\}`$, $`\xi = \xi_E`$ and $`G_q = \mathrm{Sel}_2(E^{(D)}) = \langle \xi, x \rangle`$ by (257). For a place $`v`$ let $`\lambda_v \subset H^1(\mathbb Q_v, V)`$ be the image of $`E^{(D)}(\mathbb Q_v)/2`$. By Step 2 of (257), $`\lambda_2`$ and $`\lambda_d`$ are the images of $`E`$ and each is a line, and $`\lambda_q = \ell_q`$ is the line of Step 3 of (257). The pairing $`\langle\ ,\ \rangle_v`$ on $`H^1(\mathbb Q_v, V)`$ is the cup product through the Weil pairing. It is perfect by local duality, and each $`\lambda_v`$ is its own annihilator (the images are maximal isotropic, as in Step 3 of (256)).

## The data

$`\kappa(q) = [s = 2]`$ with $`s`$ of `ellrank` on the twist by $`-q^*`$, $`q^* = q`$ if $`q \equiv 3 \pmod 4`$ and $`4q`$ if not. The script finds $`r_2 + s = 2`$ and $`s \in \{0, 2\}`$ at every pair, which is the Selmer rank of (257), and $`\kappa`$ equal to the 48 values of (256) at $`q \le 200`$. `ellrank` with `ellrankinit(E)` raised no error: no twist needed the direct call. Where $`\kappa = 0`$, the twist has rank 2 ($`r_1 = 2`$) or rank 0 with $`Ш[2]`$ in $`2Ш[4]`$ ($`r_1 = 0`$, $`s = 0`$).

| $`d`$ | pairs, $`q \le 5000`$ | $`\kappa = 1`$ | $`\kappa = 0`$, $`r_1 = 2`$ | $`\kappa = 0`$, $`r_1 = 0`$ |
|---|---|---|---|---|
| 11 | 173 | 85 | 38 | 50 |
| 19 | 164 | 81 | 34 | 49 |
| 43 | 170 | 89 | 12 | 69 |
| 67 | 162 | 80 | 16 | 66 |
| 163 | 181 | 92 | 6 | 83 |
| all | 850 | 427 | 106 | 317 |

The split of $`\kappa = 0`$ by $`r_1`$ is from the same runs and is not used.

## Step 1: $`Ш^1_S(V) = 0`$ at the 850 pairs

At each pair $`L(S, 2)`$ has rank 7, so $`H^1(G_S, V)`$ has 7 nonzero classes of square norm, with the class group of $`L`$ trivial and certified by `bnfcertify`. None is trivial at $`2`$, $`d`$, $`q`$ and $`\infty`$, and no $`u \ne 1`$ in $`\langle -1, 2, d, q \rangle`$ has $`\mathbb Q(\sqrt u)`$ split at all four. So $`Ш^1_S(V) = Ш^1_S(\mathbb Z/2) = 0`$, and by Poitou–Tate duality, $`V`$ and $`\mathbb Z/2`$ being self-dual, $`Ш^2_S(V) = 0`$. This is the check of Step 1 of (256), made at every pair of the data and not only at the 48. It is open for a general $`q`$.

The script also checks the facts used below, at all pairs. The cubic of $`L`$ has one root mod $`q`$, so $`q = \mathfrak q_1 \mathfrak q_2`$ with degrees 1 and 2. $`\xi_E`$ is a square at $`\mathfrak q_1`$ exactly where $`P_E \in 2E(\mathbb F_q)`$, at all 1,713 inert $`q \le 5000`$. $`E^{(D)}`$ has Kodaira type $`\mathrm I_0^*`$ at $`q`$ with $`c_q = 2`$. The class $`\xi_E`$ is trivial at $`\infty`$ for every $`d`$. At 2 it is trivial only for $`d = 19`$, and at $`d`$ it is trivial for $`d = 43, 163`$.

## Step 2: the global lift

Let $`\rho_0 = \delta_4(P_E) \in Z^1(G_{\mathbb Q}, E[4])`$, $`\rho_0(\sigma) = \sigma R - R`$ with $`4R = P_E`$. It is unramified outside $`2d`$ and $`[2]_* \rho_0 = \xi`$. On the set $`E[4]`$ the group acts on $`E^{(D)}[4]`$ by $`\sigma * y = \psi(\sigma)\, \sigma y`$, as in Step 8(b) of (256). For $`c \in C^1(G_S, V)`$, $`\rho_0 + c`$ is a cocycle of $`E^{(D)}[4]`$ exactly when

```math
dc = \psi \cup \xi ,
```

since $`-y = y + 2y`$ on $`E[4]`$, as in Step 3 of (255). Then $`[2]_*(\rho_0 + c) = \xi`$.

**Lemma 1.** A cochain $`c`$ with $`dc = \psi \cup \xi`$ exists.

*Proof.* The obstruction is the class of $`\psi \cup \xi`$ in $`H^2(G_S, V)`$. At $`2`$ and $`\infty`$ the local $`H^2`$ is 0 (H1 of Step 8 of (256)). At $`d`$, $`D`$ is a square, so $`\psi_d = 0`$. At $`q`$, $`H^2(\mathbb Q_q, V) \cong \mathbb Z/2`$ is dual to $`V^{G_q} = \langle T \rangle`$, and the pairing of $`\psi \cup \xi`$ with $`T`$ is $`(D, a)_q`$, where $`\xi_q = (a, b')`$ in the description of Step 8(a) of (256). Here $`\xi_q = 0`$, since $`P_E \in 2E(\mathbb F_q)`$, so $`a`$ is a square and the symbol is 1. So the class lies in $`Ш^2_S(V)`$, which is 0 by Step 1. $`\square`$

Put $`\rho = \rho_0 + c`$. It is unramified outside $`S`$, and any other lift is $`\rho + \iota(z)`$ with $`z \in Z^1(G_S, V)`$, $`\iota : V \to E[4]`$ the inclusion.

## Step 3: three local terms

By the Weil pairing definition of Poonen and Stoll (§12.2, equal to the Cassels–Tate pairing by Proposition 34, as in Step 8(a) of (256)), with $`\rho`$ as the global lift, so that their $`\bar\epsilon`$ is 0,

```math
\kappa(q) = \langle \xi, x \rangle = \sum_v T_v, \qquad T_v = \langle \tau_v, x_v \rangle_v, \qquad \iota(\tau_v) = \rho_v - \delta_4^{(D)}(P_v), \quad \delta_2^{(D)}(P_v) = \xi_v ,
```

with $`P_v \in E^{(D)}(\mathbb Q_v)`$. $`\tau_v`$ is fixed up to $`\ker \iota`$, which lies in $`\lambda_v`$ (it is the image of $`V^{G_v}`$ under the connecting map), and $`x_v \in \lambda_v`$ is orthogonal to $`\lambda_v`$, so $`T_v`$ does not depend on the choice. The pairing is alternating, so $`\langle \xi, x \rangle = \langle \xi, x + \xi \rangle`$.

**Proposition 2.** $`\kappa(q) = T_2 + T_d + T_q`$, with:

1. $`T_v = 0`$ for $`v \notin \{2, d, q\}`$;
2. $`T_d = \langle c_d, x_d \rangle_d`$;
3. $`T_v = 0`$ at $`v = 2, d`$ if $`x_v = 0`$, and $`T_v = [\tau_v \notin \lambda_v]`$ if $`x_v \ne 0`$;
4. $`T_q = [\rho|_{G_q} \ne 0 \text{ in } H^1(\mathbb Q_q, E^{(D)}[4])]`$.

*Proof.* (1) At $`\infty`$, $`H^1(\mathbb R, V) = 0`$. At $`v \nmid 2dq\infty`$, $`E^{(D)}`$ has good reduction, $`\rho_v`$ and $`\delta_4(P_v)`$ are unramified, and inertia acts trivially on $`V`$ and on $`E[4]`$, so $`\iota`$ is injective on $`\mathrm{Hom}(I_v, V)`$ and $`\tau_v`$ is unramified. Two unramified classes pair to 0 at an odd $`v`$. $`n = 1`$, so there is no prime of $`n`$.

(2) $`D`$ is a square at $`d`$, so $`E^{(D)} \cong E`$ over $`\mathbb Q_d`$ with the same action on $`E[4]`$, and $`P_d = P_E`$ gives $`\delta_4^{(D)}(P_d) = \rho_0|_{G_d}`$. Then $`\iota(\tau_d) = \iota(c_d)`$, where $`c_d`$ is a cocycle because $`\psi_d = 0`$.

(3) $`\lambda_v`$ is a line equal to its annihilator and $`x_v \in \lambda_v`$. If $`x_v \ne 0`$, then $`\langle \tau_v, x_v \rangle = 0`$ exactly when $`\tau_v \in x_v^\perp = \lambda_v`$.

(4) $`\xi_q = 0`$, so take $`P_q = 0`$ and $`\iota(\tau_q) = \rho_q`$, with $`\rho_q \in \ker [2]_* = \iota H^1(\mathbb Q_q, V)`$. $`x_q \ne 0`$: otherwise $`x`$ is unramified at $`q`$, so it lies in $`H^1(G_{\{2,d\}}, V)`$ and in the local images at $`2`$ and $`d`$, which is $`A_c = \langle \xi \rangle`$ by Step 2 of (257), against $`x \notin \langle \xi \rangle`$. Then $`x_q`$ spans $`\lambda_q`$, and $`T_q = 0`$ exactly when $`\tau_q \in x_q^\perp = \lambda_q`$. The kernel of $`\iota`$ is the image of the connecting map from $`H^0(\mathbb Q_q, V) = \langle T \rangle`$, which sends $`T`$ to $`\delta_D(T)`$, the Kummer class of $`T`$ in $`E^{(D)}(\mathbb Q_q)[2]`$. By Step 3(b) of (257), $`T \notin 2E^{(D)}(\mathbb Q_q)`$, so $`\delta_D(T) \ne 0`$ and it spans $`\lambda_q`$. So $`\ker \iota = \lambda_q`$. So $`\tau_q \in \lambda_q`$ exactly when $`\rho_q = \iota(\tau_q) = 0`$. $`\square`$

**Corollary 3** (the form of the term at $`q`$). Let $`t`$ be a generator of tame inertia and $`\varphi`$ a Frobenius in $`G_q`$. $`\rho|_{G_q} = 0`$ if and only if there is $`R_0 \in E[4]`$ with $`2 R_0 = \rho(t)`$ and

```math
\rho(\varphi) - \psi(\varphi)\, \varphi R_0 + R_0 \in \langle T \rangle .
```

*Proof.* Wild inertia acts trivially on $`E[4]`$ and $`\psi`$, so $`\rho`$ is a homomorphism on it to a 2-group, which is 0. A coboundary is $`\sigma * R - R`$. On $`t`$, $`\psi(t) = -1`$ ($`q \,\|\, D`$) and $`t`$ acts trivially, so $`\rho(t) = -2R = 2R`$. So $`R \in R_0 + V`$. On $`\varphi`$ the condition is $`\rho(\varphi) = \psi(\varphi) \varphi (R_0 + v) - R_0 - v`$ for some $`v \in V`$, and $`(\psi(\varphi) \varphi - 1) V = (\varphi - 1) V = \langle T \rangle`$, as $`\varphi`$ is a transposition of $`V`$ and $`-1 = 1`$ on $`V`$. $`\square`$

The corollary is by hand. The script does not check it, and it is not a Frobenius condition: $`\rho(t)`$ and $`\rho(\varphi)`$ are values of the global cochain $`c`$ at $`G_q`$, which depends on $`D`$ through $`\psi`$.

## Step 4: what remains

By Proposition 2, $`\kappa(q)`$ is the sum of the term $`T_q`$, which is the bit of Corollary 3, and the two terms $`T_2`$, $`T_d`$, each $`0`$ or $`[\tau_v \notin \lambda_v]`$ according to $`\varepsilon_v = [x_v \ne 0]`$. The bits $`\varepsilon_2, \varepsilon_d`$ are the local classes at 2 and $`d`$ of $`x`$, which is a generator of the degree-2 prime $`\mathfrak q_2`$ of $`L`$ times an element of $`L(S_0, 2)`$ ($`x`$ has square norm and is ramified at $`q`$, so its valuation at $`\mathfrak q_1`$ is even and at $`\mathfrak q_2`$ odd). They flip with $`x \mapsto x + \xi`$ where $`\xi_v \ne 0`$. A rule for $`\kappa(q)`$ needs each of $`[\tau_2 \notin \lambda_2]`$, $`[\tau_d \notin \lambda_d]`$ and $`T_q`$ as a function of $`\mathrm{Frob}_q`$ in a fixed field. None is given here. Each depends on the global $`c`$, which depends on $`q`$ through $`\psi`$ and through the generators of the primes of $`F = L(\sqrt{\xi})`$ over $`q`$.

The reading of the three terms as Frobenius conditions that the task suggests, $`\rho`$ at $`\mathrm{Frob}_q`$ and a ray class symbol of the degree-1 prime of $`L`$, is not borne out by the data of Step 5: the class of $`\mathfrak q_1`$ in the ray class groups of $`L`$ of conductor dividing $`2^6 d^2 \infty`$ does not determine $`\kappa`$.

## Step 5: candidate laws that fail

Each candidate is a function of $`q`$ through data fixed by a Frobenius class in a field unramified outside $`\{2, d, \infty\}`$. The script takes the classes of $`q`$ it defines, and for each:

- the leave-one-out error of the majority vote of the other $`q`$ of the class, which is 0.5 for a guess and 0 for a law;
- the accuracy of the vote trained on the first half of the $`q`$ and tested on the second, over the $`q`$ whose class has a strict majority.

A control shuffles $`\kappa`$ and has error 0.49 to 0.50 at all $`d`$. The entries are classes / leave-one-out error / hold-out right of predicted. The classes of $`\mathfrak q_1, \mathfrak q_2`$ are in the ray class group of $`L`$ of the conductor shown, with $`\infty`$; "full" is the whole class. The rows with $`\mathfrak q_1`$ alone are the same as with both.

| candidate | $`d = 11`$ | $`d = 19`$ | $`d = 43`$ | $`d = 67`$ | $`d = 163`$ |
|---|---|---|---|---|---|
| $`q \bmod 8`$ | 4 / 0.451 / 43 of 87 | 4 / 0.668 / 32 of 65 | 4 / 0.447 / 36 of 69 | 4 / 0.420 / 46 of 81 | 4 / 0.470 / 40 of 91 |
| $`q \bmod 8d`$ | 20 / 0.578 / 27 of 56 | 36 / 0.564 / 32 of 75 | 78 / 0.453 / 20 of 44 | 102 / 0.481 / 19 of 34 | 152 / 0.508 / 10 of 22 |
| $`(q \bmod 8,\ v_2(q+1),\ \text{level of } P_E)`$ | 18 / 0.477 / 33 of 69 | 14 / 0.616 / 32 of 57 | 16 / 0.462 / 33 of 63 | 17 / 0.451 / 39 of 65 | 18 / 0.475 / 36 of 83 |
| Legendre bits of $`L(\{2,d\},2)`$ at $`\mathfrak q_1`$, $`q \bmod 8`$, level | 27 / 0.630 / 28 of 61 | 25 / 0.381 / 33 of 58 | 28 / 0.397 / 27 of 58 | 27 / 0.454 / 37 of 63 | 28 / 0.544 / 25 of 61 |
| ray class of $`\mathfrak q_1`$, $`2^5 d\,\infty`$, mod 2 | 8 / 0.607 / 38 of 76 | 8 / 0.448 / 36 of 66 | 8 / 0.441 / 34 of 68 | 8 / 0.448 / 31 of 59 | 8 / 0.619 / 30 of 71 |
| same, $`2^4 d\,\infty`$, mod 4 | 32 / 0.636 / 27 of 71 | 32 / 0.515 / 32 of 60 | 32 / 0.588 / 31 of 68 | 32 / 0.556 / 32 of 64 | 32 / 0.459 / 39 of 75 |
| same, $`2^5 d\,\infty`$, full | 168 / 0.494 / 2 of 3 | 157 / 0.494 / 2 of 3 | 169 / 0.494 / 0 of 0 | 161 / 0.506 / 0 of 1 | 181 / 0.500 / 0 of 0 |
| symbols of $`F(S_0, 2)`$ at the 4 primes of $`F`$ over $`q`$ | 32 / 0.486 / 30 of 63 | 78 / 0.613 / 15 of 39 | 112 / 0.518 / 13 of 30 | 32 / 0.457 / 33 of 59 | 121 / 0.528 / 12 of 26 |

$`S_0 = \{2, d\}`$ and the level of $`P_E`$ is the largest $`k \le v_2(q+1)`$ with $`P_E \in 2^k E(\mathbb F_q)`$. The $`\mathbb F_2`$-linear solve of $`\kappa`$ on the bits of the Legendre symbols of $`L(S_0, 2)`$ at $`\mathfrak q_1`$, of the symbols of $`F(S_0, 2)`$ at the four primes, $`q \bmod 16`$ and the level has no solution at any $`d`$ (up to 67 unknowns, 162 to 181 $`q`$). The two entries of 0.38 and 0.40, at $`d = 19`$ and $`43`$, have hold-out accuracy 33 of 58 and 27 of 58, which is a guess: they are chance.

## What the page rests on

- The Weil pairing definition of the Cassels–Tate pairing (Poonen and Stoll, §12.2, Proposition 34), its alternation, Poitou–Tate duality and local Tate duality.
- Steps 1 to 4 of (257) and Steps 1 and 8(a) of (256), for $`G_q`$, the lines $`\lambda_v`$, H1, and the lift of $`\xi`$ in the form of Step 3.
- PARI, in exact steps: `ellrank`, the class group of $`L`$ certified by `bnfcertify`, local squares by `nfislocalpower`, `elllocalred`. The ray class and $`F(S, 2)`$ symbols of Step 5 use the class group of $`F`$, which is not certified, and are tests and not proofs.
- Not covered: $`q \gt 5000`$ and a general $`q`$ for Step 1; a Frobenius condition for any of $`T_2`$, $`T_d`$, $`T_q`$. The reference list for a governing field is Smith (arXiv:1702.02325), Remark 8.7, where the governing fields of Cohn and Lagarias for 2-class ranks are recalled, and for $`2^k`$ with $`k \gt 3`$ said to be likely wrong.
