# The 2-Selmer group of the twists by $`k`$ inert primes, law (261)

Draft. The finite steps are in [inert_261.py](../laws/inert_261.py), output in [inert_261.txt](../results/inert_261.txt). The notation is that of [inert-257.md](inert-257.md) and [inert-258.md](inert-258.md). MR is Mazur and Rubin, "Ranks of twists of elliptic curves and Hilbert's tenth problem", Invent. Math. 181 (2010), [arXiv:0904.3709](https://arxiv.org/abs/0904.3709), numbered as in the arXiv version (§2 and §3 read). PR is Poonen and Rains, "Random maximal isotropic subspaces and Selmer groups", [arXiv:1009.0287](https://arxiv.org/abs/1009.0287) (§1, §2.2, §4 read). BT is Burungale and Tian, "A rank zero $`p`$-converse to a theorem of Gross–Zagier, Kolyvagin and Rubin", [arXiv:2506.03465](https://arxiv.org/abs/2506.03465) (Theorem 1.1 read).

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`K = \mathbb Q(\sqrt{-d})`$, $`E`$ the curve of conductor $`d^2`$ with CM by $`\mathcal O_K`$, $`L = \mathbb Q(\theta) = \mathbb Q(E[2])`$ of discriminant $`-4d`$, $`V = E[2]`$, $`f`$ the cubic $`x^3 + a_4 x + a_6`$ of $`E`$ with roots $`\theta_1, \theta_2, \theta_3`$, and $`M`$ the Galois closure of $`L`$. Let $`T = \{q_1, \dots, q_k\}`$ be $`k \ge 1`$ distinct odd primes inert in $`K`$. The **$`T`$-family** is the set of $`D = -m`$ with $`m = q_1 \cdots q_k n`$ or $`4 q_1 \cdots q_k n`$, $`n`$ odd and squarefree, every prime $`p \mid n`$ inert in $`L`$ (the primes $`p \nmid 2d`$ that split in $`K`$ with $`a_p`$ odd). Exactly one of the two gives a fundamental $`-m`$, and $`n = 1`$ is allowed. Put $`s = (-1)^{k+1}`$ and $`S = \{2, d\} \cup T`$.

## Statement

Let $`W = H^1(G_{\{2,d\}}, V)`$, the three nonzero classes of $`L(\{2,d\}, 2)`$ with square norm. Let $`\lambda_2 = H^1_f(\mathbb Q_2, E)`$, and $`\lambda_d^{+} = H^1_f(\mathbb Q_d, E)`$, $`\lambda_d^{-} = H^1_f(\mathbb Q_d, E^{(-1)})`$. Put

```math
A_s = \{x \in W : x_2 \in \lambda_2,\ x_d \in \lambda_d^{s}\}, \qquad a = \dim A_s ,
```

so $`A_+ = \langle \xi_E \rangle`$ ($`\xi_E`$ the Kummer class of $`P_E \in E(\mathbb Q) \setminus 2E(\mathbb Q)`$) for $`k`$ odd, and $`A_- = A^-`$ of (258) for $`k`$ even. At a prime $`q`$ inert in $`K`$, $`q = \mathfrak q_1 \mathfrak q_2`$ in $`L`$ with degrees 1 and 2, and $`H^1(\mathbb Q_q, V) \subset L_q^\times / L_q^{\times 2} = (\mathbb Q_q^\times / \square) \times (\mathbb Q_{q^2}^\times / \square)`$ is the group of classes $`(x_1, x_2)`$ with $`x_1 N(x_2)`$ a square. For such a class put

```math
\lambda_q(x) = \mathrm{ord}_{\mathfrak q_2}(x) \bmod 2, \qquad \mu_q(x) = [x_1 \text{ is a nonsquare unit at } \mathfrak q_1], \qquad u_q(x) = \mu_q(x) + m_q \lambda_q(x),
```

with $`m_q = [f'(\theta_1) \text{ is a nonsquare in } \mathbb Q_q]`$ for the root $`\theta_1 \in \mathbb Z_q`$ of $`f`$ (its valuation is even, so this is the symbol of its unit part). Let $`\varphi_q = \mu_q|_{A_s}`$ (the map of (258)), $`\varphi = (\varphi_q)_{q \in T} \colon A_s \to \mathbb F_2^k`$, $`v = \mathrm{rank}\, \varphi`$, $`N = \varphi(A_s)^\perp \subset \mathbb F_2^k`$ for the standard dot product, so $`\dim N = k - v`$. For $`y \in N`$ with support $`\sigma`$, $`x_y`$ is a class of $`H^1(G_{\{2,d\} \cup \sigma}, V)`$ with the conditions of $`A_s`$ at 2 and $`d`$, none at $`\sigma`$, and $`\lambda_q(x_y) = y_q`$. Let $`\Phi`$ have the rows $`\varphi(a_j)`$ for a basis $`a_j`$ of $`A_s`$, and $`X`$ the rows $`u(x_y) = (u_q(x_y))_{q \in T}`$ for $`y`$ in a basis of $`N`$.

**Theorem (261).** For every $`k \ge 1`$, every $`T`$ and every $`D`$ of the $`T`$-family:

1. $`\mathrm{Sel}_2(E^{(D)})`$ is one subgroup $`G_T \subset H^1(\mathbb Q, V)`$ that depends on $`(d, T)`$ only.
2. $`x_y`$ exists, and is unique modulo $`A_s`$, for every $`y \in N`$.
3. With $`M = \binom{\Phi}{X}`$,

```math
\dim \mathrm{Sel}_2(E^{(D)}) = a - v + k - \mathrm{rank}_{\mathbb F_2} M .
```

4. Modulo the row space of $`\Phi`$ the rows of $`X`$ are the Gram matrix $`C(y, y') = \sum_{q \in \mathrm{supp}\, y'} u_q(x_y)`$ of a symmetric form on $`N`$, which is alternating. So $`\mathrm{rank}\, M = v + \mathrm{rank}\, C`$, $`\mathrm{rank}\, C`$ is even, and

```math
\dim \mathrm{Sel}_2(E^{(D)}) = a - v + \mathrm{corank}\, C \equiv a + k \pmod 2 .
```

5. Let $`C`$ also denote any alternating $`k \times k`$ matrix over $`\mathbb F_2`$ whose form restricts to the form of claim 4 on $`N`$ (one exists, and it is unique where $`v = 0`$). Then $`\dim \mathrm{Sel}_2(E^{(D)}) = \mathrm{corank}_{\mathbb F_2} B`$ for the alternating matrix $`B = \begin{pmatrix} 0_{a \times a} & \Phi \\ \Phi^{\mathsf T} & C \end{pmatrix}`$ of size $`a + k`$.
6. $`a = 1`$ for $`k`$ odd. For $`k`$ even, $`a = 0`$ at $`d = 11, 19, 67`$ and $`a = 2`$ at $`d = 43, 163`$.

**Where $`v = 0`$:** $`N = \mathbb F_2^k`$, $`x_y`$ for $`y = e_i`$ is the class $`x^{(q_i)}`$ of (258) (ramified at $`q_i`$ only), and $`C = (c(q_i, q_j))`$ is the symmetric $`k \times k`$ matrix with zero diagonal of (258): $`\dim \mathrm{Sel}_2 = a + \mathrm{corank}\, C`$.

**Where $`v \gt 0`$:** the primes with $`\varphi_q = 0`$ give $`y = e_q`$. The other vectors of a basis of $`N`$ are supported on circuits: sets $`\sigma`$ of primes with $`\varphi_\sigma`$ of rank $`|\sigma| - 1`$ (RREF of $`\Phi`$ gives one per free column). For $`a = 1`$ these are the pairs $`\{q, q'\}`$ with $`\varphi_q = \varphi_{q'} = 1`$, and for $`a = 2`$ they are pairs with $`\varphi_q = \varphi_{q'} \ne 0`$ and triples with $`\varphi_q + \varphi_{q'} + \varphi_{q''} = 0`$, all three nonzero. The entries are the symbols $`u_{q''}(x_\sigma)`$ of the class $`x_\sigma`$ at the other primes, and its diagonal terms $`u_q(x_\sigma)`$ at $`q \in \sigma`$.

**Cases.**

- $`k = 1`$, $`a = 1`$: $`v = 1`$ ($`\varphi_q(\xi_E) = 1`$) gives $`N = 0`$, $`M = \Phi = (1)`$, dimension $`1 - 1 + 1 - 1 = 0`$. $`v = 0`$ gives $`N = \mathbb F_2`$, $`C = (0)`$, dimension $`1 + 1 = 2`$. This is (257).
- $`k = 2`$: $`a = 0`$ has $`v = 0`$ and $`C = \bigl(\begin{smallmatrix} 0 & c \\ c & 0 \end{smallmatrix}\bigr)`$, dimension 2 if $`c = 0`$ and 0 if $`c = 1`$. $`a = 2`$: $`v = 2`$ gives $`N = 0`$, $`M = \Phi`$ of rank 2, dimension 0. $`v = 1`$ gives $`N`$ a line, $`C = 0`$ (alternating), dimension $`2 - 1 + 1 = 2`$. $`v = 0`$ gives dimension $`2 + 2 = 4`$ if $`c = 0`$ and $`2`$ if $`c = 1`$. This is the table of (258).
- $`k = 3`$, $`a = 1`$: $`v = 0`$ gives $`1 + \mathrm{corank}\, C \in \{2, 4\}`$ with $`C`$ a $`3 \times 3`$ alternating matrix. $`v = 1`$ gives $`\mathrm{corank}\, C \in \{0, 2\}`$ with $`C`$ on the plane $`N = \varphi(\xi_E)^\perp`$, one bit $`C(y_1, y_2)`$.
- Where $`\varphi_q(\xi_E) = 1`$ at all three primes, $`N = \langle e_1 + e_2, e_2 + e_3 \rangle`$ and the bit needs the classes $`x_{\{q_1, q_2\}}`$ and $`x_{\{q_2, q_3\}}`$: it is not a function of the symbols $`c(q_i, q_j)`$, which do not exist there.

## Step 1: the Selmer group is a subgroup of $`H^1(G_S, V)`$

As in Step 1 of [inert-257.md](inert-257.md): at $`p \mid n`$, $`V^{G_p} = 0`$, so $`H^1(\mathbb Q_p, V) = 0`$; at $`p \notin S`$, $`p \nmid n`$, $`H^1_f = H^1_{\mathrm{ur}}`$ (MR Lemma 2.2(ii)); at $`\infty`$, $`H^1(\mathbb R, V) = 0`$. So

```math
\mathrm{Sel}_2(E^{(D)}) = \{x \in H^1(G_S, V) : x_2 \in \lambda_2(D),\ x_d \in \lambda_d(D),\ x_{q} \in \ell_{q}(D)\ (q \in T)\}.
```

- **At $`d`$.** $`(-1/d) = -1`$, $`(q/d) = -1`$ for $`q \in T`$ (inert in $`K`$, and $`(q/d) = (-d/q)`$ as $`d \equiv 3 \pmod 4`$), $`(p/d) = 1`$ for $`p \mid n`$. So $`(D/d) = (-1)(-1)^k = (-1)^{k+1} = s`$: $`D`$ is a square at $`d`$ for $`k`$ odd and a nonsquare for $`k`$ even, and $`\lambda_d(D) = \lambda_d^{s}`$.
- **At 2.** $`D`$ lies in one of the four unit classes of $`\mathbb Q_2^\times / \square`$ (for $`D = -m`$ odd, $`m \equiv 3, 7 \pmod 8`$, and for $`D = -4m'`$, $`m' \equiv 1, 5 \pmod 8`$). The script finds $`\lambda_2(D) = \lambda_2`$ in all four ($`D = -3, -7, -4, -20`$), as in Step 2 of (257).
- **At $`q \in T`$.** $`q \,\|\, D`$, and by Step 3 of (257) $`\ell_q(D)`$ is one line $`\ell_q`$, the same for both ramified classes of $`D`$ at $`q`$.

So $`\mathrm{Sel}_2(E^{(D)}) = G_T := \{x \in H^1(G_S, V) : x_2 \in \lambda_2,\ x_d \in \lambda_d^s,\ x_q \in \ell_q\ (q \in T)\}`$ depends on $`(d, T)`$ only. This is claim 1.

## Step 2: the base group (finite)

The script finds, with the class group of $`L`$ trivial and certified by `bnfcertify`, $`|W| = 8`$, the lines $`\lambda_2`$ (the image of $`E^{(D)}(\mathbb Q_2)/2`$ is the line of $`E`$ for the four classes of $`D`$), $`\lambda_d^{\pm}`$ (dimension 1, from $`\dim E(\mathbb Q_d)[2] = 1`$, MR Lemma 2.2(i)), and

| $`d`$ | 11 | 19 | 43 | 67 | 163 |
|---|---|---|---|---|---|
| $`a`$, $`k`$ odd, $`A_+ = \langle \xi_E \rangle`$ | 1 | 1 | 1 | 1 | 1 |
| $`a`$, $`k`$ even, $`A_- = A^-`$ | 0 | 0 | 2 | 0 | 2 |

This is claim 6. The sampled points give the images exactly, as the dimensions are known (Step 2 of (257)).

## Step 3: the lines at $`q`$ in coordinates

Let $`q \in T`$. $`\mathrm{Frob}_q`$ is a transposition of $`V`$, so $`H^1(\mathbb Q_q, V)`$ has dimension $`h^0 + h^2 = 1 + 1 = 2`$ (Euler characteristic, local duality). For a class of $`H^1(\mathbb Q_q, V)`$ the norm condition gives $`\mu_q(x) = [\text{the unit part of } x_2 \text{ is a nonsquare in } \mathbb F_{q^2}]`$, as $`N \colon \mathbb F_{q^2}^\times \to \mathbb F_q^\times`$ is $`u \mapsto u^{q+1}`$, a square exactly for squares, and $`\mathrm{ord}(x_1)`$ is even. The map $`(\lambda_q, \mu_q) \colon H^1(\mathbb Q_q, V) \to \mathbb F_2^2`$ is an isomorphism: if both vanish then $`x_1`$ is a square unit, the unit part of $`x_2`$ is a square, and the valuation of $`x_2`$ is even, so $`x`$ is trivial. So the map is injective, hence bijective by dimension. Then:

- $`H^1_{\mathrm{ur}}(\mathbb Q_q, V) = \{\lambda_q = 0\} = \{0, w_q\}`$ with $`\mu_q(w_q) = 1`$.
- $`\ell_q = \{0, e_q\}`$ with $`\lambda_q(e_q) = 1`$ and $`\mu_q(e_q) = m_q`$. By Step 3(b) and (c) of (257), $`\ell_q = \langle \delta_D(T_0) \rangle`$ for the point $`T_0 = (D\theta_1, 0)`$ of order 2 over $`\mathbb Q_q`$, with $`\delta_D(T_0) = x - D\theta = D(\theta_1 - \theta_2) \in \mathbb Q_{q^2}^\times`$ at $`\mathfrak q_2`$. With $`D = q w`$, $`w \in \mathbb Z_q^\times`$, and $`\beta = \theta_1 - \theta_2`$ a $`q`$-unit up to a square ($`E`$ has good reduction at $`q`$, the roots of the 2-division cubic of a model good at $`q`$ are distinct mod $`q`$, and the short model $`y^2 = f(x)`$ is that model scaled by $`x \mapsto 36 x`$ and translated by an integer), $`\lambda_q = 1`$ and $`\mu_q = \chi_{\mathbb F_{q^2}}(w \beta_0) = \chi_{\mathbb F_{q^2}}(\beta_0)`$ for the unit part $`\beta_0`$ of $`\beta`$, as $`w \in \mathbb F_q^\times`$ is a square in $`\mathbb F_{q^2}`$. And $`\chi_{\mathbb F_{q^2}}(\beta_0) = \chi_{\mathbb F_q}(N(\beta_0))`$, the symbol of the unit part of $`N(\beta)`$, that is the symbol of $`f'(\theta_1)`$ in $`\mathbb Q_q`$, since $`N(\beta) = (\theta_1 - \theta_2)(\theta_1 - \theta_3) = f'(\theta_1)`$. So $`\mu_q(e_q) = m_q`$ for every $`D`$.

In these coordinates $`x \in H^1(\mathbb Q_q, V)`$ is $`\lambda_q(x)\, e_q + u_q(x)\, w_q`$, where $`u_q(x) = \mu_q(x) + m_q \lambda_q(x)`$ is the coordinate in the unramified line along $`\ell_q`$. Hence

```math
x_q \in \ell_q \iff u_q(x) = 0, \qquad x_q \in H^1_{\mathrm{ur}} \iff \lambda_q(x) = 0 .
```

The script checks, at every inert $`q \le 100`$ and the five $`d`$, that the image of $`E^{(D)}(\mathbb Q_q)/2`$ for $`D = q`$ and $`q \varepsilon`$ is one line with $`\lambda_q = 1`$, $`\mu_q = m_q`$, and that the image for $`D = 1`$ and $`\varepsilon`$ has $`\lambda_q = 0`$, $`\mu_q = 1`$. It also checks that $`\varphi_q(\xi_E) = 0`$ exactly where $`P_E \in 2E(\mathbb F_q)`$ (Step 3(d) of (257)).

## Step 4: the comparison and the relaxed group

Let $`p_1`$ be a prime inert in $`L`$ with $`p_1 \equiv (-1)^k q_1 \cdots q_k \pmod 8`$ and $`p_1 \nmid 2 d n \prod q_i`$. It exists by Chebotarev, as $`M \cap \mathbb Q(\zeta_8) = \mathbb Q`$ (Step 4 of (257)). Put

```math
q' = (-1)^k p_1 q_1 \cdots q_k, \qquad F = \mathbb Q(\sqrt{q'}), \qquad D_0 = D q' \sim s\, n\, p_1, \qquad E_0 = E^{(D_0)}, \qquad E_0^F \cong E^{(D)} .
```

$`D_0`$ and $`D`$ have the same class at 2 and at $`d`$. Where each place stands in MR Lemmas 2.10 and 2.11, for $`E_0`$ and $`F`$:

| place $`v`$ | $`k`$ odd ($`q' \lt 0`$, $`F`$ imaginary) | $`k`$ even ($`q' \gt 0`$, $`F`$ real) | $`\delta_v`$ |
|---|---|---|---|
| 2 | $`q' \equiv 1 \pmod 8`$, splits: 2.10(i) | same | 0 |
| $`d`$ | $`(q'/d) = (-1)^k \prod (q_i/d)\,(p_1/d) = (-1)^k (-1)^k \cdot 1 = 1`$, splits: (i) | same | 0 |
| $`\infty`$ | ramified, $`\Delta_{E_0} \lt 0`$ ($`L`$ has one real place): (iv) | splits: (i) | 0 |
| $`p_1`$ | ramified, $`E_0(\mathbb Q_{p_1})[2] = V^{G_{p_1}} = 0`$: (ii) | same | 0 |
| $`p \mid n`$ | unramified, $`E_0(\mathbb Q_p)[2] = 0`$: (ii) | same | 0 |
| $`q \in T`$ | good reduction, $`F`$ ramified: 2.11, $`H^1_f(E_0) \cap H^1_f(E_0^F) = 0`$ | same | $`\dim E_0(\mathbb Q_q)[2] = 1`$ |
| any other $`v`$ | good reduction, $`F`$ unramified: (v) | same | 0 |

($`(p_1/d) = (-d/p_1) = 1`$ as $`p_1`$ splits in $`K`$.) The set of MR Proposition 3.3 is $`T`$, and $`t = k`$. The hypotheses of Proposition 3.3 fail at $`p_1`$ (additive reduction, $`F`$ ramified), but its proof uses them only through 2.10 off $`T`$ and 2.11 on $`T`$, which the table gives. $`\mathrm{Sel}_2(E_0)`$: a class is unramified at $`T`$, trivial at $`p \mid n p_1`$, and has the conditions of $`E_0`$ at 2 and $`d`$, which are those of $`A_s`$. So $`\mathrm{Sel}_2(E_0) = A_s`$.

Let $`S^T`$, $`S_T`$ be the relaxed and strict groups of $`E_0`$ at $`T`$ (MR Definition 3.1). Then $`S^T = \{x \in H^1(G_S, V) : x_2 \in \lambda_2,\ x_d \in \lambda_d^s\}`$, $`G_T \subset S^T`$, and $`S_T = \ker \varphi \subset A_s`$: a class with $`x_q = 0`$ at every $`q \in T`$ is unramified there and lies in $`A_s`$, with $`\mu_q = \varphi_q = 0`$. By MR Lemma 3.2,

```math
\dim S^T = \dim S_T + \sum_{q \in T} \dim H^1_f(\mathbb Q_q, E_0) = (a - v) + k .
```

Kramer's theorem (MR Theorem 2.7) with the table gives $`d_2(E^{(D)}) \equiv d_2(E_0) + k = a + k \pmod 2`$, and Proposition 3.3 gives $`d_2(E^{(D)}) = a - v + d'`$, $`0 \le d' \le k - v`$, $`d' \equiv k - v \pmod 2`$.

**The same for a subset.** For $`\sigma \subseteq T`$ and the same parity $`s`$, the whole step holds with $`\sigma`$ in place of $`T`$: take $`q' = (-1)^{|\sigma|} p_1 \prod_{q \in \sigma} q`$ with $`p_1 \equiv (-1)^{|\sigma|} \prod_\sigma q \pmod 8`$, $`D_0 = s\, n\, p_1`$, and the target twist $`E^{(D_\sigma)}`$, $`D_\sigma = s (-1)^{|\sigma|} n \prod_\sigma q`$ (odd, so one of the four unit classes at 2), a nonsquare or square at $`d`$ as $`s`$ says since $`(D_\sigma/d) = s (-1)^{|\sigma|} (-1)^{|\sigma|} = s`$. $`D_\sigma`$ may be positive, which Step 8 allows. The table is the same with $`\sigma`$ for $`T`$. So $`\dim S^\sigma = a - v_\sigma + |\sigma|`$ and $`d_2(E^{(D_\sigma)}) \equiv a + |\sigma| \pmod 2`$ where $`v_\sigma = \mathrm{rank}\, \varphi_\sigma`$, and $`\mathrm{Sel}_2(E^{(D_\sigma)}) = \{x \in S^\sigma : u_q(x) = 0\ (q \in \sigma)\}`$.

## Step 5: reciprocity

Let $`\langle\ ,\ \rangle_v`$ be the pairing on $`H^1(\mathbb Q_v, V)`$ from the cup product and the Weil pairing $`V \times V \to \mu_2`$ (the unique nondegenerate alternating form on $`V`$, the same for every twist), with values in $`H^2(\mathbb Q_v, \mu_2) = \frac12 \mathbb Z / \mathbb Z`$. It is symmetric and nondegenerate (Tate local duality). For every elliptic curve $`E'/\mathbb Q`$ with $`E'[2] = V`$ the group $`H^1_f(\mathbb Q_v, E')`$ is its own annihilator for it (PR Proposition 4.10, with $`A = E'`$ and $`\lambda = [2]`$, Example 4.17; the proof is Tate local duality).

- At $`q \in T`$ the lines $`H^1_{\mathrm{ur}} = H^1_f(\mathbb Q_q, E_0)`$ and $`\ell_q = H^1_f(\mathbb Q_q, E^{(D)})`$ are isotropic and distinct (Step 3), so $`H^1(\mathbb Q_q, V) = \ell_q \oplus H^1_{\mathrm{ur}}`$ is a hyperbolic plane with $`\langle e_q, w_q \rangle = 1`$: if $`\langle e_q, w_q \rangle = 0`$ then $`e_q`$ would be in $`(H^1_{\mathrm{ur}})^\perp = H^1_{\mathrm{ur}}`$. In coordinates, for $`x = \lambda e_q + u\, w_q`$ and $`x' = \lambda' e_q + u'\, w_q`$,

```math
\langle x, x' \rangle_q = \lambda u' + u \lambda' .
```

- Global classes $`x, x' \in S^T`$ satisfy $`\sum_v \langle x_v, x'_v \rangle_v = 0`$ (the exact sequence $`0 \to \mathrm{Br}(\mathbb Q) \to \oplus_v \mathrm{Br}(\mathbb Q_v) \to \mathbb Q / \mathbb Z \to 0`$, as in the proof of PR Theorem 4.13(a)). At $`v \notin T`$ both classes lie in $`H^1_f(\mathbb Q_v, E_0)`$ (at 2 and $`d`$ by the definition of $`S^T`$, at $`p \mid n p_1`$ both vanish, at other $`v`$ both are unramified, at $`\infty`$ the group is 0), and the term is 0. So

```math
\sum_{q \in T} \bigl( \lambda_q(x)\, u_q(x') + u_q(x)\, \lambda_q(x') \bigr) = 0 \quad (x, x' \in S^T). \tag{R}
```

**Claim 2.** The map $`\lambda = (\lambda_q)_{q \in T} \colon S^T \to \mathbb F_2^k`$ has kernel $`A_s`$ (a class unramified at $`T`$ lies in $`W`$ with the conditions at 2 and $`d`$) and image $`N`$. Indeed, for $`a \in A_s`$, $`u_q(a) = \varphi_q(a)`$, and (R) with $`x' = a`$ gives $`\varphi(a) \cdot \lambda(x) = 0`$. So the image lies in $`N`$, and its dimension is $`\dim S^T - a = k - v = \dim N`$ (Step 4). So $`\lambda(S^T) = N`$: $`x_y`$ exists for every $`y \in N`$ and is unique modulo $`\ker \lambda = A_s`$, and $`S^T = A_s \oplus \langle x_{y_1}, \dots, x_{y_{k-v}} \rangle`$ for a basis $`y_b`$ of $`N`$.

## Step 6: the dimension

$`G_T = \{x \in S^T : u(x) = 0\}`$ (Step 3, and $`G_T \subset S^T`$). So $`\dim G_T = \dim S^T - \mathrm{rank}(u|_{S^T})`$. The map $`u`$ on the basis $`a_j`$, $`x_{y_b}`$ of $`S^T`$ has the rows of $`M`$ (for $`a_j`$, $`u(a_j) = \varphi(a_j)`$). Hence

```math
\dim G_T = (a - v + k) - \mathrm{rank}\, M . \qquad \text{(claim 3)}
```

## Step 7: the matrix is the Gram matrix of an alternating form

Let $`\Lambda = \mathrm{loc}_T(S^T) \subset \mathcal H = \oplus_{q \in T} H^1(\mathbb Q_q, V)`$, with $`\mathcal L_\ell = \oplus \ell_q`$ and $`\mathcal L_{\mathrm{ur}} = \oplus H^1_{\mathrm{ur}}`$. $`\mathcal H`$ has dimension $`2k`$ with the nondegenerate sum of the local pairings, and $`\mathcal L_\ell`$, $`\mathcal L_{\mathrm{ur}}`$ are transverse maximal isotropic subspaces. $`\Lambda \cong S^T / S_T`$ has dimension $`k`$ (Step 4) and is isotropic by (R). So **$`\Lambda`$ is a maximal isotropic subspace, and**

```math
\mathrm{Sel}_2(E^{(D)}) / S_T \cong \Lambda \cap \mathcal L_\ell, \qquad \mathrm{Sel}_2(E_0) / S_T \cong \Lambda \cap \mathcal L_{\mathrm{ur}} \quad (\dim = v),
```

the first because $`G_T = \{x \in S^T : \mathrm{loc}_T x \in \mathcal L_\ell\}`$ and the second because a class of $`S^T`$ with $`\mathrm{loc}_T x \in \mathcal L_{\mathrm{ur}}`$ is in $`A_s`$. This is the form of PR Theorem 4.13 and Remark 4.14 at the places of $`T`$: the Selmer group is the intersection of two maximal isotropic subspaces of a hyperbolic space of dimension $`2k`$, with the other places absorbed into $`\Lambda`$. (PR's quadratic form is not used below.)

**Symmetry.** For $`y, y' \in N`$, $`C(y, y') = \sum_{q \in \mathrm{supp}\, y'} u_q(x_y) = \sum_q u_q(x_y) \lambda_q(x_{y'})`$. By (R), $`C(y, y') + C(y', y) = 0`$. A change of $`x_y`$ by $`a \in A_s`$ changes $`C(y, \cdot)`$ by $`\varphi(a) \cdot y' = 0`$. So $`C`$ is a well-defined symmetric form on $`N`$, and the rows of $`X`$, taken modulo the row space of $`\Phi`$ ($`= \varphi(A_s) = N^\perp`$), are its Gram matrix: the row space of $`M`$ is $`N^\perp + \{C(y, \cdot)\}`$, and $`\mathrm{rank}\, M = v + \mathrm{rank}\, C`$.

**Zero diagonal.** Take $`y`$ supported on a circuit $`\sigma`$ ($`v_\sigma = |\sigma| - 1`$, so $`N_\sigma = \varphi_\sigma(A_s)^\perp = \langle 1_\sigma \rangle`$). By Step 4 for the subset $`\sigma`$, $`d_2(E^{(D_\sigma)}) = a - v_\sigma + \dim \ker C_\sigma \equiv a + |\sigma| \pmod 2`$, where $`C_\sigma`$ is the form of Step 7 for $`\sigma`$ on the line $`N_\sigma`$, and $`C_\sigma(1_\sigma, 1_\sigma) = C(y, y) = \sum_{q \in \sigma} u_q(x_y)`$. So $`\dim \ker C_\sigma \equiv |\sigma| - v_\sigma = 1`$: $`C_\sigma = 0`$ and $`C(y, y) = 0`$. A basis of $`N`$ from the reduced echelon form of $`\Phi`$ consists of such vectors (the vector of a free column $`f`$ is supported on $`f`$ and the pivot columns whose rows contain $`f`$, and these pivot columns are independent), and $`y \mapsto C(y, y)`$ is additive in characteristic 2 for a symmetric form. So $`C(y, y) = 0`$ for all $`y \in N`$: **$`C`$ is alternating, its rank is even, and** $`\dim G_T = a - v + \mathrm{corank}\, C \equiv a - v + (k - v) \equiv a + k \pmod 2`$. This is claim 4, and agrees with Kramer's parity of Step 4.

**The cases.** $`v = 0`$: $`N = \mathbb F_2^k`$, $`y = e_i`$ has $`\sigma = \{q_i\}`$, $`x_{e_i} = x^{(q_i)}`$, and $`C_{ij} = u_{q_j}(x^{(q_i)}) = \mu_{q_j}(x^{(q_i)}) = c(q_i, q_j)`$ for $`i \ne j`$ (the class is unramified at $`q_j`$), the symbol of (258). $`C_{ii} = 0`$ is the statement that all of $`S^{(q_i)}`$ lies in $`\ell_{q_i}`$ (Step 4 of (258)). The table of Statement follows by evaluating $`a - v + k - \mathrm{rank}\, M`$. $`\square`$

**The bordered matrix (claim 5).** $`B (\alpha, y) = (\Phi y,\ \Phi^{\mathsf T} \alpha + C y)`$ for $`\alpha \in \mathbb F_2^a`$, $`y \in \mathbb F_2^k`$. $`\Phi y = 0`$ means $`y \in N`$. $`\Phi^{\mathsf T} \alpha + C y = 0`$ is solvable in $`\alpha`$ exactly when $`C y \in \mathrm{row}(\Phi) = \varphi(A_s) = N^\perp`$, that is $`C(y, y') = 0`$ for all $`y' \in N`$: $`y`$ is in the radical of the form on $`N`$. The solutions $`\alpha`$ for one such $`y`$ form a coset of $`\ker \Phi^{\mathsf T}`$, of dimension $`a - v`$. So $`\dim \ker B = (a - v) + \mathrm{corank}(C|_N)`$, which with claim 4 is claim 5. $`C`$ exists: for a basis $`y_b`$ of $`N`$ completed by $`z_c`$ to a basis of $`\mathbb F_2^k`$, with $`P`$ the matrix of the basis, take $`C = P^{-\mathsf T} \mathrm{diag}(C_N, 0) P^{-1}`$; it is alternating as $`C_N`$ is.

For $`a = 1`$ ($`k`$ odd) $`B`$ is the matrix $`C`$ of (258) bordered by one row and column $`\varphi(\xi_E)`$: $`\xi_E`$ acts as a prime "at infinity". If every $`\varphi_q(\xi_E)`$ is an independent uniform bit and $`C`$ is uniform, $`B`$ is a uniform alternating matrix of size $`k + 1`$ (a uniform alternating matrix is a uniform border and a uniform block), and $`\dim \mathrm{Sel}_2`$ is the corank of a random alternating $`(k+1) \times (k+1)`$ matrix. This is the model of the statistics below.

## Step 8: the sign of $`D`$ and the symbol at both parities

**The twists by $`+m`$.** Steps 1 to 7 use the sign of $`D`$ only through $`s = (D/d)`$. For $`D = \epsilon m`$ with $`\epsilon = \pm 1`$, $`(D/d) = \epsilon\,(-1)^k`$ ($`(-1/d) = -1`$, $`(m/d) = (-1)^k`$), the class of $`D`$ at 2 is again one of the four unit classes, $`D`$ is ramified at each $`q \in T`$, and the base twist is the same, $`F = \mathbb Q(\sqrt{q'})`$ with $`q' = (-1)^k p_1 q_1 \cdots q_k`$ and $`D_0 = D q' \sim s\, n\, p_1`$. So the theorem holds for $`D = +m`$ ($`m`$ or $`4m`$ fundamental) with $`s = (-1)^k`$ in place of $`(-1)^{k+1}`$: the dimension is $`a_s - v + k - \mathrm{rank}\, M`$ with the data of the parity $`s`$. The script checks it by `ellrank` at $`D = +m`$.

**Proposition (the symbol does not depend on the parity).** Let $`Z_s`$ be the set of $`q`$ with $`\varphi_q = 0`$ on $`A_s`$, and $`c^{s}(q, q') = \mu_{q'}(x^{(q)}_s)`$ for $`q, q' \in Z_s`$, with $`x^{(q)}_s`$ the class of $`S^{(q)}`$ ramified at $`q`$ for the parity $`s`$. For $`q, q' \in Z_+ \cap Z_-`$, $`c^+(q, q') = c^-(q, q')`$.

*Proof.* Let $`W_2 = \{x \in W : x_2 \in \lambda_2\}`$ (no condition at $`d`$). The finite step finds $`W_2 = A_+ + A_-`$ at all five $`d`$ (dimension 1 at $`d = 11, 19, 67`$ where $`A_- = 0`$, and 2 at 43 and 163 where $`A_- = W`$). $`x^{(q)}_+`$ and $`x^{(q)}_-`$ are classes of $`H^1(G_{\{2,d,q\}}, V)`$ with $`\lambda_q = 1`$ and $`x_2 \in \lambda_2`$, so $`\eta = x^{(q)}_+ + x^{(q)}_-`$ is unramified at $`q`$, lies in $`W`$, and has $`\eta_2 \in \lambda_2`$: $`\eta \in W_2`$, $`\eta = \alpha_+ + \alpha_-`$ with $`\alpha_s \in A_s`$. For $`q' \in Z_+ \cap Z_-`$, $`\mu_{q'}(\alpha_s) = \varphi_{q'}(\alpha_s) = 0`$. So $`\mu_{q'}(x^{(q)}_+) = \mu_{q'}(x^{(q)}_-)`$. $`\square`$

*Consequence.* For $`T \subset Z_+ \cap Z_-`$, $`v = 0`$ at both parities and the matrix $`C_T`$ is the same. So

```math
\dim \mathrm{Sel}_2(E^{(-m)}) = a_s + \mathrm{corank}\, C_T, \qquad \dim \mathrm{Sel}_2(E^{(+m)}) = a_{-s} + \mathrm{corank}\, C_T ,
```

and the two differ by $`a_{-s} - a_s`$: for $`k`$ odd, $`-1`$ at $`d = 11, 19, 67`$ and $`+1`$ at 43 and 163, and the opposite for $`k`$ even. The script checks the equality of $`c^+`$ and $`c^-`$ at every pair of $`Z_+ \cap Z_-`$ with $`q, q' \le 800`$ or 1500.

## Step 9: rank 0 and the central value

**Corollary.** If $`\dim \mathrm{Sel}_2(E^{(-m)}) = 0`$ then $`L(E^{(-m)}, 1) \ne 0`$. By the theorem this holds exactly when $`v = a`$ and $`C`$ is nondegenerate on $`N`$.

*Proof.* $`E(\mathbb Q)/2 \subset \mathrm{Sel}_2 = 0`$ gives rank 0, and $`Ш[2] = 0`$ gives $`Ш[2^\infty] = 0`$ (a nonzero 2-primary torsion group has an element of order 2). In $`0 \to E(\mathbb Q) \otimes \mathbb Q_2 / \mathbb Z_2 \to \mathrm{Sel}_{2^\infty} \to Ш[2^\infty] \to 0`$ both ends vanish, so $`\mathrm{corank}_{\mathbb Z_2} \mathrm{Sel}_{2^\infty}(E^{(-m)}/\mathbb Q) = 0`$. $`E^{(-m)}`$ has CM by an order of $`K`$. BT Theorem 1.1 with $`p = 2`$ gives $`\mathrm{ord}_{s=1} L(s, E^{(-m)}) = 0`$. $`\square`$

**The family.** The condition "$`v = a`$ and $`C`$ nondegenerate on $`N`$" depends on $`(d, T)`$ only (Step 1). So for each such $`T`$, $`L(E^{(-m)}, 1) \ne 0`$ for every $`m = q_1 \cdots q_k n`$ or $`4 q_1 \cdots q_k n`$ with $`n`$ odd squarefree and every prime of $`n`$ inert in $`L`$: an infinite family. The same holds for $`D = +m`$ with the parity $`-s`$ (Step 8; $`E^{(+m)}`$ has CM and BT applies).

*Not claimed:* the BSD quotient of the corollary. Its oddness, and the 2-adic valuation of $`\sqrt{dm}\, L / \Omega`$, are data (see the check).

## The check

[inert_261.py](../laws/inert_261.py), output [inert_261.txt](../results/inert_261.txt), run as `uv run --with numpy --with sympy --with cypari2 python laws/inert_261.py [--step check|stats|app|stretch]`. Each block of the output file is headed by its command.

| step | what it computes |
|---|---|
| arith | the class group of $`L`$ (trivial, certified), $`\mathrm{Gal}(M/\mathbb Q) = S_3`$, every inert $`q`$ is $`\mathfrak q_1 \mathfrak q_2`$ (degrees 1, 2), the least prime inert in $`L`$ in each class mod 8 |
| base | $`a`$ for both parities, $`\xi_E`$; the lines at $`q`$ in the coordinates $`(\lambda_q, \mu_q)`$ for $`D = q, q\varepsilon, 1, \varepsilon`$ against $`m_q`$; $`\varphi_q(\xi_E) = 0 \iff P_E \in 2E(\mathbb F_q)`$ |
| gens | $`L(S, 2) = \mathbb F_2^g`$ from $`-1`$, the fundamental unit and a generator of each prime of $`L`$ over 2, $`d`$ and each $`q`$; the norm, the image modulo the lines at 2 and $`d`$ (by membership), and $`(\lambda_q, \mu_q)`$ are linear functionals |
| law | $`G_T`$ as the kernel of $`u`$ on $`S^T`$ ("direct"); $`a - v + k - \mathrm{rank}\, M`$ from the classes $`x_\sigma`$ of the subsets $`\sigma`$ ("law"); $`\mathrm{corank}\, B`$; asserts that $`C`$ is symmetric with zero diagonal |
| check | `ellrank` ($`r_2 + s`$) at the twist by $`-m`$ at $`n = 1`$ and at three $`n \ne 1`$ per set; at $`D = +m`$ with the other parity; (257) at $`k = 1`$ and the table of (258) at $`k = 2`$; three controls |
| stats | the dimension over the sets against the model, the matrix $`c`$ against random symmetric matrices, the Poonen–Rains laws |
| app | $`L(E^{(-m)}, 1)`$, $`L / \mathrm{bsd}`$ and $`\sqrt{dm}\, L / \Omega`$ from PARI |
| stretch | $`W_2 = A_+ + A_-`$; $`c`$ at both parities; $`c`$ against features and residue classes; the splitting of $`q'`$ in $`L(\sqrt{x^{(q)}})`$ |

## Results (data)

### Comparison with `ellrank`

`ellrank` ($`r_2 + s`$) agrees with the law at all 49324 sets of the three runs below, at all 144066 twists at $`n \ne 1`$ (three per set, $`n`$ a prime or a product of two primes of the cell below 400), and at all 14619 twists by $`D = +m`$ at the other parity: 0 failures. `ellrank([ellrankinit(E), F])` raised the PARI error at 0 twists, so `ellrank(F)` was not needed.

Sets of primes $`q \le 100`$, $`k = 1, \dots, 6`$ (at most 1500 sets per $`(d, k)`$, chosen at random above that):

| $`d`$ | $`k`$ | sets | twists at $`n \ne 1`$ | $`\dim \mathrm{Sel}_2`$: 0 / 2 / 4 / 6 | $`\max v`$ | $`\max |\sigma|`$ | flip | diagonal | (258) on 2 primes |
|---|---|---|---|---|---|---|---|---|---|
| 11 | 1 | 11 | 33 | 5 / 6 / 0 / 0 | 1 | 1 | 11 | 6 | n/a |
| 11 | 2 | 55 | 162 | 34 / 21 / 0 / 0 | 0 | 1 | 55 | 55 | n/a |
| 11 | 3 | 165 | 483 | 89 / 76 / 0 / 0 | 1 | 2 | 119 | 160 | 79 |
| 11 | 4 | 330 | 973 | 164 / 166 / 0 / 0 | 0 | 1 | 200 | 253 | 164 |
| 11 | 5 | 462 | 1356 | 238 / 223 / 1 / 0 | 1 | 2 | 334 | 346 | 239 |
| 11 | 6 | 462 | 1356 | 222 / 240 / 0 / 0 | 0 | 1 | 281 | 346 | 242 |
| 19 | 1 | 13 | 39 | 6 / 7 / 0 / 0 | 1 | 1 | 13 | 7 | n/a |
| 19 | 2 | 78 | 231 | 43 / 35 / 0 / 0 | 0 | 1 | 78 | 78 | n/a |
| 19 | 3 | 286 | 830 | 140 / 145 / 1 / 0 | 1 | 2 | 145 | 274 | 135 |
| 19 | 4 | 715 | 2082 | 370 / 342 / 3 / 0 | 0 | 1 | 423 | 527 | 312 |
| 19 | 5 | 1287 | 3760 | 669 / 614 / 4 / 0 | 1 | 2 | 707 | 912 | 613 |
| 19 | 6 | 1500 | 4386 | 755 / 740 / 5 / 0 | 0 | 1 | 846 | 1082 | 736 |
| 43 | 1 | 10 | 30 | 7 / 3 / 0 / 0 | 1 | 1 | 10 | 3 | n/a |
| 43 | 2 | 45 | 134 | 26 / 19 / 0 / 0 | 2 | 2 | 33 | 19 | n/a |
| 43 | 3 | 120 | 351 | 59 / 61 / 0 / 0 | 1 | 2 | 99 | 119 | 70 |
| 43 | 4 | 210 | 620 | 119 / 91 / 0 / 0 | 2 | 3 | 149 | 208 | 99 |
| 43 | 5 | 252 | 732 | 112 / 139 / 1 / 0 | 1 | 2 | 175 | 186 | 154 |
| 43 | 6 | 210 | 616 | 106 / 104 / 0 / 0 | 2 | 3 | 137 | 154 | 103 |
| 67 | 1 | 12 | 36 | 8 / 4 / 0 / 0 | 1 | 1 | 12 | 4 | n/a |
| 67 | 2 | 66 | 193 | 36 / 30 / 0 / 0 | 0 | 1 | 66 | 66 | n/a |
| 67 | 3 | 220 | 649 | 107 / 113 / 0 / 0 | 1 | 2 | 145 | 218 | 130 |
| 67 | 4 | 495 | 1439 | 236 / 256 / 3 / 0 | 0 | 1 | 363 | 371 | 223 |
| 67 | 5 | 792 | 2329 | 346 / 435 / 11 / 0 | 1 | 2 | 418 | 559 | 401 |
| 67 | 6 | 924 | 2696 | 382 / 529 / 13 / 0 | 0 | 1 | 540 | 665 | 425 |
| 163 | 1 | 16 | 47 | 10 / 6 / 0 / 0 | 1 | 1 | 16 | 6 | n/a |
| 163 | 2 | 120 | 350 | 65 / 55 / 0 / 0 | 2 | 2 | 80 | 55 | n/a |
| 163 | 3 | 560 | 1628 | 298 / 262 / 0 / 0 | 1 | 2 | 372 | 554 | 269 |
| 163 | 4 | 1500 | 4357 | 731 / 759 / 10 / 0 | 2 | 3 | 1061 | 1472 | 753 |
| 163 | 5 | 1500 | 4377 | 699 / 790 / 11 / 0 | 1 | 2 | 1008 | 1129 | 757 |
| 163 | 6 | 1500 | 4379 | 667 / 811 / 22 / 0 | 2 | 3 | 913 | 1106 | 763 |

Sets of 3 primes $`q \le 300`$ (2500 random sets per $`d`$):

| $`d`$ | $`k`$ | sets | twists at $`n \ne 1`$ | $`\dim \mathrm{Sel}_2`$: 0 / 2 / 4 / 6 | $`\max v`$ | $`\max |\sigma|`$ | flip | diagonal | (258) on 2 primes |
|---|---|---|---|---|---|---|---|---|---|
| 11 | 3 | 2500 | 7322 | 1204 / 1279 / 17 / 0 | 1 | 2 | 1690 | 2435 | 1143 |
| 19 | 3 | 2500 | 7300 | 1274 / 1216 / 10 / 0 | 1 | 2 | 1776 | 2466 | 1217 |
| 43 | 3 | 2500 | 7344 | 1108 / 1355 / 37 / 0 | 1 | 2 | 1595 | 2371 | 1197 |
| 67 | 3 | 2500 | 7306 | 1160 / 1334 / 6 / 0 | 1 | 2 | 1840 | 2455 | 1259 |
| 163 | 3 | 2500 | 7265 | 1109 / 1352 / 39 / 0 | 1 | 2 | 1542 | 2389 | 1216 |

Sets with $`\varphi_q = 0`$ at every prime ($`v = 0`$), and pairs at $`d = 43, 163`$ up to 1000:

| $`d`$ | $`k`$ | sets | twists at $`n \ne 1`$ | $`\dim \mathrm{Sel}_2`$: 0 / 2 / 4 / 6 | $`\max v`$ | $`\max |\sigma|`$ | flip | diagonal | (258) on 2 primes |
|---|---|---|---|---|---|---|---|---|---|
| 43 | 2 | 3321 | 9728 | 1316 / 1923 / 82 / 0 | 2 | 2 | 2264 | 2005 | n/a |
| 163 | 2 | 4000 | 11620 | 1646 / 2270 / 84 / 0 | 2 | 2 | 2788 | 2354 | n/a |
| 11 | 3 | 816 | 2404 | 0 / 730 / 86 / 0 | 0 | 1 | 410 | 542 | 526 |
| 11 | 5 | 1500 | 4390 | 0 / 1293 / 206 / 1 | 0 | 1 | 656 | 987 | 966 |
| 19 | 3 | 816 | 2377 | 0 / 738 / 78 / 0 | 0 | 1 | 410 | 531 | 530 |
| 19 | 5 | 1500 | 4375 | 0 / 1331 / 169 / 0 | 0 | 1 | 633 | 990 | 944 |
| 67 | 3 | 455 | 1338 | 0 / 411 / 44 / 0 | 0 | 1 | 243 | 308 | 282 |
| 67 | 5 | 1500 | 4389 | 0 / 1288 / 211 / 1 | 0 | 1 | 614 | 1065 | 919 |
| 43 | 3 | 1500 | 4395 | 0 / 1329 / 171 / 0 | 0 | 1 | 738 | 936 | 256 |
| 43 | 4 | 1500 | 4400 | 0 / 662 / 822 / 16 | 0 | 1 | 948 | 1161 | 696 |
| 43 | 5 | 1500 | 4392 | 0 / 1261 / 239 / 0 | 0 | 1 | 648 | 968 | 337 |
| 163 | 3 | 1500 | 4356 | 0 / 1326 / 174 / 0 | 0 | 1 | 737 | 972 | 240 |
| 163 | 4 | 1500 | 4364 | 0 / 699 / 790 / 11 | 0 | 1 | 991 | 1135 | 698 |
| 163 | 5 | 1500 | 4347 | 0 / 1238 / 261 / 1 | 0 | 1 | 684 | 1006 | 353 |

The columns flip, diagonal and (258) on 2 primes count the sets at which the control prediction differs from `ellrank` (one entry of $`M`$ flipped; the diagonal of $`C`$ set to 1; the law at the first two primes of the set, parity of (258)).

### Statistics

The model: $`\varphi_q`$ uniform in $`A_s^*`$, independent over $`q`$, and $`C`$ a uniform alternating matrix on $`N`$. For $`a = 1`$ it is the corank of a uniform alternating $`(k+1) \times (k+1)`$ matrix (script assert), for $`a = 0`$ that of a uniform alternating $`k \times k`$ matrix. The entries are the fractions of sets of $`k`$ primes $`q \le 200`$ with each dimension, $`\pm`$ the jackknife error over the primes (the sets share primes), and the model value in parentheses:

| $`d`$ | $`k`$ | $`a`$ | sets | dim 0 (model) | dim 2 (model) | dim 4 (model) |
|---|---|---|---|---|---|---|
| 11 | 3 | 1 | 1771 | 0.479 ± 0.042 (0.438) | 0.516 ± 0.038 (0.547) | 0.005 ± 0.006 (0.016) |
| 11 | 4 | 0 | 6000 | 0.475 ± 0.035 (0.438) | 0.517 ± 0.029 (0.547) | 0.008 ± 0.007 (0.016) |
| 19 | 3 | 1 | 2024 | 0.472 ± 0.034 (0.438) | 0.523 ± 0.030 (0.547) | 0.005 ± 0.005 (0.016) |
| 19 | 4 | 0 | 6000 | 0.457 ± 0.042 (0.438) | 0.533 ± 0.034 (0.547) | 0.011 ± 0.008 (0.016) |
| 43 | 3 | 1 | 1140 | 0.431 ± 0.065 (0.438) | 0.552 ± 0.050 (0.547) | 0.018 ± 0.016 (0.016) |
| 43 | 4 | 2 | 4845 | 0.458 ± 0.069 (0.410) | 0.526 ± 0.053 (0.566) | 0.017 ± 0.017 (0.024) |
| 67 | 3 | 1 | 1140 | 0.470 ± 0.036 (0.438) | 0.529 ± 0.035 (0.547) | 0.001 ± 0.002 (0.016) |
| 67 | 4 | 0 | 4845 | 0.451 ± 0.044 (0.438) | 0.538 ± 0.036 (0.547) | 0.011 ± 0.009 (0.016) |
| 163 | 3 | 1 | 3276 | 0.485 ± 0.033 (0.438) | 0.509 ± 0.029 (0.547) | 0.006 ± 0.005 (0.016) |
| 163 | 4 | 2 | 6000 | 0.465 ± 0.025 (0.410) | 0.526 ± 0.022 (0.566) | 0.009 ± 0.005 (0.024) |

Poonen and Rains, Proposition 2.6(c): for $`Z`$ uniform among the maximal isotropic subspaces of a hyperbolic space of dimension $`2n`$ and $`W`$ fixed, $`\dim (Z \cap W)`$ is a sum of independent Bernoulli variables $`B_i`$ with $`\Pr(B_i = 1) = 1/(2^{i-1} + 1)`$, $`i = 1, \dots, n`$. The script prints it at $`n = k`$ conditioned on the parity: at $`k = 4`$ it gives $`0.474, 0.519, 0.007`$ for dimensions $`0, 2, 4`$, against $`0.438, 0.547, 0.016`$ for a random alternating $`4 \times 4`$ matrix. The two differ because for $`a = 0`$ the Lagrangian $`\Lambda`$ is transverse to $`\mathcal L_{\mathrm{ur}}`$ ($`v = 0`$), and the corank is that of a graph of an alternating map, not of a uniform Lagrangian. As $`k \to \infty`$ the alternating corank tends to the parity-conditioned limit of Proposition 2.6(f), $`0.419, 0.559, 0.021, \dots`$ for even dimensions and $`0.839, 0.160, 0.001`$ for odd ones.

The matrix $`c`$ itself, on the primes $`q \le 600`$ ($`d = 11, 19, 67`$) or $`q \le 1500`$ ($`d = 43, 163`$) with $`\varphi_q = 0`$ ($`Z`$): the density of $`c = 1`$, and the $`z`$-score of the fraction of $`k`$-subsets whose principal submatrix has the smallest corank, against 200 random symmetric matrices with zero diagonal of the same size:

| $`d`$ | parity | $`|Z|`$ | density of $`c = 1`$ | $`z`$ of the corank-minimal fraction, $`k = 2, 3, 4`$ |
|---|---|---|---|---|
| 11 | even | 56 | 0.531 | +2.3, +2.6, +2.6 |
| 11 | odd | 30 | 0.554 | +2.1, +1.9, +1.8 |
| 19 | even | 54 | 0.508 | +0.5, +0.8, +0.8 |
| 19 | odd | 28 | 0.508 | +0.3, +0.4, +0.4 |
| 43 | even | 31 | 0.492 | -0.2, -0.7, -0.8 |
| 43 | odd | 61 | 0.501 | +0.1, +0.0, +0.0 |
| 67 | even | 52 | 0.508 | +0.5, +0.6, +0.6 |
| 67 | odd | 24 | 0.518 | +0.6, +0.4, +0.1 |
| 163 | even | 27 | 0.530 | +1.1, +1.1, +0.9 |
| 163 | odd | 59 | 0.513 | +1.1, +1.1, +1.1 |

### Rank 0 and the central value

At every twist of rank 0 by the law, $`L(E^{(-m)}, 1) \ne 0`$ (as BT Theorem 1.1 gives, Step 9), the quotient $`L / \mathrm{bsd}`$ of PARI is an odd integer, and $`v_2(\sqrt{dm}\, L / \Omega) = k + 1`$; at the twists of rank 2 the quotient is never an odd integer (either $`L = 0`$, or $`L \ne 0`$ with an even square). $`\Omega`$ is the real period of $`E`$ (`E.omega()[0]`, $`E(\mathbb R)`$ connected). The twists have $`|D| \le \min(10^5, 2.8 \cdot 10^6 / d)`$, where PARI's stack of 1.1 GB suffices for `ellL1`.

| $`d`$ | $`k`$ | $`\dim \mathrm{Sel}_2`$ | twists | $`L \ne 0`$ | $`L / \mathrm{bsd}`$ odd integer | $`v_2(\sqrt{dm}\, L / \Omega)`$: value (count) | largest $`m`$ |
|---|---|---|---|---|---|---|---|
| 11 | 1 | 0 | 14 | 14 | 14 | [(2, 14)] | 70132 |
| 11 | 1 | 2 | 6 | 4 | 0 | [(4, 3), (6, 1), (L = 0, 2)] | 24163 |
| 11 | 2 | 0 | 20 | 20 | 20 | [(3, 20)] | 82999 |
| 11 | 2 | 2 | 6 | 5 | 0 | [(5, 3), (7, 1), (9, 1), (L = 0, 1)] | 92852 |
| 11 | 3 | 0 | 20 | 20 | 20 | [(4, 20)] | 98623 |
| 11 | 3 | 2 | 6 | 5 | 0 | [(6, 4), (8, 1), (L = 0, 1)] | 78767 |
| 11 | 4 | 0 | 2 | 2 | 2 | [(5, 2)] | 97223 |
| 11 | 4 | 2 | 3 | 2 | 0 | [(7, 1), (9, 1), (L = 0, 1)] | 94367 |
| 19 | 1 | 0 | 15 | 15 | 15 | [(2, 15)] | 20687 |
| 19 | 1 | 2 | 6 | 3 | 0 | [(6, 3), (L = 0, 3)] | 58724 |
| 19 | 2 | 0 | 20 | 20 | 20 | [(3, 20)] | 76708 |
| 19 | 2 | 2 | 6 | 3 | 0 | [(5, 2), (7, 1), (L = 0, 3)] | 44255 |
| 19 | 3 | 0 | 20 | 20 | 20 | [(4, 20)] | 89835 |
| 19 | 3 | 2 | 6 | 4 | 0 | [(6, 3), (8, 1), (L = 0, 2)] | 80031 |
| 19 | 4 | 0 | 6 | 6 | 6 | [(5, 6)] | 95511 |
| 19 | 4 | 2 | 4 | 1 | 0 | [(7, 1), (L = 0, 3)] | 84747 |
| 43 | 1 | 0 | 10 | 10 | 10 | [(2, 10)] | 54931 |
| 43 | 1 | 2 | 6 | 4 | 0 | [(4, 2), (6, 1), (8, 1), (L = 0, 2)] | 48199 |
| 43 | 2 | 0 | 20 | 20 | 20 | [(3, 20)] | 58404 |
| 43 | 2 | 2 | 6 | 5 | 0 | [(5, 2), (7, 3), (L = 0, 1)] | 55759 |
| 43 | 3 | 0 | 20 | 20 | 20 | [(4, 20)] | 59015 |
| 43 | 3 | 2 | 6 | 4 | 0 | [(6, 2), (8, 2), (L = 0, 2)] | 61239 |
| 43 | 4 | 0 | 20 | 20 | 20 | [(5, 20)] | 64815 |
| 43 | 4 | 2 | 6 | 6 | 0 | [(11, 3), (7, 3)] | 62715 |
| 67 | 1 | 0 | 13 | 13 | 13 | [(2, 13)] | 25019 |
| 67 | 1 | 2 | 6 | 5 | 0 | [(4, 3), (6, 1), (8, 1), (L = 0, 1)] | 32399 |
| 67 | 2 | 0 | 20 | 20 | 20 | [(3, 20)] | 41107 |
| 67 | 2 | 2 | 6 | 5 | 0 | [(5, 2), (7, 3), (L = 0, 1)] | 38964 |
| 67 | 3 | 0 | 20 | 20 | 20 | [(4, 20)] | 40299 |
| 67 | 3 | 2 | 6 | 4 | 0 | [(10, 1), (6, 2), (8, 1), (L = 0, 2)] | 29876 |
| 67 | 4 | 0 | 20 | 20 | 20 | [(5, 20)] | 40260 |
| 67 | 4 | 2 | 6 | 5 | 0 | [(7, 5), (L = 0, 1)] | 40740 |
| 163 | 1 | 0 | 15 | 15 | 15 | [(2, 15)] | 8251 |
| 163 | 1 | 2 | 6 | 5 | 0 | [(4, 4), (6, 1), (L = 0, 1)] | 12319 |
| 163 | 2 | 0 | 20 | 20 | 20 | [(3, 20)] | 13243 |
| 163 | 2 | 2 | 6 | 6 | 0 | [(5, 4), (7, 1), (9, 1)] | 15355 |
| 163 | 3 | 0 | 20 | 20 | 20 | [(4, 20)] | 16891 |
| 163 | 3 | 2 | 6 | 5 | 0 | [(6, 3), (8, 2), (L = 0, 1)] | 15879 |
| 163 | 4 | 0 | 20 | 20 | 20 | [(5, 20)] | 16995 |
| 163 | 4 | 2 | 6 | 5 | 0 | [(11, 2), (7, 2), (9, 1), (L = 0, 1)] | 17043 |

### The symbol $`c`$

No closed form. See the results file, one line per $`d`$ and parity: the best affine combination over $`\mathbb F_2`$ of 13 symmetric features (Legendre symbols $`(q^*/q')`$, $`(2/\cdot)`$, $`(3/\cdot)`$, $`(5/\cdot)`$, $`q \bmod 4`$, $`m_q`$, $`g_q`$, as sums and products over the pair) agrees with $`c`$ no better than the best combination for permuted labels, and the classes of $`(q, q')`$ modulo $`4, 8, 24, d, 8d`$ are no purer than for permuted labels. The splitting of the degree-1 prime over $`q'`$ in the sextic $`L(\sqrt{x^{(q)}})`$ is $`c(q, q')`$ at all 120 tested pairs per $`d`$ and parity (`rnfidealprimedec`): this is the definition, now checked in a second way.


## What the proof rests on

- MR Theorem 2.7 (Kramer), Lemmas 2.2, 2.10, 2.11 and 3.2 and the argument of Proposition 3.3, read. Kramer's theorem and Mazur's Corollaries 4.4 and 4.6 (under 2.10(v) and 2.11) are cited through MR and not read.
- PR Proposition 4.10 (the images of local Kummer maps are maximal isotropic), the reciprocity of the Brauer group as used in the proof of Theorem 4.13(a), and Proposition 2.6(c) and (f) for the comparison laws, read. Local duality and the Euler characteristic formula (Steps 3 and 5), and Chebotarev (Step 4): standard, not re-read.
- BT Theorem 1.1 for the Corollary of Step 9.
- Steps 1 and 3 of [inert-257.md](inert-257.md) for the lines at 2 and $`q`$.
- The finite steps of the script: the class group of $`L`$, $`W`$, the lines at 2 and $`d`$, $`a`$, $`W_2 = A_+ + A_-`$, $`m_q`$ and $`\varphi_q`$ per $`q`$; the linear algebra over $`\mathbb F_2`$.
- Proved without the data: Theorem (261), the symmetry and zero diagonal of $`C`$, the bordered matrix, the twists by $`+m`$, the equality of $`c`$ at both parities, and the corollary of Step 9. Data only: the comparisons with `ellrank` (ranges in the tables), the statistics, the BSD quotients and $`v_2 = k + 1`$, and the absence of a closed form for $`c`$.
