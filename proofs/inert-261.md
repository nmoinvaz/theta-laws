# The 2-Selmer group of the twists by $`k`$ inert primes, law (261), and the 2-part of BSD at rank 0

The finite steps are in [inert_261.py](../laws/inert_261.py), output in [inert_261.txt](../results/inert_261.txt). The notation is that of [inert-257.md](inert-257.md) and [inert-258.md](inert-258.md). The numbers of lemmas are those of the arXiv versions.

- MR: Mazur and Rubin, "Ranks of twists of elliptic curves and Hilbert's tenth problem", Invent. Math. 181 (2010), [arXiv:0904.3709](https://arxiv.org/abs/0904.3709), §2 and §3.
- PR: Poonen and Rains, "Random maximal isotropic subspaces and Selmer groups", [arXiv:1009.0287](https://arxiv.org/abs/1009.0287), §2.2 and §4.
- BT: Burungale and Tian, "A rank zero $`p`$-converse to a theorem of Gross–Zagier, Kolyvagin and Rubin", [arXiv:2506.03465](https://arxiv.org/abs/2506.03465), Theorem 1.1.
- BF: Burungale and Flach, "The conjecture of Birch and Swinnerton-Dyer for certain elliptic curves with complex multiplication", [arXiv:2206.09874](https://arxiv.org/abs/2206.09874), Theorem 1.1 and Corollary 2.

Kramer's congruence (Trans. Amer. Math. Soc. 264 (1981) 121–135) is used only through MR Theorem 2.7, cited as stated.

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`K = \mathbb Q(\sqrt{-d})`$, $`E`$ the curve of conductor $`d^2`$ with CM by $`\mathcal O_K`$, $`L = \mathbb Q(\theta) = \mathbb Q(E[2])`$ of discriminant $`-4d`$, $`V = E[2]`$, $`f`$ the cubic $`x^3 + a_4 x + a_6`$ of $`E`$ with roots $`\theta_1, \theta_2, \theta_3`$, and $`M`$ the Galois closure of $`L`$. $`E^{(D)}`$ is the twist by $`D`$, and $`E^{(D)}[2] = V`$. Let $`T = \{q_1, \dots, q_k\}`$ be $`k \ge 1`$ distinct odd primes inert in $`K`$, $`\epsilon \in \{1, -1\}`$ and $`s = \epsilon (-1)^k`$. The **$`(T, \epsilon)`$-family** is the set of $`D = \epsilon m`$ with

```math
m = q_1 \cdots q_k\, n \ \text{or}\ 4 q_1 \cdots q_k\, n, \qquad n \text{ odd and squarefree}, \qquad \text{every } p \mid n \text{ inert in } L ,
```

and $`D`$ a fundamental discriminant. The primes $`p \mid n`$ are the primes $`p \nmid 2d`$ that split in $`K`$ with $`a_p`$ odd (the cell of (255)). Exactly one of the two integers gives a fundamental $`D`$, and $`n = 1`$ is allowed. The set $`\mathcal S = \{2, d\} \cup T`$ is the set of primes where the classes of $`\mathrm{Sel}_2`$ may ramify.

## Statement

Let $`W = H^1(G_{\{2,d\}}, V)`$, the group of classes of $`L(\{2, d\}, 2)`$ with square norm. It has 3 nonzero classes. Let $`\lambda_2 = H^1_f(\mathbb Q_2, E)`$, $`\lambda_d^{+} = H^1_f(\mathbb Q_d, E)`$ and $`\lambda_d^{-} = H^1_f(\mathbb Q_d, E^{(-1)})`$. For $`s = \pm 1`$ put

```math
A_s = \{x \in W : x_2 \in \lambda_2,\ x_d \in \lambda_d^{s}\}, \qquad a_s = \dim A_s ,
```

so $`A_+ = \langle \xi_E \rangle`$, with $`\xi_E`$ the Kummer class of $`P_E \in E(\mathbb Q) \setminus 2E(\mathbb Q)`$, and $`A_-`$ is the group $`A^-`$ of (258).

At a prime $`q`$ inert in $`K`$, $`q = \mathfrak q_1 \mathfrak q_2`$ in $`L`$ with degrees 1 and 2, and $`H^1(\mathbb Q_q, V) \subset L_q^\times / L_q^{\times 2} = (\mathbb Q_q^\times / \square) \times (\mathbb Q_{q^2}^\times / \square)`$ is the group of classes $`(x_1, x_2)`$ with $`x_1 N(x_2)`$ a square. For such a class put

```math
\lambda_q(x) = \mathrm{ord}_{\mathfrak q_2}(x) \bmod 2, \qquad \mu_q(x) = [x_1 \text{ is a nonsquare unit at } \mathfrak q_1], \qquad u_q(x) = \mu_q(x) + m_q \lambda_q(x),
```

with $`m_q = [f'(\theta_1) \text{ is a nonsquare in } \mathbb Q_q]`$ for the root $`\theta_1 \in \mathbb Z_q`$ of $`f`$. Fix $`s`$. Let $`\varphi_q = \mu_q|_{A_s}`$, $`\varphi = (\varphi_q)_{q \in T} \colon A_s \to \mathbb F_2^k`$, $`v = \mathrm{rank}\, \varphi`$ and $`Y = \varphi(A_s)^\perp \subset \mathbb F_2^k`$ for the standard dot product, so $`\dim Y = k - v`$. For $`y \in Y`$ with support $`\sigma`$, $`x_y`$ is a class of $`H^1(G_{\{2,d\} \cup \sigma}, V)`$ with the conditions of $`A_s`$ at 2 and $`d`$, none at $`\sigma`$, and $`\lambda_q(x_y) = y_q`$. Let $`\Phi`$ have the rows $`\varphi(a_j)`$ for a basis $`a_j`$ of $`A_s`$, and $`X`$ the rows $`u(x_y) = (u_q(x_y))_{q \in T}`$ for $`y`$ in a basis of $`Y`$. Put $`\mathcal M = \binom{\Phi}{X}`$.

**Theorem (261).** For every $`k \ge 1`$, $`T`$, $`\epsilon`$ and $`D`$ of the $`(T, \epsilon)`$-family, with $`s = \epsilon (-1)^k`$ and $`a = a_s`$:

1. $`\mathrm{Sel}_2(E^{(D)})`$ is one subgroup $`G_{T,s} \subset H^1(\mathbb Q, V)`$ that depends on $`(d, T, s)`$ only.
2. $`x_y`$ exists, and is unique modulo $`A_s`$, for every $`y \in Y`$.
3. $`\dim \mathrm{Sel}_2(E^{(D)}) = a - v + k - \mathrm{rank}_{\mathbb F_2} \mathcal M`$.
4. Modulo the row space of $`\Phi`$ the rows of $`X`$ are the Gram matrix $`C(y, y') = \sum_{q \in \mathrm{supp}\, y'} u_q(x_y)`$ of a symmetric form on $`Y`$, and the form is alternating. So $`\mathrm{rank}\, \mathcal M = v + \mathrm{rank}\, C`$, $`\mathrm{rank}\, C`$ is even, and $`\dim \mathrm{Sel}_2(E^{(D)}) = a - v + \mathrm{corank}\, C \equiv a + k \pmod 2`$.
5. Let $`C`$ also denote any alternating $`k \times k`$ matrix over $`\mathbb F_2`$ whose form restricts to that of claim 4 on $`Y`$ (one exists, and it is unique where $`v = 0`$). Then $`\dim \mathrm{Sel}_2(E^{(D)}) = \mathrm{corank}\, B`$ for the alternating matrix $`B = \begin{pmatrix} 0_{a \times a} & \Phi \\ \Phi^{\mathsf T} & C \end{pmatrix}`$ of size $`a + k`$.
6. $`a_+ = 1`$. $`a_- = 0`$ at $`d = 11, 19, 67`$ and $`a_- = 2`$ at $`d = 43, 163`$.

For $`D = -m`$ this is $`s = 1`$ for $`k`$ odd and $`s = -1`$ for $`k`$ even.

**Where $`v = 0`$.** $`Y = \mathbb F_2^k`$, $`x_{e_i}`$ is the class $`x^{(q_i)}`$ of (258) (ramified at $`q_i`$ only), and $`C = (c(q_i, q_j))`$ is the symmetric matrix with zero diagonal of (258): $`\dim \mathrm{Sel}_2 = a + \mathrm{corank}\, C`$.

**Where $`v \gt 0`$.** The primes with $`\varphi_q = 0`$ give $`y = e_q`$. The other vectors of a basis of $`Y`$ are supported on circuits: sets $`\sigma`$ of primes whose $`\varphi_q`$ satisfy exactly one relation, $`\sum_{q \in \sigma} \varphi_q = 0`$, with every proper subset independent. Since $`\dim A_s^* = a \le 2`$, a circuit has at most 3 elements. For $`a = 1`$ these are the pairs with $`\varphi_q = \varphi_{q'} = 1`$. For $`a = 2`$ they are the pairs with $`\varphi_q = \varphi_{q'} \ne 0`$ and the triples with $`\varphi_q + \varphi_{q'} + \varphi_{q''} = 0`$, all three nonzero. The entries of $`C`$ are the symbols $`u_{q''}(x_\sigma)`$ of the class $`x_\sigma`$ at the other primes.

**Cases.**

- $`k = 1`$, $`s = 1`$: $`v = 1`$ gives $`Y = 0`$, $`\mathcal M = \Phi = (1)`$, dimension $`1 - 1 + 1 - 1 = 0`$. $`v = 0`$ gives $`C = (0)`$ and dimension 2. This is (257).
- $`k = 2`$, $`s = -1`$: $`a = 0`$ has $`v = 0`$ and dimension 2 if $`c = 0`$, 0 if $`c = 1`$. For $`a = 2`$: $`v = 2`$ gives dimension 0; $`v = 1`$ gives $`Y`$ a line, $`C = 0`$ (alternating) and dimension $`2 - 1 + 1 = 2`$; $`v = 0`$ gives 4 if $`c = 0`$ and 2 if $`c = 1`$. This is the table of (258).
- $`k = 3`$, $`s = 1`$: $`v = 0`$ gives $`1 + \mathrm{corank}\, C \in \{2, 4\}`$ with $`C`$ a $`3 \times 3`$ alternating matrix. $`v = 1`$ gives $`\mathrm{corank}\, C \in \{0, 2\}`$ with $`C`$ on the plane $`Y = \varphi(\xi_E)^\perp`$. Where $`\varphi_q(\xi_E) = 1`$ at all three primes, $`Y = \langle e_1 + e_2, e_2 + e_3 \rangle`$ and the one bit $`C(y_1, y_2)`$ needs the classes $`x_{\{q_1, q_2\}}`$ and $`x_{\{q_2, q_3\}}`$. It is not a function of the symbols $`c(q_i, q_j)`$, which do not exist there.

**Corollary (the 2-part of BSD).** Let $`\epsilon = -1`$, and suppose $`\dim \mathrm{Sel}_2(E^{(-m)}) = 0`$, that is $`v = a`$ and $`C`$ nondegenerate on $`Y`$. Then for every $`m`$ of the $`(T, -1)`$-family, $`L(E^{(-m)}, 1) \ne 0`$, $`Ш(E^{(-m)})`$ is finite of odd order, and

```math
\frac{\sqrt{dm}\, L(E^{(-m)}, 1)}{\Omega} = 2^{k + 1}\, \#Ш(E^{(-m)}),
```

with $`\Omega`$ the real period of $`E`$. So $`v_2(\sqrt{dm}\, L / \Omega) = k + 1`$ exactly.

## Step 1: the Selmer group is a subgroup of $`H^1(G_{\mathcal S}, V)`$

As in Step 1 of [inert-257.md](inert-257.md).

- At $`p \mid n`$: $`p`$ is inert in $`L`$, so $`\mathrm{Frob}_p`$ has order 3 and $`V^{G_p} = 0`$. $`V`$ is self-dual by the Weil pairing, so $`H^2(\mathbb Q_p, V)`$ is dual to $`V^{G_p} = 0`$, and $`h^1 = h^0 + h^2 = 0`$ for $`p`$ odd. Every class is trivial at $`p`$.
- At $`p \notin \mathcal S`$, $`p \nmid n`$: $`E^{(D)}`$ has good reduction and $`H^1_f = H^1_{\mathrm{ur}}`$ (MR Lemma 2.2(ii)).
- At $`\infty`$: $`\Delta_E \lt 0`$ as $`L`$ has one real place, so $`\Delta_{E^{(D)}} = D^6 \Delta_E \lt 0`$ and $`E^{(D)}(\mathbb R)`$ is connected. $`H^1(\mathbb R, V) = 0`$: complex conjugation swaps two of the three nonzero points of $`V`$, so $`V`$ is the free module $`\mathbb F_2[C_2]`$.

So $`\mathrm{Sel}_2(E^{(D)}) = \{x \in H^1(G_{\mathcal S}, V) : x_2 \in \lambda_2(D),\ x_d \in \lambda_d(D),\ x_q \in \ell_q(D)\ (q \in T)\}`$, with $`\lambda_v(D) = \ell_v(D) = H^1_f(\mathbb Q_v, E^{(D)})`$. The primes of $`n`$ add no condition and no freedom.

- **At $`d`$.** $`(-1/d) = -1`$. By reciprocity for $`d \equiv 3 \pmod 4`$, $`(q/d) = (-d/q) = -1`$ for $`q \in T`$ and $`(p/d) = 1`$ for $`p \mid n`$. So $`(D/d) = \epsilon (-1)^k = s`$: $`D`$ is a square at $`d`$ if $`s = 1`$ and a nonsquare unit if $`s = -1`$, and $`\lambda_d(D) = \lambda_d^{s}`$.
- **At 2.** $`D`$ is in one of the four unit classes of $`\mathbb Q_2^\times / \square`$ ($`D \equiv 1 \pmod 4`$ gives 1 or 5 mod 8, and $`D = 4 m'`$ with $`m' \equiv 3 \pmod 4`$ gives 3 or 7). Step 2 gives $`\lambda_2(D) = \lambda_2`$ in all four.
- **At $`q \in T`$.** $`q \,\|\, D`$, and by Step 3 of (257) $`\ell_q(D)`$ is one line $`\ell_q`$, the same for both ramified classes of $`D`$ at $`q`$.

So $`\mathrm{Sel}_2(E^{(D)}) = G_{T,s} := \{x \in H^1(G_{\mathcal S}, V) : x_2 \in \lambda_2,\ x_d \in \lambda_d^s,\ x_q \in \ell_q\ (q \in T)\}`$ depends on $`(d, T, s)`$ only. This is claim 1. The sign of $`D`$ enters only through $`s`$.

## Step 2: the base group (finite)

The script finds, with the class group of $`L`$ trivial and certified by `bnfcertify`, that $`W`$ has 3 nonzero classes (dimension 2: the five generators $`-1`$, the fundamental unit, one prime over 2 and two over $`d`$, cut by the three norm conditions $`-1, 2, d`$). It finds the lines $`\lambda_2`$ (the image of $`E^{(D)}(\mathbb Q_2)/2`$ is the line of $`E`$ for the four classes of $`D`$), $`\lambda_d^{\pm}`$ (dimension 1), and

| $`d`$ | 11 | 19 | 43 | 67 | 163 |
|---|---|---|---|---|---|
| $`a_+`$ | 1 | 1 | 1 | 1 | 1 |
| $`a_-`$ | 0 | 0 | 2 | 0 | 2 |

This is claim 6. The sampled points give the images exactly, as the dimensions are known. At 2, $`E^{(D)}(\mathbb Q_2) \cong \mathbb Z_2 \times (\text{odd})`$ since $`V^{G_2} = 0`$ ($`L \otimes \mathbb Q_2`$ is a field: one prime over 2, totally ramified), so the image is a line. At $`d`$, $`d = \mathfrak P_1^2 \mathfrak P_2`$ gives one root of $`f`$ in $`\mathbb Q_d`$, and $`\dim H^1_f = \dim E(\mathbb Q_d)[2] = 1`$ (MR Lemma 2.2(i)).

**Controls.** The lines at 2 of $`E^{(D)}`$ for $`D = \pm 2, \pm 6, \pm 10`$ are not the line of $`E`$, at all six values and all five $`d`$: the restriction to odd $`m`$ is needed. $`A_+ \ne A_-`$ at all five $`d`$: the class of $`D`$ at $`d`$ changes the group.

## Step 3: the lines at $`q`$ in coordinates

Let $`q \in T`$. $`\mathrm{Frob}_q`$ is a transposition of $`V`$, so $`H^1(\mathbb Q_q, V)`$ has dimension $`h^0 + h^2 = 1 + 1 = 2`$. For a class of $`H^1(\mathbb Q_q, V)`$ the norm condition gives $`\mathrm{ord}(x_1)`$ even and $`\mu_q(x) = [\text{the unit part of } x_2 \text{ is a nonsquare in } \mathbb F_{q^2}]`$, as $`N \colon \mathbb F_{q^2}^\times \to \mathbb F_q^\times`$ is $`u \mapsto u^{q+1}`$, a square exactly for squares. The map $`(\lambda_q, \mu_q) \colon H^1(\mathbb Q_q, V) \to \mathbb F_2^2`$ is injective: if both vanish, $`x_1`$ is a square unit, the unit part of $`x_2`$ is a square and its valuation is even, so $`x`$ is trivial. It is an isomorphism by dimension. Then:

- $`H^1_{\mathrm{ur}}(\mathbb Q_q, V) = \{\lambda_q = 0\} = \{0, w_q\}`$ with $`\mu_q(w_q) = 1`$. By MR Lemma 2.2(ii) this is $`H^1_f(\mathbb Q_q, E_0)`$ for every $`E_0`$ with good reduction at $`q`$.
- $`\ell_q = \{0, e_q\}`$ with $`\lambda_q(e_q) = 1`$ and $`\mu_q(e_q) = m_q`$. By Step 3(b) and (c) of (257), $`\ell_q = \langle \delta_D(P_q) \rangle`$ for the point $`P_q = (D \theta_1, 0)`$ of order 2 over $`\mathbb Q_q`$, and $`\delta_D(P_q)`$ is $`D (\theta_1 - \theta_2)`$ at $`\mathfrak q_2`$. Write $`D = q w`$, $`w \in \mathbb Z_q^\times`$, and $`\beta = \theta_1 - \theta_2`$. For a model of $`E`$ good at $`q`$ the monic cubic $`g = x^3 + (b_2/4) x^2 + (b_4/2) x + b_6/4`$, whose roots $`e_i`$ are the $`x`$-coordinates of the points of order 2, has discriminant $`\Delta / 16`$, a $`q`$-unit, so its roots are distinct mod $`q`$. The short model $`y^2 = f(x)`$ has $`x_f = 36 x + 3 b_2`$, so $`\theta_i = 36 e_i + 3 b_2`$ and $`\beta = 36 (e_1 - e_2)`$ with $`e_1 - e_2`$ a unit, and $`\mathrm{ord}(\beta)`$ is even (0, or 2 at $`q = 3`$). So $`\lambda_q = 1`$ and $`\mu_q = \chi_{\mathbb F_{q^2}}(w \beta_0) = \chi_{\mathbb F_{q^2}}(\beta_0)`$ for the unit part $`\beta_0`$, as $`w \in \mathbb F_q^\times`$ is a square in $`\mathbb F_{q^2}`$. And $`\chi_{\mathbb F_{q^2}}(\beta_0) = \chi_{\mathbb F_q}(N(\beta_0))`$, the symbol of $`N(\beta) = (\theta_1 - \theta_2)(\theta_1 - \theta_3) = f'(\theta_1)`$. So $`\mu_q(e_q) = m_q`$ for every $`D`$.

In these coordinates $`x = \lambda_q(x)\, e_q + u_q(x)\, w_q`$, so

```math
x_q \in \ell_q \iff u_q(x) = 0, \qquad x_q \in H^1_{\mathrm{ur}} \iff \lambda_q(x) = 0 .
```

The script checks at every inert $`q \le 200`$ and the five $`d`$ that the image of $`E^{(D)}(\mathbb Q_q)/2`$ for $`D = q`$ and $`q \eta`$ ($`\eta`$ a nonsquare mod $`q`$) is one line with $`\lambda_q = 1`$, $`\mu_q = m_q`$, and that the image for $`D = 1`$ and $`\eta`$ has $`\lambda_q = 0`$, $`\mu_q = 1`$.

**Control.** With $`u_q = \mu_q`$ ($`m_q`$ dropped) the group $`\{u = 0\}`$ on $`S^T`$ has the wrong rank against `ellrank` at 135 of the 276 sets of $`k \le 2`$ primes at $`d = 11`$, and at 65 to 139 sets per $`d`$ in the table below. The reciprocity sum of Step 5 does not see $`m_q`$: it is unchanged by $`u \mapsto u + c \lambda`$. So $`m_q`$ enters only through the line $`\ell_q`$, in the dimension and in the diagonal of $`C`$.

## Step 4: the comparison and the relaxed group

Let $`p_1`$ be a prime inert in $`L`$ with $`p_1 \equiv (-1)^k q_1 \cdots q_k \pmod 8`$ and $`p_1 \nmid 2 d n q_1 \cdots q_k`$. It exists by Chebotarev, as $`M \cap \mathbb Q(\zeta_8) = \mathbb Q`$: the only proper normal subfield of $`M`$ is $`K`$, which is none of $`\mathbb Q(i), \mathbb Q(\sqrt 2), \mathbb Q(\sqrt{-2})`$ as $`d \gt 2`$ is a prime. The script lists the least $`p_1`$ in each class mod 8. Put

```math
q' = (-1)^k p_1 q_1 \cdots q_k, \qquad F = \mathbb Q(\sqrt{q'}), \qquad D_0 = D q' \sim s\, n\, p_1, \qquad E_0 = E^{(D_0)}, \qquad E_0^F \cong E^{(D)} .
```

$`q'`$ does not depend on $`\epsilon`$. $`D_0`$ and $`D`$ have the same class at 2 and at $`d`$, as $`q' \equiv 1 \pmod 8`$ and $`(q'/d) = 1`$. The places, for $`E_0`$ and $`F`$ (MR Lemmas 2.10 and 2.11):

| place $`v`$ | $`k`$ odd ($`q' \lt 0`$, $`F`$ imaginary) | $`k`$ even ($`q' \gt 0`$, $`F`$ real) | $`\delta_v`$ |
|---|---|---|---|
| 2 | $`q' \equiv 1 \pmod 8`$, splits: 2.10(i) | same | 0 |
| $`d`$ | $`(q'/d) = (-1)^k \prod (q_i/d)\, (p_1/d) = (-1)^k (-1)^k \cdot 1 = 1`$, splits: (i) | same | 0 |
| $`\infty`$ | ramified, $`\Delta_{E_0} \lt 0`$: (iv) | splits: (i) | 0 |
| $`p_1`$ | ramified, $`E_0(\mathbb Q_{p_1})[2] = V^{G_{p_1}} = 0`$: (ii) | same | 0 |
| $`p \mid n`$ | unramified, $`E_0(\mathbb Q_p)[2] = 0`$: (ii) | same | 0 |
| $`q \in T`$ | good reduction, $`F`$ ramified: 2.11, $`H^1_f(E_0) \cap H^1_f(E_0^F) = 0`$ | same | $`\dim E_0(\mathbb Q_q)[2] = 1`$ |
| any other $`v`$ | good reduction, $`F`$ unramified: (v) | same | 0 |

Here $`(p_1/d) = (-d/p_1) = 1`$ as $`p_1`$ splits in $`K`$. The hypotheses of MR Proposition 3.3 fail at $`p_1`$ and at $`p \mid n`$ (additive reduction, not split in $`F`$). The proof below uses MR only through Lemma 2.10 off $`T`$, Lemma 2.11 on $`T`$, Lemma 3.2 and Theorem 2.7, and Proposition 3.3 is not needed as stated.

**Sel$`_2(E_0) = A_s`$.** A class of $`\mathrm{Sel}_2(E_0)`$ is unramified at $`T`$, trivial at $`p \mid n p_1`$ ($`H^1(\mathbb Q_p, V) = 0`$ as in Step 1, for $`p_1`$ too), and has the conditions of $`E_0`$ at 2 and $`d`$, which are those of $`A_s`$. So it lies in $`W`$ with those conditions, and conversely.

Let $`S^T`$, $`S_T`$ be the relaxed and strict groups of $`E_0`$ at $`T`$ (MR Definition 3.1). By the same argument,

```math
S^T = \{x \in H^1(G_{\mathcal S}, V) : x_2 \in \lambda_2,\ x_d \in \lambda_d^s\}, \qquad G_{T,s} \subset S^T, \qquad S_T = \ker \varphi \subset A_s :
```

a class with $`x_q = 0`$ at every $`q \in T`$ is unramified there, so lies in $`A_s`$, and $`x_q = 0`$ means $`\mu_q = \varphi_q = 0`$. By MR Lemma 3.2 and Lemma 2.2(i),

```math
\dim S^T = \dim S_T + \sum_{q \in T} \dim H^1_f(\mathbb Q_q, E_0) = (a - v) + k .
```

By MR Theorem 2.7 and the table, $`d_2(E^{(D)}) \equiv d_2(E_0) + k = a + k \pmod 2`$.

**The same for a subset.** Let $`\sigma \subseteq T`$. Take $`p_1`$ in the class $`(-1)^{|\sigma|} \prod_\sigma q`$ mod 8, $`q'_\sigma = (-1)^{|\sigma|} p_1 \prod_\sigma q`$, $`D_0 = s\, n\, p_1`$ and the target $`D_\sigma = s (-1)^{|\sigma|}\, n \prod_{q \in \sigma} q`$ (any sign, odd, so in one of the four unit classes at 2). $`(D_\sigma / d) = s (-1)^{|\sigma|} (-1)^{|\sigma|} = s`$. The table is the same with $`\sigma`$ for $`T`$, and $`\mathrm{Sel}_2(E_0) = A_s`$ again. So $`\dim S^\sigma = a - v_\sigma + |\sigma|`$ with $`v_\sigma = \mathrm{rank}\, \varphi_\sigma`$, $`d_2(E^{(D_\sigma)}) \equiv a + |\sigma| \pmod 2`$, and $`\mathrm{Sel}_2(E^{(D_\sigma)}) = \{x \in S^\sigma : u_q(x) = 0\ (q \in \sigma)\}`$, by Steps 1 and 3 for $`D_\sigma`$ ($`q \,\|\, D_\sigma`$ for $`q \in \sigma`$, and $`E^{(D_\sigma)}`$ has good reduction at $`q \in T \setminus \sigma`$).

## Step 5: reciprocity

Let $`\langle\ ,\ \rangle_v`$ be the pairing on $`H^1(\mathbb Q_v, V)`$ from the cup product and the Weil pairing $`V \times V \to \mu_2`$ (the unique nondegenerate alternating form on $`V`$, the same for every twist), with values in $`H^2(\mathbb Q_v, \mu_2) = \tfrac12 \mathbb Z / \mathbb Z`$. It is nondegenerate (Tate local duality), and alternating: it is the bilinear form of the quadratic form $`q_v`$ of PR Corollary 4.6, so $`\langle x, x \rangle = 2 q_v(x) = 0`$. For every elliptic curve $`E'/\mathbb Q`$ with $`E'[2] = V`$ the group $`H^1_f(\mathbb Q_v, E')`$ is its own annihilator (PR Proposition 4.10 with $`A = E'`$ and $`\lambda = [2]`$, Example 4.17; the proof is Tate local duality, at every local field).

At $`q \in T`$ the lines $`H^1_{\mathrm{ur}} = H^1_f(\mathbb Q_q, E_0)`$ and $`\ell_q = H^1_f(\mathbb Q_q, E^{(D)})`$ are isotropic and distinct (Step 3). If $`\langle e_q, w_q \rangle = 0`$ then $`e_q \in (H^1_{\mathrm{ur}})^\perp = H^1_{\mathrm{ur}}`$, which is false. So $`H^1(\mathbb Q_q, V) = \ell_q \oplus H^1_{\mathrm{ur}}`$ is a hyperbolic plane, and for $`x = \lambda e_q + u\, w_q`$, $`x' = \lambda' e_q + u'\, w_q`$,

```math
\langle x, x' \rangle_q = \lambda u' + u \lambda' .
```

For global $`x, x' \in S^T`$, $`\sum_v \langle x_v, x'_v \rangle_v = 0`$ (the sum of the invariants of a global Brauer class, as in the proof of PR Theorem 4.13(a)). At $`v \notin T`$ both classes lie in $`H^1_f(\mathbb Q_v, E_0)`$ (at 2 and $`d`$ by the definition of $`S^T`$, at $`p \mid n p_1`$ both vanish, at other $`v`$ both are unramified, at $`\infty`$ the group is 0), which is isotropic, so the term is 0. So

```math
\sum_{q \in T} \bigl( \lambda_q(x)\, u_q(x') + u_q(x)\, \lambda_q(x') \bigr) = 0 \quad (x, x' \in S^T). \tag{R}
```

**Claim 2.** The map $`\lambda = (\lambda_q)_{q \in T} \colon S^T \to \mathbb F_2^k`$ has kernel $`A_s`$ (a class unramified at $`T`$ lies in $`W`$ with the conditions at 2 and $`d`$). For $`a' \in A_s`$, $`u_q(a') = \varphi_q(a')`$, and (R) with $`x' = a'`$ gives $`\varphi(a') \cdot \lambda(x) = 0`$. So $`\lambda(S^T) \subset Y`$, and $`\dim \lambda(S^T) = \dim S^T - a = k - v = \dim Y`$. So $`\lambda(S^T) = Y`$: $`x_y`$ exists for every $`y \in Y`$ and is unique modulo $`A_s`$, and $`S^T = A_s \oplus \langle x_{y_1}, \dots, x_{y_{k-v}} \rangle`$ for a basis $`y_b`$ of $`Y`$.

## Step 6: the dimension

$`G_{T,s} = \{x \in S^T : u(x) = 0\}`$ (Step 3, and $`G_{T,s} \subset S^T`$), and $`u`$ is linear on $`S^T`$. On the basis $`a_j`$, $`x_{y_b}`$ of $`S^T`$ it has the rows of $`\mathcal M`$ ($`u(a_j) = \varphi(a_j)`$). Hence

```math
\dim G_{T,s} = (a - v + k) - \mathrm{rank}\, \mathcal M . \qquad \text{(claim 3)}
```

This step and the last one use no Kramer congruence.

## Step 7: the matrix is the Gram matrix of an alternating form

**Symmetry.** For $`y, y' \in Y`$, $`C(y, y') = \sum_q u_q(x_y) \lambda_q(x_{y'})`$. By (R), $`C(y, y') + C(y', y) = 0`$. A change of $`x_y`$ by $`a' \in A_s`$ changes $`C(y, \cdot)`$ by $`\varphi(a') \cdot y' = 0`$, as $`y' \in Y = \varphi(A_s)^\perp`$. So $`C`$ is a well-defined symmetric form on $`Y`$. The row space of $`\Phi`$ is $`\varphi(A_s) = Y^\perp`$, and the rows of $`X`$ modulo $`Y^\perp`$ are the functionals $`C(y, \cdot)`$ on $`Y`$. So $`\mathrm{rank}\, \mathcal M = v + \mathrm{rank}\, C`$ and $`\dim G_{T,s} = a - v + \mathrm{corank}\, C`$.

**Zero diagonal.** Let $`\sigma`$ be a circuit and $`y = 1_\sigma`$, so that $`Y_\sigma = \varphi_\sigma(A_s)^\perp = \langle 1_\sigma \rangle`$ and $`v_\sigma = |\sigma| - 1`$. The class $`x_y`$ is unramified outside $`\{2, d\} \cup \sigma`$, so it lies in $`S^\sigma`$, and it is the class $`x_\sigma`$ of Step 4 for $`\sigma`$. By Steps 5 and 6 for $`\sigma`$ and Step 4 for $`\sigma`$,

```math
d_2(E^{(D_\sigma)}) = a - v_\sigma + \dim \ker C_\sigma \equiv a + |\sigma| \pmod 2,
```

where $`C_\sigma`$ is the form on the line $`Y_\sigma`$, $`C_\sigma(1_\sigma, 1_\sigma) = C(y, y)`$. So $`\dim \ker C_\sigma \equiv |\sigma| - v_\sigma = 1`$: $`C_\sigma = 0`$ and $`C(y, y) = 0`$.

A basis of $`Y`$ of circuit vectors exists. Put $`\Phi`$ in reduced echelon form, with columns indexed by the primes of $`T`$. For a free column $`f`$ the kernel vector is $`y_f = e_f + \sum_{p \in P} e_p`$, with $`P`$ the pivot columns whose row has a 1 in column $`f`$. In $`\Phi`$ the column $`f`$ is the sum of the columns of $`P`$, which are independent, so the relation is unique and no proper subset of $`\sigma = \{f\} \cup P`$ is dependent: $`\sigma`$ is a circuit. These vectors are a basis of $`Y`$. Since $`C`$ is symmetric, $`y \mapsto C(y, y)`$ is additive in characteristic 2, so $`C(y, y) = 0`$ on all of $`Y`$. **$`C`$ is alternating**, its rank is even, and $`\dim G_{T,s} = a - v + \mathrm{corank}\, C \equiv a - v + (k - v) \equiv a + k \pmod 2`$. This is claim 4, and agrees with Kramer's parity of Step 4.

**The cases.** $`v = 0`$: $`Y = \mathbb F_2^k`$, $`y = e_i`$ has $`\sigma = \{q_i\}`$, $`x_{e_i} = x^{(q_i)}`$, and $`C_{ij} = u_{q_j}(x^{(q_i)}) = \mu_{q_j}(x^{(q_i)}) = c(q_i, q_j)`$ for $`i \ne j`$ (the class is unramified at $`q_j`$), the symbol of (258). $`C_{ii} = 0`$ is the statement that all of $`S^{(q_i)}`$ lies in $`\ell_{q_i}`$ (Step 4 of (258)). The table of the Statement follows by evaluating $`a - v + k - \mathrm{rank}\, \mathcal M`$.

**The bordered matrix (claim 5).** $`B (\alpha, y) = (\Phi y,\ \Phi^{\mathsf T} \alpha + C y)`$ for $`\alpha \in \mathbb F_2^a`$, $`y \in \mathbb F_2^k`$. $`\Phi y = 0`$ means $`y \in Y`$. $`\Phi^{\mathsf T} \alpha + C y = 0`$ is solvable in $`\alpha`$ exactly when $`C y \in \mathrm{row}(\Phi) = Y^\perp`$, that is $`C(y, y') = 0`$ for all $`y' \in Y`$: $`y`$ is in the radical of the form on $`Y`$. The solutions $`\alpha`$ for one such $`y`$ form a coset of $`\ker \Phi^{\mathsf T}`$, of dimension $`a - v`$. So $`\dim \ker B = (a - v) + \mathrm{corank}(C|_Y)`$, which is claim 5. $`C`$ exists: for a basis $`y_b`$ of $`Y`$ completed by $`z_c`$ to a basis of $`\mathbb F_2^k`$, with $`P`$ the matrix of the basis, take $`C = P^{-\mathsf T} \mathrm{diag}(C_Y, 0) P^{-1}`$. It is alternating as $`C_Y`$ is.

For $`a = 1`$ the matrix $`B`$ is the matrix $`C`$ of (258) bordered by one row and column $`\varphi(\xi_E)`$: $`\xi_E`$ acts as a prime "at infinity". If every $`\varphi_q(\xi_E)`$ is an independent uniform bit and $`C`$ is uniform, $`B`$ is a uniform alternating matrix of size $`k + 1`$ and $`\dim \mathrm{Sel}_2`$ is its corank. This is a model (see the data), not a proved statement.

## Step 8: the symbol at both parities

Let $`Z_s`$ be the set of $`q`$ with $`\varphi_q = 0`$ on $`A_s`$, and $`c^{s}(q, q') = \mu_{q'}(x^{(q)}_s)`$ for $`q, q' \in Z_s`$, with $`x^{(q)}_s`$ the class of $`S^{(q)}`$ ramified at $`q`$ for the parity $`s`$.

**Proposition.** For $`q, q' \in Z_+ \cap Z_-`$, $`c^+(q, q') = c^-(q, q')`$.

*Proof.* Let $`W_2 = \{x \in W : x_2 \in \lambda_2\}`$ (no condition at $`d`$). The finite step finds $`W_2 = A_+ + A_-`$ at all five $`d`$ (dimension 1 at $`d = 11, 19, 67`$, where $`A_- = 0`$, and 2 at 43 and 163, where $`A_- = W`$). $`x^{(q)}_\pm`$ are classes of $`H^1(G_{\{2,d,q\}}, V)`$ with $`\lambda_q = 1`$ and $`x_2 \in \lambda_2`$, so $`\eta = x^{(q)}_+ + x^{(q)}_-`$ is unramified at $`q`$ and lies in $`W_2`$: $`\eta = \alpha_+ + \alpha_-`$ with $`\alpha_s \in A_s`$. For $`q' \in Z_+ \cap Z_-`$, $`\mu_{q'}(\alpha_s) = \varphi_{q'}(\alpha_s) = 0`$. So $`\mu_{q'}(x^{(q)}_+) = \mu_{q'}(x^{(q)}_-)`$. $`\square`$

**Consequence.** For $`T \subset Z_+ \cap Z_-`$, $`v = 0`$ at both parities and the matrix $`C_T`$ is the same. So for $`m`$ fixed,

```math
\dim \mathrm{Sel}_2(E^{(-m)}) = a_{s} + \mathrm{corank}\, C_T, \qquad \dim \mathrm{Sel}_2(E^{(+m)}) = a_{-s} + \mathrm{corank}\, C_T ,
```

with $`s = (-1)^{k+1}`$. The two differ by $`a_{-s} - a_s`$.

## Step 9: rank 0 and the central value

**Corollary.** If $`\dim \mathrm{Sel}_2(E^{(D)}) = 0`$ then $`L(E^{(D)}, 1) \ne 0`$. By the theorem this holds exactly when $`v = a`$ and $`C`$ is nondegenerate on $`Y`$.

*Proof.* $`E^{(D)}(\mathbb Q)/2 \subset \mathrm{Sel}_2 = 0`$ gives rank 0, and $`Ш[2] = 0`$ gives $`Ш[2^\infty] = 0`$ (a nonzero 2-primary torsion group has an element of order 2). In $`0 \to E^{(D)}(\mathbb Q) \otimes \mathbb Q_2 / \mathbb Z_2 \to \mathrm{Sel}_{2^\infty} \to Ш[2^\infty] \to 0`$ both ends vanish, so $`\mathrm{corank}_{\mathbb Z_2} \mathrm{Sel}_{2^\infty}(E^{(D)}/\mathbb Q) = 0`$. $`E^{(D)}`$ has CM by an order of $`K`$, and BT Theorem 1.1 with $`p = 2`$ (E defined over $`\mathbb Q`$) gives $`\mathrm{ord}_{s=1} L(s, E^{(D)}) = 0`$. $`\square`$

The condition depends on $`(d, T, s)`$ only (Step 1), so for each such $`T`$, $`L(E^{(D)}, 1) \ne 0`$ at every $`D`$ of the $`(T, \epsilon)`$-family: an infinite family.

## Step 10: the 2-part of BSD

Let $`\epsilon = -1`$, $`\dim \mathrm{Sel}_2(E^{(-m)}) = 0`$, and $`E' = E^{(-m)}`$ in its minimal model with real period $`\Omega(E')`$. The steps of [inert-254.md](inert-254.md) apply, as they use of $`d`$ only $`d \equiv 3 \pmod 8`$ (true at all five $`d`$) and the local checks at all five $`d`$ of [inert_sha.py](../laws/inert_sha.py).

1. **BSD for $`E'`$** (254, Step 1; BF Corollary 2, which covers every CM curve over $`\mathbb Q`$ with $`L \ne 0`$). By Step 9, $`L(E', 1) \ne 0`$. So $`E'(\mathbb Q)`$ and $`Ш(E')`$ are finite and $`L(E', 1)/\Omega(E') = \#Ш(E')\, \prod_p c_p(E') / \#E'(\mathbb Q)^2`$.
2. **No torsion** (254, Step 2). $`E'(\mathbb Q) = 0`$.
3. **Tamagawa numbers at the odd primes of $`m`$** (254, Step 3). $`c_p(E')`$ is 1 plus the number of roots of the 2-division cubic of $`E`$ mod $`p`$. At $`q \in T`$, inert in $`K`$, $`\mathrm{Frob}_q`$ is a transposition and the cubic has one root: $`c_q = 2`$. At $`p \mid n`$, $`p`$ splits in $`K`$ and is inert in $`L`$: $`\mathrm{Frob}_p`$ is a 3-cycle, the cubic has no root and $`c_p = 1`$. So $`\prod_{p \mid m,\ p \text{ odd}} c_p = 2^k`$.
4. **The terms at 2 and $`d`$** (254, Step 4). With $`R(m) = \sqrt{dm}\, \Omega(E') / \Omega`$: $`R(m) = 1`$ as $`8 \nmid m`$ ($`m`$ is odd or $`4 \cdot`$ odd), $`c_2(E') = 1`$ and $`c_d(E') = 2`$, both classes of $`-m`$ at $`d`$.
5. **$`Ш`$ is odd.** $`Ш[2] = 0`$ (Step 9).

So $`\sqrt{dm}\, L(E', 1) / \Omega = R(m) \cdot L(E', 1)/\Omega(E') = 1 \cdot \#Ш \cdot c_2 c_d\, 2^k = 2^{k+1}\, \#Ш`$, with $`\#Ш`$ odd. $`\square`$

The proof rests on the local terms of 254 Step 4, checked by PARI in all classes (not proved in a closed form), and on BF. Step `bsd` of the script compares the formula with PARI's BSD quotient (below).

## The check

[inert_261.py](../laws/inert_261.py), output [inert_261.txt](../results/inert_261.txt), run as `uv run --with numpy --with sympy --with cypari2 python laws/inert_261.py --step <step> [--d ...] [--k ...] [--Q ..] [--nsample ..] [--zonly] [--workers 4]`. Each block of the output file is headed by its command. Each step has a control (a mutant that must fail).

| step | what it checks | control (fails) |
|---|---|---|
| `arith` | $`L`$ has one real place, one prime over 2, $`d = \mathfrak P_1^2 \mathfrak P_2`$; class group of $`L`$ trivial, certified; $`\mathrm{Gal}(M/\mathbb Q) = S_3`$; every inert $`q`$ is $`\mathfrak q_1 \mathfrak q_2`$; $`W`$ has 3 nonzero classes; least $`p_1`$ in each class mod 8 | the primes split in $`K`$ are not $`\mathfrak q_1 \mathfrak q_2`$ |
| `base` | $`a_\pm`$, $`\xi_E`$; $`\varphi_q(\xi_E) = 0 \iff P_E \in 2E(\mathbb F_q)`$ | the line at 2 for $`D = \pm 2, \pm 6, \pm 10`$; $`A_+ \ne A_-`$ |
| `local` | the line $`\ell_q`$ in the coordinates $`(\lambda_q, \mu_q)`$, $`D = q, q\eta, 1, \eta`$, $`q \le 200`$; $`\{u = 0\}`$ against `ellrank` at the sets of $`k \le 2`$ primes | $`u = \mu`$ (no $`m_q`$) |
| `compare` | $`\mathrm{Sel}_2(E^{(s n p_1)}) = A_s`$; $`q'`$, $`p_1`$, $`D q' \sim s n p_1`$; $`\dim S^T = a - v + k`$; $`a - v \le \dim \le a + k - 2v`$ and parity | $`s`$ reversed in $`E_0`$; $`p_1 \equiv q_1 \cdots q_k`$; $`\dim S^T = a + k`$ |
| `recip` | (R) on pairs of a basis of $`S^T`$; $`\lambda(S^T) = Y`$; $`u(x_y + a) = u(x_y) + \varphi(a)`$; $`C(y,y) = 0`$ at every $`y \in Y`$ | the form with $`\lambda\lambda'`$ added |
| `law` | $`G_{T,s}`$ as $`\ker u`$ on $`S^T`$, as $`a - v + k - \mathrm{rank}\,\mathcal M`$ and as $`\mathrm{corank}\, B`$, against `ellrank` at $`n = 1`$, $`n \ne 1`$ and $`D = +m`$; $`C`$ symmetric with zero diagonal; parity; (257), (258) | one entry of $`\mathcal M`$ flipped; diagonal set to 1; (258) on the first two primes |
| `sign` | $`W_2 = A_+ + A_-`$; $`c^+ = c^-`$; law at $`D = \epsilon m`$ with $`s = \epsilon (-1)^k`$ against `ellrank` | $`A_+ \cap A_-`$; $`c^+(q,q')`$ against $`c^-(q,q'')`$; $`s`$ reversed |
| `bsd` | Step 10 against PARI: $`L`$, $`L/\mathrm{bsd}`$, local terms, torsion, $`R`$, $`\sqrt{dm}\, L/\Omega = 2^{k+1}\, L/\mathrm{bsd}`$ | $`2^k`$ in place of $`2^{k+1}`$; the twists of rank 2 |
| `stats` | the law against the model and Poonen–Rains; $`c`$ against random symmetric matrices | the null draws |
| `stretch` | $`c`$ against features and residue classes; splitting of $`q'`$ in $`L(\sqrt{x^{(q)}})`$ | permuted labels |

`ellrank([ellrankinit(E), F])` raised the PARI error at 0 twists of the `law` step, so `ellrank(F)` was not needed there. The `compare`, `local` and `sign` steps call `ellrank(F)` directly.

## Results (data)

### Comparison with `ellrank`

`ellrank` ($`r_2 + s`$) agrees with the law at all 49324 sets of the runs below, at all 144066 twists at $`n \ne 1`$ (three per set, $`n`$ a prime or a product of two primes of the cell below 400), and at all 14619 twists by $`D = +m`$ at the other parity: 0 failures at $`-m`$ and 0 at $`+m`$. The columns *flip*, *diagonal* and *(258) on 2 primes* count the sets at which the control prediction differs from `ellrank`: one entry of $`\mathcal M`$ flipped; the diagonal of $`C`$ set to 1; the law of (258) at the first two primes of the set. Each run is headed by its command; sets are all sets of primes $`q \le Q`$, or at most `--nsample` random ones, and `--zonly` keeps the primes with $`\varphi_q = 0`$.

`--step law --k 1 2 3 4 5 6 --Q 100 --workers 3`

| $`d`$ | $`k`$ | sets | twists at $`n \ne 1`$ | $`\dim \mathrm{Sel}_2`$: 0 / 2 / 4 / 6 | $`\max v`$ | $`\max \lvert\sigma\rvert`$ | flip | diagonal | (258) on 2 primes |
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

`--step law --k 3 --Q 300 --nsample 2500 --workers 3`

| $`d`$ | $`k`$ | sets | twists at $`n \ne 1`$ | $`\dim \mathrm{Sel}_2`$: 0 / 2 / 4 / 6 | $`\max v`$ | $`\max \lvert\sigma\rvert`$ | flip | diagonal | (258) on 2 primes |
|---|---|---|---|---|---|---|---|---|---|
| 11 | 3 | 2500 | 7322 | 1204 / 1279 / 17 / 0 | 1 | 2 | 1690 | 2435 | 1143 |
| 19 | 3 | 2500 | 7300 | 1274 / 1216 / 10 / 0 | 1 | 2 | 1776 | 2466 | 1217 |
| 43 | 3 | 2500 | 7344 | 1108 / 1355 / 37 / 0 | 1 | 2 | 1595 | 2371 | 1197 |
| 67 | 3 | 2500 | 7306 | 1160 / 1334 / 6 / 0 | 1 | 2 | 1840 | 2455 | 1259 |
| 163 | 3 | 2500 | 7265 | 1109 / 1352 / 39 / 0 | 1 | 2 | 1542 | 2389 | 1216 |

`--step law --d 43 163 --k 2 --Q 1000 --nsample 4000 --workers 3`

| $`d`$ | $`k`$ | sets | twists at $`n \ne 1`$ | $`\dim \mathrm{Sel}_2`$: 0 / 2 / 4 / 6 | $`\max v`$ | $`\max \lvert\sigma\rvert`$ | flip | diagonal | (258) on 2 primes |
|---|---|---|---|---|---|---|---|---|---|
| 43 | 2 | 3321 | 9728 | 1316 / 1923 / 82 / 0 | 2 | 2 | 2264 | 2005 | n/a |
| 163 | 2 | 4000 | 11620 | 1646 / 2270 / 84 / 0 | 2 | 2 | 2788 | 2354 | n/a |

`--step law --d 11 19 67 --k 3 5 --zonly --Q 400 --nsample 1500 --workers 3`

| $`d`$ | $`k`$ | sets | twists at $`n \ne 1`$ | $`\dim \mathrm{Sel}_2`$: 0 / 2 / 4 / 6 | $`\max v`$ | $`\max \lvert\sigma\rvert`$ | flip | diagonal | (258) on 2 primes |
|---|---|---|---|---|---|---|---|---|---|
| 11 | 3 | 816 | 2404 | 0 / 730 / 86 / 0 | 0 | 1 | 410 | 542 | 526 |
| 11 | 5 | 1500 | 4390 | 0 / 1293 / 206 / 1 | 0 | 1 | 656 | 987 | 966 |
| 19 | 3 | 816 | 2377 | 0 / 738 / 78 / 0 | 0 | 1 | 410 | 531 | 530 |
| 19 | 5 | 1500 | 4375 | 0 / 1331 / 169 / 0 | 0 | 1 | 633 | 990 | 944 |
| 67 | 3 | 455 | 1338 | 0 / 411 / 44 / 0 | 0 | 1 | 243 | 308 | 282 |
| 67 | 5 | 1500 | 4389 | 0 / 1288 / 211 / 1 | 0 | 1 | 614 | 1065 | 919 |

`--step law --d 43 --k 3 4 5 --zonly --Q 1000 --nsample 1500 --workers 3`

| $`d`$ | $`k`$ | sets | twists at $`n \ne 1`$ | $`\dim \mathrm{Sel}_2`$: 0 / 2 / 4 / 6 | $`\max v`$ | $`\max \lvert\sigma\rvert`$ | flip | diagonal | (258) on 2 primes |
|---|---|---|---|---|---|---|---|---|---|
| 43 | 3 | 1500 | 4395 | 0 / 1329 / 171 / 0 | 0 | 1 | 738 | 936 | 256 |
| 43 | 4 | 1500 | 4400 | 0 / 662 / 822 / 16 | 0 | 1 | 948 | 1161 | 696 |
| 43 | 5 | 1500 | 4392 | 0 / 1261 / 239 / 0 | 0 | 1 | 648 | 968 | 337 |

`--step law --d 163 --k 3 4 5 --zonly --Q 1000 --nsample 1500 --workers 3`

| $`d`$ | $`k`$ | sets | twists at $`n \ne 1`$ | $`\dim \mathrm{Sel}_2`$: 0 / 2 / 4 / 6 | $`\max v`$ | $`\max \lvert\sigma\rvert`$ | flip | diagonal | (258) on 2 primes |
|---|---|---|---|---|---|---|---|---|---|
| 163 | 3 | 1500 | 4356 | 0 / 1326 / 174 / 0 | 0 | 1 | 737 | 972 | 240 |
| 163 | 4 | 1500 | 4364 | 0 / 699 / 790 / 11 | 0 | 1 | 991 | 1135 | 698 |
| 163 | 5 | 1500 | 4347 | 0 / 1238 / 261 / 1 | 0 | 1 | 684 | 1006 | 353 |

The other steps, counts per $`d`$ (all assert-checked; the controls fail where counted):

| $`d`$ | `local`: primes $`q`$ / $`m_q = 1`$ / sets $`k \le 2`$ / control fails | `compare`: $`E_0`$ twists / sets / $`s`$ reversed fails / $`p_1`$ fails / $`S^T`$ fails | `recip`: sets / pairs / $`y`$ / control fails | `sign`: pairs of $`c`$ / twists $`\pm m`$ / control $`c^+(q,q'')`$ / $`s`$ reversed fails |
|---|---|---|---|---|
| 11 | 23 / 12 / 276 / 135 | 108 / 246 / 108 / 131 / 117 | 246 / 1230 / 2199 / 199 | 1260 / 280 / 610 of 1224 / 280 |
| 19 | 24 / 12 / 300 / 139 | 108 / 253 / 108 / 133 / 117 | 253 / 1242 / 2223 / 189 | 1260 / 398 / 630 of 1224 / 398 |
| 43 | 20 / 10 / 210 / 74 | 120 / 235 / 120 / 130 / 232 | 235 / 1238 / 1294 / 136 | 930 / 176 / 426 of 899 / 176 |
| 67 | 20 / 11 / 210 / 107 | 108 / 252 / 108 / 132 / 127 | 252 / 1207 / 2168 / 193 | 930 / 438 / 416 of 899 / 438 |
| 163 | 28 / 14 / 406 / 65 | 92 / 256 / 92 / 136 / 250 | 256 / 1296 / 1334 / 127 | 702 / 502 / 342 of 675 / 502 |

At every run all asserts pass, with no failures at the twists and the controls failing at the counts shown.

### Rank 0 and the 2-part of BSD

At every twist of rank 0 by the law, $`L(E^{(-m)}, 1) \ne 0`$, and the corollary of Step 10 holds against PARI: $`L/\mathrm{bsd}`$ is an odd integer (a square), the local terms are $`R = 1`$, $`c_2 = 1`$, $`c_d = 2`$, $`c_q = 2`$ at $`q \in T`$, $`c_p = 1`$ at $`p \mid n`$, there is no torsion, and $`\sqrt{dm}\, L/\Omega = 2^{k+1}\, L/\mathrm{bsd}`$ exactly, at 579 twists. At the 213 twists of rank 2 the quotient is never an odd integer. $`\Omega`$ is the real period of $`E`$ (`E.omega()[0]`, $`E(\mathbb R)`$ connected). The twists have $`m \le \min(10^5, 2.8 \cdot 10^6 / d)`$, where PARI's stack of 1.1 GB suffices for `ellL1`.

| $`d`$ | $`k`$ | $`\dim \mathrm{Sel}_2`$ | twists | $`L \ne 0`$ | $`L/\mathrm{bsd}`$ odd integer | a square | largest $`m`$ | control |
|---|---|---|---|---|---|---|---|---|
| 11 | 1 | 0 | 14 | 14 | 14 | 14 | 70132 | $`2^k`$: fails at 14 of 14 |
| 11 | 1 | 2 | 9 | 6 | 0 | 6 | 49403 | odd integer at 0 of 9 |
| 11 | 2 | 0 | 52 | 52 | 52 | 52 | 94615 | $`2^k`$: fails at 52 of 52 |
| 11 | 2 | 2 | 14 | 9 | 0 | 9 | 56068 | odd integer at 0 of 14 |
| 11 | 3 | 0 | 33 | 33 | 33 | 33 | 98515 | $`2^k`$: fails at 33 of 33 |
| 11 | 3 | 2 | 14 | 10 | 0 | 10 | 49623 | odd integer at 0 of 14 |
| 11 | 4 | 0 | 2 | 2 | 2 | 2 | 97223 | $`2^k`$: fails at 2 of 2 |
| 11 | 4 | 2 | 2 | 1 | 0 | 1 | 94367 | odd integer at 0 of 2 |
| 19 | 1 | 0 | 15 | 15 | 15 | 15 | 20687 | $`2^k`$: fails at 15 of 15 |
| 19 | 1 | 2 | 9 | 6 | 0 | 6 | 58724 | odd integer at 0 of 9 |
| 19 | 2 | 0 | 52 | 52 | 52 | 52 | 89311 | $`2^k`$: fails at 52 of 52 |
| 19 | 2 | 2 | 14 | 10 | 0 | 10 | 73927 | odd integer at 0 of 14 |
| 19 | 3 | 0 | 45 | 45 | 45 | 45 | 96015 | $`2^k`$: fails at 45 of 45 |
| 19 | 3 | 2 | 14 | 11 | 0 | 11 | 96276 | odd integer at 0 of 14 |
| 19 | 4 | 0 | 2 | 2 | 2 | 2 | 95511 | $`2^k`$: fails at 2 of 2 |
| 19 | 4 | 2 | 2 | 0 | 0 | 0 | 84747 | odd integer at 0 of 2 |
| 43 | 1 | 0 | 10 | 10 | 10 | 10 | 54931 | $`2^k`$: fails at 10 of 10 |
| 43 | 1 | 2 | 10 | 8 | 0 | 8 | 48199 | odd integer at 0 of 10 |
| 43 | 2 | 0 | 52 | 52 | 52 | 52 | 56855 | $`2^k`$: fails at 52 of 52 |
| 43 | 2 | 2 | 14 | 12 | 0 | 12 | 61451 | odd integer at 0 of 14 |
| 43 | 3 | 0 | 45 | 45 | 45 | 45 | 62335 | $`2^k`$: fails at 45 of 45 |
| 43 | 3 | 2 | 14 | 12 | 0 | 12 | 54327 | odd integer at 0 of 14 |
| 43 | 4 | 0 | 10 | 10 | 10 | 10 | 64815 | $`2^k`$: fails at 10 of 10 |
| 43 | 4 | 2 | 3 | 3 | 0 | 3 | 62715 | odd integer at 0 of 3 |
| 67 | 1 | 0 | 13 | 13 | 13 | 13 | 25019 | $`2^k`$: fails at 13 of 13 |
| 67 | 1 | 2 | 7 | 6 | 0 | 6 | 32399 | odd integer at 0 of 7 |
| 67 | 2 | 0 | 52 | 52 | 52 | 52 | 40963 | $`2^k`$: fails at 52 of 52 |
| 67 | 2 | 2 | 14 | 12 | 0 | 12 | 37271 | odd integer at 0 of 14 |
| 67 | 3 | 0 | 52 | 52 | 52 | 52 | 38335 | $`2^k`$: fails at 52 of 52 |
| 67 | 3 | 2 | 14 | 11 | 0 | 11 | 40467 | odd integer at 0 of 14 |
| 67 | 4 | 0 | 6 | 6 | 6 | 6 | 34980 | $`2^k`$: fails at 6 of 6 |
| 67 | 4 | 2 | 11 | 9 | 0 | 9 | 21255 | odd integer at 0 of 11 |
| 163 | 1 | 0 | 15 | 15 | 15 | 15 | 8251 | $`2^k`$: fails at 15 of 15 |
| 163 | 1 | 2 | 12 | 11 | 0 | 11 | 12319 | odd integer at 0 of 12 |
| 163 | 2 | 0 | 52 | 52 | 52 | 52 | 17119 | $`2^k`$: fails at 52 of 52 |
| 163 | 2 | 2 | 14 | 14 | 0 | 14 | 9844 | odd integer at 0 of 14 |
| 163 | 3 | 0 | 52 | 52 | 52 | 52 | 16555 | $`2^k`$: fails at 52 of 52 |
| 163 | 3 | 2 | 14 | 13 | 0 | 13 | 12324 | odd integer at 0 of 14 |
| 163 | 4 | 0 | 5 | 5 | 5 | 5 | 10815 | $`2^k`$: fails at 5 of 5 |
| 163 | 4 | 2 | 8 | 8 | 0 | 8 | 15295 | odd integer at 0 of 8 |

### Statistics and the symbol $`c`$

The model: $`\varphi_q`$ uniform in $`A_s^*`$, independent over $`q`$, and $`C`$ a uniform alternating matrix on $`Y`$. For $`a = 1`$ it is the corank of a uniform alternating $`(k+1) \times (k+1)`$ matrix (script assert), for $`a = 0`$ that of a uniform alternating $`k \times k`$ matrix. The entries are the fractions of sets of $`k`$ primes $`q \le 200`$ with each dimension, $`\pm`$ the jackknife error over the primes, and the model value in parentheses:

| $`d`$ | $`k`$ | $`a`$ | sets | dim 0 (model) | dim 2 (model) | dim 4 (model) |
|---|---|---|---|---|---|---|
| 11 | 3 | 1 | 1771 | 0.479 ± 0.042 (0.438) | 0.516 ± 0.038 (0.547) | 0.005 ± 0.006 (0.016) |
| 11 | 4 | 0 | 6000 | 0.475 ± 0.035 (0.438) | 0.517 ± 0.029 (0.547) | 0.008 ± 0.007 (0.016) |
| 19 | 3 | 1 | 2024 | 0.472 ± 0.034 (0.438) | 0.523 ± 0.030 (0.547) | 0.005 ± 0.005 (0.016) |
| 19 | 4 | 0 | 6000 | 0.457 ± 0.042 (0.438) | 0.533 ± 0.034 (0.547) | 0.011 ± 0.008 (0.016) |
| 67 | 3 | 1 | 1140 | 0.470 ± 0.036 (0.438) | 0.529 ± 0.035 (0.547) | 0.001 ± 0.002 (0.016) |
| 67 | 4 | 0 | 4845 | 0.451 ± 0.044 (0.438) | 0.538 ± 0.036 (0.547) | 0.011 ± 0.009 (0.016) |
| 43 | 3 | 1 | 1140 | 0.431 ± 0.065 (0.438) | 0.552 ± 0.050 (0.547) | 0.018 ± 0.016 (0.016) |
| 43 | 4 | 2 | 4845 | 0.458 ± 0.069 (0.410) | 0.526 ± 0.053 (0.566) | 0.017 ± 0.017 (0.024) |
| 163 | 3 | 1 | 3276 | 0.485 ± 0.033 (0.438) | 0.509 ± 0.029 (0.547) | 0.006 ± 0.005 (0.016) |
| 163 | 4 | 2 | 6000 | 0.465 ± 0.025 (0.410) | 0.526 ± 0.022 (0.566) | 0.009 ± 0.005 (0.024) |

Poonen and Rains, Proposition 2.6(c): for $`Z`$ uniform among the maximal isotropic subspaces of a hyperbolic space of dimension $`2n`$ and $`W`$ fixed, $`\dim (Z \cap W)`$ is a sum of independent Bernoulli variables with $`\Pr(B_i = 1) = 1/(2^{i-1} + 1)`$. At $`k = 4`$ it gives $`0.474, 0.519, 0.007`$ for dimensions 0, 2, 4 against $`0.438, 0.547, 0.016`$ for a random alternating $`4 \times 4`$ matrix. They differ because for $`a = 0`$ the Lagrangian $`\Lambda`$ is transverse to $`\mathcal L_{\mathrm{ur}}`$ ($`v = 0`$). The fit is data, not proof: the isotropy used in Step 7 is for the bilinear form, and the independence of the $`\varphi_q`$ and of the entries of $`C`$ is not proved.

The matrix $`c`$ on the primes with $`\varphi_q = 0`$ ($`q \le 600`$ for $`d = 11, 19, 67`$, $`q \le 1500`$ for 43 and 163): the density of $`c = 1`$ and the $`z`$-score of the fraction of $`k`$-subsets with the smallest corank, against 200 random symmetric matrices with zero diagonal:

| $`d`$ | parity | $`\lvert Z \rvert`$ | density of $`c = 1`$ | $`z`$ of the corank-minimal fraction, $`k = 2, 3, 4`$ |
|---|---|---|---|---|
| 11 | even | 56 | 0.531 | +2.3, +2.6, +2.6 |
| 11 | odd | 30 | 0.554 | +2.1, +1.9, +1.8 |
| 19 | even | 54 | 0.508 | +0.5, +0.8, +0.8 |
| 19 | odd | 28 | 0.508 | +0.3, +0.4, +0.4 |
| 67 | even | 52 | 0.508 | +0.5, +0.6, +0.6 |
| 67 | odd | 24 | 0.518 | +0.6, +0.4, +0.1 |
| 43 | even | 31 | 0.492 | -0.2, -0.7, -0.8 |
| 43 | odd | 61 | 0.501 | +0.1, +0.0, +0.0 |
| 163 | even | 27 | 0.530 | +1.1, +1.1, +0.9 |
| 163 | odd | 59 | 0.513 | +1.1, +1.1, +1.1 |

$`c`$ has no closed form that the script finds: the best affine combination over $`\mathbb F_2`$ of 13 symmetric features agrees with $`c`$ no better than for permuted labels, and the classes of $`(q, q')`$ modulo $`4, 8, 24, d, 8d`$ are no purer than for permuted labels. The splitting of the degree-1 prime over $`q'`$ in $`L(\sqrt{x^{(q)}})`$ is $`c(q, q')`$ at all 120 tested pairs per $`d`$ and parity, which is the definition checked a second way.

## What the proof rests on

- MR Theorem 2.7 (Kramer), Lemmas 2.2, 2.9, 2.10, 2.11 and 3.2. The proof of Theorem 2.7 (Kramer's Theorems 1 and 2) and Mazur's Corollaries 4.4 and 4.6 (under 2.10(v) and 2.11) are cited through MR as stated. Kramer's congruence is used once, for the zero diagonal of $`C`$ (Step 7). Claims 1 to 3 do not use it.
- PR Corollary 4.6, Propositions 4.10, Theorem 4.13(a) (the reciprocity step of its proof) and Example 4.17. The statistics use PR Proposition 2.6(c) and (f).
- BT Theorem 1.1 (Step 9) and BF Theorem 1.1 and Corollary 2 (Step 10).
- Local duality and the Euler characteristic formula (Steps 1 and 3), the Poitou–Tate sequence (inside MR Lemma 3.2), and Chebotarev (Step 4): standard.
- Steps 1 and 3 of [inert-257.md](inert-257.md) for the lines at 2 and $`q`$. Steps 1 to 4 of [inert-254.md](inert-254.md) for Step 10.
- The finite steps of the script: the class group of $`L`$, $`W`$, the lines at 2 and $`d`$, $`a_\pm`$, $`m_q`$ and $`\varphi_q`$ per $`q`$, $`W_2 = A_+ + A_-`$; the linear algebra over $`\mathbb F_2`$.
- Proved without the data: Theorem (261), the symmetry and zero diagonal of $`C`$, the bordered matrix, the law at $`D = +m`$, the equality of $`c`$ at both parities, and the two corollaries.
- Data only: the comparisons with `ellrank` (ranges in the tables), the statistics, the BSD quotients (the corollary is proved; the table checks it), and the absence of a closed form for $`c`$.
- The bordered matrix is also proved in Lean at every $`a`$ and $`k`$ for every $`\Phi`$ and every $`C`$, in [Inert261Gen.lean](../lean/ThetaLaws/Ternary/Inert261Gen.lean): $`\#\ker B = \#\ker \Phi^{\mathsf T} \cdot \#\mathrm{rad}_N(C)`$, with $`\mathrm{row}(\Phi) = N^\perp`$ shown by induction on $`a`$. [Inert261B.lean](../lean/ThetaLaws/Ternary/Inert261B.lean) checks it by enumeration at $`a \le 2`$, $`k \le 4`$.
- The bitmask counts of Inert261B equal the counts of Inert261Gen at every $`\Phi`$ and every alternating $`C`$ of the sizes Inert261B covers, so its enumeration follows from the general theorem, in [Inert261Join.lean](../lean/ThetaLaws/Ternary/Inert261Join.lean). $`\# \ker \Phi^{\mathsf T}`$ and $`\# \mathrm{rad}_N(C)`$ are powers of 2, so $`\dim \ker B = \dim \ker \Phi^{\mathsf T} + \dim \mathrm{rad}_N(C)`$, in [Inert261Dim.lean](../lean/ThetaLaws/Ternary/Inert261Dim.lean).
- Rank-nullity for $`\Phi^{\mathsf T}`$ is proved in Lean at every $`a`$ and $`k`$, in [Inert261Rank.lean](../lean/ThetaLaws/Ternary/Inert261Rank.lean): $`2^v`$ is the number of elements of the row space $`\{\Phi^{\mathsf T}\alpha\}`$, the span of the $`\varphi(a_j)`$, and $`\# \ker \Phi^{\mathsf T} \cdot 2^v = 2^a`$. So $`\dim \ker \Phi^{\mathsf T} = a - v`$ and $`\dim \ker B = (a - v) + \dim \mathrm{rad}_N(C)`$ for every $`\Phi`$ and $`C`$.
- $`\# W \cdot \# W^\perp = 2^k`$ for every $`W \subseteq \mathbb F_2^k`$ with 0 and closed under sums is proved in Lean, in [Inert261Row.lean](../lean/ThetaLaws/Ternary/Inert261Row.lean), by counting the pairs $`(x, y)`$ with $`x \in W`$ and $`x \cdot y = 0`$ against those with $`x \cdot y = 1`$ over $`x`$ and over $`y`$. For the row space $`W`$ of $`\Phi`$, $`Y = W^\perp = \ker \Phi`$, so $`\# Y = 2^{k - v}`$, $`\dim Y = k - v`$, and the column space of $`\Phi`$ has $`2^v`$ elements: row rank equals column rank, at every $`a`$ and $`k`$.
- Not touched: a closed form for $`c(q, q')`$, a symbol for the circuit classes at $`v \gt 0`$, the Cassels–Tate pairing on $`G_{T,s}`$ for $`k \ge 3`$.
