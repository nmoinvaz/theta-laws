# Proof: the 2-Selmer rank of the twists by two inert primes, law (258)

The finite steps are in [inert_258.py](../laws/inert_258.py), output in [inert_258.txt](../results/inert_258.txt). The notation is that of [inert-255.md](inert-255.md) and [inert-257.md](inert-257.md). MR is Mazur and Rubin, "Ranks of twists of elliptic curves and Hilbert's tenth problem", Invent. Math. 181 (2010), [arXiv:0904.3709](https://arxiv.org/abs/0904.3709). The numbers of lemmas are those of the arXiv version.

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`K = \mathbb Q(\sqrt{-d})`$, $`E`$ the curve of conductor $`d^2`$ with CM by $`\mathcal O_K`$, $`L = \mathbb Q(\theta) = \mathbb Q(E[2])`$, $`V = E[2]`$, $`M`$ the Galois closure of $`L`$. Let $`q_1 \ne q_2`$ be odd primes inert in $`K`$. The **$`(q_1, q_2)`$-family** is the set of $`D = -m`$ with

```math
m = q_1 q_2 n \ \text{or}\ 4 q_1 q_2 n, \qquad n \text{ odd and squarefree}, \qquad \text{every } p \mid n \text{ inert in } L .
```

Exactly one of $`q_1 q_2 n`$, $`4 q_1 q_2 n`$ gives a fundamental $`-m`$, and $`n = 1`$ is allowed. Put $`W = H^1(G_{\{2,d\}}, V)`$, the group of classes of $`L(\{2, d\}, 2)`$ with square norm, which has 3 nonzero classes, and

```math
A^- = \{x \in W : x_2 \in \lambda_2,\ x_d \in H^1_f(\mathbb Q_d, E^{(-1)})\}, \qquad a = \dim A^-,
```

where $`\lambda_2 = H^1_f(\mathbb Q_2, E)`$. For a prime $`q \nmid 2d`$ inert in $`K`$, $`q = \mathfrak q_1 \mathfrak q_2`$ in $`L`$ with degrees 1 and 2, and $`H^1_{\mathrm{ur}}(\mathbb Q_q, V) \cong V/(\mathrm{Frob}_q - 1)V \cong \mathbb F_2`$. Let $`\varphi_q \in \mathrm{Hom}(A^-, \mathbb F_2)`$ send a class to $`[\text{nonsquare at } \mathfrak q_1]`$. Let $`S^{(q)}`$ be the classes of $`H^1(G_{\{2,d,q\}}, V)`$ that lie in $`\lambda_2`$ at 2 and in $`H^1_f(\mathbb Q_d, E^{(-1)})`$ at $`d`$, with no condition at $`q`$. Where $`\varphi_q = 0`$, $`A^- \subset S^{(q)}`$ and $`S^{(q)} \ne A^-`$ (Step 4). Let $`x^{(q)} \in S^{(q)} \setminus A^-`$ be any class, and for $`q' \ne q`$ with $`\varphi_{q'} = 0`$

```math
c(q, q') = [x^{(q)} \text{ is a nonsquare at } \mathfrak q'_1] ,
```

$`\mathfrak q'_1`$ the degree-1 prime of $`L`$ over $`q'`$. $`x^{(q)}`$ is unramified at $`q'`$, so this is the class of $`x^{(q)}_{q'}`$ in $`H^1_{\mathrm{ur}}(\mathbb Q_{q'}, V)`$.

**Theorem (258).** $`a = 0`$ at $`d = 11, 19, 67`$ and $`a = 2`$ ($`A^- = W`$) at $`d = 43, 163`$. For every $`D`$ of the $`(q_1, q_2)`$-family, $`\mathrm{Sel}_2(E^{(D)})`$ is one subgroup of $`H^1(\mathbb Q, V)`$ that depends on $`(d, q_1, q_2)`$ only. Its dimension is, with $`v = \dim \langle \varphi_{q_1}, \varphi_{q_2} \rangle`$:

| $`d`$ | case | $`\dim \mathrm{Sel}_2(E^{(D)})`$ |
|---|---|---|
| 11, 19, 67 | $`c = 0`$ | 2 |
| | $`c = 1`$ | 0 |
| 43, 163 | $`v = 2`$ | 0 |
| | $`v = 1`$ | 2 |
| | $`v = 0`$, $`c = 0`$ | 4 |
| | $`v = 0`$, $`c = 1`$ | 2 |

At $`v = 0`$ the value $`c = c(q_1, q_2)`$ does not depend on the choice of $`x^{(q_1)}`$, and $`c(q_1, q_2) = c(q_2, q_1)`$.

## What changes from (257)

| Step | (257), one prime $`q`$ | here | why |
|---|---|---|---|
| 1 | $`D`$ a square at $`d`$, $`S = \{2, d, q, \infty\}`$ | $`D`$ a nonsquare at $`d`$, $`S = \{2, d, q_1, q_2, \infty\}`$ | $`(-1/d) = -1`$, $`(q_i/d) = -1`$ |
| 2 | base group $`\langle \xi_E \rangle`$ | base group $`A^-`$ | the line at $`d`$ is that of $`E^{(-1)}`$ |
| 3 | line $`\ell_q`$ | lines $`\ell_{q_1}, \ell_{q_2}`$, the same lines | Step 3 of (257) at each $`q_i`$ |
| 4 | $`F = \mathbb Q(\sqrt{-q p_1})`$, imaginary, $`T = \{q\}`$ | $`F = \mathbb Q(\sqrt{q_1 q_2 p_1})`$, real, $`T = \{q_1, q_2\}`$ | one comparison with $`t = 2`$ |
| 5 | Kramer's parity decides | the count leaves $`d' \in \{0, 2\}`$ at $`v = 0`$; reciprocity and one more comparison decide | $`t = 2`$ |

## Step 1: the Selmer group is a subgroup of $`H^1(G_S, V)`$

As in Step 1 of [inert-257.md](inert-257.md): at $`p \mid n`$ the prime $`p`$ is inert in $`L`$, $`H^1(\mathbb Q_p, V) = 0`$, and a class is trivial there. At $`p \notin S`$, $`p \nmid n`$, $`E^{(D)}`$ has good reduction and $`H^1_f = H^1_{\mathrm{ur}}`$ (MR Lemma 2.2(ii)). At $`\infty`$, $`E(\mathbb R)`$ is connected and $`H^1(\mathbb R, V) = 0`$. So with $`S = \{2, d, q_1, q_2, \infty\}`$,

```math
\mathrm{Sel}_2(E^{(D)}) = \{x \in H^1(G_S, V) : x_2 \in \lambda_2(D),\ x_d \in \lambda_d(D),\ x_{q_i} \in \ell_{q_i}(D)\}.
```

- At $`d`$: $`(-m/d) = (-1/d)(q_1/d)(q_2/d)(n/d) = (-1)(-1)(-1)(1) = -1`$, using $`(p/d) = (-d/p)`$ for $`d \equiv 3 \pmod 4`$. So $`D`$ is a nonsquare unit at $`d`$, $`E^{(D)} \cong E^{(-1)}`$ over $`\mathbb Q_d`$, and $`\lambda_d(D) = H^1_f(\mathbb Q_d, E^{(-1)})`$, of dimension $`\dim E(\mathbb Q_d)[2] = 1`$.
- At 2: $`D`$ has one of four classes, and $`\lambda_2(D) = \lambda_2`$ in all four (Step 2 of [inert-257.md](inert-257.md); the script checks the lines for $`D = -3, -7, -4, -20`$).
- At $`q_i`$: $`q_i \,\|\, m`$, and $`\ell_{q_i}(D)`$ is the line $`\langle \delta_1(T) + \psi_D T \rangle`$ of Step 3 of [inert-257.md](inert-257.md), the same for both ramified classes of $`D`$ at $`q_i`$, and not the unramified line.

So $`\mathrm{Sel}_2(E^{(D)}) = G_{q_1 q_2}`$, one group, which the rest computes.

## Step 2: the base twist

Let $`p_1`$ be a prime inert in $`L`$ with $`p_1 \equiv q_1 q_2 \pmod 8`$, $`p_1 \nmid 2 d q_1 q_2 n`$. It exists by Chebotarev, as $`M \cap \mathbb Q(\zeta_8) = \mathbb Q`$ ([inert-257.md](inert-257.md) Step 4). Put

```math
q' = q_1 q_2 p_1, \qquad F = \mathbb Q(\sqrt{q'}), \qquad D_0 = D q' \sim -n p_1, \qquad E_0 = E^{(D_0)}, \qquad E_0^F \cong E^{(D)}.
```

$`D_0`$ and $`D`$ have the same class at 2, as $`q' \equiv (q_1 q_2)^2 \equiv 1 \pmod 8`$. $`T = \{q_1, q_2\}`$ is the set of primes where $`F`$ is ramified and $`E_0(\mathbb Q_p)[2] \ne 0`$: $`F`$ is ramified at $`q_1, q_2, p_1`$ and $`E_0(\mathbb Q_{p_1})[2] = 0`$. Where each place stands (MR Lemmas 2.10 and 2.11, with $`K = \mathbb Q`$ and $`E_0`$ for $`E`$):

| place $`v`$ | reason | $`H^1_f`$ equal, $`\delta_v`$ |
|---|---|---|
| 2 | $`q' \equiv 1 \pmod 8`$: $`v`$ splits in $`F`$. Lemma 2.10(i) | 0 |
| $`d`$ | $`(q'/d) = (-1)(-1)(p_1/d) = 1`$, $`(p_1/d) = (-d/p_1) = 1`$ as $`p_1`$ splits in $`K`$. (i) | 0 |
| $`\infty`$ | $`q'`$ is positive: $`F`$ is real, so $`\infty`$ splits. (i) | 0 |
| $`p_1`$, $`p \mid n`$ | $`E_0(\mathbb Q_p)[2] = V^{G_p} = 0`$. (ii) | 0 |
| $`q_1`$, $`q_2`$ | $`E_0`$ has good reduction and $`F`$ is ramified. Lemma 2.11 | $`\delta = 1`$, $`H^1_f(E_0) \cap H^1_f(E_0^F) = 0`$ |
| any other $`v`$ | good reduction and $`F`$ unramified. (v) | 0 |

The hypotheses of MR Proposition 3.3 are not all met: $`E_0`$ has additive reduction at $`p_1`$, where $`F`$ is ramified. Its proof uses them only through Lemma 2.10 at $`v \notin T`$ and Lemma 2.11 at $`v \in T`$, which hold by the table. (In [inert-257.md](inert-257.md) $`F`$ was imaginary and $`\infty`$ was Lemma 2.10(iv); here it is (i).)

$`E_0`$ is a twist of the cell of (255), nonsquare at $`d`$. $`\mathrm{Sel}_2(E_0) = A^-`$: a class of $`\mathrm{Sel}_2(E_0)`$ is unramified at $`q_1, q_2`$ and trivial at $`p \mid n p_1`$, so it lies in $`W`$, with the conditions at 2 and $`d`$ of $`A^-`$ and none at the other places.

**The finite step.** The script finds $`\dim A^- = a`$, $`a = 0`$ at 11, 19, 67 and $`a = 2`$ at 43, 163, with the line at $`d`$ computed from $`E^{(-1)}`$. With the line of $`E`$ at $`d`$ (the group of (257)) the same computation gives $`\langle \xi_E \rangle`$ at all five $`d`$: the control that the class of $`D`$ at $`d`$ matters.

## Step 3: the comparison

Let $`V_T = \mathrm{loc}_T \mathrm{Sel}_2(E_0) \subset H^1_{\mathrm{ur}}(\mathbb Q_{q_1}, V) \oplus H^1_{\mathrm{ur}}(\mathbb Q_{q_2}, V) \cong \mathbb F_2^2`$. It is the image of $`A^-`$ under $`(\varphi_{q_1}, \varphi_{q_2})`$, of dimension $`v`$. The proof of MR Proposition 3.3 gives, with $`t = \sum_{q \in T} \dim H^1_f(\mathbb Q_q, E_0) = 2`$,

```math
d_2(E^{(D)}) = a - v + d', \qquad 0 \le d' \le 2 - v, \qquad d' \equiv 2 - v \pmod 2 .
```

(The sets: $`S_T \subset \mathrm{Sel}_2(E_0), \mathrm{Sel}_2(E_0^F) \subset S^T`$ and $`\mathrm{Sel}_2(E_0) \cap \mathrm{Sel}_2(E_0^F) = S_T`$ by Lemma 2.11, $`\dim S^T - \dim S_T = t`$ by Lemma 3.2, and Kramer's Theorem 2.7 with $`\sum \delta_v = t`$.) So $`v \le a`$ and:

- $`v = 2`$: $`d' = 0`$, $`d_2 = a - 2 = 0`$, and $`a = 2`$.
- $`v = 1`$: $`d' = 1`$, $`d_2 = a`$, so $`a = 2`$ and $`d_2 = 2`$.
- $`v = 0`$: $`d' \in \{0, 2\}`$ and $`d_2 \in \{a, a + 2\}`$. This is the case $`a = 0`$ and the case $`a = 2`$ with $`\varphi_{q_1} = \varphi_{q_2} = 0`$.

## Step 4: the case $`v = 0`$

**$`S^{(q)}`$ is a relaxed group.** Let $`q \in \{q_1, q_2\}`$ with $`\varphi_q = 0`$, and take $`p_1'`$ inert in $`L`$ with $`p_1' \equiv -q \pmod 8`$, $`F_q = \mathbb Q(\sqrt{-q p_1'})`$, and the base twist $`E_0' = E^{(-n p_1')}`$. Then $`E_0'^{F_q} = E^{(qn)}`$, and $`D = qn`$ is a nonsquare at $`d`$ ($`(q/d) = -1`$). The places of Step 2 are as before, with $`T = \{q\}`$: 2 splits ($`-q p_1' \equiv 1 \pmod 8`$), $`d`$ splits, and $`\infty`$ is ramified with $`\Delta_{E_0'}`$ negative, Lemma 2.10(iv). Now:

- $`S^{(q)}`$ is the relaxed group $`S^T`$, $`T = \{q\}`$, of $`E_0'`$, and also of $`E^{(qn)}`$ (the conditions at $`v \ne q`$ agree by Lemma 2.10). It depends on $`(d, q)`$ and not on $`n`$ or $`p_1'`$.
- The strict group is $`S_T = \ker \varphi_q = A^-`$. By Lemma 3.2, $`\dim S^{(q)} = a + 1`$.
- MR Proposition 3.3 with $`T = \{q\}`$, $`v_q = 0`$ gives $`d_2(E^{(qn)}) = a - 0 + d'`$, $`0 \le d' \le 1`$, $`d' \equiv 1`$, so $`d_2 = a + 1`$.
- $`\mathrm{Sel}_2(E^{(qn)}) \subset S^T`$ has the same dimension, so $`\mathrm{Sel}_2(E^{(qn)}) = S^{(q)}`$: every class of $`S^{(q)}`$ has its component at $`q`$ in $`\ell_q(qn) = \ell_q`$.

Classes of $`S^{(q)}`$ unramified at $`q`$ lie in $`W`$, so in $`A^-`$. So $`S^{(q)} \setminus A^-`$ is nonempty, its classes are ramified at $`q`$, and their components at $`q`$ are the nonzero vectors of $`\ell_q`$. For one prime, this is the set of classes the script computes for $`n = 1`$.

**The group.** Let $`S^T`$ be the relaxed group of $`E_0`$ at $`T = \{q_1, q_2\}`$ (the conditions at 2, $`d`$, none at $`q_1, q_2`$). By Lemma 3.2, $`\dim S^T = a + 2`$, as $`S_T = A^-`$ at $`v = 0`$. $`x^{(q_1)}`$ and $`x^{(q_2)}`$ lie in $`S^T`$: they are unramified at the other prime and there is no condition at $`q_1, q_2`$. $`x^{(q_1)}`$ is ramified at $`q_1`$ and unramified at $`q_2`$, $`x^{(q_2)}`$ the other way round, and $`A^-`$ is unramified at both. So $`S^T = A^- \oplus \langle x^{(q_1)}, x^{(q_2)} \rangle`$.

A class $`w + \alpha x^{(q_1)} + \beta x^{(q_2)}`$ lies in $`\mathrm{Sel}_2(E^{(D)})`$ if and only if its components at $`q_1, q_2`$ lie in $`\ell_{q_1}, \ell_{q_2}`$. $`w`$ vanishes at both ($`v = 0`$). At $`q_1`$ the component is $`\alpha x^{(q_1)}_{q_1} + \beta x^{(q_2)}_{q_1}`$, with $`x^{(q_1)}_{q_1} \in \ell_{q_1} \setminus 0`$ and $`x^{(q_2)}_{q_1} = c_{21} \in H^1_{\mathrm{ur}}`$. $`H^1(\mathbb Q_q, V)`$ has dimension 2 ($`h^1 = h^0 + h^2 = 2`$) and $`\ell_q \ne H^1_{\mathrm{ur}}`$, so it is $`\ell_q \oplus H^1_{\mathrm{ur}}`$, and the component lies in $`\ell_{q_1}`$ if and only if $`\beta c_{21} = 0`$. Likewise at $`q_2`$: $`\alpha c_{12} = 0`$. So, with $`c_{12} = c(q_1, q_2)`$ and $`c_{21} = c(q_2, q_1)`$:

```math
\mathrm{Sel}_2(E^{(D)}) = \{(w, \alpha, \beta) : \beta c_{21} = 0,\ \alpha c_{12} = 0\},
```

of dimension $`a + 2`$ if $`c_{12} = c_{21} = 0`$, and $`a`$ if both are 1, once Step 5 shows $`c_{12} = c_{21}`$. This is $`d' = 2`$ or $`0`$ of Step 3.

**$`c`$ does not depend on the choice of $`x^{(q_1)}`$.** $`x^{(q_1)}`$ is determined modulo $`A^-`$, and for $`w \in A^-`$, $`(x^{(q_1)} + w)_{q_2} = x^{(q_1)}_{q_2} + \varphi_{q_2}(w) = x^{(q_1)}_{q_2}`$, as $`\varphi_{q_2} = 0`$. The script checks that the symbol is the same at every class of $`S^{(q_1)}`$ ramified at $`q_1`$.

## Step 5: reciprocity

Let $`\langle\ ,\ \rangle_v`$ be the local pairing on $`H^1(\mathbb Q_v, V)`$ from the cup product and the Weil pairing $`V \times V \to \mu_2`$. It is symmetric and nondegenerate. Global reciprocity for $`x^{(q_1)}, x^{(q_2)} \in H^1(\mathbb Q, V)`$ gives $`\sum_v \langle x^{(q_1)}_v, x^{(q_2)}_v \rangle_v = 0`$. The terms:

- $`v = \infty`$: $`H^1(\mathbb R, V) = 0`$.
- $`v = 2`$ and $`v = d`$: both classes lie in a line, $`\lambda_2`$ and $`H^1_f(\mathbb Q_d, E^{(-1)})`$. Each is its own annihilator under the local pairing (Tate local duality: the image of the Kummer map is maximal isotropic; MR's proof of Lemma 3.2 uses this through Poitou–Tate). So the terms are 0.
- $`v = q_1`$: $`x^{(q_1)}_{q_1}`$ is a nonzero vector of $`\ell_{q_1}`$ and $`x^{(q_2)}_{q_1} = c_{21} \in H^1_{\mathrm{ur}}`$. The unramified classes pair to 0: $`H^2_{\mathrm{ur}}(\mathbb Q_q, \mu_2) = 0`$. So $`H^1_{\mathrm{ur}}`$ is its own annihilator (a line in a nondegenerate plane that is isotropic), and a vector outside it pairs to 1 with every nonzero vector in it. The term is $`c_{21}`$. Only this, and $`\ell_{q_1} \ne H^1_{\mathrm{ur}}`$, is used; the isotropy of $`\ell_{q_1}`$ is not.
- $`v = q_2`$: likewise $`c_{12}`$.
- every other $`v`$: both classes are unramified at $`v \notin S`$, and trivial at $`p \mid n p_1`$. The terms are 0.

So $`c_{12} + c_{21} = 0`$. $`\square`$

The script checks $`c_{12} = c_{21}`$ at every pair with $`v = 0`$.

## Step 6: $`\varphi_q`$ and (257)

At $`a = 2`$, $`\xi_E \in W = A^-`$ and $`\varphi_q(\xi_E) = 0`$ if and only if $`P_E \in 2E(\mathbb F_q)`$ (Step 3(d) of [inert-257.md](inert-257.md)). In the basis $`\xi_E, \xi'`$ of $`W`$ write $`\varphi_q = (1 - g_q, \psi_q)`$, $`g_q = [P_E \in 2E(\mathbb F_q)]`$ and $`\psi_q = \varphi_q(\xi')`$:

| $`(g_{q_1}, g_{q_2})`$ | rank 0 exactly when |
|---|---|
| $`(1, 1)`$ | never; the rank is 2, and 4 if $`\psi_{q_1} = \psi_{q_2} = 0`$ and $`c = 0`$ |
| $`(0, 0)`$ | $`\psi_{q_1} \ne \psi_{q_2}`$ |
| $`(1, 0)`$ | $`\psi_{q_1} = 1`$ |

At $`d = 163`$, $`q = 3, 5, 7, 11, 13`$ have $`g = 0, 1, 0, 1, 0`$, $`\varphi_3 = \varphi_{13} = (1, 1, 0)`$, $`\varphi_5 = 0`$, $`\varphi_7 = (1, 0, 1)`$, $`\varphi_{11} = (0, 1, 1)`$ on the three classes of $`W`$. So $`(3, 13)`$ has $`v = 1`$ (rank 2), $`(3, 5)`$ and $`(5, 7)`$ have $`v = 1`$ (rank 2), and $`(3, 7)`$, $`(3, 11)`$, $`(7, 11)`$ have $`v = 2`$ (rank 0). At $`a = 0`$, (257) does not enter: $`\xi_E \notin A^-`$.

## The check

[inert_258.py](../laws/inert_258.py) runs, at each $`d`$, `ellrank` at the twist by $`-m`$, $`m = q_1 q_2`$ or $`4 q_1 q_2`$, for every pair of inert odd primes $`q_1 \lt q_2`$ with $`q_2 \le Q`$, and at $`d = 43, 163`$ also for the pairs with $`\varphi_{q_1} = \varphi_{q_2} = 0`$ and $`q_2 \le Q_0`$. The rank $`r_2 + s`$ is compared with the table. It then runs the twists by $`q_1 q_2 n`$, $`n`$ a prime or a product of two primes of the cell (six $`n`$ per pair), at the pairs with $`q_2 \le 100`$ and at all rank-4 pairs.

| $`d`$ | $`a`$ | $`Q`$, $`Q_0`$ | pairs | ranks 0 / 2 / 4 | failures | twists by $`n`$ (pairs) | failures |
|---|---|---|---|---|---|---|---|
| 11 | 0 | 400 | 780 | 413 / 367 / 0 | 0 | 330 (55) | 0 |
| 19 | 0 | 400 | 741 | 388 / 353 / 0 | 0 | 468 (78) | 0 |
| 67 | 0 | 400 | 630 | 333 / 297 / 0 | 0 | 396 (66) | 0 |
| 43 | 2 | 300, 1000 | 528 | 144 / 302 / 82 | 0 | 762 (127) | 0 |
| 163 | 2 | 300, 1000 | 915 | 299 / 523 / 93 | 0 | 1278 (213) | 0 |

At $`a = 2`$ the pairs split by $`v`$: 82 of rank 4 ($`v = 0`$, $`c = 0`$) and 89 of rank 2 with $`v = 0`$, $`c = 1`$ at 43; 93 and 117 at 163. $`\varphi_q = 0`$ at 19 of the 82 inert $`q \le 1000`$ at 43 and at 21 of the 95 at 163. The rank-4 pairs with $`q_2 \le 300`$ are listed in the output: at 43, $`(37, 113)`$, $`(37, 131)`$, $`(37, 191)`$, $`(37, 241)`$, $`(113, 131)`$, $`(131, 191)`$, $`(131, 227)`$, $`(149, 241)`$, $`(227, 241)`$; at 163, $`(5, 233)`$, $`(5, 257)`$, $`(79, 241)`$, $`(79, 271)`$, $`(103, 127)`$, $`(103, 139)`$, $`(103, 233)`$ and eight more. The script counts the calls of `ellrank(F)` made after `ellrank([ellrankinit(E), F])` raised an error: none at the twists above.

| Control | fails at |
|---|---|
| $`c`$ ignored (rank $`a + 2`$ at $`v = 0`$) | the pairs with $`c = 1`$: 413 of 780 (11), 388 of 741 (19), 333 of 630 (67), 89 of 171 (43), 117 of 210 (163) |
| $`v`$ computed on $`W`$ in place of $`A^-`$ | 388 of 780 (11), 379 of 741 (19), 319 of 630 (67); none at 43, 163 where $`A^- = W`$ |
| $`v`$ from $`\varphi_{q_1}`$ alone | 144 of 528 (43), 299 of 915 (163) |
| $`S^{(q)}`$ with the line of $`E`$ at $`d`$ | 295 of 780 (11), 282 of 741 (19), 250 of 630 (67); none at 43, 163 |

The script also checks, at every $`q`$, that $`\dim S^{(q)} = \dim \ker \varphi_q + 1`$, that all of $`S^{(q)}`$ lies in $`\ell_q`$ where $`\varphi_q = 0`$, that $`\varphi_q(\xi_E) = 0`$ exactly where $`P_E \in 2E(\mathbb F_q)`$ (40, 39, 36, 82, 95 $`q`$ at $`d = 11, 19, 67, 43, 163`$), that $`c`$ is the same for all classes $`x^{(q_1)}`$, and that $`c_{12} = c_{21}`$ at every pair with $`v = 0`$.

Proved: the theorem, given the finite steps and the sources of the last section. Data: the table (ranks at $`n \ne 1`$ are data, as the group is one group by Step 1).

## The corollary

Where the table gives rank 0, $`\mathrm{Sel}_2(E^{(-m)}) = 0`$ at every $`m`$ of the family. So $`E^{(-m)}(\mathbb Q)`$ has rank 0, $`Ш[2] = 0`$ and $`\mathrm{Sel}_{2^\infty} = 0`$, and [Burungale and Tian](https://arxiv.org/abs/2506.03465), Theorem 1.1, give $`L(E^{(-m)}, 1) \ne 0`$, as in [inert-255.md](inert-255.md#the-corollary). Ш is then finite, by Rubin, and of odd order.

Step `bsd` of [inert_258.py](../laws/inert_258.py) compares this with PARI's BSD quotient at every twist with $`m \le 20{,}000`$ of the families of the pairs with $`q_2 \le 60`$:

```math
\frac{\sqrt{dm}\, L(E^{(-m)}, 1)}{\Omega} = 8\, \#Ш(E^{(-m)}), \qquad \#Ш \text{ odd},
```

with $`\Omega`$ the real period of $`E`$, at all 748 twists of the pairs of rank 0. As the control, $`L = 0`$ or $`\#Ш`$ is even at all 629 twists of the other pairs. The factor 8 rests on the BSD formula of Burungale and Flach and on PARI's local terms; it is checked, not proved.

## What the proof rests on

- MR Theorem 2.7 (Kramer), Lemmas 2.2, 2.9, 2.10, 2.11 and 3.2, and the argument of their Proposition 3.3. Theorem 2.7 rests on Kramer's Theorems 1 and 2, and Lemmas 2.10(v) and 2.11 on Mazur's Corollaries 4.4 and 4.6; these are cited through MR.
- Tate local duality at 2 and $`d`$ (Step 5), local duality and the Euler characteristic formula (Step 1, $`h^1(\mathbb Q_q, V) = 2`$), and Chebotarev.
- Step 3 of [inert-257.md](inert-257.md) for the lines $`\ell_q`$, which does not read the class of $`D`$ at $`q`$.
- Finite checks per $`d`$ (script): the class group of $`L`$, $`W`$, the lines at 2 and $`d`$, $`a`$, and $`\varphi_q`$ per $`q`$.
- Data only: the table above.
- For the corollary, Theorem 1.1 of Burungale and Tian and Rubin's finiteness of Ш.
- Steps 2 to 5 in core Lean ([Inert258.lean](../lean/ThetaLaws/Ternary/Inert258.lean), with the counting of [Inert257Dim.lean](../lean/ThetaLaws/Ternary/Inert257Dim.lean)): the comparison with $`t = 2`$ ($`v \le a`$, $`d_2 = a - v + d'`$, $`v + d' \le 2`$, $`v + d'`$ even), the rows $`v = 2`$ and $`v = 1`$, the case $`v = 0`$ (that $`\mathrm{loc}_T S^T`$ is the four classes of $`x^{(q_1)}`$ and $`x^{(q_2)}`$, $`d_2 = a + 2`$ or $`a`$, and that $`c`$ does not depend on $`x^{(q_1)}`$), reciprocity ($`c_{12} = c_{21}`$) and the table of the Theorem. The parity of Kramer's theorem with Lemma 3.2 also gives $`c_{12} = c_{21}`$ in Lean, as the mixed case has $`d_2 = a + 1`$; Step 5 is the independent proof from reciprocity. The inputs are named hypotheses (MR Lemmas 2.10, 2.11, 3.2 and Theorem 2.7 at $`T = \{q_1, q_2\}`$ and at one prime, $`\# W = 4`$ and $`\dim A^- = a`$ from the script, the local pairing), with six models, one per row of the table. Not formalized: Step 1, the lines $`\ell_q`$ and the corollary.
- Not proved: $`c(q_1, q_2)`$ as a Frobenius condition. It is a quadratic symbol in $`L`$ of a class that depends on $`q_1`$ (the 2-Selmer group of $`E^{(q_1 n)}`$ over $`L`$ at the prime over $`q_2`$), and the script gives no closed form in $`(q_1, q_2)`$.
