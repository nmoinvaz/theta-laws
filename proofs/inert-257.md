# The 2-Selmer group of the twists by one inert prime, law (257)

The finite steps are in [inert_257.py](../laws/inert_257.py), output in [inert_257.txt](../results/inert_257.txt). The notation is that of [inert-255.md](inert-255.md) and [inert-256.md](inert-256.md). MR is Mazur and Rubin, "Ranks of twists of elliptic curves and Hilbert's tenth problem", Invent. Math. 181 (2010), [arXiv:0904.3709](https://arxiv.org/abs/0904.3709), numbered as in the arXiv version.

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`K = \mathbb Q(\sqrt{-d})`$, $`E`$ the curve of conductor $`d^2`$ with CM by $`\mathcal O_K`$, $`L = \mathbb Q(\theta) = \mathbb Q(E[2])`$ of discriminant $`-4d`$, $`V = E[2]`$ and $`M`$ the Galois closure of $`L`$, with $`\mathrm{Gal}(M/\mathbb Q) = S_3`$ and $`\mathrm{Gal}(M/K) = A_3`$. $`E^{(D)}`$ is the twist by $`D`$, and $`E^{(D)}[2] = V`$. Let $`q \nmid 2d`$ be a prime inert in $`K`$. The **$`q`$-family** is the set of $`D = -m`$ with $`m = qn`$ or $`4qn`$, $`n`$ odd and squarefree, every prime $`p \mid n`$ inert in $`L`$ (these are the primes $`p \nmid 2d`$ that split in $`K`$ with $`a_p`$ odd, the cell of (255)). Exactly one of $`qn`$, $`4qn`$ gives a fundamental $`-m`$. $`n = 1`$ is allowed.

**Theorem (257).** Let $`P_E \in E(\mathbb Q) \setminus 2E(\mathbb Q)`$. For every $`D`$ of the $`q`$-family, $`\mathrm{Sel}_2(E^{(D)}) = G_q`$, one subgroup of $`H^1(\mathbb Q, V)`$ that depends on $`(d, q)`$ only. It has rank 2 if $`P_E \in 2E(\mathbb F_q)`$ and is 0 if not. Equivalently, with $`\Omega = \{R \in E(\bar{\mathbb Q}) : 2R = P_E\}`$ and $`N = \mathbb Q(\Omega, E[2])`$: $`\mathrm{Gal}(N/\mathbb Q) \cong S_4`$, $`\mathrm{Frob}_q`$ is an odd permutation, and the rank is 2 if it is a transposition and 0 if it is a 4-cycle.

The statement about $`P_E`$ does not depend on the choice of $`P_E`$: $`E(\mathbb Q)/2E(\mathbb Q) = \mathbb Z/2`$ (Step 2), and $`P \in 2E(\mathbb F_q)`$ depends only on the class of $`P`$ in $`E(\mathbb Q)/2E(\mathbb Q)`$.

## Step 1: the Selmer group is a subgroup of $`H^1(G_S, V)`$

Let $`S = \{2, d, q, \infty\}`$ and $`H^1_f(\mathbb Q_v, E^{(D)})`$ the image of $`E^{(D)}(\mathbb Q_v)/2`$ in $`H^1(\mathbb Q_v, V)`$ (MR Definition 2.1).

- At $`p \mid n`$, $`p`$ is inert in $`L`$, so $`V^{G_p} = 0`$. By local duality $`H^2(\mathbb Q_p, V)`$ is dual to $`V^{G_p}`$, which is 0, and for $`p`$ odd the Euler characteristic gives $`h^1 = h^0 + h^2`$. So $`H^1(\mathbb Q_p, V) = 0`$ and every Selmer class is trivial at $`p`$.
- At $`p \notin S`$, $`p \nmid n`$, $`E^{(D)}`$ has good reduction, and $`H^1_f = H^1_{\mathrm{ur}}`$ (MR Lemma 2.2(ii)).
- At $`\infty`$, $`E(\mathbb R)`$ is connected as $`L`$ has one real place, and $`H^1(\mathbb R, V) = 0`$: $`V^c = (c - 1)V`$ for the complex conjugation $`c`$, as $`c`$ swaps two of the three points.

So $`\mathrm{Sel}_2(E^{(D)}) \subset H^1(G_S, V)`$ and

```math
\mathrm{Sel}_2(E^{(D)}) = \{x \in H^1(G_S, V) : x_2 \in \lambda_2(D),\ x_d \in \lambda_d(D),\ x_q \in \ell_q(D)\},
```

with $`\lambda_v(D) = H^1_f(\mathbb Q_v, E^{(D)})`$ and $`\ell_q(D) = H^1_f(\mathbb Q_q, E^{(D)})`$. The primes of $`n`$ add no condition and no freedom. So $`\mathrm{Sel}_2(E^{(D)})`$ depends on $`D`$ only through its classes in $`\mathbb Q_2^\times/\square`$, $`\mathbb Q_d^\times/\square`$ and $`\mathbb Q_q^\times/\square`$.

**The class at $`d`$.** $`(-1/d) = -1`$. Reciprocity for $`d \equiv 3 \pmod 4`$ gives $`(p/d) = (-d/p)`$ for odd primes $`p`$, so $`(q/d) = -1`$ ($`q`$ inert in $`K`$) and $`(p/d) = 1`$ for $`p \mid n`$ (split in $`K`$). So $`(-m/d) = 1`$: $`D`$ is a square at $`d`$, $`E^{(D)} \cong E`$ over $`\mathbb Q_d`$, and $`\lambda_d(D) = \lambda_d(E)`$.

**The class at 2.** $`D`$ has one of four classes: $`m \equiv 3, 7 \pmod 8`$, and $`m = 4n'`$ with $`n' = qn \equiv 1, 5 \pmod 8`$. Step 2 shows $`\lambda_2(D) = \lambda_2(E)`$ in all four.

**The class at $`q`$.** $`q \parallel m`$, so $`D = q u`$ up to squares with $`u \in \mathbb Z_q^\times`$, and $`\psi_D|_{G_q}`$ is $`\psi_q`$ or $`\psi_{q\varepsilon}`$ for the two ramified quadratic characters. Step 3 shows $`\ell_q`$ is the same line for both.

So $`G_q := \{x \in H^1(G_S, V) : x_2 \in \lambda_2(E),\ x_d \in \lambda_d(E),\ x_q \in \ell_q\}`$ is the Selmer group of every $`D`$ of the family, and the rest is its dimension.

## Step 2: the base group $`A`$ (finite, per $`d`$)

$`H^1(G_{\{2,d\}}, V)`$ is the group of classes of $`L(\{2, d\}, 2)`$ with square norm. The script finds, with the class group of $`L`$ trivial and certified by `bnfcertify`, that it has 3 nonzero classes. Let $`W`$ be this group and $`A_c = \{x \in W : x_2 \in \lambda_2(c),\ x_d \in \lambda_d(E)\}`$ for each of the four classes $`c`$ at 2, with $`\lambda_2(c) = H^1_f(\mathbb Q_2, E^{(D)})`$ for $`D = -3, -7, -4, -20`$.

The script samples $`E^{(D)}(\mathbb Q_2)`$ and $`E(\mathbb Q_d)`$ for points. $`E^{(D)}(\mathbb Q_2)[2] = V^{G_2} = 0`$, as $`L \otimes \mathbb Q_2`$ is a field (it is totally ramified: $`2 \,\|\, \mathrm{disc}\, L`$ with exponent 2 and no degree-1 prime), so $`E^{(D)}(\mathbb Q_2) \cong \mathbb Z_2 \times (\text{odd})`$ and the image is a line. At $`d`$, $`\dim H^1_f = \dim E(\mathbb Q_d)[2] = 1`$ (MR Lemma 2.2(i)), as $`d \,\|\, \mathrm{disc}\, L`$ gives one degree-1 prime. The points sampled give independent classes up to these dimensions, so they span the images. The script finds:

| $`d`$ | 11 | 19 | 43 | 67 | 163 |
|---|---|---|---|---|---|
| $`\lambda_2(c) = \lambda_2(E)`$ for all four $`c`$ | yes | yes | yes | yes | yes |
| $`A_c`$ for all four $`c`$ | $`\langle \xi_E \rangle`$ | $`\langle \xi_E \rangle`$ | $`\langle \xi_E \rangle`$ | $`\langle \xi_E \rangle`$ | $`\langle \xi_E \rangle`$ |

where $`\xi_E`$ is the Kummer class of $`P_E`$: $`x(P_E) - \theta`$ up to squares in the short model. $`P_E`$ is in $`E(\mathbb Q)`$, so $`\xi_E \in \lambda_2(E) \cap \lambda_d(E)`$, and it is unramified outside $`\{2, d\}`$, as $`E`$ has good reduction there. In particular $`\mathrm{Sel}_2(E) = A_1 = \langle \xi_E \rangle`$, so $`E(\mathbb Q)/2 = \mathbb Z/2`$ and $`Ш(E)[2] = 0`$. `ellrank` gives $`[1, 1, 0]`$ at all five.

**Control.** Take $`D = -1`$, a nonsquare at $`d`$, as for the cell of (255). The classes of $`W`$ that lie in $`\lambda_2(E)`$ and in $`H^1_f(\mathbb Q_d, E^{(-1)})`$ are none at $`d = 11, 19, 67`$ and all three at 43 and 163. So the class of $`D`$ at $`d`$ changes the group, and the square class there is what the family uses.

Let $`E_0 = E^{(D_0)}`$ be a twist with $`D_0`$ positive and a square at $`d`$, in the class $`c`$ at 2, with every odd prime of $`D_0`$ inert in $`L`$. Its Selmer group is $`A_c = \langle \xi_E \rangle`$: by Step 1's argument the odd primes of $`D_0`$ add nothing, $`E_0`$ has good reduction at $`q`$, so classes are unramified there, and $`\lambda_\infty = 0`$.

## Step 3: the line at $`q`$

$`q`$ is inert in $`K`$, so $`\mathrm{Frob}_q`$ is odd in $`S_3`$: a transposition of $`V = \{0, T, T', T''\}`$, say $`T' \leftrightarrow T''`$, fixing $`T`$. So $`V^{G_q} = \{0, T\}`$, $`(\mathrm{Frob}_q - 1)V = \{0, T\}`$, and $`q = \mathfrak q_1 \mathfrak q_2`$ in $`L`$ with degrees 1 and 2.

**(a) $`H^1_f(\mathbb Q_q, E) = H^1_{\mathrm{ur}}(\mathbb Q_q, V) = V/(\mathrm{Frob}_q - 1)V \cong \mathbb Z/2`$** (MR Lemma 2.2(ii)), the class of $`T'`$ at $`\mathrm{Frob}_q`$.

**(b) $`\ell_q(D) = \langle \delta_D(T) \rangle \neq 0`$ for $`D = qu`$.** $`E^{(D)}(\mathbb Q_q)`$ has a pro-$`q`$ subgroup of finite index (MR proof of Lemma 2.2), and $`E^{(D)}(\mathbb Q_q)[2] = V^{G_q} = \mathbb Z/2`$. So its 2-primary part $`C`$ is cyclic and $`\ell_q`$ has dimension 1, spanned by the Kummer class of a generator $`g`$ of $`C`$. Let $`\delta_D`$ be the Kummer map of $`E^{(D)}`$. Choose $`R \in E[4]`$ with $`2R = T`$ and write $`\sigma R = R + t_\sigma`$, $`t_\sigma \in V`$. $`E^{(D)}(\bar{\mathbb Q}) = E(\bar{\mathbb Q})`$ with $`\sigma * P = \psi_D(\sigma)\,\sigma P`$, so $`\sigma * R - R = \psi_D(\sigma) \sigma R - R`$, which is $`t_\sigma`$ if $`\psi_D(\sigma) = 1`$ and $`-\sigma R - R = T + t_\sigma`$ if $`\psi_D(\sigma) = -1`$. Writing $`\psi_D`$ additively,

```math
\delta_D(T) = \delta_1(T) + \psi_D \cdot T, \qquad (\psi_D \cdot T)(\sigma) = \psi_D(\sigma)\, T .
```

$`\delta_1(T)`$ is unramified, as $`E`$ has good reduction at $`q`$. On the inertia group $`I_q`$, $`V`$ is trivial, so a coboundary vanishes there, and $`\delta_D(T)|_{I_q} = \psi_D|_{I_q} \cdot T \neq 0`$ as $`\psi_D`$ is ramified. So $`\delta_D(T) \neq 0`$: $`T \notin 2E^{(D)}(\mathbb Q_q)`$. Then $`C = \langle T \rangle \cong \mathbb Z/2`$ and $`g = T`$. So $`\ell_q(D) = \langle \delta_1(T) + \psi_D T \rangle`$. It is not the unramified line.

**(c) $`\ell_q(D)`$ is the same for $`D = qu`$ and $`q \varepsilon u`$.** $`\psi_{q\varepsilon} = \psi_q + \psi_\varepsilon`$, with $`\psi_\varepsilon`$ unramified, $`\psi_\varepsilon(\mathrm{Frob}_q) = 1`$. The cocycle $`\psi_\varepsilon T`$ is the coboundary of $`T'`$: $`\sigma T' - T' = \psi_\varepsilon(\sigma) T`$ for $`\sigma \in G_q`$, since $`G_q`$ acts on $`V`$ through $`\mathrm{Frob}_q`$, and $`\mathrm{Frob}_q T' - T' = T'' + T' = T`$. So $`\psi_\varepsilon T = 0`$ in $`H^1(\mathbb Q_q, V)`$ and $`\delta_{q\varepsilon u}(T) = \delta_{qu}(T)`$.

So $`\ell_q`$ is one line that depends on $`q`$ and not on $`n`$ or on the class of $`-n`$ at $`q`$. This proves that $`\mathrm{Sel}_2(E^{(D)}) = G_q`$ is one group (Step 1), once the 8 classes of $`D`$ (4 at 2, 2 at $`q`$) are seen to share $`\lambda_2`$, $`\lambda_d`$ and $`\ell_q`$. The script checks (a) to (c) on the images at all inert $`q \le 100`$ and the group $`G_q`$ of the eight classes by local images at the 62 pairs $`(d, q)`$.

**(d) $`\xi_E|_{G_q} = 0`$ if and only if $`P_E \in 2E(\mathbb F_q)`$.** $`\xi_E|_{G_q}`$ is the Kummer class of $`P_E`$ in $`E(\mathbb Q_q)/2`$. The kernel of reduction $`E(\mathbb Q_q) \to E(\mathbb F_q)`$ is pro-$`q`$, so 2-divisible, and $`P_E \in 2E(\mathbb Q_q)`$ if and only if its reduction is in $`2E(\mathbb F_q)`$. (If $`q \mid`$ the denominator of $`x(P_E)`$, the reduction is $`O`$ and both sides hold.)

## Step 4: the dimension, by Kramer's parity and MR's comparison

**The base twist.** Let $`D = qu`$ be in the family. Let $`p_1`$ be a prime inert in $`L`$ with $`p_1 \equiv -q \pmod 8`$, $`p_1 \nmid 2dqn`$. It exists by Chebotarev: $`M \cap \mathbb Q(\zeta_8) = \mathbb Q`$, as the only quadratic subfield of $`M`$ is $`K = \mathbb Q(\sqrt{-d})`$, and $`d`$ is a prime above 8, so $`K`$ is none of $`\mathbb Q(i), \mathbb Q(\sqrt 2), \mathbb Q(\sqrt{-2})`$. The script lists the least such $`p_1`$ in each class mod 8. Let

```math
q' = -q p_1, \qquad F = \mathbb Q(\sqrt{q'}), \qquad D_0 = D q' ,
```

so that $`D_0 = n p_1`$ or $`4np_1`$ up to squares, $`D_0`$ is positive, and $`E_0^F \cong E^{(D)}`$ for $`E_0 = E^{(D_0)}`$.

**Local conditions of $`E_0`$ and $`E_0^F`$.** MR Lemma 2.10 and 2.11 give $`H^1_f(\mathbb Q_v, E_0) = H^1_f(\mathbb Q_v, E_0^F)`$ with norm index $`\delta_v = 0`$ at every place $`v \ne q`$:

| $`v`$ | reason |
|---|---|
| 2 | $`q' \equiv q \cdot q = q^2 \equiv 1 \pmod 8`$, so $`v`$ splits in $`F`$: Lemma 2.10(i) |
| $`d`$ | $`(-q/d) = (-1)(-1) = 1`$ and $`(p_1/d) = (-d/p_1) = 1`$, so $`v`$ splits in $`F`$: (i) |
| $`\infty`$ | $`E_0(\mathbb R)`$ is connected, $`\Delta_{E_0}`$ is negative: (iv) |
| $`p \mid n p_1`$ | $`E_0(\mathbb Q_p)[2] = 0`$: (ii) |
| other $`v \ne q`$ | $`E_0`$ has good reduction and $`v`$ is unramified in $`F`$: (v) |

At $`q`$, $`E_0`$ has good reduction and $`q`$ ramifies in $`F`$, so by Lemma 2.11 $`H^1_f(\mathbb Q_q, E_0) \cap H^1_f(\mathbb Q_q, E_0^F) = 0`$ and $`\delta_q = \dim E_0(\mathbb Q_q)[2] = 1`$. (Step 3 shows the two lines directly.) The hypotheses of MR Proposition 3.3 are stronger than needed: its proof uses them only through Lemma 2.10 at $`v \ne q`$ and Lemma 2.11 at $`q`$, which hold here with $`T = \{q\}`$. Its argument gives the following.

**Comparison.** Let $`S_T`$, $`S^T`$ be the Selmer groups of $`E_0`$ with the condition at $`q`$ replaced by 0 and by $`H^1(\mathbb Q_q, V)`$. By Lemma 3.2, $`\dim S^T - \dim S_T = \dim H^1_f(\mathbb Q_q, E_0) = 1`$. $`\mathrm{Sel}_2(E_0) \cap \mathrm{Sel}_2(E_0^F) = S_T`$ by transversality, and both lie in $`S^T`$. With $`\mathcal V = \mathrm{loc}_q \mathrm{Sel}_2(E_0)`$ and $`\mathcal V^F = \mathrm{loc}_q \mathrm{Sel}_2(E_0^F)`$,

```math
\dim \mathcal V + \dim \mathcal V^F \le 1, \qquad d_2(E_0^F) = d_2(E_0) + \dim \mathcal V^F - \dim \mathcal V .
```

Kramer's theorem (MR Theorem 2.7) gives $`d_2(E_0^F) \equiv d_2(E_0) + \sum_v \delta_v = d_2(E_0) + 1 \pmod 2`$. So $`(\dim \mathcal V, \dim \mathcal V^F) = (1, 0)`$ or $`(0, 1)`$.

**Conclusion.** $`\mathrm{Sel}_2(E_0) = A_c = \langle \xi_E \rangle`$ (Step 2) and $`\mathcal V`$ is the image of $`\xi_E`$ at $`q`$. By Step 3(d):

| | $`\mathcal V`$ | $`d_2(E^{(D)})`$ |
|---|---|---|
| $`P_E \notin 2E(\mathbb F_q)`$ | $`\ne 0`$ | $`1 - 1 = 0`$ |
| $`P_E \in 2E(\mathbb F_q)`$ | 0 | $`1 + 1 = 2`$ |

So $`\mathrm{Sel}_2(E^{(D)}) = 0`$ or has rank 2, and with Step 1 it is $`G_q`$ for every $`D`$ of the family. When it is rank 2, $`G_q \cap A_c = S_T = \langle \xi_E \rangle`$: $`\xi_E`$ is in it, and the second class is ramified at $`q`$.

## Step 5: the Frobenius form

Let $`\Omega = \{R : 2R = P_E\}`$, a torsor under $`V`$ with $`G_{\mathbb Q}`$ acting by affine maps. $`\xi_E \neq 0`$ and $`H^1(S_3, V) = 0`$, so the restriction $`\xi_E|_{G_M} \colon G_M \to V`$ is a nonzero $`S_3`$-equivariant homomorphism. As $`V`$ is irreducible, it is onto, so $`\mathrm{Gal}(N/M) = V`$ and $`\mathrm{Gal}(N/\mathbb Q) = V \rtimes S_3 \cong S_4`$, acting on the 4 points of $`\Omega`$. $`N/M`$ is cut out by $`\xi_E`$, which is unramified at $`q`$ (Step 3(d): its restriction to $`G_q`$ is a Kummer class of $`E(\mathbb Q_q)`$, in $`H^1_{\mathrm{ur}}`$), and $`M`$ is unramified at $`q`$. So $`\mathrm{Frob}_q`$ is defined in $`S_4`$, and it lies over a transposition of $`S_3`$: an odd permutation of $`\Omega`$, a transposition or a 4-cycle. $`P_E \in 2E(\mathbb Q_q)`$ if and only if some $`R \in \Omega`$ is fixed by $`G_q = \langle \mathrm{Frob}_q \rangle`$, if and only if $`\mathrm{Frob}_q`$ is a transposition. By Chebotarev, half of the inert $`q`$ (the 6 transpositions among the 12 odd elements of $`S_4`$) have rank 2.

With $`G_d(X) = X^4 - 2a_4 X^2 - 8 a_6 X + a_4^2 - 4 x_P (X^3 + a_4 X + a_6)`$ ($`x_P`$ the $`x`$-coordinate of $`P_E`$ in $`y^2 = x^3 + a_4 x + a_6`$), whose roots are the $`x`$-coordinates of $`\Omega`$, the rank is 2 exactly where $`G_d`$ has a root mod $`q`$, pattern $`1 + 1 + 2`$, and 0 where it is irreducible. The script checks this for all inert $`q \le 5000`$ with $`q \nmid \mathrm{disc}\, G_d`$, and finds the least $`q`$ of each pattern.

## The corollary

Where $`P_E \notin 2E(\mathbb F_q)`$, $`\mathrm{Sel}_2(E^{(-m)}) = 0`$ at every $`m`$ of the family. So $`E^{(-m)}(\mathbb Q)`$ has rank 0, $`Ш[2] = 0`$ and $`\mathrm{Sel}_{2^\infty}(E^{(-m)}) = 0`$, and [Burungale and Tian](https://arxiv.org/abs/2506.03465), Theorem 1.1, give $`L(E^{(-m)}, 1) \ne 0`$, as in [inert-255.md](inert-255.md#the-corollary). Ш is then finite, by Rubin, and of odd order. The local terms of the BSD formula are those of [inert-256.md](inert-256.md#the-corollary), which do not depend on $`q`$: $`R = 1`$, $`c_2 = 1`$, $`c_d = 2`$, $`c_q = 2`$, $`c_p = 1`$ at the primes of $`n`$, and no torsion. So the BSD formula of Burungale and Flach gives, at every twist of the family,

```math
\frac{\sqrt{dm}\, L(E^{(-m)}, 1)}{\Omega} = 4\, \#Ш(E^{(-m)}), \qquad \#Ш \text{ odd},
```

and the left side has 2-adic valuation exactly 2. By Step 5 this holds at the inert $`q`$ with $`\mathrm{Frob}_q`$ a 4-cycle in $`\mathrm{Gal}(N/\mathbb Q) \cong S_4`$, a set of density one half.

Step `bsd` of [inert_257.py](../laws/inert_257.py) checks the formula against PARI's BSD quotient at every twist with $`m \le 20{,}000`$ of the families of the inert $`q \le 60`$: $`L \ne 0`$ and $`\#Ш`$ odd at all 2,546 twists of the families with $`P_E \notin 2E(\mathbb F_q)`$, and, as the control, $`L = 0`$ or $`4 \mid \#Ш`$ at all 790 of the families with $`P_E \in 2E(\mathbb F_q)`$.

## The check

[inert_257.py](../laws/inert_257.py) runs `ellrank` at the twist by $`-q`$ or $`-4q`$ for every inert $`q \le 5000`$ at the five $`d`$: the 2-Selmer rank $`r_2 + s`$ is 2 where $`P_E \in 2E(\mathbb F_q)`$ and 0 where not, at all 341, 338, 347, 336 and 351 of them (173, 164, 170, 162 and 181 of rank 2). At $`q \le 100`$ it also runs 165, 143, 180, 168 and 192 twists by $`qp`$ and $`qpp'`$ for primes of the cell, with the rank of $`n = 1`$, and the eight classes by local images at the 62 pairs $`(d, q)`$. The quartic $`G_d`$ has a root mod $`q`$ exactly at the rank-2 $`q`$. The control, $`4E(\mathbb F_q)`$ in place of $`2E(\mathbb F_q)`$, fails at 46, 47, 44, 34 and 52 of these $`q`$, all $`\equiv 3 \pmod 4`$: those where $`P_E \in 2E(\mathbb F_q)`$ and not in $`4E(\mathbb F_q)`$.

## What the proof rests on

- MR Theorem 2.7 (Kramer), Lemmas 2.2, 2.9, 2.10, 2.11 and 3.2, and the argument of their Proposition 3.3, whose hypotheses enter only through Lemma 2.10 off $`T`$ and Lemma 2.11 on $`T`$. Theorem 2.7 rests on Kramer's Theorems 1 and 2, and Lemmas 2.10(v) and 2.11 on Mazur's Corollaries 4.4 and 4.6; these are cited through MR.
- Local duality and the Euler characteristic formula (Step 1), and Chebotarev (Steps 4 and 5).
- PARI, in exact steps: the class group and units of $`L`$ certified by `bnfcertify`; local squares by `nfislocalpower`; `ellrank` for $`E`$.
- The sampled local images at 2 and $`d`$, which are exact because the dimensions are known.
- What is only data: the check against `ellrank` at $`q \le 5000`$. The theorem holds for every inert $`q`$ by Steps 1 to 5, which use $`q`$ only through $`\mathrm{Frob}_q`$ on $`V`$, the good reduction of $`E`$ at $`q`$, and the existence of $`p_1`$.
- For the corollary, Theorem 1.1 of Burungale and Tian, Rubin's finiteness of Ш, the BSD formula of Burungale and Flach, and the local terms that [inert_sha.py](../laws/inert_sha.py) checks in all 16 classes.
- Steps 1 to 4 in core Lean ([Inert257.lean](../lean/ThetaLaws/Ternary/Inert257.lean), with the counting of [Inert257Dim.lean](../lean/ThetaLaws/Ternary/Inert257Dim.lean)), with the Selmer groups as subspaces of $`H^1(G_S, V) = \mathbb F_2^n`$ cut out by local conditions: the comparison of Step 4 ($`\mathrm{Sel}_2(E_0) \cap \mathrm{Sel}_2(E_0^F) = S_T`$, $`\dim \mathcal V + \dim \mathcal V^F \le 1`$, $`d_2(E_0^F) = d_2(E_0) + \dim \mathcal V^F - \dim \mathcal V`$ and $`(\dim \mathcal V, \dim \mathcal V^F) \in \{(1, 0), (0, 1)\}`$), the table, the one group for the eight classes of $`D`$, and that where the rank is 2 the image of $`G_q`$ at $`q`$ is a line with kernel $`\langle \xi_E \rangle`$, so every class outside $`\langle \xi_E \rangle`$ is nonzero at $`q`$. [Inert257Join.lean](../lean/ThetaLaws/Ternary/Inert257Join.lean) uses that to remove $`\lambda_q(\xi') = 1`$ from Corollary 4 of [inert-base.md](inert-base.md). The inputs are named hypotheses, with two models in which they hold together: the lines at 2, $`d`$ and $`q`$ of Steps 1 and 3 and the base group of Step 2, MR Lemmas 3.2 and 2.11 and Theorem 2.7, and Step 3(d). Step 5 and the corollary are in [Inert257Frob.lean](../lean/ThetaLaws/Ternary/Inert257Frob.lean): the 24 affine maps of $`V`$ are the permutations of $`\Omega`$, an odd one is a transposition or a 4-cycle, and the rank is 2 or 0 accordingly, with Chebotarev and BSD as hypotheses. Not formalized: the local images and the base group themselves.
- Not touched: the value $`\kappa(q)`$ of the Cassels–Tate pairing on $`G_q`$.
