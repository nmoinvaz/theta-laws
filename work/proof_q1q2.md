# Two inert primes: the 2-Selmer rank of $`m = q_1 q_2 n`$

> **Superseded by [inert-258.md](inert-258.md).** Review against MR (task 11): the logic of Steps 1 to 5 holds. Fixed there: (1) the real place was not treated, and $`F = \mathbb Q(\sqrt{q_1 q_2 p_1})`$ is real, so $`\infty`$ splits, Lemma 2.10(i); (2) "$`x^{(q)}`$ is the Kummer class of the point" is not proved and is dropped, $`x^{(q)}`$ is any class of $`S^{(q)} \setminus A^-`$; (3) the independence of $`c`$ from $`x^{(q)}`$ needed $`\varphi_{q'} = 0`$ on $`A^-`$, now stated; (4) $`S^{(q)}`$ is the relaxed group of $`E_0 = E^{(-np_1')}`$ at $`T = \{q\}`$ and of $`E^{(qn)}`$, with the comparison for $`T = \{q\}`$ giving $`\mathrm{Sel}_2(E^{(qn)}) = S^{(q)}`$; (5) MR Proposition 3.3 is not applied as stated (additive reduction at $`p_1`$, where $`F`$ ramifies), only its proof with Lemmas 2.10 and 2.11; (6) Step 5 needs Tate's self-duality of $`\lambda_2`$ and $`H^1_f(\mathbb Q_d, E^{(-1)})`$ (not re-read), while at $`q_i`$ only $`H^1_{\mathrm{ur}}`$ isotropic and $`\ell_{q_i} \ne H^1_{\mathrm{ur}}`$ are used.

Draft. The data are produced by [g3_rule.py](g3_rule.py), output in [g3_rule.txt](g3_rule.txt). Notation as in [proof_257.md](proof_257.md); MR is Mazur and Rubin, [arXiv:0904.3709](https://arxiv.org/abs/0904.3709).

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`q_1 \ne q_2`$ primes $`\nmid 2d`$ inert in $`K`$, and the family $`D = -m`$, $`m = q_1 q_2 n`$ or $`4 q_1 q_2 n`$, $`n`$ odd squarefree with every prime inert in $`L`$. $`D`$ is a **nonsquare** at $`d`$: $`(-1/d) = -1`$, $`(q_i/d) = -1`$, $`(p/d) = 1`$. So $`E^{(D)}`$ over $`\mathbb Q_d`$ is $`E^{(-1)}`$, the twist of the cell of (255), and $`\mathrm{Sel}_2(E^{(D)})`$ is not the group of (257).

## The rule

Let $`W = H^1(G_{\{2,d\}}, V)`$ (3 nonzero classes), $`A^- = \{x \in W : x_2 \in \lambda_2(E),\ x_d \in H^1_f(\mathbb Q_d, E^{(-1)})\}`$, the Selmer group of the cell twists, and $`a = \dim A^-`$. The script finds $`a = 0`$ at $`d = 11, 19, 67`$ and $`a = 2`$ ($`A^- = W`$) at $`d = 43, 163`$. For a prime $`q`$ let $`\varphi_q \in \mathrm{Hom}(A^-, \mathbb F_2)`$ be $`x \mapsto [x \text{ is a nonsquare at the degree-1 prime } \mathfrak q_1 \text{ of } L]`$, which is $`x|_{G_q}`$ in $`H^1_{\mathrm{ur}}(\mathbb Q_q, V) \cong \mathbb F_2`$. By Step 3(d) of [proof_257.md](proof_257.md), $`\varphi_q(\xi_E) = 0`$ if and only if $`P_E \in 2E(\mathbb F_q)`$, that is (257) at $`q`$. Let $`S^{(q)}`$ be the classes of $`H^1(G_{\{2,d,q\}}, V)`$ in $`\lambda_2(E)`$ at 2 and $`H^1_f(\mathbb Q_d, E^{(-1)})`$ at $`d`$, no condition at $`q`$.

**Theorem (data at $`q \le 120`$ and 160, proof below).** With $`v = \dim \langle \varphi_{q_1}, \varphi_{q_2} \rangle`$:

| $`d`$ | case | $`\dim \mathrm{Sel}_2(E^{(D)})`$ |
|---|---|---|
| 11, 19, 67 ($`a = 0`$) | $`c = 0`$ | 2 |
| | $`c = 1`$ | 0 |
| 43, 163 ($`a = 2`$) | $`v = 2`$ | 0 |
| | $`v = 1`$ | 2 |
| | $`v = 0`$, $`c = 0`$ | 4 |
| | $`v = 0`$, $`c = 1`$ | 2 |

where $`c`$ is the symbol between the two primes: $`c = [x^{(q_1)} \text{ is a nonsquare at } \mathfrak q_{2,1}]`$, $`\mathfrak q_{2,1}`$ the degree-1 prime of $`L`$ over $`q_2`$, and $`x^{(q_1)}`$ a class of $`S^{(q_1)}`$ ramified at $`q_1`$ (the Kummer class of the point of $`E^{(q_1)}`$ where $`a = 0`$). Then $`c`$ is the same with $`q_1`$ and $`q_2`$ exchanged. The group is one group for the whole family.

In the terms of (257), for $`a = 2`$ write $`\varphi_q = (1 - g_q, \psi_q)`$ in the basis $`\xi_E, \xi'`$ of $`W`$, with $`g_q = 1`$ where (257) holds and $`\psi_q`$ the Legendre symbol of $`\xi'`$ at $`\mathfrak q_1`$. Then:

| $`(g_{q_1}, g_{q_2})`$ | rank 0 exactly when |
|---|---|
| $`(1, 1)`$ | never; rank is $`\ge 2`$ (4 if $`\psi_{q_1} = \psi_{q_2} = 0`$ and $`c = 0`$) |
| $`(0, 0)`$ | $`\psi_{q_1} \ne \psi_{q_2}`$ |
| $`(1, 0)`$ | $`\psi_{q_1} = 1`$ |

At $`d = 163`$ Nathan's pairs: $`g = 0, 1, 0, 1, 0`$ at $`q = 3, 5, 7, 11, 13`$ and $`\varphi_3 = \varphi_{13} = (1, 1, 0)`$, $`\varphi_5 = 0`$, $`\varphi_7 = (1, 0, 1)`$, $`\varphi_{11} = (0, 1, 1)`$ on the classes 0, 1, 2 of $`W`$. $`(3, 5)`$, $`(5, 7)`$ have $`v = 1`$ since $`\varphi_5 = 0`$, $`(3, 13)`$ has $`\varphi_3 = \varphi_{13}`$: rank 2. $`(3, 7)`$, $`(3, 11)`$, $`(7, 11)`$ have independent $`\varphi`$'s: rank 0.

At $`a = 0`$, (257) does not enter: at $`d = 11`$, $`(7, 13)`$ has $`g = (0, 1)`$ and rank 2, $`(7, 19)`$ has $`g = (0, 1)`$ and rank 0.

## Proof

**Step 1.** As in Step 1 of [proof_257.md](proof_257.md), $`\mathrm{Sel}_2(E^{(D)}) = \{x \in H^1(G_S, V) : x_2 \in \lambda_2,\ x_d \in H^1_f(\mathbb Q_d, E^{(-1)}),\ x_{q_i} \in \ell_{q_i}\}`$ with $`S = \{2, d, q_1, q_2, \infty\}`$. The line at 2 is that of $`E`$ in all four classes of $`D`$ (Step 2 there), and $`\ell_q`$ does not depend on the class of $`D`$ at $`q`$ (Step 3(c)). So the group depends on $`(d, q_1, q_2)`$ only.

**Step 2: the base twist.** Let $`p_1`$ be a prime inert in $`L`$ with $`p_1 \equiv q_1 q_2 \pmod 8`$, $`q' = q_1 q_2 p_1`$, $`F = \mathbb Q(\sqrt{q'})`$, $`D_0 = D q' \sim -n p_1`$ (up to squares), $`E_0 = E^{(D_0)}`$. $`F`$ splits at 2 ($`q' \equiv 1 \pmod 8`$) and at $`d`$ ($`(q'/d) = (-1)(-1)(1) = 1`$), $`E_0(\mathbb Q_p)[2] = 0`$ at $`p_1`$ and the primes of $`n`$, and $`E_0^F = E^{(D)}`$. $`E_0`$ is a twist of the cell of (255): $`\mathrm{Sel}_2(E_0) = A^-`$. MR Lemma 2.10 and 2.11 hold as in Step 4 of [proof_257.md](proof_257.md) with $`T = \{q_1, q_2\}`$.

**Step 3: the comparison.** The proof of MR Proposition 3.3 gives $`d_2(E_0^F) = a - v + d'`$ with $`0 \le d' \le t - v`$ and $`d' \equiv t - v \pmod 2`$, where $`t = \sum_{q \in T} \dim H^1_f(\mathbb Q_q, E_0) = 2`$ and $`V_T = \mathrm{loc}_T \mathrm{Sel}_2(E_0)`$ is the image of $`A^-`$ in $`H^1_{\mathrm{ur}}(\mathbb Q_{q_1}, V) \oplus H^1_{\mathrm{ur}}(\mathbb Q_{q_2}, V)`$, of dimension $`v`$, the rank of $`(\varphi_{q_1}, \varphi_{q_2})`$. So:

- $`v = 2`$: $`d' = 0`$, $`d_2 = a - 2 = 0`$ (this needs $`a = 2`$).
- $`v = 1`$: $`d' = 1`$, $`d_2 = a - 1 + 1 = a`$, which is 2 where $`a = 2`$.
- $`v = 0`$: $`d' \in \{0, 2\}`$, $`d_2 \in \{a, a + 2\}`$. This is the case $`a = 0`$ and the case $`a = 2`$ with $`\varphi_{q_1} = \varphi_{q_2} = 0`$.

**Step 4: the case $`v = 0`$.** Let $`S_T = A^-`$ (strict at both primes; $`v = 0`$ means every class of $`A^-`$ vanishes at both) and $`S^T`$ the classes with the conditions at 2, $`d`$ and none at $`q_1, q_2`$. By MR Lemma 3.2, $`\dim S^T = a + 2`$. For one prime, the same lemma gives $`\dim S^{(q)} = a + 1`$, and MR Proposition 3.3 with $`T = \{q\}`$ and $`D = q n`$ (so $`F = \mathbb Q(\sqrt{-q p_1})`$, $`D_0 \sim -n p_1`$) gives $`d_2(E^{(qn)}) = a + 1`$ where $`\varphi_q = 0`$. So all of $`S^{(q)}`$ lies in $`\ell_q`$ at $`q`$, and there is $`x^{(q)} \in S^{(q)}`$ with $`x^{(q)}_q \ne 0`$ in $`\ell_q`$. Then $`S^T = A^- \oplus \langle x^{(q_1)}, x^{(q_2)} \rangle`$. Write $`c_{12} \in H^1_{\mathrm{ur}}(\mathbb Q_{q_2}, V) \cong \mathbb F_2`$ for $`x^{(q_1)}_{q_2}`$ and $`c_{21}`$ for $`x^{(q_2)}_{q_1}`$. A class $`w + \alpha x^{(q_1)} + \beta x^{(q_2)}`$ is in $`\mathrm{Sel}_2(E^{(D)})`$ if and only if its components at $`q_1`$ and $`q_2`$ lie in $`\ell_{q_1}`$, $`\ell_{q_2}`$. Since $`\ell_q`$ and the unramified line $`u_q`$ are distinct, this is $`\beta c_{21} = 0`$ and $`\alpha c_{12} = 0`$. So $`d_2 = a + 2`$ if $`c_{12} = c_{21} = 0`$ and $`a`$ otherwise, once $`c_{12} = c_{21}`$.

**Step 5: reciprocity.** The local Tate pairing on $`H^1(\mathbb Q_v, V)`$ has each $`H^1_f`$ as its own annihilator (the local conditions of $`E^{(D)}`$ are self-dual; the proof of MR Lemma 3.2 uses the orthogonality of the images). So $`\langle \ell_q, u_q \rangle \ne 0`$ for the two distinct lines, a nondegenerate pairing on a 2-dimensional space. Global reciprocity for $`x^{(q_1)}, x^{(q_2)} \in H^1(G_S, V)`$ gives $`\sum_v \langle x^{(q_1)}_v, x^{(q_2)}_v \rangle = 0`$. The terms at 2, $`d`$ and $`\infty`$ are 0 as the classes lie in the lines there, and the terms at $`q_1`$, $`q_2`$ are $`c_{21}`$ and $`c_{12}`$. So $`c_{12} = c_{21}`$. $`\square`$

The script checks the symmetry too: where $`v = 0`$, all classes of $`S^{(q_1)}`$ ramified at $`q_1`$ vanish at $`\mathfrak q_{2,1}`$ if and only if all those of $`S^{(q_2)}`$ vanish at $`\mathfrak q_{1,1}`$.

## The check

For each $`d`$, all pairs of inert odd primes $`q_1 < q_2 \le Q`$, the twist $`E^{(-m)}`$ with $`m = q_1 q_2`$ or $`4 q_1 q_2`$ and $`n = 1`$, `ellrank` rank $`r_2 + s`$ against the table:

| $`d`$ | $`a`$ | $`Q`$ | pairs | ranks (0 / 2 / 4) | failures |
|---|---|---|---|---|---|
| 11 | 0 | 120 | 91 | 48 / 43 / 0 | 0 |
| 19 | 0 | 120 | 136 | 81 / 55 / 0 | 0 |
| 67 | 0 | 120 | 105 | 57 / 48 / 0 | 0 |
| 43 | 2 | 160 | 120 | 48 / 69 / 3 | 0 |
| 163 | 2 | 160 | 300 | 133 / 164 / 3 | 0 |

At $`d = 43, 163`$ the $`v = 0`$ pairs are those where both $`q_i`$ have $`\varphi_{q_i} = 0`$ (about 1/4 of the inert $`q`$): 6 pairs at 43 and 10 at 163 below 160, the least such $`q`$ being 37 at 43 and 5 at 163. With $`c = 0`$ the rank is 4: $`(37, 113)`$, $`(37, 131)`$, $`(113, 131)`$ at 43 and $`(103, 127)`$, $`(103, 139)`$, $`(127, 139)`$ at 163. With $`c = 1`$ it is 2. A run of the $`v = 0`$ pairs only ([g3_rule.py](g3_rule.py) with the argument `v0`, $`q \le 500`$, $`n = 1`$, output [g3_rule_v0.txt](g3_rule_v0.txt)) agrees with the table at all 55 pairs of the 11 such $`q`$ at 163 (26 of rank 4, 29 of rank 2) and all 36 pairs of the 9 at 43 (14 of rank 4, 22 of rank 2); at 163 these include $`(5, 233)`$, $`(5, 257)`$, $`(79, 241)`$, $`(79, 271)`$, $`(79, 467)`$. So "rank 0 or 2 for each pair" holds for $`q \le 70`$ and fails beyond.

Constant over the family: the proof gives it, as the group is one group (Step 1). [g3_family.py](g3_family.py), output [g3_family.txt](g3_family.txt), checks 47 pairs at the five $`d`$ with $`n = 1`$, ten primes of the cell and two products: 489 twists, one rank per pair, 0, 2 or 4 (4 only at $`d = 43`$ there).

## What the proof rests on

- MR Lemmas 2.2, 2.10, 2.11, 3.2, Theorem 2.7 and the proof of Proposition 3.3, read; their reductions and Kramer's theorem as in [proof_257.md](proof_257.md).
- Self-duality of the local Kummer images under the Tate pairing and global reciprocity: standard, not re-read.
- Finite checks per $`d`$: $`a`$ and the lines at 2 and $`d`$ (script, as in [proof_257.md](proof_257.md) Step 2).
- Data only: the table above (ranks at $`n = 1`$, $`Q = 120, 160`$).
- Not proved: the identification of $`c`$ with a Frobenius condition in a fixed field. $`c`$ depends on the pair $`(q_1, q_2)`$ through a Legendre symbol in $`L`$ of a class that itself depends on $`q_1`$.
