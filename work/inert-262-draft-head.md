# Proof: the 4-part of Ш over the $`(q_1, q_2, q_3)`$-family, law (262)

The finite steps are in [inert_262.py](../laws/inert_262.py), output in [inert_262.txt](../results/inert_262.txt). Notation of [inert-259.md](inert-259.md), [inert-261.md](inert-261.md) and [inert-255.md](inert-255.md). PS is Poonen and Stoll, [arXiv:math/9911267](https://arxiv.org/abs/math/9911267). MR is Mazur and Rubin, [arXiv:0904.3709](https://arxiv.org/abs/0904.3709). BT is Burungale and Tian, [arXiv:2506.03465](https://arxiv.org/abs/2506.03465).

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`K = \mathbb Q(\sqrt{-d})`$, $`L = \mathbb Q(E[2])`$, $`V = E[2]`$, and $`T = \{q_1, q_2, q_3\}`$ three distinct odd primes inert in $`K`$, $`S = \{2, d, q_1, q_2, q_3\}`$. The family is $`D = -m`$, $`m = q_1 q_2 q_3\, n`$ or $`4 q_1 q_2 q_3\, n`$, $`n`$ odd and squarefree with every prime inert in $`L`$, and $`D`$ fundamental. For $`k = 3`$ and $`\epsilon = -1`$, (261) has $`s = \epsilon (-1)^k = 1`$: $`D`$ is a square at $`d`$, $`a = a_+ = 1`$ and $`A_+ = \langle \xi_E \rangle`$. So $`\mathrm{Sel}_2(E^{(D)}) = G_T`$ is one group for the whole family, of dimension $`r = 1 - v + 3 - \mathrm{rank}\, \mathcal M`$, with $`v = \mathrm{rank}\, \varphi \in \{0, 1\}`$ and $`r`$ even. Let $`w`$ be the number of $`q_t`$ with $`\varphi_{q_t}(\xi_E) = 1`$, so $`v = [w \gt 0]`$.

- $`v = 0`$: $`\xi_E \in G_T`$, and $`G_T = \langle \xi_E \rangle \oplus \langle x_y : y \in \ker C \rangle`$ with $`C`$ the alternating $`3 \times 3`$ matrix of (261). So $`r = 1 + \mathrm{corank}\, C`$, which is 2 or 4, and $`r = 4`$ exactly where $`C = 0`$.
- $`v = 1`$: $`\xi_E \notin G_T`$. $`Y = \varphi(\xi_E)^\perp \subset \mathbb F_2^3`$ is a plane and $`\lambda = (\lambda_q) \colon G_T \to Y`$ is injective, as its kernel is $`G_T \cap A_+ = 0`$. It is onto $`Y`$ where the alternating form $`C_Y`$ on $`Y`$ is 0, and then $`r = 2`$. Where $`C_Y \ne 0`$, $`r = 0`$.

A class of $`G_T`$ has $`u_q = 0`$, so its component at $`q`$ is $`\lambda_q e_q`$: it is **zero at $`q`$** if $`\lambda_q = 0`$, and equal to the class $`\lambda`$ of the 2-torsion point there if $`\lambda_q = 1`$, which has odd valuation at the prime of degree 2 (Step 3 of (261)).

Take $`r \in \{2, 4\}`$ and a basis $`\xi_1, \dots, \xi_r`$ of $`G_T`$. $`M(D)`$ is the matrix $`\langle \xi_i, \xi_j \rangle_D`$ of the Cassels–Tate pairing. It is alternating, and its rank is the $`s`$ of `ellrank`, as in (259). The family has 32 classes: $`n \bmod 8`$ (this fixes the class of $`D`$ at 2: $`-q_1 q_2 q_3 n \bmod 8`$ for $`m = q_1q_2q_3n`$ and $`4 q_1 q_2 q_3 n`$ alike) and the three signs $`(-n/q_t)`$. The coordinates are

```math
x(c) = (x_1, \dots, x_5) = \bigl([n \equiv 3 \ (4)],\ [n \equiv \pm 3 \ (8)],\ [(-n/q_1) = -1],\ [(-n/q_2) = -1],\ [(-n/q_3) = -1]\bigr) .
```

The notation $`F_i`$, $`\alpha_{ij}`$, $`\mathfrak P_p`$, $`N_p(i, j)`$ is that of (259).

## Statement

**Theorem A (within a class).** For $`D, D_0`$ in the same class, $`M(D) + M(D_0) = \sum_{p \mid n,\ p \nmid n_0} N_p + \sum_{p \mid n_0,\ p \nmid n} N_p`$. So $`M_c := M(D) + \sum_{p \mid n} N_p`$ depends on the class $`c`$ only, and $`s(D) = \mathrm{rank}(M_c + \sum_{p \mid n} N_p)`$.

**Theorem B (affine form).** For every entry $`(i, j)`$ there are bits $`A, b_1, \dots, b_5`$ with $`M_c(i, j) = A + \sum_{k=1}^5 b_k x_k(c)`$ for all 32 classes. The six matrices at $`x = 0, e_1, \dots, e_5`$ fix all 32. Moving the linear part into $`N_p`$, with $`M = M(1)`$ and $`N'_p = N_p + \sum_k b_k (x_k(p) + x_k(1))`$,

```math
s(n) = \mathrm{rank}\Bigl(M + \sum_{p \mid n} N'_p\Bigr) \quad \text{for all } n \text{ of the family.}
```

**Proposition C.** $`b_{2+t} = a_{q_t} = [v_{\mathfrak Q}(\alpha) \text{ odd}] + \tau_t`$, for the $`\alpha`$ of the entry, $`\mathfrak Q`$ a prime of $`F_\xi`$ over the prime of degree 1 of $`L`$ over $`q_t`$, and $`\tau_t = 1`$ exactly where neither $`\xi`$ nor $`\xi'`$ is zero at $`q_t`$ and $`F_\xi`$ is inert at that prime. So three base matrices, at $`x = 0, e_1, e_2`$, fix all 32 $`M_c`$.

**Law (262).** For every set $`T`$ of three primes inert in $`K`$ with $`r \ge 2`$ and (H6) below, and every $`D`$ of the family, $`s(D) = \mathrm{rank}(M_c + \sum_{p \mid n} N_p)`$ with $`M_c`$ affine in the five coordinates of the class, its coefficients at $`x_3, x_4, x_5`$ given by Proposition C. The remaining data are $`A`$ and $`b_1`$ for each entry, and $`b_2`$ where $`\xi`$ is not trivial at 2.

**Corollary (the central value).** Let $`E' = E^{(-m)}`$ with $`-m`$ in the family, $`\Omega`$ the real period of $`E`$, and $`s = s(m)`$.

1. If $`s = r`$: $`E'`$ has rank 0, $`Ш(E')[2^\infty] \cong (\mathbb Z/2)^r`$, $`L(E', 1) \ne 0`$, and $`v_2(\sqrt{dm}\, L(E', 1)/\Omega) = 4 + r`$ exactly.
2. If $`s \lt r`$: either $`L(E', 1) = 0`$, or $`v_2(\sqrt{dm}\, L(E', 1)/\Omega) \ge 4 + 2r - s`$.

**Hypotheses.** H1 to H4 are those of (259) with the third prime. H5 is Lemma 1 below. H6: for each entry $`(i, j)`$ a basis $`(\xi, \xi')`$ of the plane $`\langle \xi_i, \xi_j \rangle`$ and $`\alpha \in F_\xi(S, 2)`$ with $`N_{F_\xi/L}(\alpha) \equiv \xi'`$ in $`L^\times / L^{\times 2}`$. H6 is a finite check at each set and each entry, as in (259).
