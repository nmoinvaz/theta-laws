# Proof: the 4-part of Ш over the $`(q_1, q_2)`$-family, law (259)

The finite steps are in [inert_259.py](../laws/inert_259.py), output in [inert_259.txt](../results/inert_259.txt). Notation of [inert-258.md](inert-258.md) and of [inert-255.md](inert-255.md). MR is Mazur and Rubin, [arXiv:0904.3709](https://arxiv.org/abs/0904.3709).

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`q_1 \ne q_2`$ odd primes inert in $`K`$, and $`D = -m`$, $`m = q_1 q_2 n`$ or $`4 q_1 q_2 n`$, $`n`$ odd squarefree with every prime inert in $`L`$. By (258) $`\mathrm{Sel}_2(E^{(D)})`$ is one group $`G`$ for the whole family, of dimension $`r \in \{0, 2, 4\}`$. Take $`r \in \{2, 4\}`$ and a basis $`\xi_1, \dots, \xi_r`$ of $`G`$. Let $`M(D)`$ be the matrix $`\langle \xi_i, \xi_j \rangle_D`$ of the Cassels–Tate pairing on $`G`$. It is alternating, and its rank is the $`s`$ of `ellrank`: $`Ш[2]/2Ш[4]`$ is $`G`$ modulo the kernel of the pairing, and the image of $`E(\mathbb Q)/2`$ is in the kernel.

The family has 16 classes: the class of $`n`$ mod 8 (this fixes the class of $`m`$ at 2) and the signs $`(-n/q_1)`$, $`(-n/q_2)`$. For indices $`i`$ below $`j`$ let $`F_i = L(\sqrt{\xi_i})`$ and $`\alpha_{ij} \in F_i(S, 2)`$, $`S = \{2, d, q_1, q_2\}`$, with $`N_{F_i/L}(\alpha_{ij}) \equiv \xi_j`$ or $`\xi_i \xi_j`$ in $`L^\times / L^{\times 2}`$. For a prime $`p`$ of the cell let $`\mathfrak P_p`$ be a prime of $`F_i`$ of degree 3 over $`p`$, and

```math
N_p(i, j) = \bigl[\alpha_{ij} \text{ is a nonsquare at } \mathfrak P_p\bigr], \qquad N_p(j, i) = N_p(i, j), \qquad N_p(i, i) = 0 .
```

## Statement

**Theorem A (within a class).** For $`D, D_0`$ in the same class, with $`n, n_0`$,

```math
M(D) + M(D_0) = \sum_{p \mid n,\ p \nmid n_0} N_p + \sum_{p \mid n_0,\ p \nmid n} N_p .
```

So $`M_c := M(D) + \sum_{p \mid n} N_p`$ depends on the class $`c`$ of $`D`$ only, and $`s(D) = \mathrm{rank}\bigl(M_c + \sum_{p \mid n} N_p\bigr)`$.

**Law B (checked, not proved).** At each pair below, $`c \mapsto M_c(i, j)`$ is an affine function of the class, for every entry $`(i, j)`$, where the classes are written in the coordinates $`[n \equiv 3 \pmod 4]`$, $`[n \equiv \pm 3 \pmod 8]`$, $`[(-n/q_1) = -1]`$, $`[(-n/q_2) = -1]`$. So the linear part of $`M_c`$ can be moved into $`N_p`$ as a sum of the characters $`(-1/p), (2/p), (q_1^*/p), (q_2^*/p)`$, $`q^* = \pm q \equiv 1 \pmod 4`$, and there is one alternating matrix $`M`$, which is $`M(1)`$, with

```math
s(n) = \mathrm{rank}\Bigl(M + \sum_{p \mid n} N'_p\Bigr) \quad \text{for all } n \text{ of the family.}
```

For $`r = 2`$ this is the (256) form: $`[s = 2] \equiv \kappa + \#\{p \mid n : p \in \mathcal S\} \pmod 2`$ with $`\kappa = [s(1) = 2]`$ and $`\mathcal S = \{p : \alpha'_{12} \text{ is a nonsquare at } \mathfrak P_p\}`$, $`\alpha'_{12} = \alpha_{12} u`$, $`u \in \langle -1, 2, q_1^*, q_2^* \rangle`$. $`\mathcal S`$ is cut out by a polynomial: $`F_1(\sqrt{\alpha'_{12}}) \cong \mathbb Q[y]/(P)`$ with $`P`$ of degree 12, and $`P \bmod p`$ is two sextics for $`p \in \mathcal S`$ and four cubics otherwise (checked at 179 to 185 primes at each of 37 pairs).

For $`r = 4`$ there is no set $`\mathcal S`$: neither $`[s = 4]`$ nor $`s/2 \bmod 2`$ is a constant plus a count of primes. The law is the rank of a matrix, with six symbols per prime.

## Proof of Theorem A

By (258) Step 1, the local conditions at $`v \in S`$ are the same for $`D`$ and $`D_0`$ in a class. $`D' = D/D_0 \sim n n_0`$ is a square at 2 (same $`n`$ mod 8), at $`d`$ (both nonsquare units), at $`q_1, q_2`$ (the same signs) and at $`\infty`$ (both negative). This is the change in Step 3 of [inert-256.md](inert-256.md), with $`S`$ now holding $`q_1, q_2`$.

Steps 3 to 5 of [inert-255.md](inert-255.md) are statements about two classes $`\xi_1, \xi_2`$ of the Selmer group and the matrix entry $`\langle \xi_1, \xi_2 \rangle`$. They use $`\dim G = 2`$ only in Step 2, to make the alternating pairing one bit. So they hold for each pair $`(\xi_i, \xi_j)`$: for any $`\alpha \in F_i`$ with $`N_{F_i/L}(\alpha) = \xi_j`$ and $`F_i(\sqrt\alpha)/F_i`$ unramified outside $`S`$,

```math
\langle \xi_i, \xi_j \rangle_D + \langle \xi_i, \xi_j \rangle_{D_0} = \#\{p \mid D' : \mathfrak P_p \text{ inert in } F_i(\sqrt\alpha)\} \bmod 2 .
```

The pairing is alternating, so $`\langle \xi_i, \xi_j \rangle = \langle \xi_i, \xi_i \xi_j \rangle`$, and $`\xi_i \xi_j`$ serves as well as $`\xi_j`$. The primes $`p \mid D'`$ are those dividing exactly one of $`n, n_0`$. Summing over the entries gives Theorem A. $`\square`$

The argument holds for every such $`\alpha`$, so different $`\alpha`$ give the same count within a class. Data, at $`d = 19`$, $`(q_1, q_2) = (3, 37)`$: the 256 solutions of the norm equation have 16 symbol vectors at the primes of the data, and they differ by the four characters $`(-1/p), (2/p), (q_1^*/p), (q_2^*/p)`$ (and $`(d/p) = (-1/p)`$ on the cell). These are characters of the class of $`n`$, which is why the vectors agree within a class and the 16 matrices $`M_c`$ differ by an affine function of $`c`$ once one vector is fixed.

What each pair needs, and the script checks (finite): $`G`$ from the local images; no nonzero class of $`L(S, 2)`$ with square norm trivial on $`S \cup \{\infty\}`$ and no $`u \ne 1`$ of $`\langle -1, 2, d, q_1, q_2 \rangle`$ split there ($`Ш^1_S(V) = Ш^1_S(\mathbb Z/2) = 0`$, used by Step 1 of (255)); and for each $`(i, j)`$ a solution $`\alpha_{ij}`$ of the norm equation, found at all 96 entries of the 47 pairs (94 with $`N \equiv \xi_j`$, 2 only with $`\xi_i \xi_j`$).

## The data

Pairs: at each $`d`$, the first four pairs of rank 2 by $`q_1 q_2`$ (and the first three of rank 4 at $`d = 43, 163`$) were explored first. The fresh pairs, run by the same code without change, are three rank-2 pairs with $`q_1 \ge 100`$ (and one with $`v = 0`$, $`c = 1`$ at $`d = 43, 163`$), and two of rank 4. Family: $`n \le 4000`$ at $`r = 2`$ and $`n \le 8000`$ at $`r = 4`$.

| $`d`$ | rank-2 pairs | rank-4 pairs | twists ($`r = 2`$ / $`r = 4`$) | $`s`$ at $`r = 2`$: 0 / 2 | $`s`$ at $`r = 4`$: 0 / 2 / 4 (%) | law failures |
|---|---|---|---|---|---|---|
| 11 | 7 | 0 | 2,422 / 0 | 1,196 / 1,226 | | 0 |
| 19 | 7 | 0 | 2,233 / 0 | 1,108 / 1,125 | | 0 |
| 43 | 8 | 5 | 2,232 / 2,585 | 1,127 / 1,105 | 1.5 / 55.3 / 43.1 | 0 |
| 67 | 7 | 0 | 1,750 / 0 | 850 / 900 | | 0 |
| 163 | 8 | 5 | 1,592 / 1,935 | 800 / 792 | 1.6 / 56.1 / 42.3 | 0 |

At all 47 pairs: $`r_2 + s = r`$ at every twist, $`s`$ is constant on none of the 16 classes (of 10 or more twists), each class has exactly one $`M_c \in \mathrm{Alt}_r(\mathbb F_2)`$ with $`\mathrm{rank}(M_c + \sum N_p) = s`$ at all its twists (17 to 41 twists per class on average; 2 candidates at $`r = 2`$, 64 at $`r = 4`$), the entries of $`M_c`$ are affine in the class (1 of 1 at $`r = 2`$, 6 of 6 at $`r = 4`$), and the law holds at all 14,749 twists. At $`r = 4`$ the distribution of $`s`$ is that of a random alternating $`4 \times 4`$ matrix over $`\mathbb F_2`$ (1.6, 54.7, 43.8 %).

| Control | fails at |
|---|---|
| additive law, $`[s = r]`$ or $`s/2 \bmod 2`$, at $`r = 4`$ | all 10 pairs (no solution of the linear system) |
| $`M`$ with every entry flipped | all twists at $`r = 2`$, 2,233 of 4,520 at $`r = 4`$; every pair |
| $`N_p`$ dropped | 5,111 of 10,229 ($`r = 2`$), 2,188 of 4,520 ($`r = 4`$); every pair |
| one entry of $`N_p`$ changed at the primes $`p \equiv 1 \pmod 3`$ | 5,058 of 10,229, 1,204 of 4,520; every pair |
| $`N_p`$ of the previous pair | 4,445 of 8,836, 1,780 of 3,616; every pair |

`ellrank(F)` replaced `ellrank([ellrankinit(E), F])` after an error of the latter ([PARI bug 2738](https://pari.math.u-bordeaux.fr/cgi-bin/bugreport.cgi?bug=2738)) at no twist of the pair families: 0 fallbacks of 14,749.

## What the proof rests on

- Steps 3 to 5 of (255) applied to each entry (read in [inert-255.md](inert-255.md); the transfer identity on $`\Gamma_0`$ was not redone). Theorem A is proved given them and the finite checks per pair.
- Law B is data: the affine form of $`c \mapsto M_c`$ at 47 pairs. It is the analogue of "the eight $`\kappa_c`$ agree" of (256), and is open for the same reason.
- `ellrank`'s $`s`$ is the rank of $`Ш[2]/2Ш[4]`$, as on [inert-255.md](inert-255.md), which is the rank of the pairing on $`G`$. The values are consistent with this at all 14,749 twists.
- Not done: a closed form for $`\alpha_{ij}`$ in $`(q_1, q_2)`$; a proof that $`\alpha_{ij}`$ exists for every pair; why $`M_c`$ is affine in $`c`$.
