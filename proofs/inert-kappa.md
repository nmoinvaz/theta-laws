# κ(q) of (256) from the formula, at scale

The constant $`\kappa(q) = [s(q^*) = 2]`$ of the law (256) is the bit of `ellrank` at the twist $`n = 1`$ of the $`q`$-family. [inert-base.md](inert-base.md) writes it as a sum of local terms. This page states the formula, says what it covers, and gives the data of [inert_kappa.py](../laws/inert_kappa.py) ([output](../results/inert_kappa.txt)), which evaluates it with no `ellrank` at every inert $`q`$ with $`P_E \in 2E(\mathbb F_q)`$ up to $`10^7`$ at $`d = 11`$ and $`3 \cdot 10^6`$ at the other four $`d`$, and compares it with `ellrank` at random $`q`$. Notation of [inert-base.md](inert-base.md), [inert-256.md](inert-256.md) and [inert-257.md](inert-257.md). The last sections give the literature on the distribution of $`\kappa`$, a test, from [inert_kappa_field.py](../laws/inert_kappa_field.py), of whether $`\kappa`$ is governed by a field, the exact fit that the test finds, and its test out of range. [inert-kappa-2.md](inert-kappa-2.md) proves that fit: it is the formula of this page at a generator of a prime of $`F`$, in full at $`d = 11, 67`$, and with a correction at the other $`d`$.

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`E`$ the curve of conductor $`d^2`$, $`q`$ a prime inert in $`K = \mathbb Q(\sqrt{-d})`$ with $`P_E \in 2E(\mathbb F_q)`$, $`q^* = q`$ if $`q \equiv 3 \bmod 4`$ and $`4q`$ otherwise, $`S = \{2, d, q\}`$, $`G_q = \mathrm{Sel}_2(E^{(-q^*)}) = \{0, \xi_E, \xi', \xi_E \xi'\}`$, $`F = L(\sqrt{\xi_E})`$ (it does not depend on $`q`$), $`\alpha \in F(S, 2)`$ with $`N_{F/L}(\alpha) \equiv \xi'`$, and $`H \in E(\mathbb F_q)`$ with $`2H = P_E`$.

## The formula

```math
\kappa(q) = \ell_2(-q) + [\alpha \lt 0] + \bigl[(-q, \alpha)_{\mathfrak Q_1} (-q, \alpha)_{\mathfrak Q_2} = -1\bigr] + [H \notin 2E(\mathbb F_q)] .
```

$`\ell_2(D) = [(\alpha, z_D)_{F_w} = -1]`$ with $`N(z_D) = D`$ in $`L_w`$ (it depends on $`D`$ through its class mod squares, so on $`q \bmod 8`$), $`\mathfrak Q_i`$ the prime of $`F`$ over the prime of $`L`$ of degree $`i`$ over $`q`$ aligned with $`H`$, and the last term is for $`\lambda_q(\xi') = 1`$, which holds at every such $`q`$ (both classes $`\xi'`$, $`\xi_E \xi'`$ are nonzero at $`q`$, as the script checks). The value does not depend on $`\alpha`$ or on $`H`$.

**Scope.** Corollary 4 of [inert-base.md](inert-base.md) is proved for every such $`q`$, with $`\epsilon_{-1} = 0`$ by Proposition 5 of [inert-base-2.md](inert-base-2.md). Its inputs are the facts of (257) and (261) ($`G_q`$, $`\lambda`$), H1 to H4 at every inert $`q`$, and an $`\alpha`$ for each pair (H6, [inert-h6.md](inert-h6.md)). The script finds $`\alpha`$ by PARI's `bnfsunit` on $`F`$ (not certified) and, in the runs marked below, checks it exactly: `nffactor` for $`N(\alpha) \equiv \xi'`$ and `idealfactor` for the even valuation outside $`S`$. The aligned primes and the half $`H`$ come from the duplication quartic of $`E`$ mod $`q`$ and residues of $`\sqrt{\xi_E}`$ ([inert-base.md](inert-base.md), Step 4). So at each $`q`$ where $`\alpha`$ is checked the value is a theorem. At the other $`q`$ of the scans it rests on PARI's $`\alpha`$ ([What is data](#what-is-data)).

## What the script does

| step | per $`q`$ |
|---|---|
| $`P_E \in 2E(\mathbb F_q)`$ | $`E(\mathbb F_q)`$ is cyclic of order $`q + 1`$ (Lemma Q), so this is $`\tfrac{q+1}{2} P_E = O`$ |
| $`\xi'`$ | the Engine of [inert_261.py](../laws/inert_261.py) with the two primes of $`L`$ over $`q`$ only: the class of $`G_q`$ other than $`0, \xi_E`$ |
| $`\alpha`$ | `bnfsunit` of $`F`$ for the primes over 2, $`d`$, $`q`$; the norms in $`L(S, 2)`$; $`\mathbb F_2`$-linear algebra |
| $`H`$, $`\mathfrak Q_i`$ | the roots of $`x^4 - 2A_4x^2 - 8A_6x + A_4^2 - 4X_P(x^3 + A_4x + A_6)`$ mod $`q`$, the sign of the residue of $`\sqrt{\xi_E}/(rw)`$ against $`((X_H - t)^2 - f'(t))/(2Y_H)`$ |
| terms | `nfhilbert` at the primes over 2, $`q`$, the sign at the real places |

For $`q \equiv 1 \bmod 4`$ the two halves $`H`$, $`H + T_1`$ differ in $`[H \notin 2E(\mathbb F_q)]`$ and in the alignment, and give the same $`\kappa`$. The script takes the half $`H \in 2E(\mathbb F_q)`$ of odd order, so the last term is 0 there. For $`q \equiv 3 \bmod 4`$ both halves have the same flag $`[P_E \notin 4E(\mathbb F_q)]`$.

## The data

Runs of [inert_kappa.py](../laws/inert_kappa.py), each block of the [output](../results/inert_kappa.txt) headed by its command, 4 workers.

**Every inert $`q`$ up to a bound (`scan`).** $`\kappa`$ from the formula alone. "Eligible" is $`P_E \in 2E(\mathbb F_q)`$.

| $`d`$ | bound | inert $`q`$ | eligible | $`\kappa = 1`$ | share of $`\kappa = 1`$ | mean time per $`q`$ | wall |
|---|---|---|---|---|---|---|---|
| 11 | $`10^7`$ | 332,458 | 166,358 (50.0%) | 82,857 | 49.81% ± 0.12 | 17.6 ms | 742 s |
| 19 | $`3 \cdot 10^6`$ | 108,449 | 54,218 | 26,967 | 49.74% ± 0.21 | 16.7 ms | 230 s |
| 43 | $`3 \cdot 10^6`$ | 108,454 | 54,247 | 26,998 | 49.77% ± 0.21 | 18.3 ms | 251 s |
| 67 | $`3 \cdot 10^6`$ | 108,475 | 54,298 | 27,122 | 49.95% ± 0.21 | 18.8 ms | 259 s |
| 163 | $`3 \cdot 10^6`$ | 108,241 | 54,223 | 27,200 | 50.16% ± 0.21 | 19.8 ms | 271 s |

The share of $`\kappa = 1`$ (%) against the bound, cumulative (± one standard error of a fair coin: 7.7 at $`10^3`$, 0.4 at $`10^6`$):

| bound | $`d = 11`$ | 19 | 43 | 67 | 163 |
|---|---|---|---|---|---|
| $`10^3`$ | 45.24 (42 $`q`$) | 52.27 (44) | 56.41 (39) | 47.22 (36) | 48.89 (45) |
| $`10^4`$ | 48.22 | 49.19 | 53.35 | 51.78 | 52.35 |
| $`10^5`$ | 48.19 | 49.86 | 50.27 | 48.94 | 50.81 |
| $`10^6`$ | 49.01 | 49.60 | 49.85 | 49.94 | 50.30 |
| $`3 \cdot 10^6`$ | 49.62 | 49.74 | 49.77 | 49.95 | 50.16 |
| $`10^7`$ | 49.81 | | | | |

At the last bound every share is within 1.6 standard errors of 1/2. The counts at $`q \le 1000`$ (42, 44, 39, 36, 45 values of $`q`$, with 19, 23, 22, 17, 22 ones) are those of [inert-base.md](inert-base.md). Split at the last bound, by $`q \bmod 8`$ (share of $`\kappa = 1`$, in %; each class has 13,400 to 13,700 values of $`q`$ at $`3 \cdot 10^6`$ and 41,500 to 41,700 at $`d = 11`$), and by the last term:

| $`d`$ | $`q \equiv 1`$ | 3 | 5 | 7 | $`q \equiv 3 \bmod 4`$, $`[H \notin 2E] = 0`$ | $`= 1`$ | $`q \equiv 1 \bmod 4`$, $`[H \notin 2E] = 0`$ |
|---|---|---|---|---|---|---|---|
| 11 | 49.57 | 49.65 | 50.33 | 49.67 | 49.82 | 49.50 | 49.95 |
| 19 | 49.64 | 49.48 | 50.14 | 49.69 | 49.44 | 49.73 | 49.89 |
| 43 | 49.64 | 50.53 | 49.42 | 49.48 | 49.91 | 50.10 | 49.53 |
| 67 | 50.68 | 49.37 | 50.18 | 49.58 | 49.96 | 48.99 | 50.42 |
| 163 | 50.47 | 49.92 | 50.56 | 49.72 | 49.66 | 49.97 | 50.51 |

At $`q \equiv 1 \bmod 4`$ the half $`H \in 2E(\mathbb F_q)`$ is used, so the last term is 0 by choice (the other half has the term 1 and the other alignment). The share of each term at $`d = 11`$ is 0.376 for $`\ell_2`$, 0.501 for $`[\alpha \lt 0]`$, 0.499 for the symbols at $`q`$ and 0.250 for $`[H \notin 2E]`$; at $`d = 19`$ ($`\xi_E`$ trivial at 2, type A) $`\ell_2`$ has share 0.247. No split differs from 1/2 by more than 2.5 standard errors. $`P_E`$ reduces to a point of order 2 mod $`q`$ only at $`d = 43`$, $`q = 71`$ ($`q \equiv 3 \bmod 4`$, alignment not needed).

**Against `ellrank` (`sample`).** 100 random eligible $`q`$ in $`(1000, 2 \cdot 10^5]`$ per $`d`$, and 12 in $`(5 \cdot 10^5, 10^6]`$ at $`d = 11`$, each with $`\alpha`$ checked by `nffactor` ($`N(\alpha) \equiv \xi'`$) and `idealfactor` (even valuation outside $`S`$). Formula $`=`$ `ellrank` at all 512, failures 0. `ellrank([ellrankinit(E), F])` raised the PARI error at 314 of the 500 and at 12 of the 12; `ellrank(F)` was called at those, no $`q`$ skipped.

| $`d`$ | $`q`$ | $`\kappa = 1`$ | fallbacks | formula, per $`q`$ | `ellrank`, per $`q`$ (max) | change in time |
|---|---|---|---|---|---|---|
| 11 | 1,451 to 198,637 | 49 | 54 | 18.2 ms | 9.54 s (15.6 s) | −99.81% |
| 19 | 1,571 to 198,083 | 44 | 64 | 17.1 ms | 10.26 s (15.1 s) | −99.83% |
| 43 | 1,427 to 199,523 | 46 | 66 | 19.8 ms | 9.99 s (15.0 s) | −99.80% |
| 67 | 1,453 to 199,909 | 57 | 64 | 20.0 ms | 10.15 s (14.7 s) | −99.80% |
| 163 | 1,597 to 196,051 | 52 | 66 | 21.4 ms | 10.53 s (15.8 s) | −99.80% |
| 11 | 531,071 to 878,789 | 7 | 12 | 22.4 ms | 15.80 s (16.4 s) | −99.86% |

The controls fail at (of the 500 $`q`$): no term at $`\infty`$ 225; no 2-adic term 175; no term at $`q`$ 260; no $`[H \notin 2E]`$ term 120; $`D = -1`$ in place of $`D = -q`$ 252; $`2\alpha`$ in the 2-adic term only 252; one prime of the pair exchanged 238; the term of the other half 238. The last two need the alignment.

**Independence of $`\alpha`$ (`scan --nalpha 8`).** At every eligible $`q \le 2 \cdot 10^4`$ (563, 565, 575, 589, 576 at the five $`d`$) the sum of the three terms $`\ell_2 + [\alpha \lt 0] + \text{symbols at } q`$ is the same at all 8 solutions $`\alpha`$ tried (the first is checked exactly by `nffactor` and `idealfactor`; the others differ from it by the kernel of the norm map).

**Lemma Q (`identity`).** At every inert $`q \le 3 \cdot 10^5`$ ($`\approx`$ 13,000 per $`d`$): $`E(\mathbb F_q)`$ is cyclic of order $`q + 1`$; $`f'(\theta_1)`$ is a nonsquare mod $`q`$ exactly where $`q \equiv 1 \bmod 4`$; at the $`\approx`$ 6,500 eligible $`q`$ per $`d`$ the class $`\xi_E`$ has symbol $`+1`$ and is trivial at $`q`$, and both $`\xi'`$ and $`\xi_E\xi'`$ are nonzero at $`q`$ with $`(D, \cdot)_{\mathfrak q_1} = -1`$ exactly where $`q \equiv 1 \bmod 4`$ (about half of them).

## What is data

- The values of $`s`$ of `ellrank` at the 512 sampled twists, to which the formula is compared.
- The class of $`G_q`$, $`\alpha`$, the aligned primes and $`H`$, computed by PARI: exact steps (the Engine, `bnfsunit` of $`F`$, `nfhilbert`, residues), with $`\alpha`$ checked by `nffactor` and `idealfactor` at the sampled $`q`$ and at $`q \le 2 \cdot 10^4`$. The class group and units of $`F`$ are not certified. At the other $`q`$ the formula is evaluated at one $`\alpha`$ that is not checked; the independence of $`\alpha`$ is part of the theorem (Theorem 2 of [inert-base.md](inert-base.md) holds for every admissible $`\alpha`$) and is tested at 2,868 $`q`$.
- The claims about $`\kappa`$ that are not in the formula: the share of $`\kappa = 1`$ tends to 1/2 (data, five $`d`$, no proof), and no split by $`q \bmod 8`$ or by the last term shows a bias.
- The counts of `ellrank(F)` fallbacks, the shares of the single terms $`\ell_2`$, $`[\alpha \lt 0]`$ and the symbols at $`q`$, and the times depend on the machine: PARI's bug and the $`\alpha`$ that `bnfinit` returns vary. The values of $`\kappa`$ do not.

Not covered: $`q`$ with $`P_E \notin 2E(\mathbb F_q)`$ ($`\mathrm{Sel}_2 = 0`$ by (257), nothing to compute), $`8 \mid m`$, and $`k \ge 2`$.

## Literature on the distribution of $`\kappa`$

Sources, with theorem numbers as in the arXiv versions: Friedlander, Iwaniec, Mazur and Rubin, "The spin of prime ideals" ([arXiv:1110.6331](https://arxiv.org/abs/1110.6331)), FIMR below; Koymans and Milovic, "Spins of prime ideals and the negative Pell equation $`x^2 - 2py^2 = -1`$" ([arXiv:1611.10337](https://arxiv.org/abs/1611.10337)), KM; Smith, "Governing fields and statistics for 4-Selmer groups and 8-class groups" ([arXiv:1607.07860](https://arxiv.org/abs/1607.07860)), Smith 1; Smith, "$`2^\infty`$-Selmer groups, $`2^\infty`$-class groups, and Goldfeld's conjecture" ([arXiv:1702.02325](https://arxiv.org/abs/1702.02325)), Smith 2; Koymans and Pagano, "On Stevenhagen's conjecture" ([arXiv:2201.13424](https://arxiv.org/abs/2201.13424)), KP; Chan, Koymans, Milovic and Pagano, "On the negative Pell equation" ([arXiv:1908.01752](https://arxiv.org/abs/1908.01752)), CKMP (introduction only). Koymans and Milovic, "Joint distribution of spins" ([arXiv:1809.09597](https://arxiv.org/abs/1809.09597)), KMJ; Fischer and Uttenthal, "The spin of prime ideals and level-raising of even Galois representations" ([arXiv:2512.14901](https://arxiv.org/abs/2512.14901)), FU; Koymans and Uttenthal, "Elliptic curves and spin" ([arXiv:2407.15644](https://arxiv.org/abs/2407.15644)), KU; McMeekin, erratum to "On the Asymptotics of a Prime Spin Relation" ([arXiv:1807.00892](https://arxiv.org/abs/1807.00892)), only its first page. Cohn and Lagarias (1983) is not read: their conjecture is quoted as stated in KM, Section 2.1, and in Smith 1, Section 1.

| source | statement read | what it needs |
|---|---|---|
| FIMR, (1.1), Theorem 1.1, 1.2 | $`\mathrm{spin}(\sigma, \mathfrak a) = (\alpha / \mathfrak a^\sigma)`$ for $`\mathfrak a = (\alpha)`$, $`\alpha`$ totally positive. $`\sum_{N\mathfrak p \le x} \mathrm{spin}(\mathfrak p) \ll x^{1 - \nu + \varepsilon}`$ over principal prime ideals, also with $`\pi \equiv \mu \bmod M`$. Unconditional for $`n = 3`$ ($`\nu = 1/10656`$, Burgess), conditional on Conjecture $`C_n`$ otherwise | $`K/\mathbb Q`$ cyclic of degree $`n \ge 3`$, totally real, totally positive units are squares, $`\sigma`$ a generator |
| FIMR, Theorem 10.1 | $`E/\mathbb Q`$ with $`K = \mathbb Q(E[2])`$ cyclic cubic, $`p`$ split completely in $`\mathbb Q(E[4])`$, $`\mathfrak p \mid p`$ with a totally positive generator that is a square at the primes of $`\Sigma`$: $`\dim \mathrm{Sel}_2(E^{(p)}) = \dim \mathrm{Sel}_2(E) + 2`$ if $`\mathrm{spin}(\mathfrak p) = +1`$, $`+ 0`$ if $`-1`$ | a 2-Selmer rank, not a Cassels–Tate bit; $`\mathbb Q(E[2])`$ cyclic |
| FIMR, Proposition 12.1, Theorem 12.2 | for an involution $`\sigma`$ of a totally real Galois $`K/\mathbb Q`$ of even degree, spin is $`(\tfrac12 \mathrm{Tr}_{K/L}\alpha / D)_L`$, a character, and $`\sum \mathrm{spin} \ll x \exp(-C\sqrt{\log x})`$ | odd discriminant $`D`$ of $`K/L`$, $`\alpha \equiv 1 \bmod 8`$ totally positive |
| KM, Theorem 1, 2, Section 2.1 | spin on $`M = \mathbb Q(\zeta_8, \sqrt{1 + i})`$ (totally complex, dihedral of order 8, $`r`$ of order 4, average over generators) oscillates, conditional on Conjecture 1 (the case $`n = 8`$ of FIMR $`C_n`$). Hence among the $`p`$ with $`8 \mid h(-4p)`$, the share with $`16 \mid h(-4p)`$ is $`\tfrac12 + O(X^{-\delta'})`$ (Theorem 2). Cohn and Lagarias conjectured that $`p \mapsto \mathrm{rk}_{2^k}\mathrm{Cl}^+(dp)`$ is Frobenian; Stevenhagen proved it for $`k \le 3`$; no governing field is known for the 16-rank | one specific octic field |
| KP, Section 1, Section 8 | Theorem 1.1 (Stevenhagen's conjecture); the reflection principle of Theorem 5.3 has a right side that resembles a spin symbol, shown to be trivial in Theorem 5.5; "there are no governing fields for the 16-rank, while there are governing fields for the 8-rank" (Section 8, citing KMJ, Theorem 3, read below) | class groups of quadratic fields |
| Smith 1, Theorem 3.2, Lemma 3.1 | $`A/k`$ with full 2-torsion over $`k`$, fixed $`F \in H^1(A[2])`$, $`F' \in H^1(A^\vee[2])`$ that are Selmer classes of the twists $`A^{(d_1)}`$, $`A^{(d_2)}`$, $`d_1/d_2`$ a square at the places of a finite set $`S`$: $`\langle F, F' \rangle_{A^{(d_1)}} = \langle F, F' \rangle_{A^{(d_2)}}`$ if $`F \cup F'`$ is alternating, and otherwise they differ by a Frobenius symbol in a quadratic extension of the field cut out by $`F, F'`$. This is the governing field of the 4-Selmer rank | $`A[2] \subset A(k)`$; $`F, F'`$ independent of the twist |
| Smith 2, Theorem 1.1, Corollary 1.2 | for $`E/\mathbb Q`$ with full rational 2-torsion and no rational cyclic subgroup of order 4, the $`2^k`$-Selmer ranks of $`E^{(d)}`$, $`d \le N`$ squarefree, follow the Markov chain of alternating matrices; $`\#\{d \le N : \mathrm{corank} \ge 2\} = o(N)`$ | all $`d \le N`$ (primes $`d`$ have density 0), full rational 2-torsion |
| KMJ, Theorem 1, Theorem 2, Sections 2.3, 2.5 | $`K/\mathbb Q`$ Galois of any group and degree $`n`$ (totally real with totally positive units squares, or totally complex), $`S \subset \mathrm{Gal}(K/\mathbb Q)`$ non-empty with $`\sigma \in S \Rightarrow \sigma^{-1} \notin S`$, joint spin $`s_{\mathfrak p} = \prod_{\sigma \in S} (\pi / \sigma\pi)_K`$ weighted by a function $`\psi`$ of $`\pi \bmod F`$ that is invariant under squares of units: $`\sum_{N\mathfrak p \le X} s_{\mathfrak p} \ll X^{1 - \delta/(54 \lvert S \rvert^2 n (12 n + 1)) + \epsilon}`$ conditional on Conjecture $`C_{\lvert S \rvert n}`$. For $`K/\mathbb Q`$ totally real Galois the spins of $`\sigma_1, \dots, \sigma_t`$, no $`\sigma_i^{-1}`$ among them, are independent fair signs (Theorem 2, conditional on $`C_{tn}`$). Spins of $`\sigma`$ and $`\sigma^{-1}`$ together are a Chebotarev condition (KMJ, Section 1, citing McMeekin). Section 5 says that the dominant contribution is from primes of degree 1 | $`K`$ Galois; a prime of $`K`$ of degree 1 over $`p`$ |
| KMJ, Theorem 3, Section 5 | assuming $`C_n`$ for all $`n`$ there is no governing field for the 16-rank of $`\mathbb Q(\sqrt{-4p})`$; $`E = \mathbb Q(\zeta_8, \sqrt{1 + i})`$ governs the 8-rank ($`8 \mid h(-4p)`$ iff $`p`$ splits completely in $`E`$) | the proof writes the 16-rank condition as $`\psi_0(\pi)(r(\pi)/\pi)_E`$ with $`\pi`$ a prime of $`E`$ of degree 1 |
| FU, Theorems 1.2, 1.3, Section 4 | the first spin result for a field that is not Galois over $`\mathbb Q`$: $`F(\zeta_3)`$ of degree 8 with one non-trivial automorphism, $`F`$ a quartic subfield of an $`A_4`$ field $`K`$. The cubic spin $`s_{\mathfrak a} = (N_{K/F}(\sigma\alpha)/\mathfrak a)_3`$, $`\alpha`$ a generator of $`N_{F(\zeta_3)/F}\mathfrak a`$ and $`\sigma \in \mathrm{Gal}(K/\mathbb Q) \setminus \mathrm{Gal}(K/F)`$, over primes of degree 1 over $`\mathbb Q`$, also inside an abelian Chebotarev class: $`\sum \ll X^{1 - \delta}`$, conditional on Conjecture $`C_{12}`$ (cubic characters). Section 4: the primes of degree 3 of $`K(\zeta_3)`$ are too few for a sieve, so the symbol is moved to a subfield where the primes have degree 1 | cubic residue symbols; abelian Chebotarev classes of the base only |
| KU, Theorem 1.1, Corollary 1.2 | unconditional cubic spin over a totally imaginary biquadratic field $`K(\zeta_3)`$, $`K`$ imaginary quadratic: $`\lvert \sum [\mathfrak p] \rvert \le C X^{1 - 1/3200}`$; $`a_p(E)`$ is a cube with density 1/3 for $`E`$ with CM by $`K`$, also in an abelian Chebotarev class | cubic; $`K(\zeta_3)`$ biquadratic |
| McMeekin, Theorem 1.2* (erratum, first page) | densities of the sets of rational primes with $`\mathrm{spin}(\mathfrak p, \sigma) = \mathrm{spin}(\mathfrak p, \sigma^{-1})`$ and related relations, for the cyclic fields $`K(n, \ell)`$ | cyclic $`K`$; relations between $`\sigma`$ and $`\sigma^{-1}`$ only |

**No theorem applies to $`\kappa(q)`$ as written.** The reasons, with what each would need:

1. $`E[2](\mathbb Q) = 0`$ and $`\mathrm{Gal}(\mathbb Q(E[2])/\mathbb Q) = S_3`$ (not cyclic): the hypotheses of FIMR (cyclic, totally real), of Smith 1 and Smith 2 (full 2-torsion over the base) fail. Over $`\tilde L = \mathbb Q(E[2])`$ the curve has full 2-torsion, but $`[\tilde L : \mathbb Q] = 6`$ is even and $`\tilde L`$ is totally complex.
2. In Smith 1, Theorem 3.2 the pair $`(F, F')`$ is fixed while $`d`$ varies. Here the pair is $`(\xi_E, \xi')`$ with $`\xi' = \xi'(q) \in \mathrm{Sel}_2(E^{(-q^*)})`$ of odd valuation at the degree-2 prime of $`L`$ over $`q`$: it depends on $`q`$, and the family has one prime. In the data below the stored $`\alpha`$ is, up to $`F(S_0, 2)`$, a generator $`\varpi`$ of a prime of $`F`$ of degree 2 over $`q`$ (next section). The symbols of the formula at $`\mathfrak Q_1, \mathfrak Q_2`$ are then residues of generators of primes above $`q`$ at other primes above $`q`$: the shape of a spin, with the conjugation of $`F`$ over $`L`$ (an involution: governed, FIMR Proposition 12.1) at $`\mathfrak Q_2`$, and an element of order 3 of $`S_3`$ at $`\mathfrak Q_1`$.
3. The spin results (FIMR Theorem 1.1, KM Theorem 1) are for the specific fields named above. A statement for $`\tilde L`$ ($`S_3`$, degree 6, totally complex, $`\sigma`$ of order 3 not generating the group, like $`r`$ in KM) needs: the case $`n = 6`$ of FIMR Conjecture $`C_n`$ (only $`n = 3`$ is unconditional, FIMR Section 1); the averaging over units of KM, as $`\tilde L`$ has no positivity to fix the generator; and Chebotarev conditions in non-abelian fields (FIMR Theorem 1.2 allows congruences modulo $`M`$ only). KMJ Theorem 1 does not need cyclic, but it is a sum over primes of $`K`$ of degree 1 for a Galois $`K`$, and no Galois field with $`\mathrm{Frob}_q`$ a transposition has such a prime over $`q`$.
4. Even with a spin theorem, $`\kappa`$ must be written as a sum of one spin symbol and Frobenius terms in a fixed field. The formula gives $`\kappa`$ through $`\alpha`$, which is found by solving a norm equation; a closed form of $`\alpha`$ in $`q`$ is open. The terms $`\ell_2(-q)`$ and $`[\alpha \lt 0]`$ depend on $`\alpha`$ and only their sum with the symbols does not.

5. What each source would give for the share $`\tfrac12`$ of $`\kappa = 1`$. Write $`M`$ for the Galois closure of $`F`$ over $`\mathbb Q`$ ($`[M : \mathbb Q] \ge 12`$, as $`M`$ contains the $`S_3`$ field $`\tilde L`$ and $`F \not\subset \tilde L`$). Every $`q`$ of the data has $`\mathrm{Frob}_q`$ mapping to a transposition of $`S_3`$, so every prime of $`M`$ over $`q`$ has degree 2 or 4.
   - FIMR Theorem 1.1, 1.2 and KM Theorem 1, 2: nothing ($`F`$ is not Galois, not cyclic, the primes are not of degree 1).
   - KMJ Theorem 1, 2: for $`K = M`$ the joint spin is a sum over primes of $`M`$ of degree 1, that is over the $`q`$ that split completely in $`M`$, a set of density at most $`1/12`$ that holds no $`q`$ of the data. Nothing about $`\kappa`$. Theorem 3 is of the other kind: it deduces that no governing field exists from the oscillation of a spin, which is the pattern of the data below for $`\kappa`$ (no field of the tested kind).
   - FU Theorem 1.2, 1.3: the one source for a base that is not Galois. $`N_{3@1}`$ has the shape of its $`s_{\mathfrak a}`$: at a prime $`\mathfrak Q_1'`$ of degree 1 of the non-Galois field $`F`$, the symbol of a generator of another prime over the same $`q`$. That $`\mathfrak Q_2'`$ is the prime that the construction $`N_{M/F}(\sigma \cdot)`$ of FU produces is not checked. Their theorem is for cubic symbols over $`F(\zeta_3)`$ and needs $`C_{12}`$. A quadratic version for the sextic $`F`$, with $`C_n`$ for an $`n`$ not computed here, would say that $`N_{3@1}`$ is a fair sign over the primes of degree 1 in every abelian Chebotarev class of $`F`$. Those classes carry the ray class bits $`R_{s}`$, $`R_{2}`$, $`R_{d}`$ of the fit and $`[q \equiv 3 \bmod 4]`$. It would not give the joint law with $`P_2`$ (a Frobenius in $`\mathbb Q(E[4], \tfrac14 P_E)`$, not known to be abelian over $`F`$) or with $`N_{3@2}`$ (of involution type, a Hecke character by FIMR Proposition 12.1, if the symbol is the one of that proposition).
   - KU Theorem 1.1: unconditional, but cubic and for a biquadratic totally imaginary field. Nothing for a quadratic symbol on $`F`$.
   - McMeekin, Theorem 1.2*: cyclic $`K`$. Nothing.

   So no read source gives the share $`\tfrac12`$ of $`\kappa = 1`$. The closest is FU, and the missing step is a quadratic analogue of FU Theorem 1.3 for $`F`$ with the primes of degree 1 and a Chebotarev class that is not abelian over $`F`$.

## Is $`\kappa`$ governed by a field? (data)

Data of [inert_kappa_field.py](../laws/inert_kappa_field.py) ([output](../results/inert_kappa_field.txt)), at every eligible $`q`$ of the scans above: $`q \le 10^7`$ at $`d = 11`$, $`q \le 3 \cdot 10^6`$ at the other four $`d`$. Nothing here is proved: each claim is a count over this range. The formula of this page gives $`\kappa(q)`$, and for each $`q`$ the script also computes bits that depend on the Frobenius of $`q`$ in a fixed finite extension, or on a generator of a prime above $`q`$. $`S_0 = \{2, d\}`$, $`\mathfrak Q_1, \mathfrak Q_2`$ the aligned primes of $`F`$ of degrees 1, 2 over $`q`$ and $`\mathfrak Q_1', \mathfrak Q_2'`$ the others (the order $`0, 1, 2, 3`$ below; at $`q \equiv 3 \bmod 4`$ the alignment is the one of the formula).

| bits | what they are | field |
|---|---|---|
| $`P_j`$, $`j = 2..6`$ | $`[P_E \in 2^j E(\mathbb F_q)]`$ | $`\mathbb Q(E[2^j], \tfrac{1}{2^j}P_E)`$ |
| $`q \bmod 64`$ | five bits | $`\mathbb Q(\zeta_{64})`$ |
| $`L_i`$, $`L4_i`$ | $`\beta_i`$ nonsquare, not a 4th power at the primes $`\mathfrak q_1, \mathfrak q_2`$ of $`L`$ over $`q`$, for a basis $`\beta_i`$ of $`L(S_0, 2)`$ (5 elements) | $`\tilde L(\sqrt[4]{L(S_0, 2)})`$ |
| $`F_i`$, $`F4_i`$ | the same at the four primes of $`F = L(\sqrt{\xi_E})`$ over $`q`$ (quartic at $`\mathfrak Q_1, \mathfrak Q_2`$ only), basis of $`F(S_0, 2)`$ (7 to 9 elements) | $`F(\sqrt[4]{F(S_0, 2)})`$ |
| $`\mathrm{spin}`$ | $`(\pi_q / \mathfrak q_2)`$, $`\pi_q`$ a generator of $`\mathfrak q_1`$, and with $`\pi_q`$ times the unit that makes a character $`\chi`$ of $`L^\times`$ vanish (4 characters) | none (a spin) |
| $`N_{i@j}`$ | the quadratic symbol of the normalized generator $`\hat\varpi_i`$ of the $`i`$-th prime of $`F`$ over $`q`$ at the $`j`$-th, $`i \ne j`$ (12 bits); $`\hat\varpi_i`$ is the generator times the unit of $`F`$ that kills four symbols at primes over $`2`$ and $`d`$, so it is fixed up to squares | none (a spin) |
| $`R_{d}, R_s, R_2`$ | the Legendre symbols of $`\hat\varpi_i`$ at the primes over $`d`$, its signs at the real places and the 2-adic symbol $`\ell_2`$ of the formula | ray class field of $`F`$ of conductor $`8d\infty`$ |

The raw generators of PARI ($`\mathrm{Fspin}_{i@j}`$) are also recorded. They depend on PARI's unit, so a statement about them is not about a function of the prime; they are used in the third pool only.

**Test.** For a group of bits the $`q`$ are grouped by the joint value. Per class the script counts the $`q`$ and the share of $`\kappa = 1`$ (a governed bit has share 0 or 1 in every class). Over all classes: $`\chi^2`$ that the share is common (any function of the group is covered); the purity $`\sum \max(k, n - k)/N`$ against its mean over 20 shuffles of $`\kappa`$; and over all sets of at most 3 bits of a pool, the largest correlation of $`\kappa`$ with the parity of the set and the largest $`\chi^2`$ of $`\kappa`$ against the joint value of the set (any function), against the same largest value for shuffled $`\kappa`$. Last, exact $`\mathbb F_2`$-affine fits: the system is solved on 4,000 random $`q`$ and checked at all of them. Controls: $`[H \notin 2E(\mathbb F_q)]`$ (the last term of the formula, computed by a different route from the bits $`P_j`$) must be detected, and shuffled $`\kappa`$ must not.

**Controls (every $`d`$).** $`[H \notin 2E]`$ has purity 1 and share 0 or 1 in every class of $`(P_2, P_3, q \bmod 4, q \bmod 8)`$, is a function of $`P_2`$ ($`= 1 + P_2`$, exact at all $`q`$) and is detected as the largest parity and the largest $`\chi^2`$ of the governed pool ($`|z|`$ from 233 to 408, $`\chi^2 = N`$). Shuffled $`\kappa`$: purity within 2.9 standard deviations of the null in each group, and no exact fit.

**Results** (counts over the range of each row; the output has every line).

| $`d`$ | eligible $`q`$ | $`q \le`$ | $`\kappa = 1`$ | $`\chi^2`$ z over the 13 governed groups | purity z | best parity of $`\le 3`$ governed bits (largest for shuffled $`\kappa`$) | best $`\chi^2`$ of $`\le 3`$ governed bits (shuffled) |
|---|---|---|---|---|---|---|---|
| 11 | 166,358 | $`10^7`$ | 49.81% | −1.1 to +1.4 | −1.1 to +1.0 | 3.5 (4.1) | 26.1 (23.1) |
| 19 | 54,218 | $`3 \cdot 10^6`$ | 49.74% | −2.0 to +1.2 | −1.8 to −0.2 | 4.6 (4.9) | 26.1 (20.5) |
| 43 | 54,247 | $`3 \cdot 10^6`$ | 49.77% | −1.8 to +2.0 | −2.1 to +2.3 | 4.5 (4.2) | 29.9 (30.7) |
| 67 | 54,298 | $`3 \cdot 10^6`$ | 49.95% | −0.2 to +2.1 | −0.4 to +2.0 | 4.0 (4.0) | 27.9 (28.2) |
| 163 | 54,223 | $`3 \cdot 10^6`$ | 50.16% | −1.4 to +0.8 | −1.6 to +1.1 | 4.0 (4.0) | 30.1 (30.5) |

The 13 governed groups are $`P_j`$; $`P_j`$ with $`q \bmod 64`$; $`L`$ at $`\mathfrak q_1`$, at $`\mathfrak q_2`$, at both; $`L4`$; $`F`$ at each of the four primes (four groups); $`F4`$; the spin bits of $`L`$; $`q \bmod 64`$ with the spin bits of $`L`$. Each group has 4 to 22 bits and 2 to 7,200 classes. In none of them is there a class with 30 or more $`q`$ in which the share of $`\kappa = 1`$ is 0 or 1.

- **Governed bits do not give $`\kappa`$.** For every $`d`$ and every governed group the $`\chi^2`$ and the purity are those of shuffled $`\kappa`$ (the z-scores above lie in $`[-2.1, 2.3]`$). The largest parity of at most 3 of the governed bits (98 to 116 bits, 157,000 to 260,000 sets) has $`|z| \le 4.6`$, as for shuffled $`\kappa`$ (4.0 to 4.9), and the largest $`\chi^2`$ of $`\kappa`$ against the joint value of at most 3 bits (any function of the set, 7 degrees of freedom) is that of shuffled $`\kappa`$. In particular $`\kappa`$ is not a function of $`[P_E \in 2^j E(\mathbb F_q)]`$ ($`j \le 6`$) and $`q \bmod 64`$, of the quadratic and quartic symbols of a basis of $`L(S_0, 2)`$ at the primes of $`L`$ over $`q`$, or of those of a basis of $`F(S_0, 2)`$ at the primes of $`F`$ over $`q`$, in the aligned order. A function of more than 3 bits outside a group is not excluded.
- **A governed bit is detected.** $`[H \notin 2E(\mathbb F_q)]`$ is computed by the quartic roots of the formula, not from the bits $`P_j`$. In every class of $`(P_2, P_3, q \bmod 4, q \bmod 8)`$ it has share 0 or 1 (7 classes, all pure); it is $`1 + P_2`$ at every $`q`$; it is the largest parity ($`|z|`$ from 233 to 408) and the largest $`\chi^2`$ ($`= N`$); and it is an exact affine and quadratic function of the governed bits. Shuffled $`\kappa`$ has purity within 1.3 standard deviations of the null and no exact fit.
- **The solution $`\alpha`$ is a generator of a prime of degree 2.** At every $`q`$ of every row, $`v(\alpha)`$ is odd at exactly one of the four primes of $`F`$ over $`q`$, and that prime has degree 2 over $`q`$ (the aligned one at 83,394, 26,956, 27,023, 27,231, 27,103 of the $`q`$ of the five rows, the other at the rest). So $`\alpha`$ is, up to $`F(S_0, 2)`$ and squares, a generator of a prime of $`F`$ of degree 2 over $`q`$ ($`F`$ has class number 1 by PARI). That one parity is odd at $`\mathfrak Q_2 \cup \mathfrak Q_2'`$ is forced by $`N_{F/L}(\alpha) \equiv \xi'`$ (Step 3 of (261)); that it is odd at one prime only and even at the degree-1 primes is the normalization of the script.
- **The spin of $`L`$ is flat.** $`(\pi_q / \mathfrak q_2)`$ and its normalizations: the share of $`\kappa = 1`$ is the same where the bit is 0 and 1, $`|z| \le 2.2`$ at all five $`d`$ (bit 1 at 49.7% to 50.2% of the $`q`$; $`\varepsilon`$ is a square at $`\mathfrak q_2`$ at every $`q`$ at $`d = 43, 163`$).
**The symbols of generators of the primes of $`F`$ over $`q`$ are not flat.** $`N_{i@j}`$ is the quadratic symbol of the normalized generator of the $`i`$-th prime at the $`j`$-th (order: aligned degree 1, other degree 1, aligned degree 2, other degree 2). With these 12 bits in the pool:

| $`d`$ | parity of $`\le 3`$ bits with the normalized generator symbols (shuffled) | $`\chi^2`$ of $`\le 3`$ bits (shuffled) | exact affine fit | exact quadratic fit, generator symbols needed |
|---|---|---|---|---|
| 11 | 205.2 (4.5) | 57430.1 (25.8) | $`P_2 + [q \equiv 3 \bmod 4] + N_{3@1} + N_{3@2} + R_{s,3@1} + R_{2,3}`$ at all $`q`$ | yes: $`N_{3@1}`$ and $`N_{3@2}`$ |
| 19 | 116.5 (4.9) | 14423.9 (24.3) | none | none |
| 43 | 115.8 (4.5) | 13423.1 (30.7) | none | yes: $`N_{3@1}`$ |
| 67 | 118.2 (4.4) | 27156.1 (28.2) | $`P_2 + [q \equiv 3 \bmod 4] + N_{3@1} + N_{3@2} + R_{s,3@1} + R_{2,3}`$ at all $`q`$ | yes: $`N_{3@1}`$ and $`N_{3@2}`$ |
| 163 | 59.9 (5.1) | 7027.5 (30.5) | none | yes: $`N_{3@1}`$ and $`N_{3@2}`$ |

At $`d = 11`$ and $`67`$ the exact affine fit is the same function, and it is solved on 4,000 random $`q`$ and holds at all $`q`$ of the range; the quadratic fit is affine in the canonical bits plus the products of a ray class or $`q`$ bit with a symbol of an element of $`F(S_0, 2)`$ (about 700 to 1,200 unknowns, solved on twice as many $`q`$, checked at every $`q`$). The control $`[H \notin 2E]`$ is exact without generator symbols, shuffled $`\kappa`$ has no solution, and $`\kappa`$ has no solution without the generator symbols, at every $`d`$. At $`d = 19`$ (type A at 2, where the 2-adic symbol of a generator is taken at one of the two primes over 2) no fit was found with these bits.
- **Which symbols.** The symbol $`N_{3@1}`$ is that of the normalized generator of the other prime of degree 2, $`\mathfrak Q_2'`$, at the other prime of degree 1, $`\mathfrak Q_1'`$: the two primes of different degrees. The symbols of the pairs swapped by the conjugation of $`F/L`$ ($`N_{0@1}, N_{1@0}, N_{2@3}, N_{3@2}`$) are largely determined by two governed bits ($`\chi^2`$ from 6,865 to 166,358, equal to $`N`$ for $`N_{2@3}`$, $`N_{3@2}`$ at $`d = 11`$; exact quadratic functions of the governed bits at $`d = 43`$), as the involution case of FIMR, Proposition 12.1 predicts for a Hecke character. The 8 symbols of pairs of different degrees are not: $`\chi^2`$ of $`N_{i@j}`$ against two governed bits is 7.9 to 23.4 at all five $`d`$ (shuffled: 8.7 to 22.6), and none of them is an exact quadratic function of the governed bits.

**What this says.** (Data, not proved.) $`\kappa`$ is not a function of the Frobenius of $`q`$ in the fields above, including to the level of quartic symbols of $`L(S_0, 2)`$ and $`F(S_0, 2)`$. In the exact fits $`\kappa`$ is a quadratic function of governed bits (ray class bits of the generator at 2, at the real places and at the primes over $`d`$, times unit symbols) plus the symbols $`N_{3@1}`$ (and $`N_{3@2}`$, governed up to the same bits at $`d = 43`$) of one normalized generator of a prime over $`q`$ at the other primes over $`q`$. At $`d = 11`$ and $`67`$ the fit is the formula of this page with $`\alpha`$ replaced by that generator: its sign, its 2-adic symbol and its symbols at $`\mathfrak Q_1'`$ and $`\mathfrak Q_2`$. So the part of $`\kappa`$ that no governing field of the tested kind carries is one symbol of the type of a spin (a generator of a prime above $`q`$ at another prime above $`q`$ that is not its conjugate under an automorphism of $`F`$), in the sense of FIMR (it is not the spin $`(\pi_q / \mathfrak q_2)`$ of $`L`$, which is flat). This is the pattern of the 16-rank of class groups (KM, KP, Section 8, KMJ Theorem 3), where no governing field is known. The fit at $`d = 11`$ and $`67`$ is proved in [inert-kappa-2.md](inert-kappa-2.md) (Theorem 2), and the failure of the fit at $`d = 19, 43, 163`$ is explained there: the normalized generator is admissible only where $`N_{F/L}(\hat\varpi)\,\xi''`$ is a square, and an exact affine fit holds at every $`d`$ for the generator times the element $`u`$ of $`F(S_0, 2)`$ that repairs it.

**Machine dependence.** The bases of $`L(S_0, 2)`$ and $`F(S_0, 2)`$, the generators and $`\alpha`$ come from `bnfinit`, whose choices depend on the machine. The statistics of the groups built from them and the counts of $`\alpha`$ move with those choices (at $`d = 19`$ and $`43`$ between two machines); the exact fits, the controls and $`\kappa`$ itself do not.

**What this does not show.** The test is on functions of at most 3 bits and on all bits of a group jointly; a governing field whose Frobenius needs other invariants of $`q`$ is not excluded, and a bit that is a function of 4 or more of the bits tested is seen only if it is in a group. The fits are exact on the range of the scan and are not proofs. The normalization of the generators fixes them up to squares and uses four symbols at primes over $`2`$ and $`d`$; other normalizations change the bits $`N_{i@j}`$ by governed bits.

## The fit out of range (data)

The fit of the table above is fixed, with no refit, and compared with the formula of this page at the eligible $`q`$ beyond the scans: `--part oor` of [inert_kappa_field.py](../laws/inert_kappa_field.py) ([output](../results/inert_kappa_field.txt)), in runs by range on 3 workers. At each $`q`$ it computes $`\kappa`$ by the formula of this page and the six bits $`P_2`$, $`[q \equiv 3 \bmod 4]`$, $`N_{3@1}`$, $`N_{3@2}`$, $`R_{s,3@1}`$, $`R_{2,3}`$ of the normalized generator of $`\mathfrak Q_2'`$.

| $`d`$ | $`q`$ range | inert $`q`$ | eligible | $`\kappa = 1`$ | failures | wall |
|---|---|---|---|---|---|---|
| 11 | $`(10^7, 1.15 \cdot 10^7]`$ | 46,323 | 23,009 | 11,419 (49.63%) | 0 | 106 s |
| 11 | $`(1.15 \cdot 10^7, 1.3 \cdot 10^7]`$ | 46,037 | 23,050 | 11,379 (49.37%) | 0 | 100 s |
| 67 | $`(3 \cdot 10^6, 4.5 \cdot 10^6]`$ | 49,425 | 24,759 | 12,377 (49.99%) | 0 | 135 s |
| 67 | $`(4.5 \cdot 10^6, 6 \cdot 10^6]`$ | 48,529 | 24,470 | 12,207 (49.89%) | 0 | 123 s |

The fit has no failure at 46,059 eligible $`q`$ at $`d = 11`$ and 49,229 at $`d = 67`$. The share of $`\kappa = 1`$ is 49.50% (2.2 standard errors below 1/2) and 49.94%. Controls, the share of the $`q`$ at which the fit with one term dropped fails (it is the share of 1 of that bit):

| term dropped | $`P_2`$ | $`[q \equiv 3 \bmod 4]`$ | $`N_{3@1}`$ | $`N_{3@2}`$ | $`R_{s,3@1}`$ | $`R_{2,3}`$ | $`N_{3@0}`$ in place of $`N_{3@1}`$ |
|---|---|---|---|---|---|---|---|
| $`d = 11`$ | 75.0% | 50.0% | 49.9% | 25.0% | 50.2% | 25.0% | 50.0% |
| $`d = 67`$ | 74.9% | 50.1% | 49.8% | 50.2% | 50.1% | 25.0% | 49.9% |

Three terms fail at a share other than one half because the bit is biased: $`P_2 = 1`$ at all $`q \equiv 1 \bmod 4`$ and at half of the others, $`R_{2,3} = 1`$ at a quarter of the $`q`$, and $`N_{3@2}`$ is a bit of involution type at $`d = 11`$ that is 1 at a quarter of the $`q`$.

## The share 1/2: not proved

The route is: (a) write $`\kappa(q) = G(\mathrm{Frob}_q) + N_{3@1}(q)`$ with $`G`$ a class function on the Galois group of a fixed finite extension (the data have an extra term $`N_{3@2}`$ of involution type at $`d = 11, 67, 163`$, which is a class function by FIMR Proposition 12.1 in principle, and is determined by two governed bits at $`d = 11`$), (b) prove that the spin $`N_{3@1}`$ equidistributes, jointly with the Frobenius classes of $`G`$. What is missing:

1. (a) is proved at $`d = 11, 67`$ in the form $`\kappa = P_2 + [q \equiv 3 \bmod 4] + R_s + R_2 + N_{3@1} + N_{3@2}`$ ([inert-kappa-2.md](inert-kappa-2.md), Theorem 2). $`P_2`$ and $`[q \equiv 3 \bmod 4]`$ are Frobenius bits of $`q`$. $`R_s`$ and $`R_2`$ are bits of the ray class of $`\mathfrak Q_2'`$ of $`F`$ of conductor $`8 d \infty`$ (the sign of a generator and its 2-adic symbol). It is not proved that the two symbols $`N_{3@1}`$, $`N_{3@2}`$ are all that is left: they are the spin-type part. At $`d = 19, 43, 163`$ there is an extra correction $`\Gamma`$, a quadratic function of ray class bits and governed bits, exact in the data and proved as a formula (Theorem 1 there).
2. (b) needs a spin theorem for a field of the shape of $`\tilde L`$ or $`F`$ (degree 6, $`S_3`$ or its subfields, totally complex or with 2 real places, $`\sigma`$ of order 3 not generating the group). FIMR Theorem 1.1 covers totally real cyclic fields of degree $`n \ge 3`$; KM Theorem 1 covers one octic dihedral field and is conditional on the case $`n = 8`$ of Conjecture $`C_n`$; KMJ Theorem 1 covers Galois fields, over primes of degree 1; FU Theorem 1.3 has a non-Galois base and cubic symbols. The case $`n = 6`$ of $`C_n`$ is not known (only $`n = 3`$ is, by Burgess).
3. Joint equidistribution with Frobenius conditions in non-abelian fields is not in FIMR Theorem 1.2 (congruences only) or in FU Theorem 1.3 (abelian Chebotarev classes).

So the share of $`\kappa = 1`$ remains data ($`49.7\%`$ to $`50.2\%`$ in the scans, within 1.6 standard errors of 1/2 at every $`d`$; 49.50% and 49.94% at the 46,059 and 49,229 further $`q`$ at $`d = 11`$ and 67 of the previous section).

Continued in [inert-kappa-2.md](inert-kappa-2.md): the proof of the fit and its correction at every $`d`$, and in [inert-kappa-3.md](inert-kappa-3.md): a normalized generator at each $`d`$ for which the fit is a theorem, and the test of the share $`\tfrac12`$ on its symbols.
