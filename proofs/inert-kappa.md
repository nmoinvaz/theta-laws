# κ(q) of (256) from the formula, at scale

The constant $`\kappa(q) = [s(q^*) = 2]`$ of the law (256) is the bit of `ellrank` at the twist $`n = 1`$ of the $`q`$-family. [inert-base.md](inert-base.md) writes it as a sum of local terms. This page states the formula, says what it covers, and gives the data of [inert_kappa.py](../laws/inert_kappa.py) ([output](../results/inert_kappa.txt)), which evaluates it with no `ellrank` at every inert $`q`$ with $`P_E \in 2E(\mathbb F_q)`$ up to $`10^7`$ at $`d = 11`$ and $`3 \cdot 10^6`$ at the other four $`d`$, and compares it with `ellrank` at random $`q`$. Notation of [inert-base.md](inert-base.md), [inert-256.md](inert-256.md) and [inert-257.md](inert-257.md).

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`E`$ the curve of conductor $`d^2`$, $`q`$ a prime inert in $`K = \mathbb Q(\sqrt{-d})`$ with $`P_E \in 2E(\mathbb F_q)`$, $`q^* = q`$ if $`q \equiv 3 \bmod 4`$ and $`4q`$ otherwise, $`S = \{2, d, q\}`$, $`G_q = \mathrm{Sel}_2(E^{(-q^*)}) = \{0, \xi_E, \xi', \xi_E \xi'\}`$, $`F = L(\sqrt{\xi_E})`$ (it does not depend on $`q`$), $`\alpha \in F(S, 2)`$ with $`N_{F/L}(\alpha) \equiv \xi'`$, and $`H \in E(\mathbb F_q)`$ with $`2H = P_E`$.

## The formula

```math
\kappa(q) = \ell_2(-q) + [\alpha \lt 0] + \bigl[(-q, \alpha)_{\mathfrak Q_1} (-q, \alpha)_{\mathfrak Q_2} = -1\bigr] + [H \notin 2E(\mathbb F_q)] .
```

$`\ell_2(D) = [(\alpha, z_D)_{F_w} = -1]`$ with $`N(z_D) = D`$ in $`L_w`$ (it depends on $`D`$ through its class mod squares, so on $`q \bmod 8`$), $`\mathfrak Q_i`$ the prime of $`F`$ over the prime of $`L`$ of degree $`i`$ over $`q`$ aligned with $`H`$, and the last term is for $`\lambda_q(\xi') = 1`$, which holds at every such $`q`$ (both classes $`\xi'`$, $`\xi_E \xi'`$ are nonzero at $`q`$, as the script checks). The value does not depend on $`\alpha`$ or on $`H`$.

**Scope.** Corollary 4 of [inert-base.md](inert-base.md) is proved for every such $`q`$, with $`\epsilon_{-1} = 0`$ by Proposition 5 there. Its inputs are the facts of (257) and (261) ($`G_q`$, $`\lambda`$), H1 to H4 at every inert $`q`$, and an $`\alpha`$ for each pair (H6, [inert-h6.md](inert-h6.md)). The script finds $`\alpha`$ by PARI's `bnfsunit` on $`F`$ (not certified) and, in the runs marked below, checks it exactly: `nffactor` for $`N(\alpha) \equiv \xi'` and `idealfactor` for the even valuation outside $`S`$. The aligned primes and the half $`H`$ come from the duplication quartic of $`E`$ mod $`q`$ and residues of $`\sqrt{\xi_E}`$ ([inert-base.md](inert-base.md), Step 4). So at each $`q`$ where $`\alpha`$ is checked the value is a theorem. At the other $`q`$ of the scans it rests on PARI's $`\alpha`$ ([What is data](#what-is-data)).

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

Not covered: $`q`$ with $`P_E \notin 2E(\mathbb F_q)`$ ($`\mathrm{Sel}_2 = 0`$ by (257), nothing to compute), $`8 \mid m`$, and $`k \ge 2`$.

## Literature on the distribution of $`\kappa`$

Read for this section (arXiv, theorem numbers as in the arXiv versions): Friedlander, Iwaniec, Mazur and Rubin, "The spin of prime ideals" ([arXiv:1110.6331](https://arxiv.org/abs/1110.6331)), FIMR below; Koymans and Milovic, "Spins of prime ideals and the negative Pell equation $`x^2 - 2py^2 = -1`$" ([arXiv:1611.10337](https://arxiv.org/abs/1611.10337)), KM; Smith, "Governing fields and statistics for 4-Selmer groups and 8-class groups" ([arXiv:1607.07860](https://arxiv.org/abs/1607.07860)), Smith 1; Smith, "$`2^\infty`$-Selmer groups, $`2^\infty`$-class groups, and Goldfeld's conjecture" ([arXiv:1702.02325](https://arxiv.org/abs/1702.02325)), Smith 2; Koymans and Pagano, "On Stevenhagen's conjecture" ([arXiv:2201.13424](https://arxiv.org/abs/2201.13424)), KP; Chan, Koymans, Milovic and Pagano, "On the negative Pell equation" ([arXiv:1908.01752](https://arxiv.org/abs/1908.01752)), CKMP (introduction only). Cohn and Lagarias (1983) is not read: their conjecture is quoted as stated in KM, Section 2.1, and in Smith 1, Section 1.

| source | statement read | what it needs |
|---|---|---|
| FIMR, (1.1), Theorem 1.1, 1.2 | $`\mathrm{spin}(\sigma, \mathfrak a) = (\alpha / \mathfrak a^\sigma)`$ for $`\mathfrak a = (\alpha)`$, $`\alpha`$ totally positive. $`\sum_{N\mathfrak p \le x} \mathrm{spin}(\mathfrak p) \ll x^{1 - \nu + \varepsilon}`$ over principal prime ideals, also with $`\pi \equiv \mu \bmod M`$. Unconditional for $`n = 3`$ ($`\nu = 1/10656`$, Burgess), conditional on Conjecture $`C_n`$ otherwise | $`K/\mathbb Q`$ cyclic of degree $`n \ge 3`$, totally real, totally positive units are squares, $`\sigma`$ a generator |
| FIMR, Theorem 10.1 | $`E/\mathbb Q`$ with $`K = \mathbb Q(E[2])`$ cyclic cubic, $`p`$ split completely in $`\mathbb Q(E[4])`$, $`\mathfrak p \mid p`$ with a totally positive generator that is a square at the primes of $`\Sigma`$: $`\dim \mathrm{Sel}_2(E^{(p)}) = \dim \mathrm{Sel}_2(E) + 2`$ if $`\mathrm{spin}(\mathfrak p) = +1`$, $`+ 0`$ if $`-1`$ | a 2-Selmer rank, not a Cassels–Tate bit; $`\mathbb Q(E[2])`$ cyclic |
| FIMR, Proposition 12.1, Theorem 12.2 | for an involution $`\sigma`$ of a totally real Galois $`K/\mathbb Q`$ of even degree, spin is $`(\tfrac12 \mathrm{Tr}_{K/L}\alpha / D)_L`$, a character, and $`\sum \mathrm{spin} \ll x \exp(-C\sqrt{\log x})`$ | odd discriminant $`D`$ of $`K/L`$, $`\alpha \equiv 1 \bmod 8`$ totally positive |
| KM, Theorem 1, 2, Section 2.1 | spin on $`M = \mathbb Q(\zeta_8, \sqrt{1 + i})`$ (totally complex, dihedral of order 8, $`r`$ of order 4, average over generators) oscillates, conditional on Conjecture 1 (the case $`n = 8`$ of FIMR $`C_n`$). Hence among the $`p`$ with $`8 \mid h(-4p)`$, the share with $`16 \mid h(-4p)`$ is $`\tfrac12 + O(X^{-\delta'})`$ (Theorem 2). Cohn and Lagarias conjectured that $`p \mapsto \mathrm{rk}_{2^k}\mathrm{Cl}^+(dp)`$ is Frobenian; Stevenhagen proved it for $`k \le 3`$; no governing field is known for the 16-rank | one specific octic field |
| KP, Section 1, Section 8 | Theorem 1.1 (Stevenhagen's conjecture); the reflection principle of Theorem 5.3 has a right side that resembles a spin symbol, shown to be trivial in Theorem 5.5; "there are no governing fields for the 16-rank, while there are governing fields for the 8-rank" (Section 8, citing Koymans–Milovic, Joint distribution of spins, Theorem 3, not read) | class groups of quadratic fields |
| Smith 1, Theorem 3.2, Lemma 3.1 | $`A/k`$ with full 2-torsion over $`k`$, fixed $`F \in H^1(A[2])`$, $`F' \in H^1(A^\vee[2])`$ that are Selmer classes of the twists $`A^{(d_1)}`$, $`A^{(d_2)}`$, $`d_1/d_2`$ a square at the places of a finite set $`S`$: $`\langle F, F' \rangle_{A^{(d_1)}} = \langle F, F' \rangle_{A^{(d_2)}}`$ if $`F \cup F'`$ is alternating, and otherwise they differ by a Frobenius symbol in a quadratic extension of the field cut out by $`F, F'`$. This is the governing field of the 4-Selmer rank | $`A[2] \subset A(k)`$; $`F, F'`$ independent of the twist |
| Smith 2, Theorem 1.1, Corollary 1.2 | for $`E/\mathbb Q`$ with full rational 2-torsion and no rational cyclic subgroup of order 4, the $`2^k`$-Selmer ranks of $`E^{(d)}`$, $`d \le N`$ squarefree, follow the Markov chain of alternating matrices; $`\#\{d \le N : \mathrm{corank} \ge 2\} = o(N)$ | all $`d \le N`$ (primes $`d`$ have density 0), full rational 2-torsion |

**No theorem applies to $`\kappa(q)`$ as written.** The reasons, with what each would need:

1. $`E[2](\mathbb Q) = 0`$ and $`\mathrm{Gal}(\mathbb Q(E[2])/\mathbb Q) = S_3`$ (not cyclic): the hypotheses of FIMR (cyclic, totally real), of Smith 1 and Smith 2 (full 2-torsion over the base) fail. Over $`\tilde L = \mathbb Q(E[2])`$ the curve has full 2-torsion, but $`[\tilde L : \mathbb Q] = 6`$ is even and $`\tilde L`$ is totally complex.
2. In Smith 1, Theorem 3.2 the pair $`(F, F')`$ is fixed while $`d`$ varies. Here the pair is $`(\xi_E, \xi')`$ with $`\xi' = \xi'(q) \in \mathrm{Sel}_2(E^{(-q^*)})`$ of odd valuation at the degree-2 prime of $`L`$ over $`q`$: it depends on $`q`$, and the family has one prime. In the data below the stored $`\alpha`$ is, up to $`F(S_0, 2)`$, a generator $`\varpi`$ of a prime of $`F`$ of degree 2 over $`q`$ ([the pattern of valuations](#is-κ-governed-by-a-field-data)). The symbols of the formula at $`\mathfrak Q_1, \mathfrak Q_2`$ are then residues of generators of primes above $`q`$ at other primes above $`q`$: the shape of a spin, with the conjugation of $`F`$ over $`L`$ (an involution: governed, FIMR Proposition 12.1) at $`\mathfrak Q_2`$, and an element of order 3 of $`S_3`$ at $`\mathfrak Q_1`$.
3. The spin results (FIMR Theorem 1.1, KM Theorem 1) are for the specific fields named above. A statement for $`\tilde L`$ ($`S_3`$, degree 6, totally complex, $`\sigma`$ of order 3 not generating the group, like $`r`$ in KM) needs: the case $`n = 6`$ of FIMR Conjecture $`C_n`$ (only $`n = 3`$ is unconditional, FIMR Section 1); the averaging over units of KM, as $`\tilde L`$ has no positivity to fix the generator; and Chebotarev conditions in non-abelian fields (FIMR Theorem 1.2 allows congruences modulo $`M`$ only).
4. Even with a spin theorem, $`\kappa`$ must be written as a sum of one spin symbol and Frobenius terms in a fixed field. The formula gives $`\kappa`$ through $`\alpha`$, which is found by solving a norm equation; a closed form of $`\alpha`$ in $`q`$ is open question 5 of the report on the base matrix. The terms $`\ell_2(-q)`$ and $`[\alpha \lt 0]`$ depend on $`\alpha`$ and only their sum with the symbols does not.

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

**Controls (every $`d`$).** $`[H \notin 2E]`$ has purity 1 and share 0 or 1 in every class of $`(P_2, P_3, q \bmod 4, q \bmod 8)`$, is a function of $`P_2`$ ($`= 1 + P_2`$, exact at all $`q`$) and is detected as the largest parity and the largest $`\chi^2`$ of the governed pool (parity $`|z| \approx 233`$, $`\chi^2 = N`$). Shuffled $`\kappa`$: purity within 2 standard deviations of the null in each group, and no exact fit.
