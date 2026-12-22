# The family $`m = 8n`$: the 2-Selmer rank, and the 4-part at $`d = 19`$

Draft. The finite steps are in the `q2_section` of [inert_259.py](../laws/inert_259.py), output in [inert_259.txt](../results/inert_259.txt). Notation of [proof_257.md](proof_257.md) and [inert-255.md](inert-255.md).

Let $`d \in \{11, 19, 43, 67, 163\}`$ and let $`\mathcal F_2`$ be the set of $`D = -8n`$, $`n`$ odd and squarefree, every prime $`p \mid n`$ inert in $`L`$ (so $`p`$ splits in $`K`$ with $`a_p`$ odd), $`d \nmid n`$. $`-8n`$ is fundamental, and $`n = 1`$ is allowed.

**Theorem (q = 2).** For every $`D \in \mathcal F_2`$, $`\mathrm{Sel}_2(E^{(D)})`$ is the same group for all $`D`$ with the same class of $`n`$ mod 8, and in fact the same for all four classes. It has rank 2 at $`d = 19`$ and rank 0 at $`d = 11, 43, 67, 163`$.

**Theorem (4-part at $`d = 19`$).** The law of [law_259.md](law_259.md) holds with $`r = 2`$, $`S = \{2, d\}`$ and the four classes of $`n`$ mod 8: for each class $`M_c`$ is constant, and [data] $`M_c`$ is the same in the four classes, so $`[s = 2] \equiv \kappa + \#\{p \mid n : p \in \mathcal S\}`$, $`\kappa = [s(8) = 2]`$.

## Proof of the first theorem

The comparison of [proof_257.md](proof_257.md) is not needed: $`2 \in S = \{2, d, \infty\}`$ already, so no new prime enters.

**Step 1.** At $`p \mid n`$, $`H^1(\mathbb Q_p, V) = 0`$ ($`p`$ inert in $`L`$). At $`p \notin \{2, d\}`$, $`p \nmid n`$, $`E^{(D)}`$ has good reduction and $`H^1_f = H^1_{\mathrm{ur}}`$ (MR Lemma 2.2(ii)). At $`\infty`$, $`H^1(\mathbb R, V) = 0`$. So $`\mathrm{Sel}_2(E^{(D)}) \subset W = H^1(G_{\{2,d\}}, V)`$, the 3 nonzero classes of $`L(\{2, d\}, 2)`$ with square norm (class group of $`L`$ certified trivial), cut out by the local images at 2 and $`d`$.

**Step 2.** At $`d`$: $`(-8n/d) = (-1/d)(2/d)(n/d) = (-1)(-1)(1) = 1`$, as $`d \equiv 3 \pmod 8`$ gives $`(2/d) = -1`$ and $`(n/d) = (-d/n) = 1`$ for $`n`$ a product of primes split in $`K`$. So $`D`$ is a square at $`d`$, $`E^{(D)} \cong E`$ over $`\mathbb Q_d`$, and $`\lambda_d = H^1_f(\mathbb Q_d, E)`$ for every $`D \in \mathcal F_2`$. At 2: $`D \sim -2n`$ with $`n`$ a unit, so the class of $`D`$ in $`\mathbb Q_2^\times / \square`$ is one of four, by $`n`$ mod 8, and $`\lambda_2(D) = H^1_f(\mathbb Q_2, E^{(D)})`$ is a line ($`E(\mathbb Q_2)[2] = 0`$). The script computes it for one $`D = -2n_r`$ in each class $`r = 1, 3, 5, 7`$ ($`n_r`$ a product of primes of the cell, so that $`D`$ is a square at $`d`$), by sampling points of $`E^{(D)}(\mathbb Q_2)`$ to the full dimension 1.

**Step 3 (finite).** The nonzero classes of $`W`$ in each line:

| $`d`$ | in $`\lambda_d(E)`$ | in $`\lambda_d(E^{(-1)})`$ | in $`\lambda_2(E)`$ | in $`\lambda_2(E^{(-2n)})`$, $`n \equiv 1, 3, 5, 7`$ | in both lines used here | $`\dim \mathrm{Sel}_2`$ |
|---|---|---|---|---|---|---|
| 11 | 1 | 1 | 1 | 1, 1, 1, 1 | 0 | 0 |
| 19 | 3 | 1 | 1 | 3, 3, 3, 3 | 3 | 2 |
| 43 | 1 | 3 | 3 | 1, 1, 1, 1 | 0 | 0 |
| 67 | 1 | 1 | 1 | 1, 1, 1, 1 | 0 | 0 |
| 163 | 1 | 3 | 3 | 1, 1, 1, 1 | 0 | 0 |

(The "both lines used here" count is the one of the script, for $`\lambda_2(E^{(-2n)})`$ and $`\lambda_d(E)`$, in each of the four classes.) So $`\mathrm{Sel}_2(E^{(D)}) = W`$ at $`d = 19`$ for every $`D \in \mathcal F_2`$, of rank 2, and 0 at the other four. $`\square`$

## Check

At every $`n \le 12{,}500`$ of $`\mathcal F_2`$ with $`8n \le 10^5`$: $`\mathrm{ellrank}`$ gives $`r_2 + s = 2`$ at all 909 twists at $`d = 19`$, and 0 at all 996, 776, 715 and 567 twists at $`d = 11, 43, 67, 163`$. At $`d = 19`$ the call `ellrank([ellrankinit(E), F])` raised an error at 838 of the 909 twists and `ellrank(F)` was used there; at the other four $`d`$ no fallback was needed.

## The 4-part at $`d = 19`$

$`W`$ is the Selmer group of every $`D`$, so (255) Steps 3 to 5 apply as in [law_259.md](law_259.md) with $`S = \{2, d\}`$, $`F = L(\sqrt{\xi_1})`$, and $`D, D_0`$ in the same class of $`n`$ mod 8 ($`D' \sim n n_0`$ is a square at 2 and at $`d`$). The script finds (data, $`d = 19`$, 909 twists): $`s \in \{0, 2\}`$ at 462 and 447 twists, constant on none of the four classes, additive with one $`\kappa`$ (consistent system), exactly one $`M_c \in \{0, 1\}`$ in each of the four classes, the four $`M_c`$ affine in $`(n \bmod 8)`$ (one linear condition: $`M_1 + M_3 + M_5 + M_7 = 0`$), $`\kappa = 0`$, and $`[s = 2] \equiv \kappa + \#\{p \mid n : p \in \mathcal S\}`$ at all 909 twists. Controls: one symbol changed fails at 452 twists, $`\kappa + 1`$ at all 909.

With four classes the affine condition is one equation, so this is weaker evidence than at the pairs of (259); the within-class form is proved given the finite checks of Step 1 and the existence of $`\alpha`$.

## What the proof rests on

- MR Lemma 2.2, local duality (Step 1), $`(2/d) = -1`$ for $`d \equiv 3 \pmod 8`$.
- The finite check of Step 3, with the lines sampled to their full dimension.
- Steps 3 to 5 of (255) for the law.
- Not explained: why $`W`$ lies in $`\lambda_d(E)`$ and in $`\lambda_2(E^{(-2n)})`$ at $`d = 19`$ only. In the table, $`W`$ lies in $`\lambda_d(E)`$ only at 19, in $`\lambda_d(E^{(-1)})`$ only at 43, 163, and in $`\lambda_2(E)`$ only at 43, 163.
