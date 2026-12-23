# Task 14: the 2-Selmer rank over k inert primes, as a matrix law

**Proved** ([work/inert-261.md](../w14/work/inert-261.md), Theorem (261)): for every $`k \ge 1`$, every set $`T`$ of $`k`$ odd primes inert in $`K`$ and every $`D = \pm m`$ of the $`T`$-family, $`\mathrm{Sel}_2(E^{(D)})`$ is one group, and $`\dim = a - v + k - \mathrm{rank}\, M = \mathrm{corank}\, B`$ with $`B = \bigl(\begin{smallmatrix} 0 & \Phi \\ \Phi^{\mathsf T} & C \end{smallmatrix}\bigr)`$ alternating of size $`a + k`$. It gives (257) at $`k = 1`$ and the table of (258) at $`k = 2`$. Where $`v = 0`$, $`C = (c(q_i, q_j))`$ as in (258). Where $`v \gt 0`$ the entries are symbols of classes ramified on circuits of $`\varphi`$ (pairs, and triples at $`a = 2`$), not of $`c(q_i, q_j)`$: at $`k = 3`$ with $`\varphi_q(\xi_E) = 1`$ at all three primes the rank hangs on one pair-class bit. Also proved: $`C`$ is alternating (Kramer's parity on each circuit); $`c(q, q')`$ is the same at both parities of $`k`$ (from $`W_2 = A_+ + A_-`$); the law holds at $`D = +m`$ with the parity flipped; rank 0 gives $`\mathrm{Sel}_{2^\infty} = 0`$ and, by Burungale–Tian Theorem 1.1, $`L(E^{(-m)}, 1) \ne 0`$ on whole infinite families. **Data:** `ellrank` agrees at 49324 sets and 144066 twists at $`n \ne 1`$ with 0 failures and 0 PARI fallbacks; the statistics fit the random-alternating model; at 335 twists of rank 0 the BSD quotient is an odd integer with $`v_2(\sqrt{dm}\, L / \Omega) = k + 1`$, and at 115 twists of rank 2 it is never odd. **Failed or not found:** no closed form for $`c(q_1, q_2)`$ (every candidate is at the level of permuted labels); no symbol for the circuit classes; the BSD sample reaches $`m \le 10^5`$ only at $`d = 11, 19`$ (PARI stack, $`d |D| \le 2.8 \cdot 10^6`$).

## 1. The law (261)

Statement and proof are in the draft (Steps 1 to 9, MR Lemmas 2.10 and 2.11 per parity of $`k`$ in the table of Step 4). $`S^T = A_s \oplus \langle x_y \rangle`$ (Step 5, from MR Lemma 3.2 and reciprocity), $`\mathrm{Sel}_2 = \{x \in S^T : u(x) = 0\}`$ with $`u_q = \mu_q + m_q \lambda_q`$, $`m_q = [f'(\theta_1) \notin \mathbb Q_q^{\times 2}]`$.

| $`d`$ | $`a`$ ($`k`$ odd / even) | inert $`q \le 100`$ | (257) primes tested | (258) pairs tested | $`\max |\sigma|`$ | $`D = +m`$ sets tested |
|---|---|---|---|---|---|---|
| 11 | 1 / 0 | 11 | 11 | 55 | 2 | 2561 |
| 19 | 1 / 0 | 13 | 13 | 78 | 2 | 2777 |
| 43 | 1 / 2 | 10 | 10 | 3366 | 3 | 2847 |
| 67 | 1 / 0 | 12 | 12 | 66 | 2 | 2698 |
| 163 | 1 / 2 | 16 | 16 | 4120 | 3 | 3736 |

In the script: $`m_q`$ and the coordinates of $`\ell_q`$ against the local images at all inert $`q \le 100`$; $`C`$ symmetric with zero diagonal and $`\mathrm{corank}\, B`$ = dimension at all 49324 sets; $`\varphi_q(\xi_E) = 0 \iff P_E \in 2E(\mathbb F_q)`$. $`|\sigma|`$ is the size of the largest circuit class used.

## 2. The check

Sets of $`k = 1, \dots, 6`$ primes $`q \le 100`$ (all sets, or 1500 random ones), $`k = 3`$ with $`q \le 300`$ (2500 random sets), sets with $`v = 0`$ ($`k = 3, 4, 5`$, $`q \le 400`$ or 1000) and all pairs $`q \le 1000`$ at $`d = 43, 163`$. Three twists at $`n \ne 1`$ per set, and $`D = +m`$ at up to 400 sets per $`(d, k)`$. Controls: the share of sets at which the control prediction differs from `ellrank`.

| $`d`$ | sets | twists $`n \ne 1`$ | failures | fallbacks | dim 0 / 2 / 4 / 6 | flip one entry | diagonal 1 | (258) on 2 primes |
|---|---|---|---|---|---|---|---|---|
| 11 | 6301 | 18479 | 0 | 0 | 1956 / 4034 / 310 / 1 | 60% | 81% | 54% |
| 19 | 8695 | 25380 | 0 | 0 | 3257 / 5168 / 270 / 0 | 58% | 79% | 52% |
| 43 | 11168 | 32742 | 0 | 0 | 2853 / 6947 / 1352 / 16 | 61% | 73% | 37% |
| 67 | 6964 | 20375 | 0 | 0 | 2275 / 4400 / 288 / 1 | 61% | 82% | 53% |
| 163 | 16196 | 47090 | 0 | 0 | 5225 / 9568 / 1391 / 12 | 63% | 75% | 42% |
| all | 49324 | 144066 | 0 | 0 | | | | |

Dimension 6 occurs at 30 sets ($`a = 2`$, $`k = 4`$, $`v = 0`$, $`C = 0`$; $`a = 1`$, $`k = 5`$, $`v = 0`$, corank 5) and `ellrank` agrees. 27512 of the sets have $`v \gt 0`$ (their rows of $`X`$ come from circuits). At $`d = 43`$ the 3321 pairs $`q \le 1000`$ have 82 of rank 4 and 89 of rank 2 at $`v = 0`$, as in (258).

## 3. Statistics and the application

Model: $`\varphi_q`$ uniform and independent, $`C`$ uniform alternating on $`N`$ (for $`a = 1`$: a uniform alternating $`(k+1) \times (k+1)`$ matrix). Observed fraction of sets of $`k`$ primes $`q \le 200`$ with $`\dim`$ 0 / 2 / 4, $`\pm`$ jackknife error over the primes, model in parentheses:

| $`d`$ | $`k`$ | $`a`$ | sets | dim 0 | dim 2 | dim 4 |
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

18 of the 20 cells of dimension 0 and 2 are within 1.5 errors of the model; the others are $`d = 163`$, $`k = 4`$, dim 0 (+2.2), $`d = 163`$, $`k = 4`$, dim 2 (-1.8). Dimension 4 at $`k = 3`$ needs $`\varphi_q(\xi_E) = 0`$ at all three primes and $`C = 0`$, so the pool matters: with $`z`$ primes of the pool having $`\varphi_q(\xi_E) = 0`$, $`\binom{z}{3}/8`$ sets are expected if the entries of $`C`$ are independent fair bits, against 9 observed at $`d = 11`$ ($`z = 9`$ of 23, 10.5 expected); 10 observed at $`d = 19`$ ($`z = 9`$ of 24, 10.5 expected); 20 observed at $`d = 43`$ ($`z = 10`$ of 20, 15.0 expected); 1 observed at $`d = 67`$ ($`z = 7`$ of 20, 4.4 expected); 19 observed at $`d = 163`$ ($`z = 13`$ of 28, 35.8 expected). The sets share primes, so the spread of these counts is far above Poisson (one matrix $`c`$ of 36 to 78 entries decides them). On the matrix $`c`$ (primes $`q \le 600`$ or 1500 with $`\varphi = 0`$): density of $`c = 1`$ and $`z`$-scores against 200 random symmetric matrices of the same size for $`k = 2, 3, 4`$ (even / odd parity):

| $`d`$ | density even / odd | $`z`$, even | $`z`$, odd |
|---|---|---|---|
| 11 | 0.531 / 0.554 | +2.3, +2.6, +2.6 | +2.1, +1.9, +1.8 |
| 19 | 0.508 / 0.508 | +0.5, +0.8, +0.8 | +0.3, +0.4, +0.4 |
| 43 | 0.492 / 0.501 | -0.2, -0.7, -0.8 | +0.1, +0.0, +0.0 |
| 67 | 0.508 / 0.518 | +0.5, +0.6, +0.6 | +0.6, +0.4, +0.1 |
| 163 | 0.530 / 0.513 | +1.1, +1.1, +0.9 | +1.1, +1.1, +1.1 |

The largest $`|z|`$ is 2.6 (even parity, $`d = 11`$; the three values are one density), in 30 comparisons. Poonen–Rains (Prop. 2.6(c), (f)): the finite law of $`\dim(Z \cap W)`$ for uniform $`Z`$ gives 0.474 / 0.519 / 0.007 at $`k = 4`$ (even), against 0.438 / 0.547 / 0.016 for the alternating corank; they differ because $`v = 0`$ forces $`\Lambda`$ transverse to $`\mathcal L_{\mathrm{ur}}`$. As $`k \to \infty`$ the alternating corank tends to 0.419 / 0.559 / 0.021 (even) and 0.839 / 0.160 / 0.001 (odd), the parity-conditioned limit of Prop. 2.6(f).

BSD quotient (PARI `ellL1(Em, 0) / ellbsd(Em)` at the minimal model), $`|D| \le \min(10^5, 2.8 \cdot 10^6 / d)`$:

| $`d`$ | rank 0: twists | $`L \ne 0`$ | quotient odd | $`v_2(\sqrt{dm}\, L / \Omega)`$, $`k = 1, 2, 3, 4`$ | rank 2: twists | $`L = 0`$ | quotient odd | largest $`m`$ |
|---|---|---|---|---|---|---|---|---|
| 11 | 56 | 56 | 56 | 2, 3, 4, 5 | 21 | 5 | 0 | 98623 |
| 19 | 61 | 61 | 61 | 2, 3, 4, 5 | 22 | 11 | 0 | 95511 |
| 43 | 70 | 70 | 70 | 2, 3, 4, 5 | 24 | 5 | 0 | 64815 |
| 67 | 73 | 73 | 73 | 2, 3, 4, 5 | 24 | 5 | 0 | 41107 |
| 163 | 75 | 75 | 75 | 2, 3, 4, 5 | 24 | 3 | 0 | 17043 |

$`v_2 = k + 1`$ at all 335 rank-0 twists is data. Under BSD the factor $`2^k`$ would be the product of the Tamagawa numbers $`c_q = 2`$ (type $`I_0^*`$, one root of the 2-division cubic mod $`q`$); the constant 1 is not derived.

## 4. Stretch: a closed form for $`c(q_1, q_2)`$

None found. Tests on the pairs of $`Z`$ ($`q \le 800`$ or 1500): best $`\mathbb F_2`$-combination of 13 symmetric features ($`(q^*/q')`$, $`(2/\cdot)`$, $`(3/\cdot)`$, $`(5/\cdot)`$, $`q \bmod 4`$, $`m_q`$, $`g_q`$ as sums and products) against the best combination for permuted labels; purity of $`c`$ on the classes of $`(q, q')`$ modulo $`4, 8, 24, d, 8d`$ (largest $`|z|`$ shown); splitting of the degree-1 prime over $`q'`$ in $`L(\sqrt{x^{(q)}})`$ (`rnfidealprimedec`); equality at the two parities.

| $`d`$ | parity | pairs | density | best fit | permuted | max $`|z|`$ classes | splitting = $`c`$ | $`c^+ = c^-`$ |
|---|---|---|---|---|---|---|---|---|
| 11 | even | 2346 | 0.521 | 0.534 | 0.537 ± 0.003 | 2.0 | 120 of 120 | |
| 11 | odd | 630 | 0.538 | 0.556 | 0.562 ± 0.007 | 1.3 | 120 of 120 | 630 of 630 |
| 19 | even | 2211 | 0.509 | 0.538 | 0.537 ± 0.003 | 0.6 | 120 of 120 | |
| 19 | odd | 630 | 0.503 | 0.556 | 0.561 ± 0.008 | 2.2 | 120 of 120 | 630 of 630 |
| 43 | even | 465 | 0.492 | 0.563 | 0.577 ± 0.009 | 1.5 | 120 of 120 | |
| 43 | odd | 1830 | 0.501 | 0.539 | 0.536 ± 0.003 | 1.3 | 120 of 120 | 465 of 465 |
| 67 | even | 2211 | 0.500 | 0.539 | 0.538 ± 0.004 | 0.6 | 120 of 120 | |
| 67 | odd | 465 | 0.503 | 0.589 | 0.573 ± 0.007 | 1.5 | 120 of 120 | 465 of 465 |
| 163 | even | 351 | 0.530 | 0.564 | 0.580 ± 0.010 | 1.1 | 120 of 120 | |
| 163 | odd | 1711 | 0.513 | 0.531 | 0.537 ± 0.003 | 1.1 | 120 of 120 | 351 of 351 |

Ruled out: any affine combination of these features, any function of the residues modulo the listed moduli (a closed form of that kind would show purity far above the permuted level). What the splitting test shows is the definition, checked a second way. The one result: $`c^+ = c^-`$ at every common pair (proved, Step 8), so $`c`$ is one symbol of the pair $`(q, q')`$ whatever the parity of $`k`$.

## Files

- `laws/inert_261.py`: `uv run --with numpy --with sympy --with cypari2 python laws/inert_261.py [--step check|stats|app|stretch] [--d ...] [--k ...] [--Q ..] [--nsample ..] [--zonly] [--workers 4]`; all asserts pass, ruff clean.
- `results/inert_261.txt`: the outputs, each block headed by its command. Run times: `check` $`k \le 6`$, $`q \le 100`$ 344 s; $`k = 3`$, $`q \le 300`$ 373 s; $`v = 0`$ sets and pairs up to 1000 2020 s (three runs of 590, 392 and 1038 s); `stats` 279 s; `stretch` 42 s; `app` 594 s (2 workers). At most 4 processes, `nice -n 10`.
- `work/inert-261.md`: the proof draft. `work/NOTES.md`: the log. Nothing committed.

## Open questions

1. A closed form for $`c(q_1, q_2)`$: a reciprocity law in the cubic field $`L`$ between the degree-2 prime over $`q_1`$ (a generator $`\pi`$ with the units of Step 2) and the degree-1 prime over $`q_2`$. It is symmetric and parity-free; no Legendre-type feature sees it.
2. A symbol for the circuit classes at $`v \gt 0`$, and whether the triple symbols at $`a = 2`$ reduce to pair symbols.
3. A proof that $`C`$ is alternating without Kramer's parity, from a quadratic refinement of the local pairing (PR Cor. 4.6) that is the same for $`E_0`$ and $`E^{(D)}`$.
4. Independence of the $`c(q_i, q_j)`$ and of the $`\varphi_q`$ as the primes vary (Chebotarev for $`\varphi`$; a Rédei–Smith type equidistribution for $`c`$): it would give the alternating-corank law, with limit the Poonen–Rains law, for fixed $`k`$ and the density of rank 0.
5. The 2-part of BSD for these twists: $`v_2(\sqrt{dm}\, L / \Omega) = k + 1`$ and an odd quotient at rank 0, from Tamagawa numbers and the 2-adic period.
6. The Cassels–Tate pairing on $`G_T`$ for $`k \ge 3`$ (the 4-part of Ш), as (256) and (259) do for $`k \le 2`$.
7. The same at the fields where 2 splits or ramifies.
