## The data

Sets of three primes inert in $`K`$. At each $`d`$: all sets with every $`q_t \le 60`$ and $`r \ge 2`$ (204 sets, all with $`r = 2`$), and the three sets of least product with $`r = 4`$ among the primes up to 400 (15 sets; $`r = 4`$ needs $`v = 0`$ and $`C = 0`$). Family: $`n \le 8000`$ at $`r = 2`$ and $`n \le 16000`$ at $`r = 4`$, so $`m \le 3.9 \cdot 10^{10}`$. The first table lists the sets by $`d`$ and $`r`$: for $`r = 2`$, those with $`v = 0`$ and those with $`v = 1`$ by $`w`$.

| $`d`$ | sets $`r=2`$: $`v=0`$ / $`v=1`$ ($`w=1,2,3`$) | sets $`r=4`$ | twists | $`n`$ bound | least twists per class | $`s`$ at $`r=2`$: 0 / 2 | $`s`$ at $`r=4`$: 0 / 2 / 4 | `ellrank(F)` fallbacks | law failures |
|---|---|---|---|---|---|---|---|---|---|
| 11 | 17: 4 / 13 (6, 6, 1) | 3 | 14,986 | 8000, 16000 | 10 | 5,573 / 5,630 | 59 / 2,074 / 1,650 | 0 | 0 |
| 19 | 26: 1 / 25 (5, 16, 4) | 3 | 18,932 | 8000, 16000 | 9 | 7,709 / 7,761 | 52 / 1,861 / 1,549 | 0 | 0 |
| 43 | 10: 0 / 10 (4, 4, 2) | 3 | 8,083 | 8000, 16000 | 8 | 2,498 / 2,672 | 48 / 1,570 / 1,295 | 0 | 0 |
| 67 | 42: 0 / 42 (0, 22, 20) | 3 | 22,344 | 8000, 16000 | 7 | 9,915 / 9,741 | 45 / 1,498 / 1,145 | 0 | 0 |
| 163 | 109: 1 / 108 (18, 50, 40) | 3 | 44,346 | 8000, 16000 | 4 | 21,122 / 21,061 | 27 / 1,175 / 961 | 0 | 0 |

At all 219 sets: $`r_2 + s = r`$ at every twist (108,691 twists); every one of the 32 classes has at least 4 twists; each class has exactly one $`M_c`$ with the rank law at all its twists; every entry is separable and affine in $`x`$; the law of Theorem B holds at every twist, failures 0; H6 holds at every entry (an $`\alpha`$ with the properties of the `alpha` step was found at each, and a second solution gives the same law). At $`r = 2`$, $`s = 0`$ and $`s = 2`$ occur at 46,817 and 46,865 twists. At $`r = 4`$, $`s = 0, 2, 4`$ occur at 1.5%, 54.5%, 44.0% of 15,009 twists (a random alternating $`4 \times 4`$ matrix over $`\mathbb F_2`$ has rank 0, 2, 4 with probability 1.6%, 54.7%, 43.8%, as in (259)).

The constants of Proposition C, by case at each prime $`q_t`$ of each entry (882 constants), with the number at which each mutant of the `val` step differs from the fitted value:

| $`d`$ | constants | A split / inert | B1 split / inert | B2 split / inert | no $`\tau`$ fails at | degree-2 parity fails at | $`b_2`$ = Hilbert | sets with $`r=2`$ and B2 forced | rule $`w \ge 2`$ wrong at |
|---|---|---|---|---|---|---|---|---|---|
| 11 | 105 | 44 / 0 | 12 / 17 | 9 / 23 | 23 | 34 | 35 of 35 | 1 of 17 | 6 |
| 19 | 132 | 60 / 0 | 7 / 34 | 6 / 25 | 25 | 52 | 44 of 44 | 4 of 26 | 16 |
| 43 | 84 | 36 / 0 | 15 / 9 | 10 / 14 | 14 | 28 | 28 of 28 | 2 of 10 | 4 |
| 67 | 180 | 75 / 0 | 31 / 19 | 31 / 24 | 24 | 87 | 60 of 60 | 20 of 42 | 22 |
| 163 | 381 | 135 / 0 | 66 / 53 | 68 / 59 | 59 | 164 | 127 of 127 | 40 of 109 | 50 |

At every set the three base matrices predict the other 29 classes and the law holds at their 98,452 twists (failures 0), and flipping one base matrix breaks it. $`b_2`$ is the Hilbert symbol at all 294 entries. At every set with $`r = 2`$, $`v = 1`$, a free basis exists exactly where $`w \le 2`$: the least number of primes of case B2 is 1 at the 67 sets with $`w = 3`$ (1, 4, 2, 20, 40 at $`d = 11, 19, 43, 67, 163`$; the column "B2 forced") and 0 at the other 137, so the rule $`w \ge 2`$ is wrong at the sets with $`w = 2`$.

| Step | Control | Fails |
|---|---|---|
| `hyp` | the six changed inputs | each, at all 219 sets |
| `group` | $`Ш^1`$ test without the places of $`T`$ and $`\infty`$ | finds classes, at all 219 sets |
| `data` | $`r + 2`$ for $`r`$ | at every twist |
| `alpha` | $`\alpha p`$, $`p \notin S`$ | not of even valuation, at all 219 sets |
| `fit` | one data bit flipped; $`M`$ flipped; $`N_p`$ dropped; one class value flipped; $`f(1)`$ flipped | each, at all 219 sets |
| `val` | $`\tau`$ dropped; the parity at the primes of degree 2; one base matrix flipped | at 145 and 365 of the 882 constants; at all 219 sets |
| `case` | the rule $`w \ge 2`$ | at the sets of the last column above |
| `tame` | $`\omega`$ dropped; $`\varphi`$ trivial on $`V`$; $`t^{-1}`$ for $`t^{-q}`$ | change the result or break the cocycle in 6, 4, 12 of 24 runs |

`ellrank([ellrankinit(E), F])` replaced by `ellrank(F)` after a PARI error at no twist of the 108,691: 0 fallbacks. The twists are in the output file, with one line per set.

### The central value

At the twists with $`m \le 2.8 \cdot 10^6/d`$ of the sets above, from PARI's `ellL1`, `ellbsd` and the local terms of the minimal model. $`E'(\mathbb Q)`$ has no torsion at any of them. Where $`s = r`$: $`L \ne 0`$, $`L/\mathrm{bsd}`$ is an integer, equal to $`2^r`$ times an odd number, $`\sqrt{dm}\, L/\Omega = 16\, L/\mathrm{bsd}`$ and $`v_2 = 4 + r`$. Where $`s \lt r`$ and $`L \ne 0`$: $`v_2 \ge 4 + 2r - s`$, with equality at most of them.

| $`d`$ | twists | $`s=r`$: exact $`v_2 = k+1+r`$ | control $`k+1`$ fails | $`s \lt r`$, $`L \ne 0`$: $`\ge`$ holds | equality | control $`k+1+r`$ fails | $`s \lt r`$, $`L = 0`$ |
|---|---|---|---|---|---|---|---|
| 11 | 66 | 35 | 35 | 15 | 12 | 15 | 16 |
| 19 | 75 | 41 | 41 | 22 | 15 | 22 | 12 |
| 43 | 87 | 41 | 41 | 28 | 20 | 28 | 18 |
| 67 | 97 | 40 | 40 | 37 | 26 | 37 | 20 |
| 163 | 83 | 36 | 36 | 39 | 23 | 39 | 8 |

The control $`v_2 = 4`$ (no factor $`Ш`$) fails at every twist of $`s = r`$, and the control $`v_2 = 4 + r`$ fails at every twist with $`s \lt r`$ and $`L \ne 0`$.

## Every $`k`$: the check at $`k = 4`$

At $`k = 4`$, $`\epsilon = -1`$ gives $`s = -1`$: $`a = 0`$ at $`d = 11, 19, 67`$ and $`a = 2`$ at $`d = 43, 163`$, and there are $`2^6 = 64`$ classes. The script runs unchanged with `--k 4`. At each $`d`$, a random sample of five sets of inert $`q \le 60`$ with $`r \ge 2`$ (fewer where fewer exist) and the two sets with $`r = 4`$ of least product with $`q \le 400`$; $`n \le 32000`$, $`m \le 5.6 \cdot 10^{11}`$. The columns $`v`$ are $`v = 0`$ at $`d = 11, 19, 67`$ for both $`r`$, and $`v = 2`$ ($`r = 2`$), $`v = 1`$ ($`r = 4`$) at $`d = 43, 163`$.

| $`d`$ | sets $`r=2`$ | sets $`r=4`$ | twists | $`n`$ bound | least twists per class | $`s`$ at $`r=2`$: 0 / 2 | $`s`$ at $`r=4`$: 0 / 2 / 4 | `ellrank(F)` fallbacks | law failures |
|---|---|---|---|---|---|---|---|---|---|
| 11 | 5 | 2 | 16,702 | 32000 | 22 | 5,958 / 5,972 | 77 / 2,575 / 2,120 | 0 | 0 |
| 19 | 5 | 2 | 15,358 | 32000 | 18 | 5,514 / 5,456 | 64 / 2,407 / 1,917 | 0 | 0 |
| 43 | 4 | 2 | 11,112 | 32000 | 15 | 3,733 / 3,675 | 55 / 1,987 / 1,662 | 0 | 0 |
| 67 | 5 | 2 | 11,998 | 32000 | 12 | 4,227 / 4,343 | 58 / 1,848 / 1,522 | 0 | 0 |
| 163 | 4 | 3 | 9,583 | 32000 | 12 | 2,799 / 2,677 | 75 / 2,218 / 1,814 | 0 | 0 |

All 34 sets pass every step: one $`M_c`$ per class (64 classes, at least 12 twists each), separable and affine in the six coordinates, the law at 64,753 twists with failures 0, 0 fallbacks, and the three base matrices predict the other 61 classes (61,602 twists, failures 0). Constants (356):

| $`d`$ | constants | A split / inert | B1 split / inert | B2 split / inert | no $`\tau`$ fails at | degree-2 parity fails at | $`b_2`$ = Hilbert | sets with $`r=2`$ and B2 forced | rule $`w \ge 2`$ wrong at |
|---|---|---|---|---|---|---|---|---|---|
| 11 | 68 | 34 / 0 | 17 / 5 | 2 / 10 | 10 | 19 | 17 of 17 | 3 of 5 | 3 |
| 19 | 68 | 28 / 0 | 10 / 15 | 2 / 13 | 13 | 19 | 17 of 17 | 3 of 5 | 3 |
| 43 | 64 | 24 / 0 | 12 / 11 | 7 / 10 | 10 | 21 | 16 of 16 | 2 of 4 | 2 |
| 67 | 68 | 34 / 0 | 10 / 7 | 7 / 10 | 10 | 23 | 17 of 17 | 4 of 5 | 4 |
| 163 | 88 | 44 / 0 | 8 / 13 | 7 / 16 | 16 | 31 | 22 of 22 | 2 of 4 | 2 |

B2 is forced (no free basis) at 14 of the 23 sets with $`r = 2`$. $`a_q = [v_{\mathfrak Q}(\alpha) \text{ odd}] + \tau`$ and the local formula at 2 hold at all 356 and 89 entries. The corollary was checked at 7 twists ($`m \le 2.8 \cdot 10^6/d`$ leaves few at $`k = 4`$): $`v_2 = 5 + r`$ at the 4 twists with $`s = r`$ and $`v_2 \ge 5 + 2r - s`$ at the 2 with $`s \lt r`$ and $`L \ne 0`$, $`L = 0`$ at 1.

## What the proof rests on

- The Weil pairing definition of the Cassels–Tate pairing (PS, §12.2, with Proposition 34), its alternation (Cassels, recalled in the Introduction of PS), Poitou–Tate duality and Hilbert reciprocity. Theorems A and B and Lemmas 1 and 2 are proved from these, from H1 to H4 (proved above for every set) and from H6 (a finite check at each entry).
- Steps 3 to 5 of [inert-255.md](inert-255.md) for each entry (read there; the transfer identity on $`\Gamma_0`$ was not redone), Steps 1 to 3 of [inert-261.md](inert-261.md) for $`G_T`$ and the lines at $`q_t`$, and Step 8 (e) of [inert-256.md](inert-256.md) for the tame representatives.
- Proposition C: cases A and B1 are proved on the page; case B2 is the finite computation `tame_check`, run by `--tame` (24 runs).
- The corollary: BT, Theorem 1.1; Coates–Wiles and Rubin as in [inert-255.md](inert-255.md); BF, Corollary 2, and the local terms, as in Step 10 of [inert-261.md](inert-261.md); the structure of $`Ш[2^\infty]`$ from the alternating nondegenerate pairing (PS, Introduction).
- Data: the class group and units of $`L`$ (certified, in (261)); the class group and units of the fields $`F_\xi`$ by `bnfinit` without certification, used only to produce $`\alpha`$, which the script then checks without them (`nffactor` for $`N(\alpha)`$, `idealfactor` for the valuations); `ellrank`; the matrices $`M_c`$ at the three base classes ($`A`$, $`b_1`$, and $`b_2`$ where $`\xi`$ is not trivial at 2), each fixed by `ellrank`'s $`s`$ in its class; the local formula at 2 (tested at 294 and 89 entries, not re-derived).
- Not done: H6 for a general $`T`$ (the existence of $`\alpha`$; it needs the Hilbert symbols $`(\xi, \xi')_w`$ at every place $`w`$ of $`L`$ and the class group of $`F_\xi`$); one base matrix per set ($`A`$ and $`b_1`$ from local data); a closed form for $`\alpha`$ in $`T`$.
