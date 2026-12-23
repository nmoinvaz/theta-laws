# Task 19 report: the 4-part of Ш over three inert primes, law (262)

**Summary.** Proved on `proofs/inert-262.md`: Theorems A and B and Proposition C of (259) for $`k = 3`$ (32 classes, five coordinates, constants $`a_{q_t}`$ from valuations), hence the law (262) with three base matrices; Lemma 1, that $`Ш^1_{S'}`$ and $`Ш^2_{S'}`$ vanish for every finite $`S'`$ (this removes the per-pair H5 check of (259), for every $`k`$); Lemma 2, that case B2 of Proposition C is forced exactly at the sets with $`v = 1`$ and $`w = 3`$; the corollary $`v_2(\sqrt{dm}\,L/\Omega) = 4 + r`$ where $`s = r`$ and $`\ge 4 + 2r - s`$ elsewhere; and the same theorem for every $`k`$. Data: the three base matrices (the bits $`A`$, $`b_1`$ of each entry, from `ellrank`), the existence of $`\alpha`$ at each entry (H6), the local formula at 2, the class groups of the fields $`F_\xi`$ (`bnfinit`, uncertified; $`\alpha`$ is re-checked without them), and all counts below. Nothing failed in the final runs: 219 sets at $`k = 3`$ (204 with $`r = 2`$, 15 with $`r = 4`$, 108,691 twists) and 34 sets at $`k = 4`$ (64,753 twists) have 0 law failures, 0 `ellrank(F)` fallbacks, and every control fails. Not proved: H6 in general, and $`A`$, $`b_1`$ without `ellrank`. An earlier run crashed in the control "$`\alpha`$ times a prime" (my bug, a wrong PARI call at 3 of 5 $`d`$); it was replaced by "$`\alpha p`$" and everything was rerun.

## Item 1: the law at $`k = 3`$

No argument of (259) changes; each is a sum of local terms. What changes: (1) H5 is proved for all sets (Lemma 1: a class trivial at $`q`$ is unramified there, so it is trivial at $`2, d, \infty`$ on $`S_0 = \{2, d\}`$, which is checked at the five $`d`$); (2) $`s = +1`$ for $`k`$ odd, so $`D`$ is a square at $`d`$, $`a = 1`$, $`A = \langle \xi_E \rangle`$, and at $`v = 1`$ (198 of the 204 sets) $`G_T \cong Y = \varphi(\xi_E)^\perp`$ has no class unramified everywhere; (3) hence case B2 is forced at $`w = 3`$ (any two of $`110, 011, 101`$ overlap), so the finite B2 computation carries the proof there; at $`k \le 2`$ and $`r = 2`$ it is never forced. Counts: four terms $`\Phi_v`$, $`x \in \mathbb F_2^5`$, shift $`(0,1,1,1,1)`$ of the isogeny, with the three constants separated by locality.

| $`d`$ | sets $`r=2`$ ($`v=0`$ / $`v=1`$) | sets $`r=4`$ | B2 forced ($`r=2`$) | law failures |
|---|---|---|---|---|
| 11 | 17 (4 / 13) | 3 | 1 | 0 |
| 19 | 26 (1 / 25) | 3 | 4 | 0 |
| 43 | 10 (0 / 10) | 3 | 2 | 0 |
| 67 | 42 (0 / 42) | 3 | 20 | 0 |
| 163 | 109 (1 / 108) | 3 | 40 | 0 |

## Item 2: the check (`laws/inert_262.py`, $`k = 3`$)

All sets of inert $`q \le 60`$ with $`r \ge 2`$ (none with $`r = 4`$), plus the three $`r = 4`$ sets of least product with $`q \le 400`$ at each $`d`$. Law at every twist with $`n \le 8000`$ ($`r = 2`$) or $`16000`$ ($`r = 4`$), $`m \le 3.9 \cdot 10^{10}`$.

| $`d`$ | sets $`r=2`$: $`v=0`$ / $`v=1`$ ($`w=1,2,3`$) | sets $`r=4`$ | twists | $`n`$ bound | least twists per class | $`s`$ at $`r=2`$: 0 / 2 | $`s`$ at $`r=4`$: 0 / 2 / 4 | `ellrank(F)` fallbacks | law failures |
|---|---|---|---|---|---|---|---|---|---|
| 11 | 17: 4 / 13 (6, 6, 1) | 3 | 14,986 | 8000, 16000 | 10 | 5,573 / 5,630 | 59 / 2,074 / 1,650 | 0 | 0 |
| 19 | 26: 1 / 25 (5, 16, 4) | 3 | 18,932 | 8000, 16000 | 9 | 7,709 / 7,761 | 52 / 1,861 / 1,549 | 0 | 0 |
| 43 | 10: 0 / 10 (4, 4, 2) | 3 | 8,083 | 8000, 16000 | 8 | 2,498 / 2,672 | 48 / 1,570 / 1,295 | 0 | 0 |
| 67 | 42: 0 / 42 (0, 22, 20) | 3 | 22,344 | 8000, 16000 | 7 | 9,915 / 9,741 | 45 / 1,498 / 1,145 | 0 | 0 |
| 163 | 109: 1 / 108 (18, 50, 40) | 3 | 44,346 | 8000, 16000 | 4 | 21,122 / 21,061 | 27 / 1,175 / 961 | 0 | 0 |

Proposition C, at 882 constants (A / B1 / B2 at 350 / 263 / 269): $`a_q = [v_{\mathfrak Q}(\alpha)\text{ odd}] + \tau`$ equals the fitted coefficient at all; without $`\tau`$ it fails at 145, with the parity at the degree-2 prime at 365. Three base matrices predict the other 29 classes at 98,452 twists (0 failures); one flipped fails at all 219 sets. $`b_2`$ = Hilbert symbol at 294 of 294 entries. Other controls (each fails at all 219 sets): six changed hypotheses, the $`Ш^1`$ test without $`T`$, $`r+2`$, $`\alpha p`$, one data bit, $`M`$ flipped, $`N_p`$ dropped, one class value, $`f(1)`$, and the three mutants of the B2 computation (6, 4, 12 of 24 runs).

## Item 3: the application

At $`s = r`$: rank 0, $`Ш[2^\infty] \cong (\mathbb Z/2)^r`$, $`L \ne 0`$ (BT, Theorem 1.1) and $`v_2 = k + 1 + r = 4 + r`$. At $`s \lt r`$: $`L = 0`$ or $`v_2 \ge 4 + 2r - s`$ (the pairing on $`Ш[2]`$ has rank $`s`$ = the number of summands $`\mathbb Z/2`$). Checked against PARI at the twists with $`m \le 2.8 \cdot 10^6/d`$ (408 twists): $`s = r`$ at 193, exact; $`s \lt r`$, $`L \ne 0`$ at 141 (equality at 96); $`L = 0`$ at 74. Controls ($`v_2 = k+1`$; $`v_2 = k+1+r`$ at $`s \lt r`$) fail at 193 of 193 and 141 of 141.

| $`d`$ | twists | $`s=r`$: exact $`v_2 = k+1+r`$ | control $`k+1`$ fails | $`s \lt r`$, $`L \ne 0`$: $`\ge`$ holds | equality | control $`k+1+r`$ fails | $`s \lt r`$, $`L = 0`$ |
|---|---|---|---|---|---|---|---|
| 11 | 66 | 35 | 35 | 15 | 12 | 15 | 16 |
| 19 | 75 | 41 | 41 | 22 | 15 | 22 | 12 |
| 43 | 87 | 41 | 41 | 28 | 20 | 28 | 18 |
| 67 | 97 | 40 | 40 | 37 | 26 | 37 | 20 |
| 163 | 83 | 36 | 36 | 39 | 23 | 39 | 8 |

## Item 4: every $`k`$, and $`k = 4`$

The proof runs for every $`k`$ (Theorem ($`k`$) on the page): H1 to H4 hold for every $`T`$, Lemma 1 for every $`S'`$, and Steps 1 to 3 and Proposition C are local at 2 or at one $`q_t`$. Left as finite checks: H6 at each entry, and the base data. At $`k = 4`$: $`s = -1`$, $`a = 0`$ or 2, 64 classes, $`n \le 32000`$, $`m \le 5.6 \cdot 10^{11}`$. 23 sets with $`r = 2`$ and 11 with $`r = 4`$, 356 constants, three base matrices predict the other 61 classes at 61,602 twists. B2 forced at 14 of 23. BSD: 7 twists only ($`2.8 \cdot 10^6/d`$ bound), $`v_2 = 5 + r`$ at the 4 with $`s = r`$.

| d | sets r=2 | sets r=4 | twists | n bound | least twists per class | s at r=2: 0 / 2 | s at r=4: 0 / 2 / 4 | `ellrank(F)` fallbacks | law failures |
|---|---|---|---|---|---|---|---|---|---|
| 11 | 5: 5 / 0 (0, 0, 0) | 2 | 16,702 | 32000 | 22 | 5,958 / 5,972 | 77 / 2,575 / 2,120 | 0 | 0 |
| 19 | 5: 5 / 0 (0, 0, 0) | 2 | 15,358 | 32000 | 18 | 5,514 / 5,456 | 64 / 2,407 / 1,917 | 0 | 0 |
| 43 | 4: 0 / 0 (0, 0, 0) | 2 | 11,112 | 32000 | 15 | 3,733 / 3,675 | 55 / 1,987 / 1,662 | 0 | 0 |
| 67 | 5: 5 / 0 (0, 0, 0) | 2 | 11,998 | 32000 | 12 | 4,227 / 4,343 | 58 / 1,848 / 1,522 | 0 | 0 |
| 163 | 4: 0 / 0 (0, 0, 0) | 3 | 9,583 | 32000 | 12 | 2,799 / 2,677 | 75 / 2,218 / 1,814 | 0 | 0 |

## Files

| file | usage | run time |
|---|---|---|
| `laws/inert_262.py` | `uv run --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 11 --r4 3 --bsd --workers 3` ($`k = 3`$); `--k 4 --Q 60 --sample 5 --r4 2 --nmax 32000 --nmax4 32000`; `--tame`; `--skip N --limit N` split a run | tame 187 s; $`k = 3`$: 5, 6, 4, 7 min at $`d = 11, 19, 43, 67`$, 12 min at 163 (two parts); $`k = 4`$: 5 to 6 min per $`d`$ |
| `results/inert_262.txt` | 12 blocks (tame, five $`d`$ at $`k = 3`$ in six runs, five at $`k = 4`$), each headed by its command | |
| `proofs/inert-262.md` | the page | |

Nothing else in the repo was edited, nothing committed. In the output file the label "all 5 mutants fail" was corrected to 6 by `sed` after the run (six mutants were run; the code now prints the count). Drafts, run logs and NOTES are in `~/w19/work/`.

## Open questions

1. H6: does $`\alpha`$ exist at every entry for every $`T`$? It needs $`(\xi, \xi')_w = 1`$ at every place of $`L`$ and control of the class group of $`F_\xi`$. It was found at all entries of all 253 sets.
2. Can $`A`$ and $`b_1`$ (the base matrix) be computed from local data, so that the law needs no `ellrank`? $`a_q`$ is local; $`a_2`$ is local where $`\xi`$ is trivial at 2 (tested, not proved).
3. Proof of the local formula at 2 ($`b_2`$ = Hilbert symbol), tested at 294 + 89 entries.
4. At $`v = 1`$, $`r = 2`$ the bit $`s`$ is one bit per class; is there a relation with the bit $`C_Y = 0`$ of (261) that explains why $`s = 0`$ and $`s = 2`$ are equally frequent (46,817 and 46,865)?
5. Is the 4-part distribution at $`r = 4`$ (1.5%, 54.5%, 44.0%) that of a random alternating matrix, as the page's data suggest? No proof.
6. At $`s \lt r`$ with $`L \ne 0`$, $`v_2(\#Ш) = 2r - s`$ at 96 of 141 twists. Which $`Ш[2^\infty]`$ occurs when it is larger?
7. $`k \ge 5`$: $`2^{k+2}`$ classes need $`n`$ far beyond $`10^5`$ at $`k = 5`$ for 3 twists per class; is a smarter fit (the three base matrices only) enough?
8. `bnfcertify` for the fields $`F_\xi`$ (degree 6) was not run.
