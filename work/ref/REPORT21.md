# Task 21 report: review of law (262), and the local term at 2

**Summary.** Law (262) holds up: no false step found. Theorems A and B, Proposition C (cases A and B1), Lemmas 1 and 2 and Theorem ($`k`$) are correct as written, given H6 and the finite computations; the four required reruns (`--tame`, $`k = 3`$ at $`d = 11`$ and 43, $`k = 4`$ at $`d = 43`$) reproduce `results/inert_262.txt` line by line, including the label changed by `sed` ("all 6 mutants fail": the code prints `len(muts)`). Eight gaps, none changing a result, fixed on the page or in the script: the local formula at 2 was cited to a step of (256) that does not contain it; Ш finiteness was cited to Rubin, whom p = 2 excludes; the data check of that formula could not fail; five smaller ones. **Proved:** the local term at 2, $`b_2 = [v_{\mathfrak P}(\alpha) \text{ odd}] = [(-d, \alpha)_{\mathfrak P} = -1]`$ where $`\xi`$ is trivial at 2 (`proofs/inert-local2.md`), and its form where $`\xi'`$ is trivial at 2 and $`\xi`$ is not, $`b_2 = [v_w(\mathrm{Tr}\,\alpha + 2\eta) \text{ odd}]`$. **Data:** the formula at 48 + 97 + 294 entries (every entry of (256)'s 9 pairs, (259) and (262)), at all 64 solutions $`\alpha`$ per set at $`k = 1`$, and for $`2\alpha`$; the B1 formula at 318 of 318 bases; for both classes nonzero at 2 (B2), $`b_2 = [v_w(\mathrm{Tr}(\alpha\nu) + 2\eta') \text{ odd}]`$ at 384 of 384 bases, not proved. **Failed:** the earlier data check of $`b_2`$ was 0 against 0 at every entry; a first guess for B2 with a random quartic twist $`\nu`$ gave no constant (the nonunit rule was found afterwards); B2 has no proof.

## Item 1: review of (262)

Full review in `work/review_262.md`; the page was edited (list below). Reruns, `nice -n 10`, 3 workers:

| command | run time | lines | differing |
|---|---|---|---|
| `--tame` | 190 s | 1 | 0 |
| `--d 11 --r4 3 --bsd` | 289 s | 26 | 0 |
| `--d 43 --r4 3 --bsd` | 239 s | 19 | 0 |
| `--d 43 --k 4 --Q 60 --sample 5 --r4 2 --nmax 32000 --nmax4 32000 --bsd` | 272 s | 12 | 0 |

Lines compared with timings dropped (`work/tools/cmp.py`). Totals recomputed from the file agree with the page (219 sets, 108,691 twists; 34 sets, 64,753; 882 and 356 constants; 98,452 and 61,602 predicted twists).

| item | lines | verdict |
|---|---|---|
| Lemma 1 ($`Ш^1_{S'}, Ш^2_{S'} = 0`$ for every $`S' \supset \{2, d\}`$) | 61–65 | correct; inflation step omitted (G5) |
| Lemma 2 (B2 forced iff $`v = 1`$, $`w = 3`$) | 67–72 | correct: $`Y = \{110, 011, 101\}`$ has no disjoint pair; $`w = 2`$: 110, 001; $`w = 1`$: 010, 001. Counts 1+4+2+20+40 = 67 |
| $`k = 2 \to 3`$ (what changes) | 41–49 | correct; $`(-m/d) = +1`$ rechecked by hand |
| Theorems A, B (locality of $`\Phi_v`$, isogeny, affine) | 74–118 | correct; $`b_2 = a_2`$ needs independence of $`b`$ from the representatives (G6) |
| Proposition C | 122–127 | A and B1 correct; B2 is the 24 `tame` runs, reproduced |
| Theorem ($`k`$) | 144–148 | correct given H6 |
| Corollary 1, equality at $`s = r`$ | 137–139 | correct (BT Thm 1.1, BF Cor. 2) |
| Corollary 2, bound at $`s \lt r`$ | 140 | correct; $`Ш[2] \cap 2Ш = 2Ш[4]`$ has dimension $`\#\{e_i \ge 2\}`$ |

Sources read: PS (Introduction: alternating by Cassels; §12.2 and Proposition 34), BT (Theorem 1.1), BF (Theorem 1.1, Corollary 2), MR (not used in the body). Fixes, all listed with lines in the review: G1 local formula at 2 proved (new page), page cites it; G2 finiteness of $`E'(\mathbb Q)`$ and Ш from BF Cor. 2 in place of Rubin; G3 BF's undefined $`\Omega(E^+)`$ read as the real period, supported by PARI's integral $`L/\mathrm{bsd}`$; G4 local terms $`R, c_2, c_d`$ labeled as checked, not proved; G5 Lemma 1 inflation step added; G6 independence of the representatives stated; G7 the 0-against-0 check named and replaced by `inert_local2.py`; G8 script: `assert ctl or cs or len(T) < 3` (the control finds nothing at $`k \le 2`$, so `--k 1`, `--k 2` crashed). Also: MR dropped from the header, remark that nothing is claimed for $`r = 4`$ in Lemma 2, the corollary for every $`k`$ ($`k + 1 + r`$), B2-forced versus B2 constants.

## Item 2: the local term at 2

**Formula.** With $`(\xi, \xi')`$ a basis of the plane of an entry, $`F = L(\sqrt\xi)`$, $`N_{F/L}(\alpha) = \xi'`$, $`\Phi_2(D, D^*) = \mathrm{inv}_2(\psi_K \cup b + c^* \cup \xi')`$ is the coefficient $`b_2`$ of $`x_2`$. Where $`\xi`$ is a square in $`L_w`$ ($`w \mid 2`$):

```math
b_2 = [(-d, \alpha)_{\mathfrak P} = -1] = [v_{\mathfrak P}(\alpha) \text{ odd}], \quad \mathfrak P \mid w \text{ a prime of } F .
```

**Proof** (`proofs/inert-local2.md`, Steps 1 to 3). (1) 2 is totally ramified in $`L`$: the decomposition group is $`S_3`$ ($`-d \equiv 5 \pmod 8`$ makes $`K_2`$ unramified) and the inertia is $`A_3`$; so $`(-d, x)_{L_w} = (-1)^{v_w(x)}`$. (2) Take coset representatives in the decomposition group $`G_2`$. Then $`\xi|_{G_2} = 0`$ as a cochain, so $`c^*|_{G_2} = 0`$ and $`b|_{G_2}`$ is a character; $`b|_{G_2}`$ is the transfer of the Kummer character of $`\alpha_{\mathfrak P}`$. (3) Transfer of a Kummer character is the Kummer character of the norm (direct computation, Lemma of Step 3), so $`a_2 = (-d, N\alpha_{\mathfrak P})_{\mathbb Q_2} = (-1)^{v_{\mathfrak P}(\alpha)}`$. (4) $`a_2`$ does not depend on the representatives, as $`M_c`$ and the $`N_p`$ do not and the coefficients of independent affine functions are unique. The two primes agree because $`v_w(\xi')`$ is even. No hypothesis beyond those of (262) is used; H6 (existence of $`\alpha`$) remains, and a basis with $`\xi`$ trivial at 2 exists for every entry, so $`b_2`$ is local for all entries.

**Checks** (`laws/inert_local2.py`, `results/inert_local2.txt`):

| $`k`$ | sets | entries | stored $`\alpha`$: $`b_2 = 1`$ at | $`2\alpha`$: $`b_2 = 1`$ at | all 64 $`\alpha`$ per set | controls $`(-1,\alpha)`$ / $`(d,\alpha)`$ / $`(2,\alpha)`$ fail at |
|---|---|---|---|---|---|---|
| 1 | 48 (holds the 9 pairs of (256)) | 48 | 0 | 48 of 48 | 3,072 of 3,072 | 19 / 19 / 26 |
| 2 | 47 pairs of (259) | 97 | 0 | 97 of 97 | | 46 / 46 / 58 |
| 3 | 219 sets of (262) | 294 | 0 | 294 of 294 | | 137 / 137 / 140 |

Per entry: unique $`M_c`$ in the classes $`x = 0`$ and $`x = e_2`$, $`b_2`$ equals the parity, parity equal at both primes, `ellrank(F)` fallbacks 0. Local step: 200 random $`x \in L`$ per $`d`$, $`(-d, x)_{L_w} = (-1)^{v_w(x)} = (-d, Nx)`$; controls fail at 91 to 119 and 25 to 33. **The earlier checks of (259) and (262) were vacuous:** $`v_{\mathfrak P}(\alpha)`$ is even at the stored $`\alpha`$ at every entry, so $`b_2 = 0`$ and the symbol is $`+1`$ (0 of 294, 0 of 97, 0 of 48 have $`b_2 = 1`$). (259)'s own solver was not run.

## Item 3: stretch, $`\xi`$ not trivial at 2

All bases of the plane at $`r = 2`$ ($`k = 1, 2, 3`$ added, 1,734 ordered bases, 510 without $`\alpha`$):

| type | bases | $`b_2 = 1`$ | parity formula right at | other formula right at |
|---|---|---|---|---|
| A ($`\xi`$ trivial) | 522 | | 522 | 522 (proved) |
| B1 ($`\xi'`$ trivial, $`\xi`$ not) | 318 | 160 | 158 | 318, $`b_2 = [v_w(\mathrm{Tr}\,\alpha + 2\eta) \text{ odd}]`$ (**proved**, Step 4) |
| B2 (neither) | 384 | 214 | 170 | 384, $`\alpha \to \alpha\nu`$, $`\nu = \xi + u\sqrt\xi`$, $`\xi = u^2 + v^2`$, $`u`$ a nonunit (**data**) |

B1 proof: $`\xi'|_{G_2} = 0`$, so as in type A $`b_2 = \mathrm{Ver}(\kappa_\beta)`$; Hilbert 90 in $`F_{\mathfrak P}/L_w`$ gives $`\alpha = \eta N(z)/\sigma(z)^2`$, $`z = 1 + \alpha/\eta`$, so $`\beta = \eta N(z) = \mathrm{Tr}\,\alpha + 2\eta`$. In all 702 bases of B1 and B2, $`F_{\mathfrak P}/L_w`$ is ramified, so $`v_{\mathfrak P}(\alpha)`$ is even and the parity formula gives 0: where $`\xi`$ is not trivial at 2 the formula of item 2 fails (374 bases). B2: the page reduces it ($`\xi \cup \xi = d(q \circ \xi)`$ for the anisotropic $`q`$, so $`b|_{G_2} + q \circ \xi`$ is a character) and states the data. With a random $`u`$ the leftover constant was not constant; it is 1 where $`u`$ is a unit and 0 where it is a nonunit (exploration, `work/local2/b2_explore.py`, not shipped), which the nonunit rule uses.

## Files

| file | usage | run time |
|---|---|---|
| `laws/inert_local2.py` | `uv run --with numpy --with sympy --with cypari2 python laws/inert_local2.py --k 1 --Q 200 --allalpha --stretch --workers 3`; `--k 2 --pairs259 --nmax 4000 --nmax4 8000 --stretch`; `--k 3 --r4 3 --stretch` | 57 s, 56 s, 279 s |
| `results/inert_local2.txt` | three blocks, each headed by its command | |
| `proofs/inert-local2.md` | the page | |
| `proofs/inert-262.md` | edited (11 places, list in the review) | |
| `laws/inert_262.py` | one line: `assert ctl or cs or len(T) < 3` | `--tame` 190 s; $`k = 3`$ 4 to 7 min per $`d`$ (12 at 163), $`k = 4`$ about 5 min |
| `work/review_262.md` | the review, fixes listed | |
| `work/rerun/*.txt`, `work/tools/cmp.py` | reruns and comparison | |

The scripts lint clean (`ruff --select E,F,W --line-length 120`). Nothing committed or pushed.

## Open questions

1. B2: a proof that $`b_2 = [v_w(\mathrm{Tr}(\alpha\nu) + 2\eta') \text{ odd}]`$ with $`u`$ a nonunit, i.e. the constant $`\mathrm{inv}_2 R`$ and the class $`\tilde\beta`$ of the page's reduction. Data: 384 of 384.
2. Why is $`F_{\mathfrak P}/L_w`$ ramified at every basis where $`\xi`$ is not trivial at 2 (702 of 702)? If provable, parity formula is never relevant outside type A.
3. Why is $`v_{\mathfrak P}(\alpha)`$ even at the $`\alpha`$ the scripts pick? Does (259)'s own solver do the same?
4. H6: 510 of 1,734 bases of planes have no $`\alpha`$. Which local (Hilbert symbols of $`(\xi, \xi')`$ at all places of $`L`$) and class group conditions decide it? For the A bases alone it held at every entry.
5. $`A`$ and $`b_1`$ (the base matrix) from local data, now that $`b_2`$ and the $`a_{q_t}`$ are local.
6. BF Corollary 2 for $`E/\mathbb Q`$: the definition of $`\Omega(E^+)`$ in terms of the real period, and $`R, c_2, c_d`$ in closed form (checked only in the 16 classes).
7. The inflation of cochains in Lemma 1 and the independence of $`b`$ from the representatives hold for any $`k`$; $`k \ge 5`$ is untested.
