# Review of law (262)

Referee's read of `proofs/inert-262.md` with `laws/inert_262.py` and `results/inert_262.txt`. Line numbers are those of the page as received (`git show HEAD:proofs/inert-262.md`, copy in `work/inert-262.orig.md`). Sources: Poonen and Stoll (PS), Burungale and Tian (BT), Burungale and Flach (BF, `~/dl/bf17`), Mazur and Rubin (MR), all read from the PDFs in `~/dl/ps21`, `~/dl/bt21`, `~/dl/mr21`.

## Verdict

No false statement found. The proof of Theorems A and B, Proposition C (cases A and B1), Lemma 1, Lemma 2 and Theorem ($`k`$) is correct as written, given H6 and the finite computations. Eight gaps, none changing a result: one unproved claim (the local formula at 2), two of citation, one of labeling (data presented as proved), two of omitted steps, one of the data (a check that cannot fail), one of the script. All are fixed on the page or in the script, below. The reruns reproduce the output file line by line.

## 1. Reruns

Run from `~/w21`, `nice -n 10`, 3 workers, outputs in `work/rerun/`. Compared with `work/tools/cmp.py`, which drops the timing fields (`; N s`, `total N s`) and the PARI stack notice that the rerun prints on stderr.

| command | run time | lines compared | differing lines |
|---|---|---|---|
| `--tame` | 190 s | 1 | 0 |
| `--d 11 --r4 3 --bsd --workers 3` | 289 s | 26 | 0 |
| `--d 43 --r4 3 --bsd --workers 3` | 239 s | 19 | 0 |
| `--d 43 --k 4 --Q 60 --sample 5 --r4 2 --nmax 32000 --nmax4 32000 --bsd --workers 3` | 272 s | 12 | 0 |

The sets, twist counts, `s` histograms, class counts, case counts, controls, `bsd` tables and the 24 `tame` runs are identical. **The label changed by `sed`** ("all 5 mutants fail" to "all 6") is reproduced: the code prints `len(res['muts'])`, which is 6 in all 253 set lines of the file, and the rerun prints 6. No line of the file says 5.

Totals recomputed from the file: 219 sets and 108,691 twists at $`k = 3`$ (15,009 at $`r = 4`$, histogram 231 / 8,178 / 6,600), 34 sets and 64,753 twists at $`k = 4`$, 98,452 and 61,602 twists in the predicted classes, 294 and 89 entries, fallbacks 0. The tables on the page add up: $`r = 2`$ histogram 46,817 / 46,865, constants 882 and 356, B2-forced 1+4+2+20+40 = 67 of 204, rule $`w \ge 2`$ wrong at 6+16+4+22+50, $`\mathrm{no}\ \tau`$ = B2-inert counts, 145 and 365.

## 2. Sources against the papers

| claim on the page | source | read | result |
|---|---|---|---|
| CT pairing alternating on $`Ш(E)`$, nondegenerate on $`Ш/Ш_{div}`$ (L82, L140, L247) | PS, Introduction, and Abstract | yes | correct |
| Weil pairing definition (L88): $`\sigma, \tau, \tau', \varepsilon, \beta_v, Q_v, \rho_v`$ | PS §12.2 | yes | correct, with $`\sigma`$ a cocycle so $`\bar\varepsilon = 0`$ |
| equal to the Cassels–Tate pairing (L88) | PS Proposition 34 (for $`\langle\ ,\ \rangle_P`$ with a Poincaré divisor) | yes | correct for $`E`$ with the canonical polarization |
| $`\mathrm{corank}\,\mathrm{Sel}_{2^\infty} = 0 \Rightarrow L \ne 0`$ for $`E'/\mathbb Q`$ (L137) | BT Theorem 1.1 and the sentence after it | yes | correct |
| BSD formula for $`E'/\mathbb Q`$, $`L \ne 0`$ (L138) | BF Corollary 2 | yes | correct, but its period $`\Omega(E^+)`$ is not defined in BF for $`F^+ = \mathbb Q`$ (gap G3) |
| finiteness of $`E'(\mathbb Q)`$ and $`Ш`$ for $`L \ne 0`$ (L140) | cited as "Coates–Wiles, Rubin, as in (255)" | not read | BF Corollary 2 states it for every CM $`E/\mathbb Q`$ (gap G2) |
| MR (L3) | MR | yes | not used in the body; the use in (256) cites Lemma 3.2 for a duality that only its proof invokes |

## 3. Step by step

| item | lines | verdict | note |
|---|---|---|---|
| setup, $`r = 1 - v + 3 - \mathrm{rank}\,\mathcal M`$, $`v`$, $`Y`$, $`C`$ | 5–8 | correct | from (261); $`r`$ even, so $`r \in \{0, 2\}`$ at $`v = 1`$ and $`\{2, 4\}`$ at $`v = 0`$; $`r = 4`$ iff $`C = 0`$ |
| $`M(D)`$ alternating, rank is `ellrank`'s $`s`$ | 12 | correct | $`r_2 + s = r`$ at all 108,691 twists |
| the step from $`k = 2`$ to $`k = 3`$ | 41–49 | correct | nothing in A, B, C uses $`\#T = 2`$: each step is local at 2, at one $`q_t`$ or at one $`p \mid D'`$. The three changes are right: (1) H5 is Lemma 1; (2) $`(-m/d) = +1`$ for all $`m`$ of the family at $`k = 3`$ (checked by hand: $`(q_t/d) = -1`$ for $`q_t`$ inert, $`(p/d) = +1`$ for $`p`$ in the cell, $`(-1/d) = -1`$), so $`\psi_d = 0`$ and $`s = +1`$; (3) B2 forced at $`v = 1`$, $`w = 3`$ only. The isogeny moves $`x_3, x_4, x_5`$ together, but each $`\Phi_{q_t}(D, D^*)`$ is separately equal to $`\mathrm{inv}_{q_t} M^*`$ |
| H1 to H4 | 53–59 | correct | H3: $`v_q(Nx) = v_{\mathfrak q_1}(x) + 2 v_{\mathfrak q_2}(x)`$; H4: $`-d \equiv 5 \pmod 8`$ and $`(-d/q) = -1`$ checked by hand |
| Lemma 1 ($`Ш^1_{S'}, Ш^2_{S'} = 0`$ for all $`S' \supset \{2, d\}`$) | 61–65 | correct, one step omitted (G5) | a class trivial at $`q`$ is trivial on inertia since inertia acts trivially on $`V`$; Poitou–Tate then gives $`Ш^2`$ |
| Lemma 2, $`k \le 2`$ | 67–72 | correct | the kernel of $`\lambda`$ gives a class zero at every $`q_t`$, or $`\lambda`$ is an isomorphism onto $`\mathbb F_2^2`$ |
| Lemma 2, $`k = 3`$: free basis iff $`v = 0`$ or $`w \le 2`$ | 67–72 | correct | $`w = 3`$: $`Y = \{110, 011, 101\}`$, no two disjoint; $`w = 2`$: $`\{110, 001\}`$; $`w = 1`$: $`\{010, 001\}`$; all six ordered bases of a plane are bases over $`\mathbb F_2`$. The script asserts "forced $`\iff v = 1, w = 3`$" at all 204 sets. Nothing is said for $`r = 4`$, and the proof does not need a free basis |
| Theorem A | 74–84 | correct | Steps 3 to 5 of (255) use $`\dim G = 2`$ only in Step 2. The transfer identity on $`\Gamma_0`$ (order 96) is not redone here; it is checked in core Lean in (255) |
| remark on a second $`\alpha`$ | 84 | data | "a character of the class" is the script's fit, not derived |
| Theorem B, Step 1 | 90–108 | correct | the existence of $`\rho_{D_0}`$ and $`c`$ is Lemma 1; the three vanishing conditions for $`\psi \cup \xi`$ are right; $`\Phi_v`$ is independent of the local choices (the four terms cancel in $`\mathbb F_2`$) and depends on the classes at $`v`$ only (the isomorphism $`(x, y) \mapsto (w^2 x, w^3 y)`$ is the identity on $`E[4]`$ as a set); $`\Phi_v = 0`$ if the classes agree; $`\Phi_v`$ is symmetric in $`(D_0, D)`$ since $`-c = c`$ |
| Theorem B, Step 2 (isogeny) | 110–116 | correct | $`[\sqrt{-d}] = 2\omega - 1`$ is 1 on $`V`$; on $`y \in E[4]`$, $`\varphi y = y + (\omega - 1)\,2y`$ and $`\omega - 1 = 1 + \omega`$ in $`\mathbb F_4`$; $`T_v(D^*) = T_v(D)`$ at each $`v`$ separately, so the three $`a_{q_t}`$ are separate |
| Theorem B, Step 3 (affine) | 118 | correct | $`f(5u) + f(u) = a_2`$ gives $`f(1) + f(5) = f(3) + f(7)`$ |
| identification $`b_2 = a_2`$ | 118 | gap (G6) | $`a_2`$ depends on the $`b`$ chosen; the page does not say that the coefficient does not |
| Proposition C, cases A and B1 | 122–124 | correct | |
| Proposition C, case B2 | 125 | finite computation | `--tame` reproduces all 24 runs and the three mutants (6, 4, 12) |
| local formula at 2 | 129 | gap (G1), now proved | |
| law and Corollary 1 ($`s = r`$) | 133, 137 | correct | $`2Ш[4]`$ is in the kernel, $`\langle 2y, z \rangle = \langle y, 2z \rangle = 0`$; this also covers $`Ш_{div}[2] \subset 2Ш[4]`$; then $`Ш[2^\infty] = Ш[2]`$ by induction on the exponent; BT applies |
| Corollary 2, equality at $`s = r`$ | 138–139 | correct, with G3 and G4 | $`\sqrt{dm}\,L/\Omega = 2^{k+1}\#Ш`$ with $`k = 3`$; $`v_2(\#Ш) = r`$ from $`Ш[2^\infty] \cong (\mathbb Z/2)^r`$ |
| Corollary 2, bound at $`s \lt r`$ | 140 | correct, with G2 | kernel of the pairing on $`Ш[2]`$ is $`Ш[2] \cap 2Ш = 2Ш[4]`$, of dimension $`\#\{e_i \ge 2\}`$; so $`v_2(\#Ш) \ge s + 2(r - s)`$ |
| Theorem ($`k`$) | 144–148 | correct given H6 | $`s = (-1)^{k+1}`$ and $`\psi_d = 0`$ for both parities; each step is local at 2 or one $`q_t`$ |
| central value data | 189–201 | consistent | |
| check table | 231–241 | consistent | |

The proof of locality (L102) is the point most worth a second reading, so it was redone: with exact lifts, $`z, z' \in Z^1(G_v, V)`$ change $`T_v(D_0)`$ by $`\langle z', \xi' \rangle`$, $`T_v(D)`$ by $`\langle z + z', \xi' \rangle`$ and $`\mathrm{inv}_v M_v`$ by $`\langle z, \xi' \rangle`$, which sum to 0. It stands.

## 4. Gaps and fixes

**G1. The local formula at 2 is cited, not proved (L129, L251).** The page attributes it to "Step 8 of (256), a local computation". Step 8 (e) of (256) treats $`q`$ only. At 2, (256) has data at 9 pairs. Fix: proved in the new `proofs/inert-local2.md` (cochains with representatives in the decomposition group at 2, transfer of a Kummer character, Hilbert symbol with the unramified $`\mathbb Q_2(\sqrt{-d})`$), and L129, L251 now cite it.

**G2. Ш finite where $`L \ne 0`$ is cited to Rubin (L140, L250).** Rubin's results are not among the sources read, and BT (1.2) records that Rubin's rank-zero converse needs $`p \nmid \#\mathcal O_K^\times`$, which fails at $`p = 2`$. Fix: BF Corollary 2, read, states that $`E(F^+)`$ and $`Ш(E/F^+)`$ are finite for every CM $`E/\mathbb Q`$ with $`L \ne 0`$.

**G3. $`\Omega`$ in BF Corollary 2 (L138).** BF defines $`\Omega(E)`$ for $`E/F`$ by the determinant of periods, and $`\Omega(E^+)`$ in Corollary 2 is not defined. The page reads it as the real period of the minimal model. This is the normalization the script tests: PARI's $`L/\mathrm{bsd}`$ is an integer at every twist. Fix: said on the page, as a reading supported by data.

**G4. Data stated as proved in Corollary 2 (L138).** $`R = 1`$, $`c_2 = 1`$, $`c_d = 2`$ are checked by PARI in all classes (254, Step 4), not proved; $`c_{q_t}`$, $`c_p`$ and the absence of torsion are proved ((254) Steps 2 and 3). Fix: labeled on the page.

**G5. Lemma 1 omits the inflation step (L63).** "Unramified at $`q`$, so $`x`$ comes from $`H^1(G_{S_0}, V)`$" needs that $`x`$ vanishes on all conjugates of the inertia group (the cocycle rule, with inertia acting trivially) and that the normal closure $`N`$ acts trivially on $`V`$. Fix: added.

**G6. $`b_2 = a_2`$ and the choice of $`b`$ (L118).** $`b = \mathrm{Cor}\, b'_L`$ depends on the coset representatives, and so does $`a_2`$ as $`\mathrm{inv}_2 M^*_2`$. The coefficient does not: $`N_p = b(\varphi_p^3)`$ and $`M_c(i, j) = t(D) + \sum N_p`$ do not depend on the representatives, and the coefficients of independent affine functions are unique. This is what lets Proposition C use representatives adapted to $`q_t`$ and the local formula at 2 use ones in $`G_2`$. Fix: stated in `inert-local2.md`, Step 2; the page's Proposition C proof (L122) uses the same fact.

**G7. The data check of $`b_2`$ cannot fail (L129, L174).** At the $`\alpha`$ the script picks, $`v_{\mathfrak P}(\alpha)`$ is even at every entry, so $`b_2 = 0`$ and $`(-d, \alpha)_{\mathfrak P} = +1`$: the comparison "$`b_2`$ = Hilbert at 294 of 294" is 0 against 0 (`inert_local2.py`: $`b_2 = 1`$ at 0 of 294 entries, 0 of 97, 0 of 48). The control $`(-1, \alpha)_{\mathfrak P}`$ fails at some entries only because $`(-1, \alpha)`$ can be $`-1`$. Fix: the page says so; `inert_local2.py` repeats the check with $`2\alpha`$ (the parity flips and $`b_2 = 1`$ at all 294, 97, 48 entries) and with all 64 solutions $`\alpha`$ at each of the 48 sets of $`k = 1`$ (3,072 values, $`b_2`$ equals the parity at all). The same weakness in (259) was not tested, as its script has its own solver.

**G8. Script: `group_step` stops at $`k \le 2`$.** The docstring says the script runs unchanged for other $`k`$; `--k 1` and `--k 2` raise `AssertionError` at `assert ctl or cs` (the control "H5 without the places of $`T`$ and $`\infty`$ finds classes" finds none at some sets with $`k \le 2`$). The control is meaningful for $`k \ge 3`$ only. Fix: `assert ctl or cs or len(T) < 3`; output at $`k = 3, 4`$ is unchanged.

Lesser remarks, not changed: MR is in the header but unused in the body (removed from the header); at the corollary the exponent $`k + 1`$ is for $`k = 3`$ only on the page, and the same proof gives $`k + 1 + r`$ for every $`k`$ (added, with the 7 twists of $`k = 4`$ as data); "B2 forced" is not needed by the proof, and most B2 constants in the table come from the script's preference for a basis with $`\xi`$ trivial at 2 (added); H6 is a finite check at each entry and is not proved for general $`T`$ (stated by the page; unchanged).

## 5. List of fixes

| file | where | change |
|---|---|---|
| `proofs/inert-262.md` | L3 | MR removed from the header, BF defined |
| | L32 | $`b_2`$ is local for a basis with $`\xi`$ trivial at 2, link to `inert-local2.md` |
| | L63 (Lemma 1) | the inflation step added |
| | after L72 (Lemma 2) | remark: nothing for $`r = 4`$, free basis not needed |
| | L129 | local formula at 2 proved on `inert-local2.md`; the weakness of the old comparison stated |
| | L138 | BF Corollary 2 with the period caveat; local terms split into proved and checked |
| | L140 | finiteness from BF Corollary 2 |
| | before "What this does not prove" | the corollary for every $`k`$ |
| | L174 | $`b_2 = 0`$ at all 294 entries; B2 constants versus B2 forced |
| | L250–252 | rests-on list updated |
| `laws/inert_262.py` | `group_step` | `assert ctl or cs or len(T) < 3` |
| `laws/inert_local2.py`, `proofs/inert-local2.md`, `results/inert_local2.txt` | new | the local term at 2 |
