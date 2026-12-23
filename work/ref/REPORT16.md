# Task 16 report: second reader for Theorem B, the κ theorem on the (256) page, and $`a_q`$ by valuations in (259)

**Summary.** Theorem B of `proofs/inert-259.md` is correct. Every step has a verdict in `work/review_theorem_b.md`. No step fails in substance. One sentence on the page was false (H1 said $`V^{G_\infty} = 0`$; $`E(\mathbb R)[2] \ne 0`$, and the conclusion $`H^2(\mathbb R, V) = 0`$ holds by $`\hat H^0 = 0`$). Two arguments were missing and are added: the exact global lift $`\rho`$ with $`2\rho = \xi`$, and that all 16 classes occur. $`\Phi_2`$ was computed from local cocycles and agrees with `ellrank` at every case tested. On the (256) page the new Step 8 proves that the $`\kappa_c(\alpha)`$ are affine in the class for every admissible $`\alpha`$, that $`b_3`$ is a valuation parity, and that three base cases fix all eight. The stretch is done: in (259), $`a_{q_k} = [v_{\mathfrak Q}(\alpha) \text{ odd}] + \tau`$, proved by hand in cases A and B1 and by a finite computation in case B2, so three base matrices per pair replace five. Data: `ellrank`'s $`s`$ at the base twists, the finite checks of Steps 1 and 6 (H5), the existence of $`\alpha`$. Not proved: $`A`$, $`b_1`$ and (where $`\xi`$ is not trivial at 2) $`a_2`$ from local data. Nothing failed. No twist was skipped: `ellrank` was called directly at 0 twists in both scripts.

Nothing is committed. Changes are in the working tree of `~/w16`.

## 1. Second reader of Theorem B (`work/review_theorem_b.md`)

| Step of the proof | Verdict |
|---|---|
| statement, 16 classes occur, coordinates | holds with fix (Chebotarev, class at 2 is $`-q_1q_2n \bmod 8`$) |
| H1, $`H^2(\mathbb Q_2, V) = H^2(\mathbb R, V) = 0`$ | **text fails**, conclusion holds; fixed |
| H2, H3, H4 | hold; H3's valuation clause is automatic from the square norm |
| H5, $`Ш^1_S`$, then $`Ш^2_{S'}`$ | holds (data per pair; extension to $`S'`$ re-derived) |
| exact lift $`\rho_{D_0}`$ | holds with fix (Bockstein in $`Ш^2`$; not argued on the page) |
| existence of $`c`$ on $`G_{S'}`$, two inert primes | holds (at $`q_k`$: $`(D', a)_q = 1`$, $`v_q(a)`$ even, for every class) |
| $`M`$ a cocycle, reciprocity, $`T_v`$ at $`d, \infty, p \mid DD_0`$ | holds |
| $`\Phi_v`$ depends on the local classes only (cochain level) | holds (exact lifts differ by $`(z', z)`$; isomorphism $`(w^2x, w^3y)`$) |
| separability $`f + g_1 + g_2`$ | holds with fix (all 16 classes occur) |
| CM isogeny, transport, $`c^* = (1 + \omega)\xi`$, $`dc^* = \psi_K \cup \xi`$ | holds ($`\omega \leftrightarrow \bar\omega`$ changes $`M^*`$ by $`db`$) |
| three separate constants; affine in 4 coordinates | holds |
| dictionary for $`\alpha \mapsto \alpha u`$ | holds |

**$`\Phi_2`$ from local cocycles (task 15, open question 5).** If $`\xi`$ is a square at the prime of $`L`$ over 2, take representatives in $`G_2`$. Then $`\xi|_{G_2} = 0`$, $`c^* = 0`$, $`b|_{G_2}`$ is the transfer of a Kummer character, and $`a_2 = \Phi_2(D, D^*) = (-d, \alpha_{\mathfrak P})_{L_w}`$ (projection formula, no reference). Compared with $`b_2`$ from `ellrank`:

| $`d`$ | pairs | $`\alpha`$ or entries tested | agree | mutant $`(-1, \alpha)_{\mathfrak P}`$ agrees |
|---|---|---|---|---|
| 19 (256, all 64 solutions) | 9 | 576 | 576 | 288 |
| 11 (259 entries, basis $`\xi`$ trivial at 2) | 7 | 7 | 7 | |
| 19 | 7 | 7 | 7 | |
| 43 | 13 | 38 | 38 | |
| 67 | 7 | 7 | 7 | |
| 163 | 13 | 38 | 38 | |

At the other 39 pairs of (256), $`\xi_E`$ is not trivial at 2; there $`b_2`$ comes from the base case.

## 2. The κ theorem on the (256) page (`proofs/inert-256.md`, Step 8)

Theorem K, proved on the page from H1 to H4, Step 1 and the cross-class identity: for every admissible $`\alpha`$, $`\kappa_c(\alpha) = A + b_1x_1 + b_2x_2 + b_3x_3`$ with $`A = [s(q^*) = 2]`$ and $`b_3 = [v_{\mathfrak Q}(\alpha) \text{ odd}]`$; $`\alpha u^*`$ has all eight $`\kappa_c`$ equal; the classes $`x = 0, e_1, e_2`$ fix everything. Data: $`s`$ at three twists per pair. `laws/inert_256_kappa.py` takes three base cases, predicts the other five at all 64 solutions, and checks the law.

| $`d`$ | pairs | $`\alpha`$ tested | sum | affine | $`b_3`$ = parity | five predicted | law failures |
|---|---|---|---|---|---|---|---|
| 11 | 9 | 576 | 576 | 576 | 576 | 576 | 0 of 5907 |
| 19 | 9 | 576 | 576 | 576 | 576 | 576 | 0 of 4418 |
| 43 | 10 | 640 | 640 | 640 | 640 | 640 | 0 of 2875 |
| 67 | 7 | 448 | 448 | 448 | 448 | 448 | 0 of 2871 |
| 163 | 13 | 832 | 832 | 832 | 832 | 832 | 0 of 5805 |
| all | 48 | 3072 | 3072 | 3072 | 3072 | 3072 | 0 of 21876 |

Mutants, each failing at all 48 pairs: cubic with a root in $`\mathbb Q_2`$, three real roots, $`d = 7`$, $`q`$ split in $`K`$, $`n \mapsto dn`$ (H1 to H4); one $`\kappa_c`$ flipped; $`f(1)`$ flipped; parity at the degree-2 primes; one base case changed; $`A + 1`$; $`\alpha^* q`$. Local check: $`(-1, \alpha)_{\mathfrak P}`$ fails at 32 of 64 at the 9 pairs. The valuation condition of Step 6 is now $`b_3 = 0`$, proved.

## 3. Stretch: $`a_{q_k}`$ in (259) (`proofs/inert-259.md`, Proposition C)

$`a_q = [v_{\mathfrak Q}(\alpha) \text{ odd}] + \tau`$, $`\tau = 1`$ exactly where neither $`\xi`$ nor $`\xi'`$ is zero at $`q`$ and $`F_\xi`$ is inert at the prime of $`L`$ of degree 1. Case A ($`\xi`$ zero at $`q`$) and B1 ($`\xi'`$ zero): by hand. Case B2: a finite computation in the tame quotient $`\Gamma`$ of order 32 for $`q \bmod 8 = 1, 3, 5, 7`$ (`tame_check`, 24 cases; mutants change the result in 6, 4, 12 of 24 runs). Local image at $`q`$ is a ramified line: every class nonzero at $`q_k`$ has odd valuation at the degree-2 prime (checked at all classes).

| $`d`$ | pairs | entries | constants | $`a_q`$ = parity + $`\tau`$ |
|---|---|---|---|---|---|
| 11 | 7 | 7 | 14 | 14 |
| 19 | 7 | 7 | 14 | 14 |
| 43 | 13 | 38 | 76 | 76 |
| 67 | 7 | 7 | 14 | 14 |
| 163 | 13 | 38 | 76 | 76 |
| all | 47 | 97 | 194 | 194 (cases A 124, B1 46, B2 split 13, B2 inert 11) |

Three base matrices ($`x = 0, e_1, e_2`$) predict all 16 $`M_c`$ at 47 of 47 pairs, and the rank law holds at all 12,024 twists of the other 13 classes. Without $`\tau`$ the formula fails at the 11 B2-inert constants; with the degree-2 parity at 75. A second fit with the basis $`\xi`$ trivial at 2 (possible at all 97 entries): same prediction, 12,024 twists, 0 failures, $`\tau = 1`$ at 32 constants, $`b_2`$ = Hilbert symbol at 97 of 97.

## Files, usage, run time

| File | What | Usage | Time |
|---|---|---|---|
| `proofs/inert-256.md` | Step 8 added; theorem, table and rests-on updated | | |
| `laws/inert_256_kappa.py` | rewritten: H1 to H4, sum, affine, valuation, local at 2, three base cases, law; 8 kinds of mutant | `uv run --with numpy --with sympy --with cypari2 python laws/inert_256_kappa.py [--d 11 ...] [--workers 3]` | 231 s, 3 workers |
| `results/inert_256_kappa.txt` | its output, 159 lines | | |
| `proofs/inert-259.md` | H1, exact lift, 16 classes, Proposition C, data, controls | | |
| `laws/inert_259_kappa.py` | added `tame_check`, the valuation step, `--limit` | `uv run ... python laws/inert_259_kappa.py [--d 11 ...] [--workers 3] [--limit n]` | 573 s, 3 workers |
| `results/inert_259_kappa.txt` | its output, 104 lines | | |
| `work/review_theorem_b.md` | the review | | |
| `work/stretch_259.md`, `local_model.py` | stretch draft, abstract local model | `uv run python work/local_model.py` | 3 min |
| `work/NOTES.md`, `work/step8.md`, `work/sec259.md`, `explore*.py` | log and drafts | | |

Lint (E, F, W, 120) passes on both scripts. Downloads: `~/dl/ps16` (arXiv:math/9911267), `~/dl/mr16` (arXiv:0904.3709), read with pypdf under `python -I`.

## Open questions

1. $`A`$ and $`b_1`$ from local data: no isogeny relates $`D`$ and $`-D`$. With them one base matrix per pair would suffice.
2. $`a_2`$ where $`\xi`$ is not trivial at 2 ($`c^*|_{G_2} \ne 0`$): the (256) pairs with $`d \ne 19`$. A cochain computation at 2 like Proposition C is needed, with wild ramification.
3. The projection formula for Hilbert symbols and the local Tate pairing facts are used without references; cite a read source.
4. H5 ($`Ш^1_S(V) = Ш^1_S(\mathbb Z/2) = 0`$) for every $`q`$ and every pair, and a proof that $`\alpha_{ij}`$ exists.
5. Case B2 of Proposition C rests on a finite model whose adequacy (every relevant cochain is inflated from $`\Gamma`$) is argued on the page, not machine-checked.
6. Which entries of the five base matrices at $`r = 4`$ are forced by relations among the six entries.
7. The Lean files `Inert256.lean` cover only the 15 early pairs and were not touched (outside scope).
