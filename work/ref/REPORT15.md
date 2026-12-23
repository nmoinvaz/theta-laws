# Task 15 report: the κ draft read, and Law B of (259) proved at 47 pairs

**Summary.** Claims 1 to 4 of `kappa_256.md` hold. None fails; claim 1 has four gaps (F1 to F4) and the
Poonen–Stoll citation needs one more reference (Proposition 34), and all are fixed in `work/review_kappa.md`. The
numeric tests of the claims pass at one pair per $`d`$, with a failing control each. With those fixes the claims are
extended to two inert primes and 16 classes, and **Law B is now Theorem B in `proofs/inert-259.md`**: every entry of
$`M_c`$ is affine in the four class coordinates, proved from the hypotheses H1 to H5 that
`laws/inert_259_kappa.py` checks at the 47 pairs. The five base matrices $`M_c`$ are **data** (one twist per class at
$`r = 2`$, the unique candidate over the data range at $`r = 4`$), so Law B is proved given them; "one base matrix per
pair" is not reached. Stretch: $`a_q^{(0)} = 0`$ is proved ($`b_3 = [v_{\mathfrak Q}(\alpha) \text{ odd}]`$), and
$`a_\infty = [\alpha \lt 0]`$; reciprocity then predicts $`a_d`$ from data and the prediction holds. $`a_2`$ is not
computed from cochains: it is data ($`b_2 = b_3 + [\alpha \lt 0] + [\alpha \text{ nonsquare at } \mathfrak d]`$ at all 25
pairs with $`d = 11, 19, 67`$, and no such formula at $`d = 43, 163`$). Nothing is committed. PARI bug: 0
fallbacks, no twist skipped.

## 1. Second reading (`work/review_kappa.md`)

| Item | Verdict |
|---|---|
| Claim 1: identity $`t(D) + t(D_0) = \sum S(p) + \Phi_2 + \Phi_q`$ | holds with fixes F1 to F4 |
| $`c`$ exists on $`G_{S'}`$ | holds with fixes: F1 ($`H^2(\mathbb Q_2, V) = 0`$ because the cubic has no root in $`\mathbb Q_2`$; 2 is totally ramified in $`L`$, not inert), F2 (at $`q`$, $`\psi_q \cup \xi = 0`$ for every $`\xi`$ as $`\psi_q`$ is unramified and $`a = N(b)`$ has even valuation; $`\xi_{E,q} = 0`$ is not enough in (259)) |
| $`\Phi_v`$ depends on local classes only | holds with F4 (exact lifts, isomorphism $`(w^2 x, w^3 y)`$, dependence on $`b_v`$) |
| Claim 2: $`\varphi = [\sqrt{-d}]`$ over $`\mathbb Q`$, transport | holds; $`D^* \notin \mathcal F_q`$ is harmless |
| Claim 2: $`a_2, a_q`$, affinity | holds |
| Claims 3, 4 | hold |
| PS §12.2 | right section; add Proposition 34 (P2) |

| $`d`$ | pair | locality: pairs tested / violations ($`b_2`$ over 2, $`b_3`$ over $`q`$) | controls fail | isogeny: twists, $`s`$ and Selmer dim equal | reciprocity T7: pairs / violations |
|---|---|---|---|---|---|
| 11 | (11, 13) | 96 / 0, 96 / 0 | 64 of 96 | 60 of 60 | 480 / 0 (controls 256) |
| 19 | (19, 13) | 96 / 0, 224 / 0 | 128 of 224 | 60 of 60 | 480 / 0 (256) |
| 43 | (43, 19) | 224 / 0, 96 / 0 | 64 of 96 | 60 of 60 | 96 / 0 (64) |
| 67 | (67, 11) | 96 / 0, 96 / 0 | 64 of 96 | 60 of 60 | 480 / 0 (256) |
| 163 | (163, 5) | 224 / 0, 224 / 0 | 128 of 224 | 60 of 60 | 224 / 0 (128) |

The $`b_1`$ locality test has no pair at these five pairs and is empty. Dictionary table of the draft: right, but
an identity of the construction, not a test. A first T7 run failed because of a sign bug in the test (`nfeltsign`
gives $`\pm 1`$); fixed, and recorded in the review.

## 2. Law B of (259) (`proofs/inert-259.md`, `laws/inert_259_kappa.py`)

| $`d`$ | pairs ($`r = 2`$ / $`r = 4`$) | entries | twists | twists in the 11 predicted classes | failures |
|---|---|---|---|---|---|
| 11 | 7 / 0 | 7 | 2,422 | 1,707 | 0 |
| 19 | 7 / 0 | 7 | 2,233 | 1,541 | 0 |
| 43 | 8 / 5 | 38 | 4,817 | 3,355 | 0 |
| 67 | 7 / 0 | 7 | 1,750 | 1,226 | 0 |
| 163 | 8 / 5 | 38 | 3,527 | 2,445 | 0 |
| all | 37 / 10 | 97 | 14,749 | 10,274 | 0 |

What the script checks per pair: H1 to H4; one unique $`M_c`$ per class; every entry separable (claim 1) and affine
(claim 2), 97 of 97; five base classes predict the other eleven; the rank law with the predicted $`M_c`$ at every twist
of those eleven; Law B with $`N'_p`$ at all twists. One failing mutant per step, at all 47 pairs: a cubic with a root
in $`\mathbb Q_2`$, three real roots, $`d = 7`$, $`q`$ split in $`K`$, odd valuation at $`\mathfrak q_1`$, $`n \mapsto dn`$
(H1 to H4); one class value flipped (claim 1); $`f(1)`$ flipped, which stays separable (claim 2); one base matrix
flipped (five classes); $`M`$ flipped and $`N_p`$ dropped (law). `ellrank` direct (PARI bug): 0 of 14,749.
Proof of Theorem B: cross-class identity (F1 to F4 inside), CM isogeny with explicit $`c^* = (1 + \omega)\xi_i`$, three
separate constants $`a_2, a_{q_1}, a_{q_2}`$, affine. Corrected on the page: 97 entries (95 + 2), not 96.

## 3. Stretch: $`a_q`$, $`a_\infty`$, $`a_2`$ (`work/stretch_aq.md`, `work/stretch_c.py`)

| $`d`$ | pairs | $`b_3 = [v_{\mathfrak Q}(\alpha)\ \mathrm{odd}]`$ (task 13 data, 64 solutions each) | T7 (reciprocity, one pair) | $`b_2 = b_3 + [\alpha \lt 0] + [\alpha \text{ nonsq at } \mathfrak d]`$ | no single-prime formula |
|---|---|---|---|---|---|
| 11 | 9 | 9 | 0 violations | 9 | 0 |
| 19 | 9 | 9 | 0 | 9 | 0 |
| 43 | 10 | 10 | 0 | 0 | 10 (5 with a sum of two flags, 5 with none) |
| 67 | 7 | 7 | 0 | 7 | 0 |
| 163 | 13 | 13 | 0 | 0 | 13 (8, 5) |

- **Proved** (Proposition 1): with coset representatives adapted to $`q`$, $`\xi_E|_{G_q} = 0`$ as a cochain, so
  $`M^*_q = \psi_K \cup b_q`$ and $`a_q = [b_q \text{ ramified}] = [v_{\mathfrak Q}(\alpha) \text{ odd}]`$. $`a_q`$ is
  intrinsic, so adapted representatives are legitimate. This is Step 6's valuation condition, now a theorem.
- **Proved** (Proposition 2): $`a_\infty = [\alpha \lt 0]`$ at the real places of $`F`$.
- **Data**: T7 passes, so reciprocity plus locality at $`d`$ hold (3 controls fail). The formula for $`b_2`$ in the table
  is data only.
- Consequence, proved: three base cases suffice in (256) (not four). One is not reached: $`a_2`$ (an $`a_d`$ at an
  additive prime), $`b_1`$ and $`A`$ remain.

## 4. Files

| File | What | Usage; time |
|---|---|---|
| `laws/inert_259_kappa.py` (new) | Theorem B checks, 6 mutants | `uv run --with numpy --with sympy --with cypari2 python laws/inert_259_kappa.py [--d 11 ...] [--workers 3]`; 352 s, 3 workers |
| `results/inert_259_kappa.txt` (new) | its output, 53 lines | |
| `laws/inert_259.py` (edited) | returns the raw symbol vectors (`raw`) | unchanged usage; re-run in 360 s, all asserts pass, same output except the number of primes at which $`P`$ is checked (179 for 181, at 2 pairs); `results/inert_259.txt` not replaced |
| `proofs/inert-259.md` (edited) | Law B is Theorem B, proof, data, controls | |
| `work/review_kappa.md` | the review | |
| `work/review_tests.py`, `.txt` | T1 locality, T4 isogeny | `PYTHONPATH=laws python work/review_tests.py d q ...`; 10 s per pair |
| `work/review_t7.py`, `review_t7b.py`, `.txt` | T7 reciprocity | 10 s per pair |
| `work/stretch_aq.md`, `stretch_c.py`, `stretch_c.txt` | stretch | `START=0 PYTHONPATH=laws python work/stretch_c.py`; about 15 min for 48 pairs |
| `work/NOTES.md` | log | |

`work/review_*.py` and `stretch_c.py` use task 13's code in `work/ref` (not on main). Lint (E, F, W, 120): the two
repo scripts pass. Downloads: `~/dl/ps` (arXiv:math/9911267), `~/dl/mr` (arXiv:0904.3709).

## 5. Open questions

1. Compute $`a_d`$ (hence $`a_2 = a_q + a_d + a_\infty`$) from local cochains at $`d`$, where $`E`$ has additive
   reduction. The data fix the target at $`d = 11, 19, 67`$ (a nonsquare flag at the prime with $`e = 2`$), and
   at $`d = 43, 163`$ need another functional of $`F_{\mathfrak d}^\times/\square`$.
2. $`b_1`$ and $`A`$: no isogeny relates $`D`$ and $`-D`$. What replaces it?
3. The analogue of Proposition 1 in (259), where $`\xi_{i,q} \ne 0`$ and $`F_i`$ may be inert at $`\mathfrak q_1`$.
4. H5 ($`Ш^1_S(V) = 0`$) for every $`q`$ and every pair, not only the pairs checked.
5. A second check of the cochain-level locality lemma, for example by computing $`\Phi_2`$ for one explicit pair
   from local cocycles.
6. One base matrix per pair at $`r = 4`$: do fewer twists per class fix $`M_c`$, and which relations among the six entries are forced?
