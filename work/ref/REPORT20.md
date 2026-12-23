# Task 20: the base bit κ(q) of (256), law (263)

**Result.** The data are done. The law (263) was not found: no Galois extension $M_d/\mathbb Q$ with $\kappa(q)$ a function of $\mathrm{Frob}_q$ is given, and (263) is not stated on the page. Proved, on `proofs/inert-263.md`: $\kappa(q)$ is a sum of three local terms of the Poonen–Stoll pairing at 2, $d$ and $q$ (Proposition 2), the term at $q$ is the vanishing of $\rho|_{G_q}$ in $H^1(\mathbb Q_q, E^{(D)}[4])$ (Proposition 2(4), Corollary 3), and the global lift $\rho$ exists (Lemma 1). Data, range $q \le 5000$ at 850 pairs: $\kappa(q)$ from `ellrank`; $Ш^1_S(V) = 0$ at all 850 pairs; the local facts used. Failed: every candidate rule tried, all of the type "function of a Frobenius class at $q$ in a field unramified outside $\{2, d, \infty\}$": $q \bmod 2^a d^b$, the divisibility of $P_E$ in $E(\mathbb F_q)$, ray class symbols of the degree-1 and degree-2 primes of $L$, quadratic symbols of $L(S,2)$, $F(S,2)$ and $K_3(S,2)$ at the primes over $q$. All are at chance level, in the repo script (850 pairs) and in drafts (500 to 650 pairs at $d = 11, 19, 43$, $q \le 24000$). Item 4 was not attempted.

## 1. Data

$\kappa(q) = [s(q^*) = 2]$ at every prime $q \le 5000$ inert in $K = \mathbb Q(\sqrt{-d})$ with $P_E \in 2E(\mathbb F_q)$, from `ellrank([ellrankinit(E), T])` at $n = 1$. No twist raised "bug in ellrank" or overflowed the stack, so the direct call was used 0 times. At all pairs $r_2 + s = 2$ and $s \in \{0, 2\}$, and $\kappa$ equals the 48 values of (256) at $q \le 200$. The full lists of $q$ with $\kappa = 1$ and $\kappa = 0$ are in `results/inert_263.txt`.

| $d$ | pairs | $\kappa = 1$ | $\kappa = 0$, rank 2 | $\kappa = 0$, rank 0 | inert $q \le 5000$ | data time (s, cumulative 8, 12, 20, 28, 38) |
|---|---|---|---|---|---|---|
| 11 | 173 | 85 | 38 | 50 | 341 | 8 |
| 19 | 164 | 81 | 34 | 49 | 338 | 4 |
| 43 | 170 | 89 | 12 | 69 | 347 | 8 |
| 67 | 162 | 80 | 16 | 66 | 336 | 8 |
| 163 | 181 | 92 | 6 | 83 | 351 | 10 |
| all | 850 | 427 | 106 | 317 | 1713 | 38 (4 workers) |

$\kappa$ is balanced and shows no bias mod 8, 16 or $d$ (draft, $q \le 24000$, 566, 563 and 576 pairs at $d = 11, 19, 43$).

## 2. The law (263): not found

Where $T_2 = T_d = 0$, Proposition 2 gives $\kappa = T_q$. At $d = 11$ this holds on the $q$ with $\varepsilon_2 = \varepsilon_d$ (280 of 563 pairs, draft), and $\kappa$ is independent of that split (counts 143/137 against 146/137). On those 280, $\kappa$ is balanced and the F₂-linear solve on the local data at $q$ has no solution.

Candidates in the repo script: classes / leave-one-out error / hold-out right of predicted (trained on the first half of the $q$). A law has error 0 and accuracy 1; a guess has 0.5.

| candidate | $d = 11$ | $d = 19$ | $d = 43$ | $d = 67$ | $d = 163$ |
|---|---|---|---|---|---|
| $q \bmod 8d$ | 20 / 0.578 / 27 of 56 | 36 / 0.564 / 32 of 75 | 78 / 0.453 / 20 of 44 | 102 / 0.481 / 19 of 34 | 152 / 0.508 / 10 of 22 |
| (q mod 8, $v_2(q+1)$, level of $P_E$) | 18 / 0.477 / 33 of 69 | 14 / 0.616 / 32 of 57 | 16 / 0.462 / 33 of 63 | 17 / 0.451 / 39 of 65 | 18 / 0.475 / 36 of 83 |
| Legendre bits of $L(\{2,d\},2)$ at $\mathfrak q_1$, level | 27 / 0.630 / 28 of 61 | 25 / 0.381 / 33 of 58 | 28 / 0.397 / 27 of 58 | 27 / 0.454 / 37 of 63 | 28 / 0.544 / 25 of 61 |
| class of $\mathfrak q_1, \mathfrak q_2$, $\mathrm{Cl}_{2^4 d\infty}(L)$ mod 4 | 32 / 0.636 / 27 of 71 | 32 / 0.515 / 32 of 60 | 32 / 0.588 / 31 of 68 | 32 / 0.556 / 32 of 64 | 32 / 0.459 / 39 of 75 |
| $F(S,2)$ symbols at the 4 primes over $q$ | 32 / 0.486 / 30 of 63 | 78 / 0.613 / 15 of 39 | 112 / 0.518 / 13 of 30 | 32 / 0.457 / 33 of 59 | 121 / 0.528 / 12 of 26 |

The other rows (conductors $2^5 d\infty$, $2^6 d^2 \infty$, full class, $q \bmod 64d$, $8d^2$) are in `results/inert_263.txt`. The F₂-linear solve of $\kappa$ on the Legendre bits of $L(S_0, 2)$, the symbols of $F(S_0, 2)$ at the four primes, $q \bmod 16$ and the level (31 to 67 unknowns, 162 to 181 $q$) has no solution at any $d$. The shuffled control has error 0.49 to 0.50. The two entries 0.381 and 0.397 are chance: hold-out 33 of 58 and 27 of 58, and with data above 5000 (train $q \le 5000$, test above) 256 of 464 at $d = 19$, 230 of 460 at $d = 43$, 151 of 328 at $d = 11$.

Drafts in `~/w20/work/` (not in the repo; data, $d = 11$ unless stated, 460 to 650 pairs, $q \le 24000$). Each failed against a shuffle null or by an inconsistent F₂ system:

- $\kappa$ against $q \bmod 2^a d^b$, $a \le 9$, $b \le 2$ (d = 11 and 19): conflicting classes equal the null count (`nullq.py`).
- Class of $\mathfrak q_1$, $\mathfrak q_2$ in $\mathrm{Cl}_f(L)$ for $f = 2^a d^b \infty$, $a \le 6$, $b \le 2$, mod 2, 4, 8 and full, and the bits of $(c + s) \bmod 8$ over the classes (`cells2.py`, `arc.py`).
- Linear fits and products: the symbols of $F(S_0,2)$ at the four primes ($28$ bits), the 12 mutual symbols (generator of one prime of $F$ mod another), the quartic symbols at $\mathfrak q_1$, level, $q \bmod 16$, $F \times L$ products (up to 933 features). Inconsistent (`combo.py`, `bil.py`, `mut_test.py`).
- $K_3 = LK$, the $S_3$ field of class number 1: 7 quadratic symbols at the three primes over $q$, linear and all pair products (232 features, 517 pairs): inconsistent. Ray class of $K_3$ of conductor $8 \cdot 11$ and $32 \cdot 11$ mod 4, 8 and full, and a scan of all 56,320 characters of $\mathrm{Cl}_{8\cdot 11}(K_3)$: the largest coefficient is 0.087, noise 0.04 per character (`k3.py`, `k3b.py`, `fourier.py`).
- Single Legendre symbols of $a \in [-300, 300]$ and of 342 small elements of $L$ at $\mathfrak q_1$: bias at most 0.069, noise 0.023 (`scan1.py`).
- The twists by $\pm 2^a d^b q$ at $d = 11$, $q \le 3000$: $dq$ copies $\kappa$ (the isogeny of Step 8(c) of (256)); the others carry no rule (`twists.py`).

Why these fail, as far as the theory goes: the local terms depend on the global cochain $c$, which depends on $q$ through $\psi$ and through generators of the primes of $F$ over $q$. By the Rédei analogy the relevant invariants are likely second-level (central coordinates of $\mathrm{Frob}$ in a 2-step quotient over $K_3$), which none of the tests above sees.

## 3. The proof

| $d$ | Step 1 ($Ш^1_S(V) = 0$) | local facts | Lemma 1, Proposition 2, Corollary 3 |
|---|---|---|---|
| 11 | 173 of 173 | 173 of 173 | proved |
| 19 | 164 of 164 | 164 of 164 | proved |
| 43 | 170 of 170 | 170 of 170 | proved |
| 67 | 162 of 162 | 162 of 162 | proved |
| 163 | 181 of 181 | 181 of 181 | proved |

Proved (from the Weil pairing definition, §12.2 and Proposition 34 of Poonen and Stoll, and (256), (257)): Lemma 1, the lift $\rho = \rho_0 + c$ with $dc = \psi \cup \xi$; Proposition 2, $\kappa = T_2 + T_d + T_q$ with $T_v = 0$ elsewhere, $T_d = \langle c_d, x_d \rangle$, $T_2, T_d \in \{0, [\tau_v \notin \lambda_v]\}$ and $T_q = [\rho|_{G_q} \ne 0]$; Corollary 3, the bit that decides $\rho|_{G_q} = 0$. The Corollary is by hand and not checked by the script. Data: Step 1 (the vanishing of $Ш^1_S$) at the 850 pairs, which extends Step 1 of (256) from 48 pairs, and the facts that $\xi_E$ is a square at $\mathfrak q_1$ exactly where $P_E \in 2E(\mathbb F_q)$ (all 1713 inert $q$), that the cubic has one root mod $q$, and that $E^{(D)}$ is $\mathrm I_0^*$ with $c_q = 2$.

Not proved: any Frobenius expression for $T_2$, $T_d$ or $T_q$, and Step 1 for a general $q$.

## 4. Stretch

Not attempted: the shift $u_q$ and the set $\mathcal S_{d,q}$ uniformly in $q$.

## Files

All new files are in `~/w20`, nothing else in the repo is changed, nothing is committed.

| file | what | usage and time |
|---|---|---|
| `laws/inert_263.py` | data, local facts, $Ш^1$ at all pairs, failed candidates | `uv run --with numpy --with sympy --with cypari2 python laws/inert_263.py [--qmax 5000] [--d 11 ...] [--workers 4] [--no-fail]`; 38 to 66 s in all with 4 workers or 3 (data step 38 s, failed candidates about 25 s more); ruff clean |
| `results/inert_263.txt` | its output, 132 lines | |
| `proofs/inert-263.md` | the page | |
| `work/NOTES.md`, `work/*.py` | log and drafts of Section 2 | not for the repo |
| `~/dl/kp_full2tors`, `~/dl/cn_governing` | Wang–Zhang arXiv:2303.05058, Xu arXiv:2609.03238 | only the abstracts and introductions were read; not cited on the page |

Read and cited: Poonen and Stoll §12.2 and Proposition 34; Smith arXiv:1702.02325, Remark 8.7 (Cohn–Lagarias governing fields; likely false for $2^k$ with $k \gt 3$). The Xu abstract reports governing fields of degree 256 for Pfaffians of the Cassels pairing at congruent number curves, for primes $\equiv 1 \bmod 8$, a case with full 2-torsion.

## Open questions

1. Does a governing field for $\kappa(q)$ exist? Each of $T_2$, $T_d$, $T_q$ depends on the global $c$, and the tests of Section 2 find no dependence on abelian or $K_3(S,2)$-level data.
2. Is $\kappa$ on the $q$ with $\varepsilon_2 = \varepsilon_d$, where $\kappa = T_q$, a central coordinate of $\mathrm{Frob}_q$ in the 2-step quotient of $\mathrm{Gal}$ over $K_3$ of the maximal pro-2 extension unramified outside $2d\infty$? A direct computation of the Rédei symbols for each $q$ would test it.
3. Does the self-link of $q$ (mutual symbols of the primes of $F$ over $q$) reduce to Hilbert symbols at 2, $d$ and $\infty$ of the generator, as it does for the conjugate primes of a quadratic field?
4. Step 1 ($Ш^1_S(V) = 0$) for every inert $q$ with $P_E \in 2E(\mathbb F_q)$, not only $q \le 5000$.
5. Does $\kappa$ at $d = 19$, where $\xi_E$ is trivial at 2, and at $d = 43, 163$, where it is trivial at $d$, behave as at $d = 11, 67$? Proposition 2(3) differs there ($\lambda_v$ does not contain $\xi_v$), and the split $\varepsilon_2 = \varepsilon_d$ of Section 2 was computed only at $d = 11$.
6. Does the dependence on $n$ in (256) ($\mathcal S_{d,q}$ through $\alpha_q$) give $\kappa(q)$ at a cell prime of the same field, as the symbol of $\alpha_q$ at $q$ itself? Not tested.
