# Task 29: the base matrix at even k, the bit at 2, and κ at scale

**Summary.** Proved: (1) $\epsilon_{-1} = 0$ in type B2, in fact $\epsilon(D) = 0$ for every $D$ (Proposition 5), by a global argument that needs no class of $L(S_0, 2)$ and no choice of $\Omega$; (2) $(D, \xi')_{\mathfrak q_1} = -1$ exactly where $q \equiv 1 \bmod 4$ (and $\lambda_q(\xi') = 1$), Lemma Q; (3) the reduction of the even-$k$ entry to local terms with the term at $d$ (Theorem 6, Step 6). Data: the term at $d$ vanishes at every entry tested ($\Phi_d \equiv 0$, not explained); all comparisons with `ellrank`; $\kappa$ at scale (item 4). Failed or not done: the stretch (planes without $\xi_E$); a proof of $\Phi_d \equiv 0$; and the task's premise that all 97 entries of (259) hold $\xi_E$ is false: 35 do (see 3). No commit, no push; changes are files in `~/w29`.

## 1. $\epsilon_{-1} = 0$ in type B2

Proposition 5 of `proofs/inert-base.md` (Step 5). Take $\xi' = \xi$ and $b'' = q_\xi \circ \xi$, with $q_\xi$ the $S_3$-invariant quadratic form of Step 5(c) of local2. Then $d b'' = \xi \cup \xi$, $M'' = \psi \cup b'' + c \cup \xi$ is a global 2-cocycle, and $\langle \xi, \xi \rangle_D = 0$ (alternating). Reciprocity gives $\sum_v (T_v(D) + T_v(D_0) + \mathrm{inv}_v M''_v) = 0$.
- Equal classes at $q, \infty, d$: those terms are 0. At a cell prime $p \mid D'$ representatives $s_i = \tilde\varphi^{i-1}$ make $\xi|_{G_p} = 0$, so $M''_p = 0$; the change of representatives is Lemma G, since $q_\xi(\xi + dv) = q_\xi(\xi) + \beta$ is its $\beta$.
- So $\Phi''_2(D_0, D) = 0$. In type B2, $\xi'|_{G_2} = \xi|_{G_2}$ and $b|_{G_2} + q_\xi \circ \xi$ is a character $\tilde b$, so the entry is $\Phi_2 = \mathrm{inv}_2(\psi \cup \tilde b) + \Phi''_2 = \ell_2(D/D_0)$.
- Valid for any $D/D_0$ at 2, hence $\epsilon \equiv 0$ ($\epsilon(5) = 0$ again, without Step 6 of local2), at every $d$ including 19, any plane.

Checks: `algebra` has the two new identities on $S_3 \times \mathbb Z/2$ (40 random cocycles; controls fail at 864 and 208). The earlier data ($b_1$ at 384 bases of B2, all four classes at 2 in `classes`) agree. Not independently tested: the use of the alternation at $\xi' = \xi$ (it is the same fact as the rank law).

## 2. The identity at $q$

Lemma Q (`inert-base.md`, after Step 4). $E(\mathbb F_q)$ is cyclic of order $q + 1$ ($a_q = 0$, $E[2](\mathbb F_q) = \mathbb Z/2$). The 2-descent class of $T_1$ is $(f'(\theta_1), \theta_1 - \theta_2)$ with $f'(\theta_1) = N(\theta_1 - \theta_2)$, so $f'(\theta_1)$ is a square mod $q$ iff $T_1 \in 2E(\mathbb F_q)$ iff $q \equiv 3 \bmod 4$. A class of $G_T$ at $q$ is 0 or the class of $T_1^{(D)}$, whose $\mathfrak q_1$-component is $f'(\theta_1)$, and $(D, a)_q = (a/q)$ for $v_q(D) = 1$. So $(D, \xi')_{\mathfrak q_1} = (D, \xi')_{\mathfrak q_2} = -1$ iff $\lambda_q(\xi') = 1$ and $q \equiv 1 \bmod 4$. Data: `inert_kappa.py --part identity`, every inert $q \le 3 \cdot 10^5$ at all five $d$ (about 13,000 per $d$, about 6,500 eligible): cyclic, $m_q = [q \equiv 1 \bmod 4]$, symbols as stated, $\xi'$ and $\xi_E\xi'$ nonzero at $q$ at every eligible $q$.

## 3. Even $k$

Theorem 6 and Step 6 (proved): for $\xi_E \in G_T$, $D$ a nonsquare unit at $d$,
$M_c = \ell_2(D) + [\alpha \lt 0] + \sum_q \Phi_q + \Phi_d$, $\Phi_d = [(D,\alpha)_{\mathfrak P_1}(D,\alpha)_{\mathfrak P_2} = -1] + \lambda_d(\xi')[H \notin 2E(\mathbb Q_d)]$,
$H \in E(\mathbb Q_d)$ a half of $P_E$, $\mathfrak P_1, \mathfrak P_2$ the primes of $F$ over the primes of $L$ over $d$ ($e = 1, 2$) aligned with $H$. Proof: $U_d \ne \Lambda_d$ ($T_1 \notin 2E(\mathbb Q_d)$ as $c_d = 2$; $D$ stays a nonsquare in $K_d$), so $T_d = \lambda_d [H \notin 2E(\mathbb Q_d)]$; $M_d = \psi \cup b_d$ with $b_d$ the transfer; the half $H + T_1$ flips the flag and one prime. It follows that $\xi_E \in G_T$ forces $\xi_E$ trivial at $d$, so only $d = 43, 163$.
- Premise corrected: of the 47 pairs (97 entries) of (259), $\xi_E \in G_T$ at 15 (8 at $d = 43$, 7 at $d = 163$), none at $d = 11, 19, 67$. 35 entries hold $\xi_E$ in the plane (5 + 10 × 3). The other 62 are not covered.
- Data (`classes --k 2`, 115 s): at the 35 entries, 240 classes, 2,400 twists, 20 further $\alpha$ and $-\alpha$: formula $=$ fit, failures 0, both halves $H$. Controls fail: no 2-adic term 640 of 1,280, no term at $q$ 640, $D = -1$ 640, one prime exchanged at $d$ 1,024, the two symbols at $d$ dropped 512, the flag at $d$ dropped 512.
- **Finding:** the two parts of $\Phi_d$ are each 1 at 512 of 1,280 triples and cancel at all 1,280, so $\Phi_d \equiv 0$ and the odd-$k$ formula holds unchanged. Dropping $\Phi_d$ as a whole is a control that does not fail. Why (the aligned primes have even $v(\alpha)$ where $H \in 2E(\mathbb Q_d)$) is open.
- `inert-base.md` updated: Theorems 1, 3, Corollary 4 unconditional, Theorem 6, Step 6, Lemma Q, Proposition 5, the check tables.

## 4. $\kappa$ at scale

`laws/inert_kappa.py`, `proofs/inert-kappa.md`. The formula runs in 17 to 20 ms per $q$ (an exact computation: Engine with the two primes over $q$, `bnfsunit` of the fixed field $F$, quartic roots mod $q$ for $H$, residues for the alignment). Scans, all inert $q$ with $P_E \in 2E(\mathbb F_q)$ (50.0% of inert):

| $d$ | bound | eligible $q$ | share of $\kappa = 1$ | wall (4 workers) |
|---|---|---|---|---|
| 11 | $10^7$ | 166,358 | 49.81% ± 0.12 | 742 s |
| 19 | $3 \cdot 10^6$ | 54,218 | 49.74% ± 0.21 | 230 s |
| 43 | $3 \cdot 10^6$ | 54,247 | 49.77% ± 0.21 | 251 s |
| 67 | $3 \cdot 10^6$ | 54,298 | 49.95% ± 0.21 | 259 s |
| 163 | $3 \cdot 10^6$ | 54,223 | 50.16% ± 0.21 | 271 s |

- Against the bound ($d = 11$): 45.2% at $10^3$, 48.2% at $10^5$, 49.0% at $10^6$, 49.6% at $3 \cdot 10^6$, 49.8% at $10^7$. By $q \bmod 8$ and by $[H \notin 2E(\mathbb F_q)]$ (q ≡ 3 mod 4; at q ≡ 1 mod 4 the odd-order half is used): all within 2.5 standard errors of 1/2 (tables in the page).
- `ellrank` comparison: 100 random $q$ in $(10^3, 2 \cdot 10^5]$ per $d$ and 12 in $(5 \cdot 10^5, 10^6]$ at $d = 11$: 512 of 512 equal, $\alpha$ checked by `nffactor` and `idealfactor`. `ellrank([init, F])` raised the PARI error at 326 of 512; `ellrank(F)` used, none skipped. Time per $q$: formula 17 to 22 ms, `ellrank` 9.5 to 15.8 s (−99.8%). Controls fail at 120 to 260 of 500 each.
- $\alpha$ independence: 8 solutions $\alpha$ at every eligible $q \le 2 \cdot 10^4$ (2,868 $q$), same sum.

## 5. Stretch: planes without $\xi_E$

Not done. The reference twist $D = 1$ works because $P_E$ is a canonical rational point whose class is in $G_T$ and has $T_v(1) = 0$ at every $v$. For a class $\xi \notin \langle \xi_E \rangle$ an anchor needs a rational point on some twist of the family, whose local images (alignment at each $q$, at 2) are not known in closed form; that is the same as fitting $A$ at a twist of rank $\ge 1$. Proposition 5 gives pairings $\langle \xi, \xi \rangle = 0$ only, which carry no information on $\langle \xi, \xi' \rangle$.

## Files

| file | usage | time |
|---|---|---|
| `proofs/inert-base.md` | edited | |
| `laws/inert_base.py` | `--part algebra` (0 s); `--part classes --k 2 --Q 300 --nmax 4000 --nmax4 8000 --ntw 6 --ntw4 12` (115 s); `--k 1 --Q 200` (62 s); `--k 3 --Q 60 --r4 3 --ntw4 12` (291 s) | |
| `results/inert_base.txt` | algebra, classes k = 1, 2, 3 blocks refreshed; sweep256 and b1 blocks unchanged | |
| `laws/inert_kappa.py` | `--part scan\|sample\|identity --d D --qlo --qhi [--nalpha 8] [--ns 100]`, run as `uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa.py ...`, ruff clean | scan 230 to 742 s per run; sample 5 × 260 s; identity 133 s |
| `proofs/inert-kappa.md`, `results/inert_kappa.txt` | new | |

All asserts pass; each part prints its controls. At most 4 workers under `nice -n 10`, resident memory under 1 GB.

## Open questions

1. Why $\Phi_d \equiv 0$: the aligned primes of $F$ over $d$ have even $v(\alpha)$ where $H \in 2E(\mathbb Q_d)$, and odd at one of the two where $H \notin 2E(\mathbb Q_d)$ and $\lambda_d(\xi') = 1$.
2. Planes without $\xi_E$ (62 entries at $k = 2$, every $v = 1$ set at $k = 3$): a canonical anchor other than $P_E$, or a closed form for the pairing of $E$ on such a plane.
3. Even $k$ at $d = 11, 19, 67$: no plane holds $\xi_E$, so $A$ is data at all of them.
4. Is the share of $\kappa = 1$ exactly 1/2 in the limit? Equidistribution of $\kappa$ would follow from the three symbols being independent characters; not proved.
5. A closed form for the aligned pair $(\mathfrak Q_1, \mathfrak Q_2)$ and for $\alpha$ in terms of $q$ (it is the 2-adic digit of the discrete log of $P_E$ mod $q$, plus a Hilbert symbol).
6. At $r = 4$ only the three entries $(\xi_E, \cdot)$ are predicted; the other three are not.
