# Task 25: the base matrix from local data

**Summary.** The premise "the sum of the local invariants $a_v = \mathrm{inv}_v(M^*_v)$ at $2, d, \infty, q_t$ is $A$" is false: $M^*$ is a 2-cocycle on $G_S$, so $\sum_{v \in S \cup \{\infty\}} a_v = 0$ (proved; checked, see item 1). What is true is a different decomposition, with reference twist $D = 1$ instead of $D^* = -dD$. For every entry whose plane holds $\xi_E$ (the class of the rational point of $E$), at odd $k$, every entry of $M_c$ is $\Phi_2(D) + \Phi_\infty + \sum_{q \in T} \Phi_q(D)$, three kinds of local terms, all proved: $\Phi_\infty = [\alpha \lt 0]$; $\Phi_q$ is a pair of Hilbert symbols of $\alpha$ at primes of $F$ over $q$ aligned with a point $H$ with $2H = P_E$ in $E(\mathbb F_q)$, plus $[H \notin 2E(\mathbb F_q)]$ when $\xi'$ is nonzero at $q$; $\Phi_2 = [(\alpha, z_D)_{F_w} = -1]$ with $N(z_D) = D$ exactly. The term of the point $H$ is not a symbol of $\alpha$, and there is no term at $d$ when $D$ is a square at $d$. $b_1 = [(\alpha, z_{-1})_{F_w} = -1]$ is proved in types A and B1 at every entry; in type B2 it is proved up to one bit $\epsilon_{-1}$ of the local data at 2, and $\epsilon_{-1} = 0$ is data (384 bases, five $d$). Data: all comparisons with `ellrank`, listed below, no failure at any of them. Not reduced to local data (stated, not failed): $A$ at entries whose plane lacks $\xi_E$ (every set of (262) with $v = 1$), and at even $k$ (all of (259)), where $D$ is a nonsquare at $d$ and a term $\Phi_d$ appears.

## 1. The term at each place

- **Reciprocity (Theorem 0).** $\sum_v a_v = 0$. At $d = 43, 163$ ($\xi_E$ trivial at $d$) $a_d = [(-d, \alpha)_{\mathfrak P_b} = -1]$ is proved directly ($-d$ is a square in $L_{w_a}$), and $a_2 + \sum a_q + a_\infty = a_d$ holds at all 5,376 pairs $(q, \alpha)$ of the sweep with $q \le 1000$, which verifies the sum rule. At $d = 11, 19, 67$, $a_d$ is given by the rule.
- **Reference $D = 1$ (Theorem 2).** With $\rho_1 = \delta_4(P_E)$ and the point $P_E$ at every place, $T_v(1) = 0$. Reciprocity of $M = \psi_D \cup b + c \cup \xi'$ gives $t(D) = \sum_{p \mid n} N_p + \sum_{v \in \{2, \infty\} \cup T} \Phi_v(D)$, $\Phi_v = T_v + \mathrm{inv}_v M_v$. No term at $d$: $D$ is a square there.
- **Lemma G.** Changing the representatives $s_i$ changes $\xi, \xi', b, c, \rho_1$ by explicit gauge terms and $M$ by a global coboundary, so each $\Phi_v$ is independent of them and can be computed with representatives adapted to $v$. The cochain identities are checked on $S_3 \times \mathbb Z/2$ (control fails at 2,552).
- **$\infty$:** $\Phi_\infty = [\alpha \lt 0]$ (proved from $M_\infty(\varsigma, \varsigma)$; the terms $y y'$ of $b$ and of $c \cup \xi'$ cancel).
- **$q$:** $\Phi_q(D) = [(D, \alpha)_{\mathfrak Q_1} (D, \alpha)_{\mathfrak Q_2} = -1] + \lambda_q(\xi')[H \notin 2E(\mathbb F_q)]$. $T_q = \langle \delta_2(H), \xi'_q \rangle$ (two distinct isotropic lines). The primes $\mathfrak Q_i$ are fixed by the half $H$: $\sqrt{\xi_E} \equiv \varepsilon\, r\, s_i(H)$, $s_i = ((X_H - t_i)^2 - f'(t_i)) / (2 Y_H)$. For $q \equiv 3 \bmod 4$ alignment is moot and the last term is $[P_E \notin 4E(\mathbb F_q)]$.
- **2:** type A: $T_2 = 0$ (isotropy), $\Phi_2 = (D, \alpha)_{\mathfrak P}$. B1: $T_2 = 0$, $\Phi_2 = (D, \mathrm{Tr}\,\alpha + 2\eta)_{L_w} = (\alpha, z_D)$. B2: $+ \epsilon(D)$, a homomorphism on $\mathbb Z_2^\times / \square$ with $\epsilon(5) = 0$ (local2) and $\epsilon_{-1}$ the bit left (data).
- **Under $\alpha \mapsto \alpha u$**, $u \in \langle -1, 2, q^* \rangle$: each $\Phi_v$ moves by $(u, D)_v$, the three add to $\sum_{p \mid n} (u/p)$, so $A$ does not move; the $a_v = \Phi_v(1, -d)$ move by $(u, -d)_v$ and their sum by $[(u/d) = -1]$. Checked at 618 pairs $(q, u)$; the check of $a_2, a_q$ as parities of valuations holds at all 206.

## 2. $b_1$

$b_1 = \ell_2(-1) = [(\alpha, z_{-1})_{F_w} = -1]$, $N(z_{-1}) = -1$ exactly in $L_w$: type A $= [(-1, \alpha)_{\mathfrak P} = -1]$; B1 $= [(-1, \mathrm{Tr}\,\alpha + 2\eta)_{L_w} = -1]$. Proof: $b_1 = \Phi_2(c_0, c)$ for $D/D_0 \equiv -1$ at 2; type A has $c_2 = 0$, B1 has $\xi'_2 = 0$, so $T_2$ cancels and $M_2 = \psi \cup b_2$ with $b_2$ a Kummer character. B2: Step 5 of local2 with $D$ for $-d$, plus the bit $\epsilon_{-1}$; $\epsilon_{-1} = 0$ is data. The dependence of $M_c$ on the class of $D$ at 2 is the character $\ell_2$: $b_1 = \ell_2(-1)$, $b_2 = \ell_2(5)$.

## 3. Check against the fitted $A$ and $b_1$

| what | entries / bases | $\alpha$ per entry | result | controls (fail) |
|---|---|---|---|---|
| $b_1$, $k = 1, 2, 3$ | 48 + 97 + 294 = 439 entries of local2; 522 / 318 / 384 bases of types A / B1 / B2 | 1 stored, up to 16 refitted at $r = 2$ (4,624), $-\alpha$ at 314 sets | $b_1 = \ell_2(-1)$ at all; B1 also $\mathrm{Tr}$ form at 318 | $\ell_2(-d)$: 202 of 439; $\ell_2(-1) + 1$: all; $z t_0$: B2 all 384, B1 none (as proved); $2\alpha$ does not move $\ell_2(-1)$ ($(-1, 2)_{F_w} = 1$) |
| $A$, (256), $q \le 1000$ | 206 pairs, 412 pairs $(q, H)$ | 64 | $\kappa = S + [H \notin 2E]$ at all; $S$ the same at all 64 $\alpha$ | each term dropped (198 / 146 / 194 / 202 of 412), $D = -1$ 226, $2\alpha$ in the 2-adic term 202, pair exchanged 212, other half 212 |
| $M_c$, all classes, (256), $q \le 200$ | 48 entries, 384 classes, 2,304 twists | 1 + 3 refitted | formula = fit at all | the same mutants, $M + 1$ at all 1,536 |
| $M_c$, (262), $\xi_E \in G_T$ | 6 sets $r = 2$ (192 classes), 15 sets $r = 4$ (45 entries, 480 classes) | 1 + 3 refitted ($r = 2$) | formula = fit at all; $r = 4$ rows consistent | mutants fail at 2,048 / 1,024 / 1,792 / 1,792 / 1,536 / 1,536 / 1,024 of 3,072 |

Where the formula does not apply, $A$ is data: (259) at all 97 entries (even $k$), (262) at 243 of the 294 entries of local2 (the 198 sets with $r = 2$ and $v = 1$, and the 3 entries not holding $\xi_E$ of each of the 15 sets with $r = 4$). The formula covers 48 of 48 entries at $k = 1$, 0 of 97 at $k = 2$, 51 of 294 at $k = 3$. Types at 2 with $\xi = \xi_E$: A at $d = 19$, B1 or B2 elsewhere; all three occur. `ellrank(F)` was needed at no twist.

## 4. The law without `ellrank`

(256): at all 48 sets with $q \le 200$ the whole law $s(D) = \mathrm{rank}(M_c + \sum N_p)$ is predicted from $\alpha$ and $P_E$ at 2,304 twists (all 8 classes), with no `ellrank` datum. $\kappa(q)$ from $\alpha$ against $[s(q^*) = 2]$: 206 inert $q \le 1000$ with $P_E \in 2E(\mathbb F_q)$ (42, 44, 39, 36, 45 for $d = 11, 19, 43, 67, 163$; the Engine and the point criterion agree): **no $q$ fails**. At $d = 43$, $q = 71$, $P_E$ reduces to a 2-torsion point at $\mathfrak q_1$; the alignment is undefined there but not needed ($q \equiv 3 \bmod 4$). (262): the six sets with $\xi_E \in G_T$, 1,152 twists, no failure. (259): not covered. At $r = 4$ only the three entries $(\xi_E, \cdot)$ are predicted. The formulas hold for every one of the 64 solutions $\alpha$ (so they do not depend on the machine's `bnfinit`); the $\alpha$-dependent pieces move together.

## Files

- `proofs/inert-base.md`: Theorems 0 to 3, Lemma G, Corollary 4, the check, what is data.
- `laws/inert_base.py`: parts `algebra`, `sweep256`, `classes`, `b1`; imports `inert_262`, `inert_local2`, `inert_259`, `inert_259_kappa`, `inert_256_q`; ruff clean (E, F, W, 120).
- `results/inert_base.txt`: output, each block headed by its command. Run as `uv run --with numpy --with sympy --with cypari2 python laws/inert_base.py --part P ...` under `nice -n 10`, at most 4 processes; resident memory of all processes under 1 GB (sampled with `ps` during the runs).

| command | time |
|---|---|
| `--part algebra` | 0 s |
| `--part sweep256 --Q 1000` | 83 s |
| `--part classes --k 1 --Q 200 --ntw 6` | 62 s |
| `--part classes --k 3 --Q 60 --r4 3 --ntw 6 --ntw4 12` | 321 s |
| `--part b1 --k 1 --Q 200 --stretch` | 26 s |
| `--part b1 --k 2 --stretch` | 45 s |
| `--part b1 --k 3 --Q 60 --r4 3 --stretch` | 205 s |

Downloads: `~/dl/ps25/` (Poonen–Stoll, arXiv:math/9911267; §12.2 and Proposition 34 read). Drafts and notes: `work/` (not linked).

## Open questions

1. $A$ at planes without $\xi_E$ (every $v = 1$ set of (262)): is there a class with a global exact lift and all $T_v(1) = 0$, or a closed form for $\tilde t(1)$, the pairing of $E$ itself on $\xi, \xi'$?
2. Even $k$ (all of (259), and (255) at $k = 0$): the term $\Phi_d$ for $D$ a nonsquare unit at $d$, with the alignment at $w_a, w_b$ and a half of $P_E$ in $E(\mathbb Q_d)$ (additive reduction). Does the same formula plus $\Phi_d$ hold?
3. $\epsilon_{-1} = 0$ in type B2 as a theorem (a local computation at 2 in a finite quotient of $G_{\mathbb Q_2}$, or a global argument as in Step 6 of local2). It may depend on $d$ through $P_E$; the data say 0 at all five.
4. $(D, \xi')_{\mathfrak q_1} = -1$ exactly where $q \equiv 1 \bmod 4$: a proof (it is data at all 206 $q$).
5. A closed form for the aligned pair $(\mathfrak Q_1, \mathfrak Q_2)$ without the half $H$, and for $\alpha$ in terms of $T$ (the term $[H \notin 2E]$ is the 2-adic digit of the discrete log of $P_E$ mod $q$).
6. The analogue at $q \in T$ where $P_E \notin 2E(\mathbb F_q)$ ($\xi_E \notin G_T$): a different rational point, or a class of a point on a twist of $E$ ramified exactly at the $q$ of $\mathrm{supp}\,\varphi(\xi_E)$?
