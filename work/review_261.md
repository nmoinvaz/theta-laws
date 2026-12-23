# Review of the draft of (261): `work/ref/inert-261.md`, Steps 1 to 9

Reader's stance: a referee who expects an error. Every step was read against the sources and, where the step rests on a finite fact, against a new numeric test that the original script does not run.

Sources read for this review (text extracted from the arXiv PDFs in `~/dl/mr17`, `~/dl/pr17`, `~/dl/bt17`, `~/dl/bf17`):

- MR: Mazur and Rubin, arXiv:0904.3709, §2 and §3: Lemma 2.2, Definition 2.6, Theorem 2.7, Lemmas 2.9, 2.10, 2.11, Definition 3.1, Lemma 3.2, Proposition 3.3.
- PR: Poonen and Rains, arXiv:1009.0287: Proposition 2.6(c), Corollary 4.6, Propositions 4.10 and 4.12, Theorem 4.13(a), Example 4.17.
- BT: Burungale and Tian, arXiv:2506.03465, Theorem 1.1 and its proof.
- BF: Burungale and Flach, arXiv:2206.09874, Theorem 1.1 and Corollaries 1 and 2.
- Kramer: **not read.** The paper is Trans. Amer. Math. Soc. 264 (1981) 121–135 (MR's reference [Kr]); the task text says "Compositio 1981". The AMS server refused the download (HTTP 403), and no other route was tried. Kramer enters only through MR Theorem 2.7, whose statement was read. Mazur's Corollaries 4.4 and 4.6 (under MR Lemmas 2.10(v) and 2.11) were not read either.

## Verdicts

| Step | Verdict | What |
|---|---|---|
| 1 | holds | one fix: state it for $`D = \epsilon m`$ |
| 2 | holds with a fix | $`\lvert W \rvert = 4`$, not 8 |
| 3 | holds | |
| 4 | holds with fixes | name $`H^1(\mathbb Q_{p_1}, V) = 0`$; drop the forward reference to Step 8; Proposition 3.3 is not needed as a whole |
| 5 | holds with a fix | the form is alternating; (R) does not see $`m_q`$ |
| 6 | holds | |
| 7 | holds with a fix | write the circuit argument in full |
| 8 | holds with a fix | the $`D = +m`$ half belongs in Steps 1 and 4 |
| 9 | holds | BT Theorem 1.1 read, any prime $`p`$ |

No step fails. No numeric counterexample was found. The fixes are in the page `proofs/inert-261.md`.

## Step 1

Holds.

- At $`p \mid n`$: $`p`$ is inert in $`L`$, so $`\mathrm{Frob}_p`$ has order 3 and $`V^{G_p} = 0`$. $`V`$ is self-dual by the Weil pairing and $`\mu_2`$ is trivial, so $`H^2(\mathbb Q_p, V)`$ is dual to $`V^{G_p} = 0`$. For $`p`$ odd, $`h^1 = h^0 + h^2 = 0`$ (MR Lemma 2.2 gives the dimension of $`H^1_f`$; the Euler characteristic is $`0`$ as $`p \nmid \# V = 4`$). Right.
- At $`\infty`$: $`L`$ has one real place, so $`\Delta_E \lt 0`$ and $`E(\mathbb R)`$ is connected. $`H^1(\mathbb R, V) = 0`$ because complex conjugation acts on $`V`$ as a transposition, so $`V \cong \mathbb F_2[C_2]`$ is free. Right, and it holds for either sign of $`D`$ since $`\Delta_{E^{(D)}} = D^6 \Delta_E`$.
- At $`d`$: $`(q/d) = (-d/q) = -1`$ for $`q`$ inert in $`K`$ uses $`d \equiv 3 \pmod 4`$, and $`(p/d) = 1`$ for $`p \mid n`$. Right.

Fix. The draft proves the theorem for $`D = -m`$ and treats $`D = +m`$ in Step 8. Nothing in Steps 1 to 7 uses the sign of $`D`$ except through $`s = (D/d) = \epsilon (-1)^k`$. State the theorem for $`D = \epsilon m`$ with $`s = \epsilon (-1)^k`$. This also removes the forward reference in Step 4 ("$`D_\sigma`$ may be positive, which Step 8 allows").

## Step 2

Holds with a fix.

- Fix. "$`\lvert W \rvert = 8`$" is wrong. The Statement says three nonzero classes, and so does (258). The script finds $`W`$ of dimension 2: five generators of $`L(\{2, d\}, 2)`$ ($`-1`$, the fundamental unit, one prime over 2, two over $`d`$) and three norm conditions ($`-1, 2, d`$) leave dimension 2, at all five $`d`$ (`work/ref_checks.py`, T1).
- The four unit classes of $`\mathbb Q_2^\times / \square`$ ($`1, 3, 5, 7 \bmod 8`$) are the classes of $`D = -7, -5 \cdot 4, -3, -4`$, and every $`D = \epsilon m`$ of the family falls in one of them: $`D \equiv 1 \pmod 4`$ gives 1 or 5, and $`4 \cdot (3 \bmod 4)`$ gives 3 or 7. Right for both signs.
- The images are exact because the dimensions are known: $`E^{(D)}(\mathbb Q_2) \cong \mathbb Z_2 \times (\text{odd})`$ as $`V^{G_2} = 0`$ ($`L \otimes \mathbb Q_2`$ is a field), and $`\dim E(\mathbb Q_d)[2] = 1`$ ($`d = \mathfrak P_1^2 \mathfrak P_2`$, one root of $`f`$ in $`\mathbb Q_d`$). Sampling until $`\dim`$ independent classes appear is therefore a proof. Right.
- Control found: the lines at 2 of $`E^{(D)}`$ for $`D = \pm 2, \pm 6, \pm 10`$ differ from the line of $`E`$ at all five $`d`$ (6 of 6). The restriction to odd $`m`$ is needed.

## Step 3

Holds.

- $`h^1 = h^0 + h^2 = 2`$. $`(\lambda_q, \mu_q)`$ is injective, hence an isomorphism. The norm computation $`N(u) = u^{q + 1}`$ is right.
- $`\ell_q`$ in coordinates: $`\delta_D(T_0)`$ has $`\lambda = 1`$ and $`\mu = \chi_{\mathbb F_{q^2}}(w \beta_0)`$ with $`w \in \mathbb F_q^\times`$ a square in $`\mathbb F_{q^2}`$. Right. At $`q = 3`$ the short model has $`\beta = 36 \cdot (\text{unit})`$, so $`v_3(\beta) = 2`$ is even and the class is unchanged. The draft's "a $`q`$-unit up to a square" is correct but should say so.
- The script checks the coordinates at every inert $`q \le 200`$, both ramified classes of $`D`$ at $`q`$, five $`d`$.
- Observation. The reciprocity sum (R) of Step 5 does not depend on $`m_q`$: the change of coordinates $`u \mapsto u + c \lambda`$ preserves $`\lambda u' + u \lambda'`$. So $`m_q`$ cannot be tested by (R). It enters through $`\ell_q = \{u = 0\}`$, that is, the dimension and the diagonal of $`C`$. Its control is end to end: with $`u = \mu`$ the rank is wrong at 31 of the 66 sets of $`k \le 2`$ primes at $`d = 11`$.

## Step 4

Holds with fixes.

The table of MR Lemmas 2.10 and 2.11 was checked row by row against the statements in MR:

| $`v`$ | needed | status |
|---|---|---|
| 2 | $`q' \equiv 1 \pmod 8`$: $`(-1)^k p_1 q_1 \cdots q_k \equiv (-1)^k (-1)^k (q_1 \cdots q_k)^2 \equiv 1`$ | 2.10(i), right |
| $`d`$ | $`(q'/d) = (-1)^k \cdot (-1)^k \cdot (p_1/d) = 1`$, with $`(p_1/d) = (-d/p_1) = 1`$ | 2.10(i), right |
| $`\infty`$, $`k`$ odd | $`q' \lt 0`$, $`\Delta_{E_0} \lt 0`$ for either sign of $`D_0`$ | 2.10(iv), right |
| $`\infty`$, $`k`$ even | $`q' \gt 0`$, splits | 2.10(i), right |
| $`p_1`$, $`p \mid n`$ | $`E_0(\mathbb Q_p)[2] = V^{G_p} = 0`$, $`p \nmid 2\infty`$ | 2.10(ii), right |
| $`q \in T`$ | good reduction, $`F`$ ramified | 2.11, right; $`\delta_q = \dim E_0(\mathbb Q_q)[2] = 1`$ by 2.2(i) |
| other $`v`$ | good reduction, $`F`$ unramified | 2.10(v), right |

Fixes.

1. $`S^T \subset H^1(G_S, V)`$ needs $`H^1(\mathbb Q_{p_1}, V) = 0`$ ($`p_1`$ is inert in $`L`$), not only the case $`p \mid n`$. The draft says "trivial at $`p \mid n p_1`$" without the reason.
2. $`\mathrm{Sel}_2(E_0) = A_s`$ also needs $`\lambda_2(D_0) = \lambda_2`$ and $`\lambda_d(D_0) = \lambda_d^s`$. They hold because $`D_0 = D q'`$ with $`q'`$ a square at 2 and at $`d`$. Say so. Tested: $`\mathrm{Sel}_2(E^{(s n p_1)}) = A_s`$ by `ellrank` at 91 to 114 twists per $`d`$, $`p_1`$ inert in $`L`$ below 400, $`n = 1`$ or a prime of the cell, both $`s`$ (T2).
3. MR Proposition 3.3 is not used as stated: its hypotheses fail at $`p_1`$ and at $`p \mid n`$. The draft says so. In fact the dimension formula (claim 3) uses only Lemma 3.2 and Step 5. Kramer enters only in the zero diagonal of $`C`$ (Step 7). Say that: it narrows what rests on Kramer, which was not read.
4. The paragraph "The same for a subset" refers to Step 8 for $`D_\sigma \gt 0`$. With fix 1 of Step 1 this is moot.

Numeric support (T3, `compare` in the script): $`\dim S^T = a - v + k`$, $`a - v \le \dim \mathrm{Sel}_2 \le a + k - 2v`$ and the parity of $`a + k`$ hold at 235 to 256 sets of $`k = 1, \dots, 5`$ primes per $`d`$, against `ellrank`.

## Step 5

Holds with a fix.

- Source check. PR Corollary 4.6: the bilinear form of $`q`$ is $`-\cup_{e_\lambda}`$ (the Weil pairing; the sign is moot at 2). PR Proposition 4.10: the image of the Kummer map is maximal isotropic for $`q_v`$ at every local field, 2 and $`\infty`$ included, and the proof shows $`W^\perp = W`$ by Tate duality. PR Theorem 4.13(a), proof: the invariants of a global class sum to 0. The draft cites these correctly.
- Fix. The form is **alternating**, not only symmetric, as the bilinear form of a quadratic form ($`\langle x, x \rangle = 2 q(x) = 0`$). The coordinate formula $`\lambda u' + u \lambda'`$ is alternating, so it agrees. State it.
- $`\langle e_q, w_q \rangle = 1`$: if 0, then $`e_q \in (H^1_{\mathrm{ur}})^\perp = H^1_{\mathrm{ur}}`$, but $`\lambda(e_q) = 1`$. Right.
- (R) and Claim 2. The count $`\dim \lambda(S^T) = \dim S^T - a = k - v = \dim Y`$ and $`\lambda(S^T) \subset Y`$ give equality. Right.
- Tested (T4, `recip`): (R) at 4,700 to 5,100 random pairs per $`d`$ and at all pairs of a basis (1,230 at $`d = 11`$); the shift rule $`u(x_y + a) = u(x_y) + \varphi(a)`$. Control: with $`\lambda\lambda'`$ added, (R) breaks at 136 to 199 of about 240 sets.

## Step 6

Holds. $`u`$ is linear on $`S^T`$ ($`\mu_q`$ and $`\lambda_q`$ are), and $`G_T = \ker u`$ because $`G_T \subset S^T`$. The rows are those of $`M`$. Agrees with `ellrank` at 49,324 sets (data of the draft, rerun).

## Step 7

Holds with a fix.

- Symmetry, independence of $`x_y`$ modulo $`A_s`$, and $`\mathrm{rank}\, M = v + \mathrm{rank}\, C`$ are right: $`\mathrm{row}(\Phi) = \varphi(A_s) = Y^\perp`$, and the rows of $`X`$ mod $`Y^\perp`$ are the functionals $`C(y, \cdot)`$ on $`Y`$.
- Zero diagonal. The argument is right, and every link was checked: (a) the circuit $`\sigma`$ has $`Y_\sigma = \langle 1_\sigma \rangle`$ because the relation among the $`\varphi_q`$, $`q \in \sigma`$, involves every $`q`$ (minimality); (b) $`x_y \in S^\sigma`$ as $`\lambda_q(x_y) = 0`$ off $`\sigma`$; (c) Step 4 holds for the pair $`(E_0^\sigma, F_\sigma)`$ with its own $`p_1`$, and $`\mathrm{Sel}_2(E_0^\sigma) = A_s`$ still; (d) Kramer's parity gives $`a - v_\sigma + \dim\ker C_\sigma \equiv a + \lvert\sigma\rvert`$, and $`\lvert\sigma\rvert - v_\sigma = 1`$ forces $`\dim \ker C_\sigma = 1`$; (e) additivity of $`y \mapsto C(y, y)`$ in characteristic 2.
- Fix. The RREF claim, "the supports of the basis vectors are circuits", is stated in one parenthesis. The full argument: for a free column $`f`$ the vector is $`e_f + \sum_{p \in P} e_p`$, $`P`$ the pivots whose RREF row has a 1 in column $`f`$; in $`\Phi`$ the column $`f`$ is the sum of the columns in $`P`$, which are independent, so the relation is unique and no proper subset of $`\{f\} \cup P`$ is dependent. For $`a \le 2`$ a circuit has at most $`a + 1 = 3`$ elements.
- Tested beyond the draft (T5): $`C(y, y) = 0`$ at **every** $`y \in Y`$, not only a basis, at 1,294 to 2,187 vectors per $`d`$. Control (draft): diagonal set to 1 fails at 73% to 82% of sets.

## Step 8

Holds with a fix.

- Proof of the proposition. $`\eta = x^{(q)}_+ + x^{(q)}_-`$ has $`\lambda_q = 0`$, lies in $`W`$, and has $`\eta_2 \in \lambda_2`$, so $`\eta \in W_2`$. $`W_2 = A_+ + A_-`$ is a finite fact (dimension 1 at $`d = 11, 19, 67`$, 2 at 43, 163). For $`q' \in Z_+ \cap Z_-`$ the components of $`\alpha_\pm`$ at $`q'`$ vanish. Right.
- Fix. The first half of Step 8 (the law at $`D = +m`$) is Steps 1 to 7 with $`s = \epsilon(-1)^k`$; the base twist $`q' = (-1)^k p_1 q_1 \cdots q_k`$ does not depend on $`\epsilon`$: $`D q' \sim \epsilon (-1)^k\, n\, p_1 = s\, n\, p_1`$ up to the square $`(q_1 \cdots q_k)^2`$. Merge it into Steps 1 and 4.
- Tested (T6): $`\dim \mathrm{Sel}_2(E^{(\epsilon m)})`$ equals the law with $`s = \epsilon(-1)^k`$ at 221 to 955 twists per $`d`$, both signs (`ref_checks.py`, and `sign` in the script). Control: with $`s`$ reversed, all fail (the parity of $`a + k`$ changes).
- Control found: the symbols $`\mu_{q'}(x_+^{(q)})`$ and $`\mu_{q'}(x_-^{(q)})`$ differ at 528 of 1,188 pairs where $`q'`$ is in one of $`Z_+`$, $`Z_-`$ only ($`d = 11`$). The condition $`q' \in Z_+ \cap Z_-`$ is needed.

## Step 9

Holds. BT Theorem 1.1: for $`E`$ over an imaginary quadratic field with CM by an order, any prime $`p`$, $`\mathrm{corank}_{\mathbb Z_p} \mathrm{Sel}_{p^\infty}(E/K) = 0 \Rightarrow \mathrm{ord}_{s=1} L = 0`$, and "in particular, if $`E`$ descends to $`\mathbb Q`$" the same over $`\mathbb Q`$ (their proof: the corank and the order double). $`p = 2`$ is allowed. The exact sequence and the passage from $`\mathrm{Sel}_2 = 0`$ to $`\mathrm{Sel}_{2^\infty} = 0`$ are right.

## The statement

- Claim 5 ($`B`$ alternating, $`\dim \ker B`$): the kernel computation is right. $`\mathrm{row}(\Phi)`$ is the image of $`\Phi^{\mathsf T}`$, and $`C y \in Y^\perp`$ means $`y`$ is in the radical of $`C|_Y`$.
- The classification of circuits for $`a = 1, 2`$ is right.
- The case table of Statement is right, including (257) and (258).
- "Statistics": the model is a heuristic. PR Proposition 2.6(c) is quoted correctly. The comparison is data, not proof; the page labels it.

## Experiments run for this review

`work/ref_checks.py`, at the five $`d`$, $`q \le 100`$, nice 10, under 35 s each:

| test | what | result |
|---|---|---|
| T1 | $`\dim W`$ | 2 at all five $`d`$ |
| T2 | $`\mathrm{Sel}_2(E^{(s n p_1)}) = A_s`$ | 91 to 114 twists per $`d`$, 0 failures |
| T3 | $`\dim S^T = a - v + k`$ | 235 to 256 sets per $`d`$, 0 failures |
| T4 | (R) at random pairs of $`S^T`$ | 4,700 to 5,120 pairs per $`d`$, 0 failures |
| T5 | $`C(y, y) = 0`$ at every $`y \in Y`$ | 1,294 to 2,187 vectors per $`d`$, 0 failures |
| T6 | law at $`D = \epsilon m`$, $`s = \epsilon (-1)^k`$ | 221 to 955 twists per $`d`$, 0 failures |

One mistake of the reviewer, for the record: the first T2 run drew $`p_1`$ from the primes split in $`K`$ with $`a_p`$ even, and found a rank mismatch at $`p_1 = 311`$. Those primes are not inert in $`L`$. With $`p_1`$ in the cell the test passes.
