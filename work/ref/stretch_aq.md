# Stretch: the constants $`a_q`$, $`a_\infty`$ and (data) $`a_2`$ of claim 2, for (256)

Notation of `kappa_256.md` and `review_kappa.md`. $`E`$, $`L`$, $`V = E[2]`$, $`F = L(\sqrt{\xi_E})`$, $`\xi = \xi_E`$, $`\xi' = \xi_2`$, $`\alpha`$ admissible, $`b = \mathrm{Cor}\, b'_L`$ with $`b'_L = b_L + y_1 y_2`$ (Step 5 of (255)), $`M^* = \psi_K \cup b + c^* \cup \xi'`$, $`a_v = \mathrm{inv}_v(M^*_v)`$ and $`\kappa_c = A + b_1 x_1 + a_2 x_2 + a_q x_3`$. Write $`\mathfrak Q`$ for a prime of $`F`$ of degree 1 over $`q`$ (there are two, and the norm condition $`N_{F/L}(\alpha) \equiv \xi'`$ with $`\xi'`$ unramified at the degree-1 prime $`\mathfrak q_1`$ of $`L`$ gives the same parity at both).

## Intrinsic and cochain-dependent constants

$`a_2 = b_2`$ and $`a_q = b_3`$ are intrinsic: they are differences of $`\kappa_c(\alpha)`$ between classes, and $`\kappa_c(\alpha)`$ depends on $`\alpha`$ only. $`a_d`$ and $`a_\infty`$ depend on the global cochain $`b`$, that is on the coset representatives $`s_i`$ of $`G_{\mathbb Q} / G_L`$ in $`b = \mathrm{Cor}\, b'_L`$ and on the cocycle $`\xi`$ built from them, though $`a_2 + a_q + a_d + a_\infty = 0`$ for each choice. Steps 4 and 5 of (255), claim 1 and claim 2 hold for every choice of the $`s_i`$. So $`a_q`$ may be computed with representatives adapted to $`q`$, and $`a_\infty`$ with representatives adapted to $`\infty`$.

## Proposition 1: $`a_q = [v_{\mathfrak Q}(\alpha) \text{ odd}]`$, so $`a_q^{(0)} = 0`$

Let $`\tilde\varphi \in G_q`$ be a Frobenius and $`t`$ a generator of tame inertia. $`\tilde\varphi`$ fixes one coset of $`G_L`$ (the degree-1 prime $`\mathfrak q_1`$) and swaps two (the degree-2 prime $`\mathfrak q_2`$). Take $`s_1`$ in the fixed coset, $`s_2`$ in one of the swapped, and $`s_3 = \tilde\varphi s_2`$. From Step 5 of (255), $`\xi(g)_j = y(s_j^{-1} g\, s_{g^{-1}(j)})`$ for the character $`y`$ of $`G_L`$ attached to $`\xi_E`$. As $`\xi_{E,q} = 0`$, $`\xi_E`$ is a square at $`\mathfrak q_1`$ and at $`\mathfrak q_2`$, so $`y`$ is trivial on $`G_{L_{\mathfrak q_1}}`$ and $`G_{L_{\mathfrak q_2}}`$. Then

- $`\xi(\tilde\varphi)_1 = y(s_1^{-1} \tilde\varphi s_1) = 0`$, $`\xi(\tilde\varphi)_2 = y(s_2^{-1} \tilde\varphi^2 s_2) = 0`$, $`\xi(\tilde\varphi)_3 = y(1) = 0`$;
- $`\xi(t)_j = y(s_j^{-1} t s_j) = 0`$, as $`y`$ is unramified there.

So $`\xi_E|_{G_q} = 0`$ as a cochain, $`c^*|_{G_q} = (1 + \omega)\xi_E|_{G_q} = 0`$ and $`M^*_q = \psi_K \cup b_q`$, with $`b_q`$ a character ($`db_q = \xi_E \cup \xi' = 0`$ on $`G_q`$). $`\psi_K|_{G_q}`$ is the unramified nontrivial character ($`q`$ inert), so $`a_q = (-d, b_q)_q = [b_q \text{ is ramified}] = b_q(t)`$. Now $`b_q(t) = \sum_{i=1}^3 b'_L(s_i^{-1} t s_i)`$, as $`t`$ fixes all cosets, and $`y_1`$ is unramified, so $`b'_L = b_L`$ on these elements.

- $`i = 1`$: $`s_1^{-1} t s_1`$ is inertia at a prime of $`F`$ over $`\mathfrak q_1`$ ($`F`$ splits there, $`y_1 = 0`$), and $`b_L`$ is the character of $`F(\sqrt\alpha)/F`$, which is ramified exactly when $`v_{\mathfrak Q}(\alpha)`$ is odd.
- $`i = 2, 3`$: $`s_3^{-1} t s_3 = s_2^{-1}(\tilde\varphi^{-1} t \tilde\varphi) s_2`$ and $`\tilde\varphi^{-1} t \tilde\varphi = t^{q^{-1}} w`$, $`w`$ wild. $`b_L`$ is a quadratic character on this decomposition group, trivial on wild inertia and on squares of the tame generator, and $`q`$ is odd, so the two values are equal and cancel.

So $`b_3 = a_q = [v_{\mathfrak Q}(\alpha) \text{ odd}]`$ for every admissible $`\alpha`$: $`a_q^{(0)} = 0`$. The condition of Step 6 of `inert-256.md` (even valuation at the degree-1 primes over $`q`$) is $`b_3 = 0`$, and is now proved rather than read from data.

**Data.** `inert_256_kappa.txt` (task 13): for all 64 solutions at each of the 48 pairs, $`b_3`$ is that parity (48 of 48 pairs); the control, the parity at the primes of degree 2, fails at 48 of 48. Rerun at $`d = 11`$, $`q = 13, 19, 29`$: same.

## Proposition 2: $`a_\infty = [\alpha \lt 0 \text{ at the real places of } F]`$

With $`c`$ complex conjugation, $`s_1`$ in the coset fixed by $`c`$ (the real place of $`L`$) and $`s_3 = c s_2`$: $`\xi_E|_{G_\mathbb R} = 0`$ by the same computation (the class is positive at $`\infty`$), so $`M^*_\infty = \psi_K \cup b_\infty`$, $`\psi_K(c) = 1`$, and $`a_\infty = b(c) = b'_L(s_1^{-1} c s_1) + b'_L(1) + b'_L(1) = [\alpha \lt 0]`$ at the real place of $`F`$ over the real place of $`L`$ ($`F`$ splits there, and $`N_{F/L}(\alpha) \equiv \xi'`$ is positive, so the signs at the two real places agree).

## Data: reciprocity, with $`a_d`$ as the unknown

$`a_d = a_2 + a_q + a_\infty = b_2 + b_3 + [\alpha \lt 0]`$. Locality at $`d`$ predicts that this is a function of the class of $`\alpha`$ at the primes over $`d`$. `work/review_t7.py`: 0 violations at $`(11, 13), (163, 5), (43, 19)`$ over 480, 224 and 96 pairs, and each of the three controls (omit one term) fails (see `review_kappa.md`).

`work/stretch_c.py` goes one step further and looks for which class at $`d`$. Output `work/stretch_c.txt`; the columns are the subsets of the primes of $`F`$ over $`d`$ (as $`(e, f)`$) on which $`b_2 + b_3 + [\alpha \lt 0] + \#\{\text{nonsquare flags}\}`$ is constant over the 64 solutions.

| $`d`$ | pairs | $`F`$ has over $`d`$ | $`b_2 = b_3 + [\alpha \lt 0] + [\alpha \text{ nonsquare at } \mathfrak d]`$ exactly | sum of the flags at the two primes with $`e = 1`$, constant 1 | no subset |
|---|---|---|---|---|---|
| 11 | 9 | primes with $`(e, f) = (4, 1), (2, 1)`$ | 9 (with $`\mathfrak d`$ the prime with $`e = 2`$) | 0 | 0 |
| 19 | 9 | same | 9 | 0 | 0 |
| 43 | 10 | $`(2, 1), (2, 1), (1, 1), (1, 1)`$ | 0 | 5 | 5 |
| 67 | 7 | $`(4, 1), (2, 1)`$ | 7 | 0 | 0 |
| 163 | 13 | $`(2, 1), (2, 1), (1, 1), (1, 1)`$ | 0 | 8 | 5 |

At $`d = 11, 19, 67`$ (all 25 pairs, all 64 solutions at each, constant 0 at all) the identity $`b_2 = b_3 + [\alpha \lt 0] + [\alpha \text{ nonsquare at } \mathfrak d]`$ holds exactly, with $`b_3 = [v_{\mathfrak Q}(\alpha) \text{ odd}]`$ (Proposition 1). That is a formula for $`a_2`$ in terms of local data of $`\alpha`$ at $`q`$, $`d`$ and $`\infty`$, and is **data, not proved**. At $`d = 43, 163`$ no single prime works and at 10 of 23 pairs no subset of the nonsquare flags does, so the class at $`d`$ enters through another functional of $`F_{\mathfrak d}^\times / \square`$ there.

## What this gives, and what it does not

- Proposition 1 gives $`b_3`$ from $`\alpha`$ alone, so of the four base cases $`(1, +), (7, +), (5, +), (1, -)`$ the last is not needed: three base cases fix $`A, b_1, b_2`$. Proved, for (256) at the pairs where the hypotheses of claims 1 and 2 hold.
- $`b_2 = a_2 = a_q + a_d + a_\infty`$ would follow from a computation of $`a_d`$ from local cochains at $`d`$. This was not done: $`E`$ has additive reduction at $`d`$, $`L \otimes \mathbb Q_d`$ is a product of $`\mathbb Q_d`$ and a ramified quadratic field, $`K_d`$ is ramified, and the cochain $`b_d`$ comes from $`\alpha`$ at two or four primes of $`F`$. The data above says what to expect (a nonsquare flag of $`\alpha`$ at one prime, for $`d = 11, 19, 67`$).
- $`A`$ and $`b_1`$ are not touched (no isogeny relates $`D`$ and $`-D`$, and $`-D`$ is positive and a nonsquare at $`d`$). So one base case per pair is **not** reached: three remain, or two if $`a_2`$ is computed.
- Data comparison for $`a_2`$: no independent computation, so no comparison.
