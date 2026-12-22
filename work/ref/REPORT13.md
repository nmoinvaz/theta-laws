# Task 13 report: (256) at the 48 pairs, and why κ is one bit

Proved: (256) at the 48 pairs $`(d, q)`$ with $`q \le 200`$, on `proofs/inert-256.md` (Theorem and Steps 1 to 7). Steps 2 to 5
are the argument of (255) and are unchanged. The proof needs at each pair finite checks that `laws/inert_256_q.py` makes
and that all pass: the Selmer group in the eight classes, $`Ш^1_S(V) = Ш^1_S(\mathbb Z/2) = 0`$, the identity on $`\Gamma_0`$,
an admissible $`\alpha_q`$, the eight base cases, and the law at all 21,876 twists with $`m \le 5 \cdot 10^5`$ (data, with
that range). Each step has a changed input that fails it, at all 48 pairs. The old set $`\mathcal S`$ from $`P_{d,q}`$ equals the
one from $`\alpha_q`$ at the 15 old pairs, on all cell primes to 20,000 (data). For why $`\kappa`$ is one bit: a draft proof
(`work/kappa_256.md`) that the eight $`\kappa_c`$ are an affine function of the class, which reduces the eight base cases
to four; data that all 64 solutions at all 48 pairs are affine and that four base cases predict the other four. Not
proved: one base case per pair. Failed: a valuation and sign dictionary for the coefficients $`b_1, b_2`$ ($`b_2`$ is not linear
in them at $`d = 11, 43, 163`$, $`b_1`$ not at $`d = 11`$); every candidate for $`\kappa(q)`$ in item 3 (all ruled out, see below). The PARI
bug did not occur: `ellrank` was called directly at 0 twists, none skipped.

## 1. (256) at the 48 pairs

What changes when $`\mathcal S`$ is cut out by $`\alpha_q`$: Steps 1 to 5 hold for every *admissible* $`\alpha`$ ($`(\alpha)`$
supported over $`2, d, q`$; $`N_{F/L}(\alpha) \equiv \xi_2 \in G_q \setminus \{0, \xi_E\}`$), with $`\xi_1 = \xi_E`$. Step 6 is
new: no polynomial, no index primes, no fit. The two primes of $`F`$ of degree 3 over $`p`$ are checked to give one symbol.
Step 7 uses the eight base cases to *select* $`\alpha_q`$ among the solutions; the identity within a class holds for all.

| $`d`$ | pairs | twists | $`s = 2`$ | failures | pairs with $`\kappa = 1`$ |
|---|---|---|---|---|---|
| 11 | 9 | 5907 | 2971 | 0 | 5 |
| 19 | 9 | 4418 | 2212 | 0 | 4 |
| 43 | 10 | 2875 | 1481 | 0 | 8 |
| 67 | 7 | 2871 | 1496 | 0 | 4 |
| 163 | 13 | 5805 | 2907 | 0 | 6 |
| all | 48 | 21876 | 11067 | 0 | 27 |

- The 15 old pairs are the first three $`q`$ at each $`d`$, so the 48 contain them. The old base case table is kept, as the
  two sets $`\mathcal S`$ agree. The old form is a remark on the page.
- $`q`$ divides the conductor of $`F(\sqrt{\alpha_q})/F`$ at all 48 pairs, and $`(\alpha_q)`$ is supported over $`q`$ only at 31
  pairs, over $`d`$ and $`q`$ at 17, never over 2. The conductor primes are in $`\{2, d, q\}`$ everywhere. The valuation condition at $`q`$ is not used by the proof.
- Mutants that fail (15, each at 48 of 48 pairs): twist nonsquare at $`d`$; prime of $`n`$ not inert in $`L`$; local image
  sampled one dimension too high; $`S = \{2, d\}`$; $`D`$ nonsquare at $`d`$; unramified line at $`q`$; $`Ш^1`$ with only $`q, \infty`$
  (twice); $`\alpha_q`$ times a prime; $`\alpha_q`$ times a generator; $`\alpha`$ of square norm; $`\alpha_q / \pi_q`$; $`\alpha_q \cdot (-1, 2, q)`$;
  $`\kappa + 1`$ (base, law); plus $`\omega`$ without the action of $`g`$, and $`P + 1`$ at the old pairs.
- Lean: `Inert256.lean` covers the assembly at the 15 pairs only. The page says so. Not edited (outside scope).
- The corollary is unchanged. $`c_q = 2`$ is now argued for every inert $`q`$ (one root of the cubic mod $`q`$).

## 2. Why $`\kappa`$ is one bit

Classes $`c = (n \bmod 8, (n/q))`$ with coordinates $`x = ([n \equiv 3 \bmod 4], [n \equiv \pm 3 \bmod 8], [(n/q) = -1])`$.

| $`d`$ | pairs | all 64 $`\alpha`$ affine in $`c`$ | $`b_3`$ = parity at degree-1 primes of $`q`$ | four base cases predict other four | law with $`\alpha^*`$ |
|---|---|---|---|---|---|
| 11 | 9 | 9 of 9 | 9 | 9 | 5907 twists, 0 failures |
| 19 | 9 | 9 of 9 | 9 | 9 | 4418, 0 |
| 43 | 10 | 10 of 10 | 10 | 10 | 2875, 0 |
| 67 | 7 | 7 of 7 | 7 | 7 | 2871, 0 |
| 163 | 13 | 13 of 13 | 13 | 13 | 5805, 0 |

Draft proof, `work/kappa_256.md` (not checked by a second reader):

1. **Cross-class identity.** For $`D_0, D`$ in different classes, $`t(D) + t(D_0) = \sum_{p \mid D'} S(p) + \Phi_2 + \Phi_q`$, with
   $`\Phi_v`$ a local function of the two classes at $`v`$ (Poonen–Stoll with the cocycle $`M = \psi \cup b + c \cup \xi_2`$ and
   reciprocity). So $`\kappa_c`$ is a function of $`c_2`$ plus a function of $`c_q`$. Proved in the draft.
2. **CM isogeny.** $`\varphi = [\sqrt{-d}]: E^{(D)} \to E^{(-dD)}`$ is $`\mathbb Q`$-rational, of degree $`d`$, the identity on $`E[2]`$,
   and carries the whole computation over, so $`t(-dD) = t(D)`$ with the explicit $`c^* = (1 + \omega)\xi_E`$. Then
   $`\Phi_2(u, 5u) = a_2`$ and $`\Phi_q(e, \varepsilon e) = a_q`$ are the local invariants at 2 and $`q`$ of one cocycle
   $`M^* = \psi_K \cup b + c^* \cup \xi_2`$ that does not depend on $`D`$, and $`a_2 + a_q + a_d + a_\infty = 0`$ (reciprocity).
   Hence $`\kappa_c = A + b \cdot x`$ is affine. This is the product formula the task asked for.
3. **Shifts.** $`\alpha \mapsto \alpha u`$, $`u \in \langle -1, 2, q^* \rangle`$, adds $`\omega_u = x_1, x_2, x_3`$. The effect on
   $`(a_2, a_q)`$ is the Hilbert symbol $`(-d, u)_v`$; the table in the draft agrees with $`\omega_u`$ in all four rows.
4. **Valuation at $`q`$.** $`b|_{G_q}`$ is ramified iff $`\alpha`$ has odd valuation at the degree-1 primes over $`q`$ (proved:
   the corestriction from $`\mathbb Q_{q^2}`$ is unramified). Data: $`b_3`$ equals that parity exactly, at 64 of 64 solutions at all
   48 pairs. So the valuation condition of the script is $`b_3 = 0`$.
5. **Locality test of claim 1** (`work/explore4.py`, three pairs, 2016 pairs of solutions each): $`b_2`$ is constant on
   2-adic classes of $`\alpha`$ (0 violations), $`b_3`$ on $`q`$-adic classes (0), $`b_1`$ on (2-adic, $`d`$-adic, real) classes (0).

Consequence: **four** base cases, $`(1,+), (7,+), (5,+), (1,-)`$ in $`(n \bmod 8, (n/q))`$, fix $`A, b`$ and hence $`u^*`$, and the
other four are predicted. `inert_256_kappa.py` uses four and checks four, with the law at all twists for $`\alpha^* = \alpha u^*`$.
**One base case per pair is not proved.** It needs $`b_1`$, $`a_2`$, $`a_q`$ (and the local constant $`a_q^{(0)} = 0`$) from local
theory. The same argument covers (259) (5 bits per entry instead of 16 base cases); not checked.

## 3. Stretch: $`\kappa(q) = [s(q^*) = 2]`$ as a function of $`q`$

Data: all rank-2 inert $`q \le 1500`$ (`work/explore3.py`, `explore6.py`). $`\kappa`$ is 1 at 152 of 298 $`q`$, balanced at each $`d`$.

| $`d`$ | rank-2 $`q`$ | $`\kappa = 1`$ | classes of $`q`$ mod 8 / 16 / 32 mixed | $`(q \bmod 8, P_E \in 4E(\mathbb F_q))`$ cells mixed | ray class fits (L, F; moduli $`d, 8, 8d, 16d, 8d^2`$) |
|---|---|---|---|---|---|
| 11 | 63 | 31 | 4/4, 8/8, 13/16 | 6 of 6 | none solvable (63 eq, rank $`\le`$ 9) |
| 19 | 60 | 33 | 4/4, 8/8, 14/16 | 6 of 6 | none (60 eq, rank $`\le`$ 11) |
| 43 | 61 | 32 | 4/4, 8/8, 13/16 | 6 of 6 | none (61 eq, rank $`\le`$ 12) |
| 67 | 55 | 27 | 4/4, 8/8, 9/16 | 6 of 6 | none (55 eq, rank $`\le`$ 9) |
| 163 | 59 | 29 | 4/4, 8/8, 12/16 | 6 of 6 | none (59 eq, rank $`\le`$ 12) |

Ruled out, as a function of $`q`$ (each means the same value of the input gives both $`\kappa = 0`$ and $`1`$, or the linear
system over $`\mathbb F_2`$ has no solution):

- $`q \bmod M`$ for $`M = 3, 5, 7, 8, 16, 32, 64, d, 8d`$ at all five $`d`$, $`16d`$ at $`d = 11, 19, 43, 67`$ and $`32d`$ at $`d = 11, 19, 43`$
  (a class with both values of $`\kappa`$ exists). $`16d`$ at 163, $`32d`$ at 67, 163 and larger moduli have about one $`q`$ per class: no test.
- $`[P_E \in 4E(\mathbb F_q)]`$ with $`q \bmod 8`$.
- The cycle type of $`\mathrm{Frob}_q`$ on the roots of the 4-division polynomial, and on the 16 values $`x(R)`$, $`4R = \pm P_E`$
  (patterns $`(1^4 2^6)`$, $`(1^2 2\,4^3)`$, $`(4^4)`$: each holds both $`\kappa`$ at every $`d`$).
- $`\kappa`$ affine in the classes mod 2 of the primes over $`q`$ in $`\mathrm{Cl}_{\mathfrak m}(L)`$ or $`\mathrm{Cl}_{\mathfrak m}(F)`$, $`\mathfrak m`$ dividing
  $`8d^2 \infty`$ (up to 36 features, rank at most 12, against 55 to 63 equations; labelings of $`\mathfrak Q`$ immaterial, since a
  $`\sigma`$-invariant character gives equal values at $`\mathfrak Q, \mathfrak Q'`$).
- The product of the symbols of $`\alpha_q`$ at the two degree-1 primes over $`q`$, $`= (\xi_2 / \mathfrak q_1)`$ (canonical): at $`d = 11, 19, 43`$
  ($`q \le 200`$) a value of it gives both $`\kappa`$. The symbol at the degree-2 prime of even valuation is not canonical (it varies
  over the 8 good $`\alpha`$).
- Not tested: a field attached to $`F`$ and $`\alpha_q`$ in which $`q`$ is unramified and whose group is not abelian over $`F`$.

What the draft says $`\kappa`$ is: $`A = \kappa_{(1,+)}`$, a diagonal-type constant $`K + \Psi_2 + \Psi_q`$ of local invariants at $`2, q, d, \infty`$
of the cocycle $`M`$ for the twist $`-q`$; it depends on $`\alpha_q`$, which depends on $`q`$, so it need not be a Frobenius condition in a fixed field.

## 4. Files

| File | What | Usage and time |
|---|---|---|
| `laws/inert_256_q.py` (edited) | all finite steps, 15 mutants, old-form comparison | `uv run --with numpy --with sympy --with cypari2 python laws/inert_256_q.py`; 260 s, 4 workers; `--no-compare` skips the old fits |
| `results/inert_256_q.txt` | its output, 421 lines | |
| `laws/inert_256_kappa.py` (new) | 64 solutions affine, four base cases, law with $`\alpha^*`$, 4 controls | `... python laws/inert_256_kappa.py [--d 11 ...]`; 190 s |
| `results/inert_256_kappa.txt` | its output, 150 lines | |
| `proofs/inert-256.md` (rewritten) | theorem at the 48 pairs, old form as a remark | |
| `work/kappa_256.md` | draft proof of item 2 | |
| `work/NOTES.md`, `work/explore{1..6}.py`, `work/cmp_old.py` | exploration scripts and logs, not in the repo | `explore3.py 1500` about 4 min |

Both repo scripts pass ruff (E, F, W, line length 120), print all asserts passing, and print failing mutants. Nothing is committed.

## 5. Open questions

1. Compute $`A`$, $`b_1`$, $`a_2`$, $`a_q`$ (equivalently $`\Phi_2`$ at 2 and $`\Phi_q`$ at $`q`$, and the twist by $`-1`$ at 2, which has no isogeny)
   from local cohomology. This would give one base case per pair. First step: show $`a_q^{(0)} = 0`$ at $`q`$.
2. Check the draft by computing $`a_2`$ and $`a_q`$ from explicit local cochains and comparing with $`b_2, b_3`$ of the data. The
   dictionary table is a consistency check only.
3. $`Ш^1_S(V) = 0`$ for every $`q`$, not only at 48 pairs; the same for (257)-type $`S`$ with several primes.
4. Is $`\kappa(q)`$ a Frobenius condition at all? Test the unramified primes of $`F(\sqrt{\alpha_q})`$ over $`q`$ in non-abelian
   extensions, and larger $`q`$ (to $`10^4`$) so that moduli like $`32d`$ can be tested.
5. Extend the law check beyond $`q \le 200`$ and $`m \le 5 \cdot 10^5`$ (the old five pairs went to $`2 \cdot 10^6`$).
6. (259): check claim 1 and 2 of the draft on the $`r = 2`$ and $`r = 4`$ pairs, and use five base cases of 16.
7. Certify the class group of $`F`$ (sextic) so that the count of 64 solutions is unconditional; the proof does not need it.
