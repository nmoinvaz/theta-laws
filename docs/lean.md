# Lean

[lean/](../lean) checks the steps of the proofs that are ours in core Lean 4, without Mathlib, on the toolchain of [lean-toolchain](../lean/lean-toolchain). Each cited theorem enters as a named hypothesis of the Lean theorem, with its source in the docstring, so a theorem proves its step given the results it cites. `cd lean && lake build` checks every library. Each library's results file lists `#print axioms` for its main theorems: none uses `sorryAx`, and `Lean.ofReduceBool` marks a use of `native_decide`.

The labels are those of the proof pages: formalized, formalized with hypotheses, partly formalized, and not formalized.

Lean does not check that a theorem's hypotheses can be met together; if nothing satisfies them, the theorem holds vacuously. Each library shows its hypotheses consistent where it can:

- Congruences: a model of the symbol at 2 at every field it uses; a `Symbol4` built from PARI's table; `Sym7`, `NeukirchTame` and Theorem C.
- Two-adic: a model for every law theorem it states, at every class of every field.
- Weights: a model of each cited structure in a ring where it says something, with the other premises of the laws that use it.
- Integrality: `ℚ(i)` with the valuation $`v_3(N x)`$, where Theorem V's and Lemma L's settings and every premise of Theorem C\* hold; there Lemma L's bound is attained.
- Ternary: Euler's criterion is proved; Waldspurger's relation and the modular-symbol values of (45) and (29) hold together; Theorem F has a model over $`\mathbb{Q}`$; the inputs of (27) hold with both answers. `reciprocity.py` tests the formal statements of the other cited reciprocity laws, and `descent27.py` checks the images that the model of $`\mathbb Z_2`$ and $`\mathbb Z_3`$ gives against a direct search. The hypotheses of (255) hold together at each $`d`$, by `law255_consistent`, and those of (256) at the 15 pairs of Inert256.lean and the 48 of Inert256Data.lean, by `consistent_d_q`. Those of Theorem 2 of inert-base.md hold in `model_hyp` and of Corollary 4 in `cor_model` (InertBaseSum.lean), and those of (254) at $`d = 11`$, $`m = 3`$ and $`m = 7896`$, by `model3_ok` and `model7896_ok` (Inert254.lean). Those of (257) hold in `modelA` ($`P_E \in 2E(\mathbb F_q)`$) and `modelB` ($`P_E \notin 2E(\mathbb F_q)`$) (Inert257.lean), those of (258) in six models, one per row of its table (Inert258.lean), and those of the cochain step of Theorem 0 on $`\mathbb Z/4`$ (InertBaseCochain.lean).
- Pairing: models of the numeric structures, with both answers of (67) and of the Ш step of (82). `criteria.py` finds the Hilbert-symbol criteria it cites equal to PARI's.
- Cubic: the hypotheses of the Poisson phase step hold at $`p = 13`$; those of (47) hold in $`\mathbb{Z}`$ with the zero derivation; those of (13) at $`p = 19`$ and 73, those of (14) at $`p = 19`$ in $`\mathbb F_{11}[s]/(s^2 + 3)`$ and those of (15) at $`p = 19`$ and 73, in [Cubic1315.lean](../lean/ThetaLaws/Cubic1315.lean).
- Congruent: `Jacobi` has a model, `Jacobi.model`, which is a proof of quadratic reciprocity ([The Jacobi symbol](#the-jacobi-symbol)). The theorems that take `(S : Jacobi)` and no other structure hold at it without that hypothesis. `GSym` has a model at a primary $`\pi`$ with coprime real and imaginary parts, `WSym` at a prime of prime norm and `QSym` at any $`\pi`$ of prime norm $`p \equiv 1 \pmod 4`$ ([Classical inputs](#classical-inputs)). The hypotheses of (11) and (12) hold at $`p = 13`$ and at $`p = 73`$ for both roots $`i \equiv \pm((p-1)/2)!`$, with five mutants ([Law1112.lean](../lean/ThetaLaws/Congruent/Law1112.lean)). `BaseC` of [Law1112Classical.lean](../lean/ThetaLaws/Congruent/Law1112Classical.lean) holds there too, with Wilson's theorem, Fermat's little theorem and Euler's criteria proved. [jacobi.py](../proofs/multiplier/jacobi.py) tests its seven formal statements against the symbol built from Legendre symbols, each with a corrupted copy that fails, the four laws of `GSym` against $`(\mathrm{Re}\,\alpha + r\, \mathrm{Im}\,\alpha / n)`$ with $`r \equiv -x/y \pmod n`$, the three laws of `QSym` against Euler's criterion mod $`\pi`$, and the four laws of `WSym` against $`(\alpha_a + w\, \alpha_b / p)`$ with $`w \equiv -a/b \pmod p`$.
- Sqrt2: `Jacobi` has the same model, and every theorem of (157)–(160), (163) and (164) is instantiated at it. The hypotheses of (174) and (175) hold at $`p = 5`$ in $`\mathbb Z/5`$ for the recursion, with and without Katz's splitting ([Law175.lean](../lean/ThetaLaws/Sqrt2/Law175.lean), [Law174.lean](../lean/ThetaLaws/Sqrt2/Law174.lean)). Part 5 of [jacobi.py](../proofs/multiplier/jacobi.py), [phase158.py](../proofs/sqrt-2/phase158.py), [phase158n3.py](../proofs/sqrt-2/phase158n3.py), [phase159.py](../proofs/sqrt-2/phase159.py), [phase163.py](../proofs/sqrt-2/phase163.py), [phase164.py](../proofs/sqrt-2/phase164.py) and [division160.py](../proofs/sqrt-2/division160.py) test the statements of (157)–(160) and (162)–(164) as Lean states them, and [roots161.py](../proofs/sqrt-2/roots161.py) the table of Law161 against the congruence it encodes, at 912 pairs. `mod3_consistent` gives the hypotheses of `mod3_unit` in $`\mathbb F_3`$.
- ClassOne/Law187: `Jacobi` has the same model, and the theorems of Law187 are instantiated at it. [cm_division.py](../laws/cm_division.py) tests the closed form as Lean states it, at 22,582 coprime $`(a, c)`$.
- Sqrt7/Law186: `Jacobi` has the same model, and the theorems of Law186 are instantiated at it. [sqrt7_division.py](../laws/sqrt7_division.py) tests the statement of `law186_symbol` as Lean states it, at 16,050 coprime $`(x, y)`$.
- Inert2: the hypotheses of the phase step hold at $`m = 3`$, the model of `line_phase_sign`, and those of the weight at $`m = 1`$.
- Gaussian: the hypotheses of the phases hold at $`m = 5`$, the models of `phase_odd_x` and `phase_even_sign`, and those of both cancellations at `cancel_models`.
- GaussianTau: the hypotheses of `odd_weight`, `tau_phase`, `tau_mod4` and `tau_parities` hold at every line of three $`(N, b)`$ with $`b`$ even, by `tau_models`.
- Powers: the hypotheses of `cong177`, `cong178`, `cong158` and `cong19` hold at every line of 19 $`(N, b)`$, by `models`, and the congruences with them; those of `class183`, `phase183` and `phase183v` at every line of $`N = 49`$, 169 and 343, by `models183`.
- Hex181: the hypotheses of `phase` hold at every line of $`n = 7`$, 13, 19 and 91, by `models`.
- Hex182: the hypotheses of `phase` and `norm_alpha` hold at every line of $`n = 7`$, 13, 19 and 91, by `models`.
- Fermat183: the hypotheses of `h_class`, `phase_theta` and `phase_vartheta` hold at every line of $`n = 7`$, 13, 91 and 133, by `models`.
- Sqrt7N: the hypotheses of `line_member`, `phase_even`, `phase_odd` and `line_phase` hold at every line of nine $`N`$, by `models`, and those of `norm_two` at the nine $`(N, b)`$ of `table_roots`.
- AtkinLehner: the hypotheses of `lemmaH` at $`d = 7`$, $`N = 11 \cdot 23`$, $`m = 11`$, of `pairing_matrix` at $`N = 29`$ and of `gamma250` at $`q = 7`$, $`N = 11`$ hold, by three examples that apply them; those of `sym_qN`, `lemmaP3` and `sym_v` other than `Jacobi` at one case each, by `models` and `models_prim`; those of `product` with every symbol 1, by `models_product`; over $`\mathbb Q(\sqrt{-2})`$, those of `lemmaH` at $`N = 3 \cdot 17`$, $`m = 3`$, by an example, and of `lemmaP8_3`, `sym_y` and `lemmaP8_1` by `models8`. [signs.py](../proofs/atkin-lehner/signs.py) tests Lemmas S and P, the product and the symbols of the pairing and of (250) in the residue form Lean states, at every split prime and pair $`(N, m)`$ of its run.

The other hypotheses are not shown consistent.

## Laws (2), (3), (4), (7), (8), (9), (10) and (16)

[Congruent.lean](../lean/ThetaLaws/Congruent.lean) maps each theorem to its step of [congruent-hexagonal.md](../proofs/congruent-hexagonal.md#law-2), and [lean_congruent.txt](../results/lean_congruent.txt) has the axioms and build times. $`\mathbb Z[i]`$ and $`\mathbb Z[\omega]`$ are integer pairs. [jacobi.py](../proofs/multiplier/jacobi.py) checks the five multiplier statements as Lean states them, at 662 primary $`x + yi`$ and 497 primary $`q^*`$, the matrix and constants of (16) at 784 and 74 cases, and the Fricke matrices of (3) at 1,326 pairs $`(\pi_n, b)`$, against controls that fail. It also builds the quadratic symbol mod $`\pi_n`$ from $`(a/n)`$, the quartic symbol at 160 primes from Euler's criterion, and the quadratic symbol mod $`q`$ in $`\mathbb Z[\omega]`$, and checks their laws, the phases and third lines of (9) and (10) at 480 forms and 60 primes, and the two-prime sign of $`Q_n`$ at 9,296 cases.

| Law | Step | Status | Hypotheses |
|---|---|---|---|
| (2) | $`\gamma \in \Gamma_0(4)`$ with $`\det\gamma = 1`$ and $`c\tau + d = s\pi_n^2`$; $`d \bmod 4`$ and $`(c/d)`$ by reciprocity; the root; $`j(\gamma) = \pi_n`$ | formalized with hypotheses, at every primary $`\pi_n`$ with $`y \ne 0`$ | the laws of the Jacobi symbol (Ireland–Rosen, Ch. 5) |
| (3) | the odd line: $`u = \pm i`$, $`\gamma = ((X + bY)/m, Y/2; -2n^2Y, X - bY) \in \Gamma_0(4n^2)`$ with $`\det\gamma = 1`$; $`d \equiv \bar u\nu \pmod{\pi_n}`$ and $`(d/n) = (-1)^{(n-1)/4}`$ | formalized with hypotheses, at every primary $`\pi_n`$ | the laws of the Jacobi symbol; the quadratic symbol mod $`\pi_n`$ (Ireland–Rosen, Ch. 9) |
| (3) | the even line, first bullet: $`\det M = n^2`$, $`Mw = -\bar w`$, $`4n^2fw + n^2e = \pm\bar\pi_n^2`$, $`(f/n) = (2/n)`$ and $`(2f/n) = 1`$ | formalized with hypotheses, at every primary $`\pi_n`$ | the same |
| (3) | the even line, second bullet: $`\gamma' = T^{1/2}\gamma T^{-1/2} \in \Gamma_0(4)`$, $`d' = d - c/2 \equiv d \pmod 4`$, no Shimura sign, $`(c/d') = (c/d)\,(2/n)`$; $`j(\gamma') = (2/n)\, \pi_n`$ | formalized with hypotheses, at every primary $`\pi_n`$ with $`y \ne 0`$ | the laws of the Jacobi symbol |
| (3) $`\Leftrightarrow`$ (4) | at primes: $`(i/\pi)_4 = (2i/\pi)_4\, i^{(p-1)/4}\, ((1-i)/\pi)_2\, (2/p)`$ and $`(-2/\pi)_4 = (2i/\pi)_2\, i^{(p-1)/4}\, ((1-i)/\pi)_2\, (2/p)`$, from $`(-1)^{(p-1)/4}(2/p) = 1`$ | formalized with hypotheses, at every primary prime $`\pi`$ | the quartic symbol: multiplicative, $`(i/\pi)_4 = i^{(p-1)/4}`$, $`(a/\pi)_4^2 = (a/p)`$ (Ireland–Rosen, Ch. 9) |
| (7) | at composite $`n`$: $`\Pi_{\alpha\beta}/(\alpha\beta) = (\Pi_\alpha/\alpha)(\Pi_\beta/\beta)^{N(\alpha)}`$ from $`c_{\alpha\beta} = c_\alpha c_\beta^{N(\alpha)}`$; the signs multiply; $`\Pi_{\pi_n} = (-1)^{(n-1)/2} Q_n^2`$ for odd $`f`$ | formalized with hypotheses, in any field | the elliptic-function identities for $`Y(\alpha u)`$ and $`X(\alpha u)`$ |
| (7) | the sign of $`Q_n`$, two primes: $`(\bar\pi_q/\pi_p)_2\, V_{pq} = s_q^{(p-1)/2}`$ | formalized with hypotheses | $`V_{pq}`$ from the reduction mod $`\mathfrak P`$; the laws of the Jacobi symbol |
| (9), (10) | the phases: $`\bar q`$ prime to $`q`$, $`\det M = p^2`$, $`Mw = -\bar w`$, $`4p^2fw + p^2e = u\bar q^2`$ with $`N(u) = 1`$, $`(f/p) = (\sqrt{-3}/q)_2`$, $`(2f/p) \equiv (-12)^{(p-1)/4}`$ | formalized with hypotheses, at every $`q`$ of norm $`p \equiv 1 \pmod{12}`$ | the quadratic symbol mod $`q`$ with Euler's criterion; that the form represents 1 |
| (9), (10) | the third lines: $`(2/q)_3 = q/q^*`$, $`e^3 = (2/p)`$, $`e^2 = (2/q)_3`$, $`e\, q/q^* = (2/p)`$, $`(2/q)_3^2\, q/q^* = 1`$, $`e\, (-\sqrt{-3}/q)_2\, q/q^* \equiv (-12)^{(p-1)/4}`$ | formalized with hypotheses | cubic reciprocity for 2 and the Euler criteria for $`(2/q)_3`$ and $`(2/\mathfrak P)_{12}^2`$, as congruences |
| (11), (12) | the arithmetic after the theta side's chain (Katz at level $`4p^2`$, automorphy of (8), the period), in [Law1112.lean](../lean/ThetaLaws/Congruent/Law1112.lean): $`C_p \equiv (3/i)^m`$ and $`C'_p \equiv (2/p)(-96/i)^m`$ with $`m = (p-1)/4`$, and (11), (12) in the page's form; $`(w/p) = (-\sqrt{-3}/q)_2`$ from $`4p = w^2 + 3t^2`$ and the Jacobi laws; $`i \equiv ((p-1)/2)!`$ is forced exactly where $`(2/p) = -1`$ | formalized with hypotheses, at every $`p \equiv 1 \pmod{12}`$ | the two chain congruences $`2\sqrt3 M_p \equiv C_p T_{\theta_4}(\sqrt{-3})`$ and $`2M'_p \equiv C'_p T_{\theta_3}(\sqrt{-3})`$; Euler's criterion for the symbols, as congruences; Wilson; $`(2/q)_3 = q/q^*`$; $`R^6 = -27i/1024`$ |
| (16) | theta side, Step 3: $`\gamma`$ integral as $`p \mid x + by`$, $`\det\gamma = 1`$, $`\gamma \in \Gamma_0(4n^2)`$, $`c\tau_n + d = e\pi_p^2`$, $`\gamma\tau_n = \tau_n/p^2`$, $`(d/n) = 1`$ | formalized with hypotheses, at every $`n \equiv 1 \pmod 4`$ prime to $`p`$ | the laws of the Jacobi symbol |
| (16) | theta side, Step 6: $`2^m\delta_p \equiv r^m \pmod p`$ and $`(i/\pi_N)_4 = (i/\pi_n)_4\, i^m`$ | formalized with hypotheses | Euler's criterion and the second supplement, as congruences; $`(i/\pi)_4 = i^{(N\pi - 1)/4}`$ |
| (185), (24), (25) | the phases: $`N(\nu)n^2 = \beta^2 + 1`$, $`\det M = n^2`$, $`Mz = -\bar z`$, $`4n^2fz + n^2e = \pm\bar\pi_n^2`$, $`(f/p) = (2/p)`$, $`(2f/p) = 1`$; the sign $`(-1)^{\omega(n_1)}(n_2/n_1)`$ of Corollary F in [twist-phases.md](../proofs/twist-phases.md) | formalized with hypotheses, at every primary $`\pi_n`$ and both points | the laws of the Jacobi symbol |
| (8) | at $`\tau`$: $`\gamma \in \Gamma_0(4)`$, $`(c/\lvert d\rvert) = \mathrm{sign}\, s`$, Shimura's sign, the root $`\mathrm{sign}(2s - t)\, q^*`$; $`j(\gamma) = q^*`$ | formalized with hypotheses, at every primary $`q^*`$ with $`t \ne 0`$ | the laws of the Jacobi symbol |
| (8) | at $`\tau + \tfrac12`$: $`\gamma' = T^{1/2}\gamma T^{1/2} \in \Gamma_0(4)`$, $`d' \equiv 1 \pmod 4`$, $`(c/d')\, \mathrm{sign}(a) = (-2/p)`$; $`j(\gamma') = (-2/p)\, q^*`$ | formalized with hypotheses, at every primary $`q^*`$ with $`t \ne 0`$ | the laws of the Jacobi symbol |

Shimura's transformation formula $`\theta_0(\gamma\tau) = j(\gamma, \tau)\, \theta_0(\tau)`$ (his Proposition 2.2), the theta values at $`i`$ and $`\sqrt{-3}`$, and the action of $`\gamma`$ on the upper half-plane are not formalized, nor the rest of (3): Poisson summation, the Fricke relation, the Gauss sum, Guo–Ye–Yin's formula and Tunnell's theorem. Of (3) $`\Leftrightarrow`$ (4), Matthews's formula, Gauss's lemma on his product and the step with $`\beta^2 = -1`$ are not formalized. Of (7), the elliptic-function identities, and of the sign of $`Q_n`$, the split, the reduction mod $`\mathfrak P`$, the count and the product over pairs of primes are not formalized. Of (9) and (10), the class-group step that gives $`e, f`$, the theta values at $`p^2 w`$ and Burungale–Flach's formula are not formalized. Of (16), Katz's comparison, the period step and the lemma on $`P_{np}`$ are not formalized.

## Laws (157)–(166), (168)–(170) and (172)–(175)

[Sqrt2.lean](../lean/ThetaLaws/Sqrt2.lean) maps each theorem to its step of [sqrt-2.md](../proofs/sqrt-2.md#law-157), [sqrt-2-lines.md](../proofs/sqrt-2-lines.md) or [sqrt-2-congruences.md](../proofs/sqrt-2-congruences.md#law-168), and [lean_sqrt2.txt](../results/lean_sqrt2.txt) has the axioms, build times and mutants. $`\mathbb Z[\sqrt{-2}]`$ is integer pairs. Parts 5 and 5b of [jacobi.py](../proofs/multiplier/jacobi.py) check the multiplier statements at 5,184 and 2,592 pairs $`(\lambda, b)`$, [phase158.py](../proofs/sqrt-2/phase158.py), [phase158n3.py](../proofs/sqrt-2/phase158n3.py) and [phase159.py](../proofs/sqrt-2/phase159.py) the phase steps at 186, 36 and 36 pairs $`(n, b)`$, and [division160.py](../proofs/sqrt-2/division160.py) the sign of (160) at 276 and the square of (162) at 138, and [recursion168.py](../proofs/sqrt-2/recursion168.py) the hypotheses of (168) and (169), against controls that fail.

| Law | Step | Status | Hypotheses |
|---|---|---|---|
| (157) | $`\gamma \in \Gamma_0(4)`$ at $`b`$ even and odd, and $`\gamma \in \Gamma_0(16)`$ for the $`\theta_2`$ line, with $`\det\gamma = 1`$, $`cz_0 + d = s\lambda^2`$ and $`\gamma z_0 = \tau`$ or $`w/8`$; $`d \bmod 4`$ and $`(4sxy/d)`$ by reciprocity; the root; $`j(\gamma) = \zeta\lambda`$ | formalized with hypotheses, at every $`x`$ odd, $`y \ne 0`$, $`\gcd(x, y) = 1`$ | the laws of the Jacobi symbol |
| (158) | the phase at $`n \equiv 1 \pmod 8`$: $`\det M = n^2`$, $`n^2 e + 2f(b + \sqrt{-2}) = \bar\lambda^2`$, $`(2f/n) = \chi_8(x)`$, $`\chi_8(x)\, \zeta = (-1)^{(n-1)/8}`$; at $`n \equiv 3`$, $`e \equiv 3`$ and $`m \equiv 2 \pmod 4`$, the congruence mod $`16f`$ of the sum mod $`8f`$, the unit $`-i\chi_{-4}(y)`$ | formalized with hypotheses, at every $`x \equiv 1, 3 \pmod 8`$ and even $`y \ne 0`$, and at $`x`$, $`y`$ odd | the same |
| (158) | the $`L`$ line ([Law158Line.lean](../lean/ThetaLaws/Sqrt2/Law158Line.lean)): $`N(Mq + t\gamma_0) = nM^2 + 2bMt + nct^2`$, the phase congruence mod $`8m`$, the classes mod 2, $`\chi_{-8}(mj) = \chi_{-8}(j)`$, the sign of $`T''_u`$, both expansions coefficient by coefficient for $`N \le 300`$ | formalized with hypotheses, at every line | Hecke's limit and expansion, Poisson summation, the cancellation at the primes of $`n`$, Dirichlet's $`r(N)`$ past 300, the period and the BSD formula |
| (159) | the phase: $`e \equiv 1 \pmod 4`$, $`\chi(2f) = \chi_{-8}(x)\chi_{-4}(y)`$, the unit $`i\chi_{-4}(y)`$; $`M`$ by law158_matrix | formalized with hypotheses, at every $`x`$, $`y`$ odd with $`\gcd(x, y) = 1`$ | the same |
| (160) | $`(-xy/n)`$ in closed form; $`\sigma = \chi_{-4}(n)\, \varepsilon(\lambda)\, (-xy/n)`$ is $`\chi_{-4}(x)(-1)^{y/2}`$ or $`-\chi_{-4}(y)`$, and $`(-1)^{(n-1)/8}`$ at $`x \equiv 1, 3 \pmod 8`$ | formalized with hypotheses, at every $`x`$ odd and $`y \ne 0`$ with $`\gcd(x, y) = 1`$ | the same |
| (162) | the root of the square: $`xy \equiv 2(y/2) \pmod 4`$ at $`y`$ even, and $`xy \equiv 1 \pmod 4`$ exactly when $`\chi_{-4}(y)\chi_8(x) = 1`$ at $`y`$ odd | formalized, at every odd $`x`$ and even $`y`$, and at $`x \equiv 1, 3 \pmod 8`$ and odd $`y`$ | none; Vélu's formula is cited |
| (161), (162) | the roots of unity: $`\gamma\, \tau(\gamma) = (1 + i)^4`$, $`\delta\, \tau(\delta) = -64`$ and $`(1 + \zeta_8)^8 \delta^4 = -2^{14}`$ in $`\mathbb Z[\zeta_8]`$, so both Kummer fields are abelian over $`\mathbb Q(\sqrt{-2})`$; $`\delta = \zeta_8\, \kappa^3\, \tau(\kappa)`$; the composite step's identities for $`c`$ and $`c_3`$ | formalized at all 4096 pairs of classes mod 16 | Kummer theory, Artin reciprocity, the conductor bound and the formal group are cited; the prime case at one prime of each class mod 32 is checked |
| (163) | the phase: $`e \equiv 1 \pmod 4`$, $`16f \mid e n^2 (e - \bar e b'^2)`$ and $`4 \mid \bar e b' - 1`$, so the sum mod $`8f`$ is $`S_8(0)\, \mathbf e(-\ell/4)`$; the unit $`(-1)^{(n-1)/8}`$ by law158_phase; $`m \equiv 2 \pmod 4`$ by law158_three_m | formalized with hypotheses, at every $`x \equiv 1, 3 \pmod 8`$ and even $`y \ne 0`$ with $`\gcd(x, y) = 1`$ | the same as (158) |
| (164) | the phase: $`j(\tau)^2 = (\zeta\bar\lambda)^2 = n^2 e + 2f(b + \sqrt{-2}) = C\tau + A`$ at $`\zeta = \pm1`$, and the units of (158) | formalized with hypotheses, at every odd $`x`$ and any $`y`$ for $`j(\tau)^2`$, and as law158_phase and law158_three_phase for the units | the same as (158); the equivariance of the Maass derivative is cited |
| (159), (163)–(165), (168) | the $`L`$ lines ([Law165Line.lean](../lean/ThetaLaws/Sqrt2/Law165Line.lean)): $`\partial^r e^{2\pi i A w} = r!\,(-4\pi v)^{-r} L_r^{(\kappa - 1)}(4\pi A v)\, e^{2\pi i A w}`$ for $`r \le 12`$, the Hermite form of the weights for $`r \le 10`$, the moments at $`j = 2`$, the constants $`2^{(14j - 3)/4}/(1 + \delta)`$ and of (168) | formalized with hypotheses | Hecke's continuation and the raising operator, Poisson summation, Groenewold's formula, the values of $`\vartheta^{(j)}_1`$ |
| (168) | Step 2: $`\mathcal D^{[r]} f = q_r(y)\, G^r f`$ for $`f = \theta_4`$ and $`\eta^3`$; Zagier's formula, from Eta27; at $`\sqrt{-2}`$, $`\partial^r f = q_r(1)\, G^r f`$; $`q_r(1)`$ for $`r \le 7`$ | formalized with hypotheses, at every $`r`$ | Jacobi's $`D\log\theta_i`$, Ramanujan's equation, $`y(\sqrt{-2}) = 1`$ and $`E_2^*(\sqrt{-2}) = (\theta_2^4 + \theta_3^4)(\sqrt{-2})/4`$ |
| (169) | the first step: Zagier's coefficients are $`\binom nr (\kappa + 2r)(\kappa + 2r + 2)\cdots(\kappa + 2n - 2)`$, so $`D^n f - \mathcal D^{[n]} f`$ has the factor $`\kappa + 2n - 2`$, which is $`p`$ at $`\kappa = 3`$, $`n = (p - 1)/2`$ | formalized, at every $`n`$ | none; Fermat, Lucas and Jacobi's $`\theta_3^2 = {}_2F_1`$ are cited for the rest |
| (172), (173) | Steps 1 and 2: the induction step $`\mathcal D^{[M+h]} f = \varepsilon(\mathcal D^{[M]} f + (2M + \delta - 1) P\, \mathcal D^{[M-1]} f)`$ at $`2h + 1 = 0`$, $`\delta = 0, 1`$, for any $`P`$; the bases from $`D^{h+1} f = \varepsilon Df`$ and $`D^h f = \varepsilon f`$ through the factor of (169); $`p = 0`$ gives $`2h + 1 = 0`$ | formalized with hypotheses, at every $`M \ge 1`$ | Fermat on the $`q`$-expansions; $`E_{p\pm1}`$ mod $`p`$, the division by the Hasse polynomial and Deuring are cited for the rest |
| (174) | over $`\mathbb Q(\sqrt{-3})`$, in [Law174.lean](../lean/ThetaLaws/Sqrt2/Law174.lean): Steps 1 and 2 of (172) for $`F_b`$, $`F_c`$; Step 2 from (47), $`\mathcal D^{[n]} F_{b,c} = (b_n, c_n)(t)\, G^n F_b`$ for the polynomials of Eta27; modulo $`b_h = \varepsilon \hat H`$, $`2 s_{n+h+1} = (2n+2)\, b_{h+1} s_n + b_h w`$ with $`w`$ explicit, for $`s = b, c`$ | formalized with hypotheses, at every $`n`$; the recursion has a model in $`\mathbb Z/5`$; no model with $`G \ne 0`$ and the hypotheses of (47) is given | Fermat on the $`q`$-expansions; $`U \equiv V E_{p-1}`$ as forms; Eta27's Step 2 hypotheses on $`t`$, $`G`$, $`P`$, $`F_b`$; the Hasse polynomial, Deuring and Katz are cited |
| (174) | over $`\mathbb Q(\sqrt{-7})`$: Step 2 from RVZ §7 as a hypothesis; modulo $`\hat H = H_7`$, $`b_{k+h+1} = (2k+1)\, 2 b_{h+1} b_k + \varepsilon \hat H w`$ | formalized with hypotheses, at every $`k`$ | RVZ §7, $`f_{[n]} = 2(A/21)^n B\, b_n(x)`$; Fermat; $`U \equiv V E_{p-1}`$ as forms |
| (175) | Step 3 of (172) before the division, in [Law175.lean](../lean/ThetaLaws/Sqrt2/Law175.lean): $`U = V`$ as $`q`$-series from Steps 1 and 2 and $`24P + g = E_{p+1}`$; from $`U \equiv V E_{p-1}`$, $`q_{M+h} = \varepsilon \hat H q_M + (2M + \delta - 1)(c - \varepsilon \hat H \hat g) q_{M-1}`$; $`\varepsilon\hat H = q^{(1)}_h`$ gives (175); at $`y = 1`$ with $`c(1) = \varepsilon \hat H(1) \hat g(1)`$, $`m_{1,j+p-1} \equiv m_{1,p}\, m_{1,j}`$ | formalized with hypotheses, at every $`r`$ and both $`\delta`$; models at $`p = 5`$ with $`C = 2`$ and with $`C = 0`$; three mutants fail | $`E_{p+1} \equiv E_2`$, $`E_{p-1} \equiv 1`$ and the $`q`$-expansion principle that turn $`U = V`$ into $`U \equiv V E_{p-1}`$; Katz's unit-root splitting at split $`p`$; (168) for the form of Step 2 |
| (165) | the integrality of $`m_{n,j}`$: $`m_{1,j}^2 = 1`$ where $`3 = 0`$ from the congruence of (167) at $`p = 3`$, so $`m_{1,j} \ne 0`$; $`n^{2j+1} \cdot n s^2 = (n^{j+1} s)^2`$; the forms of $`z_0`$ and $`64n^2 z_0`$ of discriminant $`-512`$, primitive at 2 | formalized with hypotheses, at every $`j`$, $`n`$ and $`b`$ | the congruence of (167); the $`q`$-expansion principle, Shimura's period theorem and Shimura reciprocity are cited |
| (166), (170) | the consequences of the shift $`m_{n,J+p+1} \equiv (J + 1)\, C\, m_{n,J}`$ and $`m_{n,p} \equiv 0`$ in a ring where $`p = 0`$: the closed form $`m_{n,j+t(p+1)} = C^t (j + 1) \cdots (j + t)\, m_{n,j}`$, $`m_{n,J} = 0`$ where the bound of (166) is positive, and $`R_{n,J} = C^t R_{n,j}`$ where it is 0, given the units $`1, \ldots, p - 1`$ | formalized with hypotheses, at every $`n`$, $`j`$ and $`t`$ | the shift itself: Steps 1 and 2 are those of (172); the $`q`$-expansion principle, Deuring and Katz are cited |

Shimura's transformation formula and its form for $`\theta_0(z) - \theta_0(4z)`$ on $`\Gamma_0(16)`$, the Poisson step, the theta values at $`\sqrt{-2}`$, and the action of $`\gamma`$ and $`M`$ on the upper half-plane are not formalized, nor the division polynomial, the formal group, Deuring's theorem and the Grössencharakter of (160), nor the theta identities, the values at $`\sqrt{-2}`$ and the $`q`$-series congruences of (168) and (169), nor Step 3's inputs ($`E_{p\pm1}`$ mod $`p`$ and the $`q`$-expansion principle) and Step 4 of (172) and (173).

## Laws (13), (14) and (15)

[Cubic1315.lean](../lean/ThetaLaws/Cubic1315.lean) maps each theorem to its step of [cubic.md](../proofs/cubic.md#law-13), and prints its axioms at the end. $`\mathbb Z[\omega]`$ is integer pairs, and $`\mathbb C`$ is a ring with a conjugation and no zero divisors.

| Law | Step | Status | Hypotheses |
|---|---|---|---|
| (13) | $`9 S_p = a^2`$ with $`S_p \in \mathbb Z`$ gives $`S_p = c^2`$; $`S_p = 0`$ at $`p = n^3 - (n-1)^3`$, from the point $`(n, 1-n)`$ | formalized with hypotheses; models at $`p = 19`$ and 73 | Rosu's Proposition 4.11 and Theorem 1.2; RVZ's integrality; the torsion of $`E_p(\mathbb Q)`$; Coates–Wiles |
| (14) | Step 1: $`J = u \bar\pi_1`$ with $`N(J) = p`$, $`J \equiv -1`$ and $`\bar\pi_1 \equiv 1 \pmod 3`$ give $`J = -\bar\pi_1`$, so $`g^3 = -p\bar\pi_1`$ | formalized, at every $`p`$ | — |
| (14) | Step 2: $`\bar u = -\bar\chi(3) u`$ for $`u = R_p p^{2/3}/g^2`$, so $`u/(\sqrt{-3}\,\bar\chi(3))`$ is real with square $`9 S_p`$, and $`t_p = \pm c`$ | formalized with hypotheses; the hypotheses hold in $`\mathbb F_{11}[s]/(s^2 + 3)`$ at $`p = 19`$ ($`t_p = 3`$); four mutants fail | $`\bar R_p = \bar\chi(3)(\bar g/\bar\pi_1) R_p`$, from Poisson summation, the Fricke involution and Rosu's Lemmas 6.4, 5.4 and Proposition 5.6; $`g\bar g = p`$; $`\bar\chi(3)^3 = 1`$ |
| (15) | Steps 1, 3, 4, 5 at $`\mathfrak P \mid \pi_1`$: $`81\sigma t_p^3 = (\ell!\, B_{(p-1)/9})^3`$, so $`t_p^3 = \xi^3`$; with RVZ's $`t_p^2 = \xi^2`$, $`t_p = \xi`$ | formalized with hypotheses, in any reduced ring; models at $`p = 19`$ ($`t_p = \xi = 0`$) and 73 ($`t_p = \xi = 1`$); five mutants fail | $`81\sqrt{-3}\,t_p^3 = \bar\pi_1 (\eta_\chi/\eta)^3`$; Katz's comparison, $`(\eta_\chi/\eta)^3 E_{p-1}^2 \equiv B^3_{(p-1)/9}`$; $`E_{p-1}(\mathcal C) \equiv (3/p)\bar\pi_1`$; Stickelberger; RVZ's Theorem 3 and $`t_p^2 = S_p`$ |

The first line of (21), the second line of (21), the mod $`p^2`$ lines, Rosu's lemmas, Poisson summation, Katz's comparison, Stickelberger's congruence and RVZ's theorems are not formalized.

## Law (19)

[ThetaLaws.lean](../lean/ThetaLaws.lean) maps each theorem to its step of [cubic.md](../proofs/cubic.md): the norms and parities of the Poisson step, its phase, the $`(-2/N\beta)`$ weights, the constants $`c_\varphi`$, the orbit sums, and Hecke's Fourier coefficients term by term up to $`M = 200`$. Hecke's limit and expansion and Poisson summation are hypotheses. [Composite19.lean](../lean/ThetaLaws/Composite19.lean) carries the phase, the class weights and the $`(-2/N\beta)`$ table to the lines of composite $`n`$ of [composite-19.md](../proofs/composite-19.md). It also proves the fourth line's weights $`(2/N\beta) = \pm(-2/N\beta)`$, its expansion up to $`M = 200`$, and the shift of its Poisson phase.

## Law (181)

[Hex181.lean](../lean/ThetaLaws/Hex181.lean) maps each theorem to its step of the (181) section of [composite-19.md](../proofs/composite-19.md#law-181): when $`\beta`$ is primary and its weight $`(-4/N\beta) = (-1)^{k/2}`$, Lipschitz's sine, Hecke's constant, the coefficients of $`S(v)`$ for $`N \le 300`$, the norm $`N(\gamma) = nct^2 - bMt + nM^2`$ and the phase of the Poisson step at $`\tau/2`$ with its sign $`(-1)^{t+M}`$, and the classes mod 2 that make the sum $`\Theta(4v) - A(v)`$. `models` checks the phase's hypotheses at every line of four $`n`$. [lean_hex181.txt](../results/lean_hex181.txt) has the axioms, the build time and sixteen mutants, each of which fails.

## Law (182)

[Hex182.lean](../lean/ThetaLaws/Hex182.lean) maps each theorem to its step of the (182) section of [composite-19.md](../proofs/composite-19.md#law-182): the class $`j(\beta) \equiv k \pmod 3`$ on the line and the rotation by $`\omega`$, Lipschitz's coefficients and Hecke's constants exactly in $`\mathbb Z[\omega]`$, the coefficients of $`B`$ and $`B_1`$ for $`N \le 200`$ and the vanishing of $`E_0`$, $`E^{16}_1`$ and $`E^{16}_2`$ for $`N \le 300`$, and the norm, classes and phase $`i^{(2x-1)M^2}`$ of the Poisson step at $`\tau'`$. `models` checks the hypotheses of the phase at every line of four $`n`$. [lean_hex182.txt](../results/lean_hex182.txt) has the axioms, the build time and sixteen mutants, each of which fails.

## Law (186)

[Sqrt7/Law186.lean](../lean/ThetaLaws/Sqrt7/Law186.lean) proves Step 5 of [sqrt-7-division.md](../proofs/sqrt-7-division.md): $`(a/7) = 1`$ at $`a \equiv 1, 2, 4 \pmod 7`$, $`(7/\lvert a \rvert) = \chi_{-4}(a)`$ for such odd $`a`$ by reciprocity, and $`(xy/n) = \chi_{-4}(x + y)`$ at $`n = x^2 + 7y^2`$ odd with $`\gcd(x, y) = 1`$, $`y \ne 0`$ and $`(x/7) = 1`$. The laws of the Jacobi symbol are the hypothesis `Jacobi` of Sqrt2; the formal group, Deuring's theorem and the Grössencharakter are cited. [lean_law186.txt](../results/lean_law186.txt) has the axioms, the build time and six mutants, each of which fails.

## Laws (236), (242), (249), (250) and the pairing of (233)

[AtkinLehner.lean](../lean/ThetaLaws/AtkinLehner.lean) maps each theorem to its step of [atkin-lehner.md](../proofs/atkin-lehner.md): the matrix of Lemma H with $`\det M = m`$, $`M\tau = \tau'`$, $`j(M, \tau) = \mu`$, $`\gamma = W_m M^{-1}`$ integral of determinant 1 and the two identities for $`\delta`$; Lemma S; Lemma P through $`(v/p) = 1`$ at $`p \equiv 1 \pmod 4`$ and $`(u/qN) = 1`$ at $`u^2 + qv^2 = 4a^2N`$; the residue map, the cross terms from (232) and the product over the primes of $`m`$, which gives $`\varepsilon_m`$; the matrix and symbol of the pairing of (233); the form and lattice of (249); the matrix and sign of (250); and over $`\mathbb Q(\sqrt{-2})`$ Lemma H at $`d = 8`$, Lemma P′ and $`\varepsilon_m`$ of (242). The hypotheses are the same `Jacobi`, (232) and its analog over $`\mathbb Q(\sqrt{-2})`$, and the normalization of Hashimoto, Long and Yang; Theorem AL, the transformation law of $`\theta_Q`$, Gauss's sum and the bijection of Gross–Kohnen–Zagier are cited on the page. [lean_atkin-lehner.txt](../results/lean_atkin-lehner.txt) has the axioms, the build time and twelve mutants, each of which fails.

## Law (232)

[PsiClasses.lean](../lean/ThetaLaws/PsiClasses.lean) proves Step 3 of [psi-reciprocity.md](../proofs/psi-reciprocity.md), [PsiReciprocity.lean](../lean/ThetaLaws/PsiReciprocity.lean) Steps 1, 2 and 4 from named hypotheses, and [AtkinLehner.lean](../lean/ThetaLaws/AtkinLehner.lean) takes (232) as a hypothesis.

| Law | Step | Status | Hypotheses |
|---|---|---|---|
| (232) | Step 3, the classes: a unit $`\equiv 1 \pmod 8`$ is a square in $`\mathbb Z_2`$ and in $`\mathbb Z_2[\omega]`$, $`\omega = (1 + \sqrt 5)/2`$, at every precision $`2^N`$, by one step in any commutative ring; a unit $`\equiv z_0^2 \pmod 8`$ is a square; for odd $`x, y`$, $`xy`$ is a square in $`\mathbb Z_2`$ exactly when $`x \equiv y \pmod 8`$, giving 4 classes $`1, 3, 5, 7`$ and 16 pairs at $`d = 7`$; in $`\mathbb Z_2[\omega]`$, $`xy`$ is a square exactly when its residue mod 8 is one of the 6 squares among the 48 residues of units ($`\mu_3 \times \{1, 5\}`$), and 8 residues of units are pairwise inequivalent and cover every unit, so $`V`$ has 8 classes where 2 is inert | formalized at every $`N`$, with the inverse of a unit mod $`2^N`$ proved; six mutants fail ($`5`$ is not a square in $`\mathbb Z_2`$, $`1 + 4\omega`$ is not one in $`\mathbb Z_2[\omega]`$, the 4 classes of $`\mathbb Z_2`$ do not cover the units of $`\mathbb Z_2[\omega]`$, one $`\mathbb Z_2`$ coordinate does not give the classes at $`d = 7`$, the step identity without a term) | none; $`\mathcal O_K \otimes \mathbb Z_2 = \mathbb Z_2 \times \mathbb Z_2`$ at $`d = 7`$ and $`= \mathbb Z_2[\omega]`$ where 2 is inert are taken from the page |

| (232) | Step 1: from the product formula $`\prod_v (x, y)_v = 1`$ over every list of places holding those where the symbol is $`-1`$, and $`(x, y)_v = (x/v)`$ for a unit $`x`$ and a uniformizer $`y`$ and $`= 1`$ for two units at the odd places, $`\prod_{v \mid 2} (\alpha, \beta)_v = (\alpha/\mathfrak q)(\beta/\mathfrak p)`$ and $`\prod_{v \mid 2} (\sqrt{-d}, \alpha)_v = (\sqrt{-d}/\mathfrak p)`$ (`two_ind`); with $`(N\alpha, N\beta)_{\mathbb Q_2} = \chi(\alpha)\chi(\beta)`$, (232) holds exactly when $`H(\alpha, \beta) = (N\alpha, N\beta)_{\mathbb Q_2}\, S(\alpha)^{\chi(\beta)} S(\beta)^{\chi(\alpha)}`$ (`step1`) | formalized with hypotheses, over any set of places | the product formula, the local values at odd places, that $`(\alpha) = \mathfrak p`$, $`(\beta) = \mathfrak q`$, $`(\sqrt{-d})`$ are primes and $`\alpha, \beta`$ are squares mod $`\sqrt{-d}`$ |
| (232) | Step 2: on the 2-adic units, $`H`$, $`(N\cdot, N\cdot)_{\mathbb Q_2}`$ and $`S(\cdot)^{\chi(\cdot)}`$ are bimultiplicative, so the ratio $`D`$ is (`D2_bi`) and takes the same value at $`x`$ and $`y`$ when $`xy = t^2`$ (`D2_sq_left`, `D2_sq_right`); $`D`$ at $`\alpha, \beta`$ is the same function of the classes (`dform_eq`) | formalized with hypotheses, over any group of units | the bimultiplicativity of the Hilbert symbols at the places over 2 and of $`\chi`$ |
| (232) | Step 4 and the conclusion: if the classes of `reps` cover the units and each pair of classes holds a pair of generators of the setting with (232) (the script), then (232) holds at every pair of the setting (`psi232`); the covering is proved for the 16 classes of $`\mathbb Z_2^\times \times \mathbb Z_2^\times`$ at $`d = 7`$ and the 8 classes of $`\mathbb Z_2[\omega]^\times`$ where 2 is inert, from PsiClasses.lean (`psi232_d7`, `psi232_inert`) | formalized with hypotheses; the hypotheses hold together in a model with trivial 2-adic part (`plain_psi232`) and in a model of Steps 1 and 2 where $`\chi \ne 0`$ and $`S(\alpha) = -1`$ (`rich_step1`); seven mutants fail (no product formula, units with symbol $`-1`$, a flipped $`(x/v)`$, $`\alpha`$ not a square mod $`\sqrt{-d}`$, $`(N\alpha, N\beta)_{\mathbb Q_2}`$ dropped, $`D`$ not bimultiplicative, and one class not covered) | the check of [psi_reciprocity.py](../laws/psi_reciprocity.py) at the split primes below 1,000, entered as `chk`; for $`\mathbb Z \times \mathbb Z`$ and $`W`$ that the symbols are trivial on 2-adic squares |

Hilbert's reciprocity law, the local values of the symbols and the check of [psi_reciprocity.py](../laws/psi_reciprocity.py) are not formalized: they are the hypotheses above.

## Law (187)

[ClassOne/Law187.lean](../lean/ThetaLaws/ClassOne/Law187.lean) proves the closed form on [class-one-division.md](../proofs/class-one-division.md) at every $`d \equiv 3 \pmod 4`$: $`(d/\lvert a \rvert) = \chi_{-4}(a)\, (a/d)`$ by reciprocity, $`(-d/N) = 1`$ at $`MN = u^2 + dv^2`$, $`(xy/n) = \chi_{-4}(x + y)`$ at $`n = x^2 + dy^2`$ and $`(x/d) = 1`$, which is `law186_symbol` at $`d = 7`$, and $`(d \cdot ac/n)`$ at $`a`$, $`c`$ even and, at $`d \equiv 3 \pmod 8`$, odd. The hypothesis is the same `Jacobi`; the formal group, Deuring's theorem and the Grössencharakter are cited. [lean_law187.txt](../results/lean_law187.txt) has the axioms, the build time and seven mutants, each of which fails.

## Law (183)

[Fermat183.lean](../lean/ThetaLaws/Fermat183.lean) maps each theorem to its step of the (183) section of [composite-19.md](../proofs/composite-19.md#law-183), and at $`m = n`$, $`n' = 1`$ to the proof of (20) on [cubic.md](../proofs/cubic.md#law-20): the sixth roots mod 3, the rotation $`G_a(\omega\mathfrak b) = \omega^{a+1} G_a(\mathfrak b)`$ and $`F = (G_1 + G_3 + G_5)/6`$, the class of $`\beta`$ mod 3 on the line, Hecke's table for $`G_5`$ and the coefficients of $`B`$ for $`N \le 200`$, the table of $`\kappa`$ at every $`(m, n')`$ mod 9 and the coefficients of $`\Theta_3`$ for $`N \le 200`$, and the class of $`h`$, the norms, the classes mod $`\sqrt{-3}`$ and the phases mod $`6m`$ and $`2m`$ of the Poisson step, stated for any odd $`h`$ and $`K`$ so that Powers uses them at every conductor. `models` checks the hypotheses at every line of four $`n`$. Hecke's limit and expansion, Poisson summation, the values of $`L(s, \chi_{-3})`$ and Hecke's root number are hypotheses. [lean_fermat183.txt](../results/lean_fermat183.txt) has the axioms, the build time and twenty-five mutants, each of which fails.

## Law (176)

[Sqrt7.lean](../lean/ThetaLaws/Sqrt7.lean) maps each theorem to its step of [sqrt-7-lines.md](../proofs/sqrt-7-lines.md): the membership of the lines, the norm $`N(\alpha) = 8n\, N(\gamma)`$ and the phase mod $`2m`$ of the Poisson step, the weight $`(2mj + kn'x/7) = (j/7)`$, the Gauss sum of $`\chi_{-7}`$ as $`g^2 = -7 + \Phi_7`$ and $`g(X^\nu) = (\nu/7)\, g`$ in $`\mathbb Z[X]/(X^7 - 1)`$, the coefficients of the expansion for $`N \le 300`$, and the constants, with Rodriguez Villegas and Yang's $`\kappa`$. Hecke's limit, the sign of the Gauss sum, Lipschitz's formula and Poisson summation are hypotheses. [lean_sqrt7.txt](../results/lean_sqrt7.txt) has the axioms, the build time and the mutants.

## Law (180)

[Powers.lean](../lean/ThetaLaws/Powers.lean) maps each theorem to its step of [power-lines.md](../proofs/power-lines.md): the membership of the lines $`m\mathbb Z + (A_0 + n'\theta)\mathbb Z`$ with $`n' = \gcd(u - 1, N)`$, the four congruences that replace $`1 - u`$ prime to $`m`$, the primary elements over $`\mathbb Q(i)`$ and of (181), the classes mod 3 of (182), the congruence and the classes mod 3 and mod 9 of (183), and that the squarefree lattice fails where a prime divides $`m`$ and $`A_0`$. The phases of the Poisson steps come from those of Inert2, Gaussian, Sqrt2, Composite19, Hex181 and Hex182 at $`n' = 1`$, with the terms in $`N`$ added, and from those of Fermat183 at $`h = 2\bar v + n'`$ and $`K = 2A_0 - n'`$. `models` checks every hypothesis at every line of 19 $`(N, b)`$ over the four kinds of field, `members` the line set against the lattice, and `old_shapes` three counterexamples, `roots182` the shifts $`b_3`$, and `models183` the hypotheses of (183) at every line of three $`N`$. [lean_powers.txt](../results/lean_powers.txt) has the axioms, the build time and thirty-two mutants, each of which fails.

## Law (179)

[Sqrt7N.lean](../lean/ThetaLaws/Sqrt7N.lean) maps each theorem to its step of [sqrt-7-conductors.md](../proofs/sqrt-7-conductors.md): the membership of the lines $`m\mathbb Z + (A_0 + n'\sqrt{-7})/2\, \mathbb Z`$ with $`n' = \gcd(u - 1, N)`$ and their parity at odd $`m`$, the norm $`N(\omega + r) = 4N^2c`$ and the ideal $`2N\mathbb Z + \beta_0\mathbb Z`$, and the phase mod $`2m`$ at $`m`$ odd and even. A counterexample shows that the phase at odd $`m`$ needs $`X`$ even. `models` checks every hypothesis at every line of nine $`N`$, 2-power ones included, `members` the line set against the lattice at five $`N`$, and `old_shape` that (176)'s lattice fails at $`N = 121`$. The expansion and the weight are those of (176). [lean_sqrt7n.txt](../results/lean_sqrt7n.txt) has the axioms, the build time and thirteen mutants, each of which fails.

## Law (178)

[Gaussian.lean](../lean/ThetaLaws/Gaussian.lean) maps each theorem to its step of [gaussian-lines.md](../proofs/gaussian-lines.md): the membership of the lines and when their elements are primary, the ideal $`n\mathbb Z + \beta_0\mathbb Z`$ and the norms of the Poisson steps, the cancellation of the odd frequencies by $`\pm\alpha`$ and by $`i\alpha`$, and the phases at $`b`$ odd, at $`b`$ even and over all $`k, l`$. Counterexamples show that the first needs $`x`$ odd and the second the sign $`(-1)^t`$. It proves the coefficients of the four expansions for $`N \le 300`$, with $`\Theta'(v) = \Theta(2v + \tfrac12)`$, Hecke's constants and the constants. Hecke's limit, Lipschitz's formula, Poisson summation, primary generators, Jacobi's $`r(N)`$ and $`\theta_3\theta_4(q) = \theta_4(q^2)^2`$ past 300 are hypotheses. [lean_gaussian.txt](../results/lean_gaussian.txt) has the axioms, the build time and the mutants.

[GaussianTau.lean](../lean/ThetaLaws/GaussianTau.lean) maps each theorem to its step of the $`\theta(\tau_n)`$ form on the same page, in the notation of (180): $`i\mathfrak b_u = \mathfrak b_{-u}`$, when $`i\beta`$ is primary, the phase of the Poisson step at $`b`$ even with its value mod 4, and the parities of $`K`$, $`R`$ and $`c`$. `rotations` checks the rotation at every line of $`N = 25`$, 65 and 125, and `tau_models` the hypotheses there with $`b`$ even. Hecke's limit, Lipschitz's formula, the expansion of $`E_0`$ and Poisson summation are hypotheses. [lean_gaussiantau.txt](../results/lean_gaussiantau.txt) has the axioms, the build time and twelve mutants, each of which fails.

## Law (177)

[Inert2.lean](../lean/ThetaLaws/Inert2.lean) maps each theorem to its step of [inert-2-lines.md](../proofs/inert-2-lines.md), at $`d = 11, 19, 43, 67, 163`$: the membership of the lines, the ideal $`n\mathbb Z + \beta_0\mathbb Z`$, the norm $`N(\alpha) = 4n\, N(\gamma)`$ and the phase mod $`2m`$ of the Poisson step, with a counterexample without the sign $`(-1)^t`$, the multiplicativity of $`(\cdot/d)`$ by Euler's criterion and the weight $`(2(2mj + kn'x)/d) = (j/d)`$, the Gauss sum of $`\chi_{-d}`$ as $`g^2 = -d + \sum_s X^s`$ in $`\mathbb Z[X]/(X^d - 1)`$, the coefficients of the expansion for $`N \le 300`$, and the constants. Hecke's limit, the sign of the Gauss sum, Lipschitz's formula, Poisson summation and $`(m/d) = 1`$ by quadratic reciprocity are hypotheses. [lean_inert2.txt](../results/lean_inert2.txt) has the axioms, the build time and the mutants.

## Law (47)

[Eta27.lean](../lean/ThetaLaws/Eta27.lean) maps each theorem to its step of [cubic.md](../proofs/cubic.md#law-47), and [lean_eta27.txt](../results/lean_eta27.txt) has the axioms and build time. Modular forms are elements of a commutative ring with a derivation, and weights are doubled so that every coefficient is an integer.

| Law | Step | Status | Hypotheses |
|---|---|---|---|
| (47) | Step 2: $`\mathcal D^{[n]} F_b = b_n(t)\, G^n F_b`$ and $`\mathcal D^{[n]} F_c = c_n(t)\, G^n F_b`$ | formalized, at every $`n`$ | the derivatives of Step 1 |
| (47) | Step 3: Zagier's formula for $`\partial^n`$ in terms of $`\mathcal D^{[r]}`$ | formalized, at every $`n`$ | $`D(1/y) = 1/(4\pi y^2)`$ |
| (47) | Step 6: $`b_n(0) = 0`$ unless $`3 \mid n`$, $`c_n(0) = 0`$ unless $`n \equiv 1 \pmod 3`$ | formalized, at every $`n`$ | — |
| (47) | Steps 4 to 6: the law | formalized with hypotheses | $`a(\rho_3) = 0`$ and $`E_2^*(\rho_3) = 0`$; the Fricke step 5; $`\partial\eta^3/\eta^3 = E_2^*/8`$ |

## Ternary forms and twists

[lean-ternary.md](lean-ternary.md) has the rows of [Ternary.lean](../lean/ThetaLaws/Ternary.lean), laws (26)–(31), (41)–(45), (51), (190), (255), (256), (257), (258), (259), (261) and (262).

## Congruences and root numbers

[Congruences.lean](../lean/ThetaLaws/Congruences.lean) maps each theorem to its step, and [lean_congruences.txt](../results/lean_congruences.txt) has the axioms and build times. No theorem uses `native_decide`; the class checks use `decide +kernel`.

| Law | Step | Status | Hypotheses |
|---|---|---|---|
| (39) | the four lines from (48) and (29), [hexagonal-congruences.md](../proofs/hexagonal-congruences.md) | formalized with hypotheses | (48), citing Hida–Tilouine and Betina–Hsieh; (29), citing Waldspurger in Purkait's form; the Chowla–Selberg value of $`\Omega`$; a period factor prime to $`p`$ |
| (40) | the first line | formalized with hypotheses | the same, and (42), citing Rodriguez Villegas–Zagier |
| (46) | the first two lines squared | formalized with hypotheses | the same, Euler's criterion and quadratic reciprocity |
| (131)–(133), (136) | Proposition T of [root-numbers.md](../proofs/root-numbers.md) | formalized with hypotheses | Tate's local constants, Hecke's triviality on $`K^*`$, Neukirch on tame symbols |
| (131), (136) | Lemma C and every class at $`d = 11, 19, 43, 67, 163`$: 5,760 cases | formalized with hypotheses | the symbol at 2, citing Neukirch and Hensel; the Gram matrix of PARI's `nfhilbert` at each field, entered; Lean builds a model of both |
| (131), (136) at $`d = 7`$ | the class checks, at both places over 2 | formalized with hypotheses | Serre's formula III.1.2 at the two places over 2; the tame formula at $`\sqrt{-7}`$ |
| (132) at $`d = 2`$, (133) at $`d = 1`$ | the class checks of local.py | formalized with hypotheses | the symbol at 2, with the Gram matrix of `nfhilbert` entered; Lean builds a model of both |
| (133) at $`d = 3`$ | the class checks of chi0.py, and the finite check of Lemma E | formalized with hypotheses; Lemma E's check formalized | the same, and the tame symbol at $`\sqrt{-3}`$ |
| (127) | the check of 2,048 triples, Lemmas J and P, and the first claim of Proposition Q, [root-numbers-higher.md](../proofs/root-numbers-higher.md) | formalized with hypotheses; the second claim of Proposition Q not formalized | the quartic symbol at $`1 + i`$, from PARI's values on generators; the reduction type from Tate's algorithm; Ireland–Rosen on Jacobi and Gauss sums; Tate (3.2.6.2) |
| (127) | Neukirch II (5.5) for Proposition Q, in [GaussHensel.lean](../lean/ThetaLaws/Congruences/GaussHensel.lean) and [QuarticElem.lean](../lean/ThetaLaws/Congruences/QuarticElem.lean): for every $`N`$ and every $`u \in \mathbb Z[i]`$ with $`u \equiv 1 \pmod{32}`$ there is $`z \equiv 1 \pmod 8`$ with $`z^4 \equiv u \pmod{2^N}`$, so $`1 + 32\mathcal O`$ consists of fourth powers in $`\mathbb Z_2[i]`$ (the step, for every $`N`$, is an identity in any commutative ring); an odd Gaussian integer is invertible mod $`2^N`$; a pairing on pairs $`(\alpha, y)`$ with values in $`\mathbb Z/4`$, bimultiplicative on exact products and locally constant in $`y`$, depends on $`y`$ only mod 32, and its classes mod 32 satisfy the fields `lt`, `mul_left` and `mul_right` of `Quartic.Symbol4` | formalized at every $`N`$; mutants fail ($`1 + 8i`$ is not a fourth power mod 32, the step identity without its $`s g`$ term, the class of a product is not the product of the classes, `mul32` with 1 for 31); [QuarticElemJoin.lean](../lean/ThetaLaws/Congruences/QuarticElemJoin.lean) builds `Quartic.Symbol4` from such a pairing and PARI's values and applies `law127_finite` | the pairing on elements: bimultiplicative (Neukirch V (3.2)) and locally constant; PARI's values; the model $`2\alpha\beta`$ shows the hypotheses can hold |
| (130) | Proposition S | partly formalized: the induction | the check of 414,305,280 cases |
| (53), (58), (62), (63) | the table and $`(\ast)`$ of Corollary Q, [congruences.md](../proofs/congruences.md), at the five fields where 2 is inert | formalized with hypotheses; not at $`d = 7`$ or 2 | the symbol at 2; $`\zeta_E^2 = -1`$ of Lemma A |
| (56) | Lemma K, the table of $`\kappa_d`$ | formalized with hypotheses | Hecke's trick; the kernel polynomial of PARI's `ellisomat`, entered |
| (52)–(63) | the last step of Theorem C, Wilson's pairing, and Corollary Q squared | formalized with hypotheses | (4.13) of Betina–Hsieh at both characters; Lemma H; $`\varepsilon(0, \lambda)^2`$; Wilson's theorem |

Where the formal statements are weaker:

- The class checks prove identities among exponents of $`\zeta_8`$. Tate's evaluation of each local phase, the phase of an exact Gauss sum, and Gauss's sign at $`\sqrt{-d}`$ are built into the computation, not derived.
- Proposition T and the class checks are separate theorems, which Lean does not join.
- The quartic symbol at $`1 + i`$ of (127) is a hypothesis; `Models.symbol4` builds one with PARI's values, so it is consistent, but Lean does not identify it with the Hilbert symbol.

## Trivial zeros and integrality

[Integrality.lean](../lean/ThetaLaws/Integrality.lean) maps each theorem to its step of [congruences-4.md](../proofs/congruences-4.md) and [congruences-5.md](../proofs/congruences-5.md), and [lean_integrality.txt](../results/lean_integrality.txt) has the axioms and build times. No theorem uses `native_decide`. A valuation is a function `v : F → ℤ` that adds on products, with fractional valuations scaled to integers.

| Law | Step | Status | Hypotheses |
|---|---|---|---|
| (56) | Corollary S: the squared line from Theorems C and D, with $`(j!)^2`$, the ratio of the $`\varepsilon`$-factors, the period ratio $`1/4`$ and $`(\bar\pi_{\mathfrak p}/\pi_{\mathfrak p})^j p^{-j} = \pi_{\mathfrak p}^{-2j}`$ | formalized with hypotheses | Theorem D, from Hida–Tilouine and Betina–Hsieh (4.13); the value of $`F_0`$ from Corollary Q; Tate (3.2.6); Lemma A |
| (57), (59)–(63) | Lemmas R and W′: the products of local phases at $`\infty`$, $`\mathfrak p`$ and $`v`$ | formalized with hypotheses | Tate (3.5.4), (3.2.5), (3.2.6.1) and (3.2.6.2); $`g(\psi)g(\bar\psi) = \psi(-1)p`$ |
| (57), (59)–(63) | Theorem I: the constant of $`\tilde N`$ in each law, the valuations at $`\ell`$, at $`d`$ and at 2, and part 3 | formalized with hypotheses | Lemma A; Serre–Tate; the integrality of the slope sums, from Silverman VII.3.1; Theorem C or C\* |
| (57), (59)–(63) | Lemma E: the telescoping sum and the chord and tangent slopes | formalized with hypotheses | Rubin's 7.12 and 7.15 |
| (52)–(63) | Theorem C\*: the division step and the last step, joined to Theorem V for $`\varepsilon = \chi_E`$ | formalized with hypotheses | Weierstrass division, from Washington 7.1 and 7.3; Katz; Tate (3.2.6.2); Theorem V's hypotheses |
| (63) | Theorem V of congruences-5.md: the Euler factors of the family, the valuation of $`R_n`$, and the vanishing | formalized with hypotheses | Hida–Tilouine Theorem II with (4.13); Katz 8.7.3, 9.4.7 and 10.4.10; Tate (3.2.6.2); the two $`p`$-adic limits |
| (63) | Lemma L: the split formula, the filter by $`\chi_E`$, the Newton polygon of $`[\sqrt{-d}]`$ and $`v_d(Y_e) \ge 1/2`$ | formalized with hypotheses | Rubin 7.12 and 7.15; Serre–Tate; the formal group and its Teichmüller coordinate; the expansion of the chord slope |
| (63) | Theorem I′: $`\tilde N`$ integral at $`d`$, at $`p`$ and at every other $`\ell`$ | formalized with hypotheses | the above, and Theorem C\* |
| (63) | Theorem I′, the last step, in [IntegralAtEveryPrime.lean](../lean/ThetaLaws/Integrality/IntegralAtEveryPrime.lean): $`\tilde N \in \mathbb Q`$ as $`\tilde N \cdot \mathrm{den} = \mathrm{num}`$ for a `Rat`, integral at $`d`$ (`at_d_full`), at $`p`$ (`at_p`) and at every other prime (`at_good_E`), has denominator 1, so $`\tilde N \in \mathbb Z`$; and a rational number whose denominator has no prime factor is an integer | formalized with hypotheses, at every prime: the hypotheses of the three theorems enter as structures `AtD`, `AtP` and `AtGood`; two mutants fail (integral at every prime but 2, and a valuation with $`v_\ell(\ell) = 0`$) | one ultrametric valuation per prime that extends the $`\ell`$-adic one ($`v_\ell(\ell) \gt 0`$, $`v_\ell(m) = 0`$ for $`\ell \nmid m`$), characteristic 0, and the rationality of $`\tilde N`$ (Theorem I part 1, as $`\tilde N \in \mathbb Q`$; the Galois argument is `part1_galois`); the hypotheses are not shown consistent |

Where the formal statements are weaker:

- The ring standing for $`\mathbb C_p`$ is any commutative ring, and the phases and valuations are abstract.
- $`c_2 = 2`$ enters only through the value of $`F_0`$, which rests on the page and xsq.py.
- Lemma R is joined to Corollary S, Lemma E to the slope hypothesis of Theorem I at split $`p`$ and in (63), and Theorem V to Theorem C\*. Part 3 of Theorem I still takes Theorem C's integrality as a hypothesis.
- The two limits of Theorem V are hypotheses; a $`p`$-adic limit is modeled as a sequence whose distance to the limit has valuation tending to infinity.
- Power series in Theorem C\* are modeled by their values on the maximal ideal.

## Weights

[Weights.lean](../lean/ThetaLaws/Weights.lean) maps each theorem to its step and says where each statement is weaker than its page, and [lean_weights.txt](../results/lean_weights.txt) has the axioms and build times. A valuation $`v(x) \ge m`$ is `Dv b m x`, $`x \in b^m R`$, in any commutative ring $`R`$ that stands for $`\mathfrak D`$. No theorem uses `native_decide`.

| Law | Step | Status | Hypotheses |
|---|---|---|---|
| (59)–(61) at inert $`p`$ | the arithmetic of [inert-p.md](../proofs/inert-p.md): the weights $`r_e = k_{e'}`$, $`e \mapsto -pe`$ without fixed points, $`\sum_e (r_e - 1) = (p^2 - 1)f/2`$, coverage exactly at $`p \gt 2n`$ and, for Rubin's Theorem 4 alone, $`p \gt 3n`$, the estimates of Lemma R and the exponents of Theorem R | formalized, at every prime $`p \ge 5`$ and every $`n`$ | none; Rubin's theorems are not formalized |
| (134), (135), (137) | Lemma 2 and Theorem 1 of [weights-2-adic.md](../proofs/weights-2-adic.md) | formalized with hypotheses | Hida–Tilouine Theorem 5.1, (5.6a) and Lemmas 0 and 1, as the inclusion–exclusion they give |
| (137) | Lemmas 0, 3 and E, and the units $`\bar\alpha(1 - \alpha) \bmod 8`$ | formalized | the table of (123), entered |
| (137), each $`F_j`$ reached | Proposition R of [weights-2-adic.md](../proofs/weights-2-adic.md): one prime per class with $`\rho = 0`$ and $`m = 0`$, checked by computation, and Theorem 1 at an exact level | formalized with hypotheses | Lemma 11's matrix of local conditions at every unit, the cited theorems of (123), the trace of a quadratic twist at 2, Lemma 3, and Hida–Tilouine as above |
| (152) | Lemma 5 and Theorem 2 | formalized with hypotheses | Hida–Tilouine Theorem II at $`p = 2`$; $`\mathfrak D`$ a discrete valuation ring with uniformizer 2 |
| (152) | the law in a run | formalized with hypotheses | the above, and $`\nabla^3 Z_0 \equiv 0 \pmod{16}`$ from steps.py |
| (152) | Lemmas 4 and 6, Theorem 3 | partly formalized: the conductor parities only | — |
| (152) | Lemma 7 and Proposition S, the bound reached at every $`\ell`$ | formalized with hypotheses | the above; $`\lvert S \setminus T \rvert + \lvert T \rvert \le \lvert S \rvert`$ in Lemma 2; 2 not a unit; $`Z_0, \ldots, Z_{11}`$ mod $`2^{48}`$ at one run from heegner49.py, checked by `decide +kernel` |
| (156) | Theorem 4 of [weights-2-adic.md](../proofs/weights-2-adic.md): $`\rho \equiv 1 \pmod 8`$, one parity of $`j`$ or none, period 4 in $`\ell`$ at $`\lvert S \rvert \le 2`$, period 2 where $`8 \mid \nabla^2 Z_0`$ | formalized with hypotheses; the value $`(\rho - \kappa^2)/4`$ is not | (152) at $`\ell = 3`$ and Theorem 2 as above; $`Z_j \in \mathbb Z_2`$ as a set of values with residues 0 and 1; Lemma 7 for $`v(\nabla^m P) \ge m + 2`$ |
| (148) | Steps 1, 2, 3, 5 and 6 of Theorem W, [weights-p-adic.md](../proofs/weights-p-adic.md) | formalized; Step 4, Lemma H, partly | the curves' coefficients, entered |
| (148), (138), (142) | the laws from Theorem W | formalized with hypotheses | Theorem W, Hida–Tilouine Theorem II with Tate and Lemma H |
| (139) at $`a = 1`$ | (138) at $`j = 0`$ with $`p \mid N_{\mathfrak q}`$: $`E_0 \equiv 0`$, so $`X_{p-1} \equiv 0 \pmod p`$ | formalized with hypotheses | Theorem W; Lemma I, the integrality of $`X_0`$ from Burungale–Flach |
| (48), (49) at split $`p`$ | the avatars, the local factor, the periods and the sign | formalized with hypotheses | Tate (3.2.6.2), Betina–Hsieh (4.13), Euler's criterion, the sign of the Gauss sum |

Lean found one display false, $`1 - \alpha/2`$ at $`j = 0`$ on weights-2-adic.md, off by a factor 2, and the residue of $`X_7`$ on weights-p-adic.md, off in sign. Both are fixed; neither changes a law.

## Two-adic Selmer groups

[TwoAdic.lean](../lean/ThetaLaws/TwoAdic.lean) maps each theorem to its step of [two-adic.md](../proofs/two-adic.md), and [lean_two-adic.txt](../results/lean_two-adic.txt) has the axioms of all 578 theorems and the build times. Every check is `decide +kernel`. The scripts in [lean/scripts](../lean/scripts) export PARI's local data to Lean.

| Law | Step | Status | Hypotheses |
|---|---|---|---|
| (123)–(125) | Theorem 1, Lemmas 5 and 6, the floor | formalized with hypotheses | Burungale–Flach with Lemma 4, Cassels, Burungale–Tian |
| (120), (121), (126) | Lemma 9 and Section 6: from the structure of $`Ш[(1+i)^\infty]`$ to the laws | formalized with hypotheses | Burungale–Flach with Theorem 1 or the period of Section 6, Cassels, Burungale–Tian; the descent sequence and the structure of finite $`\mathbb Z_2[i]`$-modules; stated with $`\sigma'`$, as Lemma 10 is not formalized |
| (128), (129) | Section 6: from $`\lvert Ш \rvert`$ a square | formalized with hypotheses | Burungale–Flach with the period of Section 6, Cassels |
| (108), (109) | the step from $`\sigma`$ to $`\ker(L + \mathrm{diag}\, s) = 0`$ and $`\ker L = \{0, \mathbf 1\}`$, at any $`k`$ | formalized with hypotheses; the readings as $`\det = 1`$ and $`\mathrm{rank} = k - 1`$ are in the next row | Lemma 10, from the local images at $`1 + i`$; Theorem 1; those of (121) |
| (108), (109) | the readings, in [Laws108Det.lean](../lean/ThetaLaws/TwoAdic/Laws108Det.lean): over $`\mathbb F_2`$ at every $`k`$, $`\det`$ by elimination (the product of the pivots) and $`\mathrm{rank}`$ as the number of pivots, with $`\ker M = 0 \iff \det M = 1`$; the kernel of an $`r \times c`$ matrix has $`2^{c - \mathrm{rank}}`$ elements; $`\ker L = \{0, \mathbf 1\} \iff \mathrm{rank}\, L = k - 1`$ for $`L`$ with zero row sums; `law108_det` and `law109_rank` restate the two laws with $`\det`$ and $`\mathrm{rank}`$ | formalized at every $`k`$; four mutants fail (no pivot search, no correction term, nonzero rows for the rank, rows with nonzero sums); $`\det`$ is the Laplace expansion at every $`k`$, by the next row | — |
| (108), (109) | $`\det`$ is the Laplace determinant at every size, in [Laws108Lap.lean](../lean/ThetaLaws/TwoAdic/Laws108Lap.lean): the Laplace expansion $`\mathrm{lap}`$ along the first row of a $`k \times k`$ matrix over $`\mathbb F_2`$ expands in two rows as $`\sum_{j \ne b} u_j v_b H(j, b)`$ with $`H`$ symmetric (`lap_succ2`), so it is unchanged by swapping rows 0 and 1, vanishes on equal rows and is unchanged by adding row 0 to row 1; then by swapping any two rows and by adding row 0 to any row (`lap_swap`, `lap_add`); at a pivot $`\mathrm{lap}\,(k+1)\,M = \mathrm{lap}\,k\,(\mathrm{schur}\,p\,M)`$ (`lap_pivot`); so $`\det M = \mathrm{lap}\,k\,M`$ at every $`k`$ and $`M`$ (`detF_eq_lap`), $`\ker M = 0 \iff \mathrm{lap}\,k\,M = 1`$ (`det_iff_lap`), and `law108_lap` restates `law108` with the Laplace determinant | formalized at every $`k`$; three mutants fail (an $`\mathrm{or}`$ for the sum, the column of the minor not shifted, a Schur complement that does not swap the pivot row to row 0) | — |
| (64), (69)–(76), (88)–(92) | the Selmer function $`\Psi`$ at $`d = 11, 19, 43, 67, 163`$ | formalized: Lean's $`\Psi`$ equals that of inert1.py at all 16,384 cases of each field | PARI's local data, entered: Gram matrices, $`\sigma`$, classes, images, units |
| (72), (73), (103)–(107) at $`n = 0`$, and (54) as (72) at one prime | Lemma 7, 320 cases, and $`\rho \ge 1`$ at every case at $`d = 43, 163`$ | formalized with hypotheses | PARI's data; the descent with Schaefer's Lemma 3.8; $`\dim \mathrm{Sel}_2 = 2\rho`$ |
| (64), (74) | Lemma 14 at $`d = 43, 163`$ | formalized with hypotheses | the above; Dedekind–Kummer and Hilbert reciprocity; the parity of $`w`$ |
| (69)–(71), (75), (76), (88)–(92), and (65), (66) as (75), (76) at one prime | Lemma 15: one sign $`\nu`$ per field, at every case and all eight generators | formalized with hypotheses | the above, and the rules of Lemma 15 for roots, classes and twists |
| (81) | the descent over $`\mathbb Q(\zeta_8)`$ of zeta8.py | formalized with hypotheses | PARI's data at $`\mathbb Q(\zeta_8)`$; reciprocity; Schaefer; Cassels; Lemma 13; Burungale–Flach; Burungale–Tian |
| (77)–(80) | the local facts of Lemma 13 at $`\sqrt{-2}`$, 16 classes | formalized | the laws of the Hilbert symbol; Lean recomputes the classes and symbols, and checks PARI's points |
| (77)–(80) | Lemma 13 at every $`k`$: the matrix of local conditions from the tame symbols at the $`\mathfrak p_i`$ and the symbols at $`\sqrt{-2}`$, its kernel twice that of $`R_s`$ or $`\hat R_z`$, and the laws | formalized with hypotheses | Schaefer's Lemma 3.8 with the local images; $`(\sqrt{-2}/\mathfrak p) = (2/p)_4`$ and $`((-2 + \sqrt 2)/p) = (2/p)_4(-4/p)_8`$; Hilbert reciprocity; $`\dim \mathrm{Sel}_{\sqrt{-2}} = 1 \iff \rho = 0`$; Burungale–Flach, Cassels, Burungale–Tian |
| — | rank over $`\mathbb F_2`$: the kernel of $`r`$ rows in $`\mathbb F_2^n`$ has $`2^{n - \mathrm{rank}}`$ vectors | formalized | — |
| (83)–(85), (93)–(102), (118) at $`d = 7`$ | Lemma 11 at every $`k`$: the 160 and 320 cases of redei7.py, the border moves, $`\dim \mathrm{Sel}_{z_7} = \dim \mathrm{Sel}_{\bar z_7}`$ by duality, and the same kernel at every choice of signs $`t`$ | formalized with hypotheses | $`\mathrm{Sel}_2 = \mathrm{Sel}_{z_7} \oplus \mathrm{Sel}_{\bar z_7}`$; Schaefer's Lemma 3.8 with reciprocity, as each Selmer group being the kernel of its matrix; Burungale–Flach, Cassels, Burungale–Tian; $`\dim \mathrm{Sel}_2 = 2 + 2\rho`$ |
| (68) | Section 8: each line is (83) or (84) at two primes, where $`\det M = \tau_1\tau_2 + \tau_1 c_{21} + \tau_2 c_{12}`$, with Hilbert reciprocity for $`c_{12} + c_{21}`$ | formalized with hypotheses | those of Lemma 11; the bits $`m`$, $`a`$, $`a'`$ for $`p_i \bmod 4`$, $`\pi_{\mathfrak n} \bmod 4`$ and $`\lambda_p \bmod 4`$ |
| (111)–(115), (118) over $`\mathbb Q(\sqrt{-3})`$ | Lemma 12 at every $`k`$: the 56 cases of redei3.py over $`\mathbb F_4`$, and the Frobenius | formalized with hypotheses | the $`\mathbb F_4`$-structure of $`\mathrm{Sel}_2`$; Schaefer as above; the same citations, with $`v_2(Y_u) = g + v_2\lvert Ш\rvert`$ |

Where the formal statements are weaker:

- In Lemma 13, the Legendre symbols at the $`\mathfrak p_i`$ and the line's class of $`D`$ enter as data.
- The reductions to $`\Psi_0`$, $`\Psi`$ and the Selmer dimension, by descent and reciprocity, are hypotheses.
- PARI's tables are tied to the true local data only by a hypothesis. Lean checks that they are consistent, not where they come from.

Lean also found that inert1.py, inert2.py and two-adic.md counted 32,768 cases per field. There are 16,384 per field; 32,768 is the total at $`d = 43`$ and 163.

## Pairings

[Pairing.lean](../lean/ThetaLaws/Pairing.lean) maps each theorem to its step of [two-adic-2.md](../proofs/two-adic-2.md) for (82) and Section 8 of [two-adic.md](../proofs/two-adic.md) for (67), and [lean_pairing.txt](../results/lean_pairing.txt) has the axioms and build times. No theorem uses `native_decide`. The check of (82) dominates the build, at about 900 s under load.

| Law | Step | Status | Hypotheses |
|---|---|---|---|
| (82) | the Hilbert criteria at $`\nu`$ and in $`L_w`$, the cones and their tangent planes, and primitivity at $`1 \mp \nu`$ | formalized | — |
| (82) | both identities at every class of $`\beta`$ mod $`\nu^8`$ with $`N(\beta) \equiv 9 \pmod{16}`$, 8,192 in each row; the control fails | formalized | eight exact cone points from a Python search, entered and checked |
| (82) | the classes cover $`\mathcal O_w^*`$, and the check carries over to $`K_\nu`$ | formalized with hypotheses | Hensel (O'Meara 63:1); the symmetry and multiplicativity of the Hilbert symbol |
| (82) | $`(\sigma/\mathfrak P) = -(2/p)_8 = (\sigma, \beta)_w`$ | formalized with hypotheses | Euler's criterion, the octic symbol, Hilbert reciprocity in $`L`$ and $`L'`$ |
| (82) | $`\Theta_2(\nu, \nu) = -(2/p)_8`$, the step to Ш, and the law | formalized with hypotheses | Fisher's Theorem 2.1 and formula; Lemma 13, Cassels, Burungale–Flach, Burungale–Tian |
| (67) | the constants of cassels7.py and the point of the reciprocity step | formalized | — |
| (67) | $`\langle \Lambda, \Lambda' \rangle = (s/\mathfrak p)_4 (z_7/\mathfrak p)`$, the step to Ш, and the law | formalized with hypotheses | Cassels's pairing, as restated by Wang and by Fisher; tame symbols and Hilbert reciprocity; the local data at the places over 2 |
| (67) | $`A_v = R_v`$ at both places over 2: 2,048 classes mod 64 at $`z_7`$ and 1,536 at $`\bar z_7`$, and points of $`D_{\Lambda'}`$ over $`\mathbb Q_2`$ | formalized with hypotheses | Hensel's lemma and Serre's formula for the Hilbert symbol over $`\mathbb Z_2`$; the criterion for $`(\gamma\sigma, \beta)_w`$ at units, checked against PARI's `nfhilbert` |
| (82) | primitivity of the cone points and planes at every odd prime; the discriminants and resultant of $`V`$ and $`W`$ | formalized with hypotheses | a prime element of $`\mathbb Z[\nu]`$ |

Where the formal statements are weaker:

- Fisher's formula enters at $`f = L_A/L_B`$. That this ratio is a pushout of $`T`$ is Fisher's Lemma 7.1, as two-adic-2.md shows, and the hypothesis carries it with the formula.
- $`K_\nu`$ is an abstract ring described by its hypotheses, not a constructed field. The global objects, $`E_D`$, its Selmer groups, $`\Theta_2`$ and $`V_1`$, are values the hypotheses constrain.
- Primitivity is proved for prime elements of $`\mathbb Z[\nu]`$, without the fact that $`\mathbb Z[\nu]`$ is a principal ideal domain. Good reduction of $`C_2`$ at the odd places stays inside Fisher's formula.
- $`\mathbb Z_2`$ and the completions $`M_w`$ are structures with cited properties, not constructed.
- The points of $`D_{\Lambda'}`$ are not joined to (67): its Selmer group stays inside the hypothesis on Ш.

## The Jacobi symbol

[JacobiModel.lean](../lean/ThetaLaws/Congruent/JacobiModel.lean) builds `Jacobi.model : Jacobi`, a Jacobi symbol $`(a/n)`$ for odd $`n \gt 0`$ with every field of [Jacobi.lean](../lean/ThetaLaws/Congruent/Jacobi.lean) proved. It contains a proof of quadratic reciprocity in core Lean, so every theorem that takes `(S : Jacobi)` holds for a real symbol. `Jacobi.model` uses only `propext`, `Classical.choice` and `Quot.sound`.

The route is Gauss's lemma and Eisenstein's lattice count. Each step is in its own file:

```
Congruences/Prime.lean              Euclid's lemma, Fermat's little theorem
Congruent/Legendre.lean             (a/p) by Euler's criterion; Euler, product, period, (-1/p)
Congruent/ListSum.lean              sums over lists, the swap of a double sum
Congruent/Gauss.lean                Gauss's lemma; Eisenstein's form, a odd
Congruent/Lattice.lean              the lattice count
Congruent/Reciprocity.lean          (2/p); (q/p)(p/q) for distinct odd primes
Congruent/JacobiModel.lean          the product over the prime factors; Jacobi.model
Congruent/JacobiLaws.lean           Law2, Law3, Law8, Law16, Law1112 at Jacobi.model
Congruent/SymbolModels.lean         GSym.model; Law3Sym and TwistPhase at it
Congruent/WSymModel.lean            WSym.model; Law910 at it
Sqrt2/JacobiLaws.lean               (157)-(160), (163), (164) at Jacobi.model
Sqrt7/JacobiLaws.lean               Law186
ClassOne/JacobiLaws.lean            Law187
AtkinLehnerJacobi.lean              AtkinLehner and AtkinLehnerPair
Ternary/JacobiLaws.lean             JacobiReciprocity, SecondSupplement, EulerCriterion
```

- The Legendre symbol is defined by Euler's criterion. The criterion is then a theorem, from Fermat's little theorem, and `leg_unique` says that a value in $`\{-1, 0, 1\}`$ congruent to $`a^{(p-1)/2}`$ is the symbol. Multiplicativity, periodicity and $`(-1/p)`$ follow, with no count of squares.
- Gauss's lemma: $`x \mapsto \min(ax \bmod p, p - ax \bmod p)`$ permutes $`[1, (p-1)/2]`$, by the injectivity argument of the proof of Fermat's little theorem. Comparing the products gives $`(a/p) = (-1)^\mu`$. Comparing the sums gives $`\mu \equiv \sum \lfloor ax/p \rfloor \pmod 2`$ for odd $`a`$.
- With $`a = 2`$, $`\mu = h - \lfloor h/2 \rfloor`$ for $`h = (p-1)/2`$, and $`(2/p) = 1`$ exactly when $`p \equiv \pm 1 \pmod 8`$. For distinct odd primes the lattice count $`\sum \lfloor qx/p \rfloor + \sum \lfloor py/q \rfloor = \frac{p-1}{2} \cdot \frac{q-1}{2}`$ gives reciprocity. Zolotarev's lemma was not used, since core Lean has no sign of a permutation.
- `jac a n` divides out `minFac n` with a fuel of `n` steps, so `decide` evaluates it. `jac_prime_mul` says $`(a/pk) = (a/p)(a/k)`$ for any prime $`p`$, whichever prime factor is divided out first. Each field is an induction on the prime factors of $`n`$ (`odd_ind`). Reciprocity for odd coprime $`m`$ and $`n`$ is first proved for $`n`$ prime, by induction on $`m`$, and then for $`n`$ by induction on its factors.
- `jac_examples` checks by `decide` the values $`(2/15) = 1`$, $`(7/15) = -1`$ and $`(-1/21) = 1`$ of [jacobi.py](../proofs/multiplier/jacobi.py), and ten more, with the zeros at $`\gcd(a, n) \gt 1`$.

Theorems that hold without a `Jacobi` hypothesis:

| Folder | File | Theorems at `Jacobi.model` |
|---|---|---|
| Congruent | [JacobiLaws.lean](../lean/ThetaLaws/Congruent/JacobiLaws.lean) | `law2_symbol`, `law2_multiplier`, `law3_even_symbol`, `law3_even_multiplier`, `law8_multiplier`, `law8_half`, `law16_dn`, `second_supp`, `t_residue` |
| Sqrt2 | [JacobiLaws.lean](../lean/ThetaLaws/Sqrt2/JacobiLaws.lean) | the symbols, multipliers and phases of (157)–(160), (163) and (164) |
| Sqrt7 | [JacobiLaws.lean](../lean/ThetaLaws/Sqrt7/JacobiLaws.lean) | `qr7`, `seven_sym`, `law186_symbol` |
| ClassOne | [JacobiLaws.lean](../lean/ThetaLaws/ClassOne/JacobiLaws.lean) | `d_sym`, `neg_d`, `symbol_xy`, `law187_even`, `law187_odd` |
| top | [AtkinLehnerJacobi.lean](../lean/ThetaLaws/AtkinLehnerJacobi.lean) | the lemmas of [AtkinLehner.lean](../lean/ThetaLaws/AtkinLehner.lean) and [AtkinLehnerPair.lean](../lean/ThetaLaws/AtkinLehnerPair.lean) that take `Jacobi`; `quartic_eq` and `law220` also without their Euler hypothesis |
| Ternary | [JacobiLaws.lean](../lean/ThetaLaws/Ternary/JacobiLaws.lean) | `JacobiReciprocity`, `SecondSupplement` and `EulerCriterion` |

Two of the symbols that the theorems of Congruent take as structures are modeled where they reduce to the Jacobi symbol:

- `GSym.model` in [SymbolModels.lean](../lean/ThetaLaws/Congruent/SymbolModels.lean) is the quadratic symbol of $`\mathbb Z[i]`$ at a primary $`\pi = x + yi`$ of norm $`n \equiv 1 \pmod 4`$ with $`\gcd(x, y) = 1`$: $`\chi(a + bi) = ((a + rb)/n)`$ with $`ry \equiv -x \pmod n`$. The last law, $`\chi(i) = (-1)^{(n-1)/4}`$, is `jac_sqrt_neg_one`, by induction on the prime factors of $`n`$. `law3_odd_symbol`, `law3_even_f`, `twist_f`, `twist_sign` and `cross_sym` follow, with $`\gcd(x, y) = 1`$ added where they had no such hypothesis.
- `WSym.model` in [WSymModel.lean](../lean/ThetaLaws/Congruent/WSymModel.lean) is the same for $`\mathbb Z[\omega]`$ at a prime of prime norm $`N \equiv 1 \pmod 4`$, with Euler's criterion from the Legendre symbol. `phase_f` and `third_lines` of Law910 follow, with the primality of the norm added.

Where hypotheses remain:

- The theorems keep their arithmetic hypotheses. Where one also takes a cited law, such as (232), Piccolo's criterion or the Atkin–Lehner transformation, that stays a hypothesis.
- `Law26Hyp` still has biquadratic reciprocity, so the theorems of Biquadratic that take it are not unconditional.
- `QSym` is the quartic symbol, which is not a Jacobi symbol. It has its own model, in [Classical inputs](#classical-inputs).
- The proof pages of (157)–(160), (186) and (187) above still say that the original theorems take `Jacobi`. They do; the files above apply them to `Jacobi.model`.

## Classical inputs

Several classical results entered the Lean files as hypotheses or structure fields. The files below prove them in core Lean, from Fermat's little theorem, Euler's criterion and the reciprocity of [The Jacobi symbol](#the-jacobi-symbol), and apply the theorems that took them. Each file ends with `#print axioms` for each theorem and model; none uses `sorryAx`, `native_decide` or an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

| Result | File | What follows |
|---|---|---|
| Wilson's theorem $`(p-1)! \equiv -1`$ | [Wilson.lean](../lean/ThetaLaws/Congruences/Wilson.lean) | `wilson` is the hypothesis of `reflection`, `half_sq` and `orbit_factorials`; `wilson_half` gives $`((p-1)/2)!^2 \equiv -(-1)^{(p-1)/2}`$ |
| Euler's criterion at 2 and 3, $`4^m \equiv (2/p)`$ and $`3^{2m} \equiv (p/3)`$ for $`p = 4m + 1`$ | [HexagonalClassical.lean](../lean/ThetaLaws/Congruences/HexagonalClassical.lean) | `law46_sq1`, `law46_sq2`, `lambda1_sq` and `law46_of_48_29_42` without the two Euler hypotheses, with $`r = (2m)!`$ |
| Euler's criterion and $`2^{2m} \equiv (-1)^m`$ | [Law16Classical.lean](../lean/ThetaLaws/Congruent/Law16Classical.lean) | `law16_constants` with $`\varepsilon = ((1 + r)/p)`$ |
| Euler's criterion, the definition of $`(2/p)_8`$ | [OcticClassical.lean](../lean/ThetaLaws/Pairing/OcticClassical.lean) | `SymbolsAtP.model` at every prime $`p \equiv 9 \pmod{16}`$; `sigma_symbol_model` |
| The Legendre symbol as a structure | [QuarticLinesClassical.lean](../lean/ThetaLaws/Congruences/QuarticLinesClassical.lean) | `Leg.model` at every odd prime; `lemmaM3_prime` |
| The quartic symbol | [QSymModel.lean](../lean/ThetaLaws/Congruent/QSymModel.lean) | `QSym.model`; `two_supp`, `one_sub_i_four`, `two_i`, `odd` and `even` of Law34 at it |
| The residue-ring facts of (11) and (12) | [Law1112Classical.lean](../lean/ThetaLaws/Congruent/Law1112Classical.lean) | `BaseC`, with `toBase`, `law11_classical`, `law12_classical` and models at $`p = 13`$ and $`73`$ |

**Wilson.** Each $`x \in [2, p-2]`$ pairs with its inverse $`x^{p-2}`$, which differs from $`x`$ because $`x^2 \equiv 1`$ forces $`x = 1`$ or $`p - 1`$. The product of a list closed under such a pairing is 1 mod $`p`$, by induction on its length.

**The residue ring of (11) and (12).** `Base` took, in the residue ring $`R`$ at $`\mathfrak P`$, the facts $`\beta^2 = -1`$ with $`\beta = ((p-1)/2)!`$, $`2^{12n} = 1`$, $`3^{6n} = 1`$, $`t^{6n} = 1`$ and the exponents `j12`, `e3` of the two Euler criteria. `BaseC` assumes only that $`p = 12n + 1`$ is prime and zero in $`R`$ and that $`R`$ has no zero divisors. Then $`2^{12n} = 1`$ is Fermat, $`3^{6n} = 1`$ is $`(3/p) = (p/3) = 1`$, $`t^{6n} = 1`$ is `t_residue` with Euler's criterion for `Jacobi.model`, and $`\beta^2 = -1`$ is `wilson_half`. The exponents exist because $`2^{4n}`$ is a cube root of 1, hence a power of $`\omega`$, and $`2^n`$ is a 12th root of 1, hence a power of $`\zeta = -\beta\omega^2`$: $`x^{12} = 1`$ gives $`x^4 \in \langle\omega\rangle`$ and $`x^3 \in \langle\beta\rangle`$, and $`x = x^4 (x^3)^3 = \zeta^{8a + 9c}`$. Cubic reciprocity for 2 stays in the reading of $`\varepsilon`$ as $`\omega^{e_3}`$.

**The quartic symbol.** For $`\pi = c + di`$ of prime norm $`p \equiv 1 \pmod 4`$, $`\varphi(x + yi) = x + y\iota`$ with $`\iota = -c\,d^{p-2}`$ is the reduction mod $`\pi`$, and $`\varphi`$ is injective on the units. $`(\alpha/\pi)_4`$ is the unit $`u`$ with $`\varphi(u) \equiv \varphi(\alpha)^{(p-1)/4} \pmod p`$, and 0 if $`\pi \mid \alpha`$ (`chi_zero_iff`). Its square on rational $`a`$ is $`(a/p)`$.

**Not proved.** Biquadratic reciprocity, cubic reciprocity for 2, Stickelberger's congruence and the Gauss sums of Congruences remain hypotheses or data. `lemmaJ_sign` of [PropQ.lean](../lean/ThetaLaws/Congruences/PropQ.lean) still takes its Euler and Jacobi inputs. The $`\gcd(x, y) = 1`$ hypothesis of `law3_odd_symbol`, `law3_even_f` and `twist_f` stays.
