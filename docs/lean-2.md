# Lean: the cubic character, cubic reciprocity and Stickelberger

This page continues [lean.md](lean.md), which states the conventions and the labels. It proves in core Lean, without Mathlib, the cubic inputs that [Classical inputs](lean.md#classical-inputs) left as hypotheses: the cubic residue symbol, cubic reciprocity for 2 and for two primary primes, the reading of $`\varepsilon`$ in (11) and (12), Stickelberger's congruence of (15), and the supplement at 3. [The converse of Euler's criterion](#the-converse-of-eulers-criterion), [the gcd hypothesis of (3) and the sign of Lemma J](#the-gcd-hypothesis-of-3-and-the-sign-of-lemma-j) are more classical inputs it proves. Each file ends with `#print axioms` for each theorem and model; none uses `sorryAx`, `native_decide` or an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

| Result | File | What follows |
|---|---|---|
| $`\mathbb Z[\omega]`$ as a commutative ring | [GWRing.lean](../lean/ThetaLaws/Congruent/GWRing.lean) | `GW` is a `CommRing` with no zero divisors (`eq_zero_of_mul`); `conj` is a ring map; `cube_roots`: $`u^3 = 1`$ gives $`1, \omega, \omega^2`$ |
| Characters and Gauss sums over $`\mathbb Z[\omega]`$ | [CharSumW.lean](../lean/ThetaLaws/Congruent/CharSumW.lean), [GaussSumW.lean](../lean/ThetaLaws/Congruent/GaussSumW.lean) | `ChW`, `ChW.sum_zero`, `ChW.jac_sum`; `gauss_bar`, `gauss_sq` in `GA p GW` |
| The cubic residue symbol | [CSymModel.lean](../lean/ThetaLaws/Congruent/CSymModel.lean) | `CSym.model`; `chi_euler`, `chi_mul`, `chi_zero_iff`, `chi_omega`, `exists_noncube` |
| The cubic Jacobi sum | [CubicGauss.lean](../lean/ThetaLaws/Congruent/CubicGauss.lean) | `jac_norm`, `J_mod3`, `J_mod2`, `pi_dvd_J`, `J_eq_pi` |
| Cubic reciprocity for 2 | [CubicTwo.lean](../lean/ThetaLaws/Congruent/CubicTwo.lean) | `chi_two_iff`, `x27_iff`; `cubic_two_proved`, `third_lines_proved` of [Law910.lean](../lean/ThetaLaws/Congruent/Law910.lean) |
| The sextic symbol of 2 | [SexticTwo.lean](../lean/ThetaLaws/Congruent/SexticTwo.lean) | `sext2`, `sext2_euler`, `sext2_unique`, `third_lines_sext`: `third_lines` with no hypothesis on $`e`$ |
| Frobenius at a prime $`q`$ | [Frobenius.lean](../lean/ThetaLaws/Congruent/Frobenius.lean) | `binom_thm`, `prime_dvd_bn`, `add_pow_prime`, `frobq` |
| Cubic reciprocity | [CubicRecip.lean](../lean/ThetaLaws/Congruent/CubicRecip.lean) | `g_pow_q`, `lemmaA`, `half`, `cubic_reciprocity` |
| $`\varepsilon`$ in (11) and (12) | [Law1112Cubic.lean](../lean/ThetaLaws/Congruent/Law1112Cubic.lean) | `eps_value`, `eps_reading`, `law11_eps`, `law12_eps` |
| Stickelberger's congruence | [CubicStick.lean](../lean/ThetaLaws/Congruent/CubicStick.lean), [Cubic1315Stick.lean](../lean/ThetaLaws/Cubic1315Stick.lean) | `bn_fac`, `T_eval`, `stick_int`; `stick_ring`, `Hyp15.ofStick`, `stick19`, `stick73` |
| Models | [CubicModels.lean](../lean/ThetaLaws/Congruent/CubicModels.lean) | the hypotheses hold at $`p = 7, 13, 19, 31`$ and in `modelC13`, `modelC73` |
| The supplement at 3 | [CubicSupp.lean](../lean/ThetaLaws/Congruent/CubicSupp.lean), [CubicSuppProof.lean](../lean/ThetaLaws/Congruent/CubicSuppProof.lean) | `Supp`, `supp7` to `supp127`: checked at 14 primes; `supp_proved`: `Supp S m n` for every primary $`\pi`$ of prime norm |
| The converse of Euler's criterion | [EulerConverse.lean](../lean/ThetaLaws/Congruent/EulerConverse.lean), [Inert256Sq.lean](../lean/ThetaLaws/Ternary/Inert256Sq.lean) | `lagrange`; `exists_sq_of_euler`, `euler_one_sq`, `leg_one_iff_sq`; `euler_one_iff_sq`: the symbol 1 of (256) is a square |

**The ring.** `GW` of [Law8.lean](../lean/ThetaLaws/Congruent/Law8.lean) and [Law910.lean](../lean/ThetaLaws/Congruent/Law910.lean) gets the instances of a `Lean.Grind.CommRing`, so `RSum.rsum` and the group algebra `GA p GW` of [GroupAlg.lean](../lean/ThetaLaws/Congruent/GroupAlg.lean) apply to it. [CharSumW.lean](../lean/ThetaLaws/Congruent/CharSumW.lean) and [GaussSumW.lean](../lean/ThetaLaws/Congruent/GaussSumW.lean) are the files of the quartic case with `GW` for `GI`; the permutations of $`[0, p)`$ and the generic sums are the ones of [CharSum.lean](../lean/ThetaLaws/Congruent/CharSum.lean).

**The cubic symbol.** For $`\pi = a + b\omega`$ of prime norm $`p \equiv 1 \pmod 3`$, $`\varphi(x + y\omega) = x + y\kappa`$ with $`\kappa = -a\, b^{p-2}`$ is the reduction mod $`\pi`$, with $`\kappa^2 + \kappa + 1 \equiv 0 \pmod p`$. $`(\alpha/\pi)_3`$ is the one of $`1, \omega, \omega^2`$ with $`\varphi(u) \equiv \varphi(\alpha)^{(p-1)/3} \pmod p`$, and 0 if $`\pi \mid \alpha`$. It exists since $`z^{p-1} - 1`$ splits as $`(z - 1)(z - \kappa)(z + 1 + \kappa)`$, and is unique since $`\varphi`$ is injective on the cube roots of 1. `CSym.model` packs it as a structure: multiplicative, 0 exactly on multiples of $`\pi`$, a cube root of 1 elsewhere, and $`(\omega/\pi)_3 = \omega^{(p-1)/3}`$.

**The Jacobi sum.** With $`g = \sum_x \chi(x) X^x`$ in `GA p GW`, $`D = p - \sum_x X^x`$ and $`J = \sum_t \chi(t)\chi(1-t)`$, the coefficientwise identities $`g \bar g = D`$ and $`g^2 = J \bar g`$ (as $`\chi^2 = \bar\chi`$) give $`J \bar J = p`$ and $`g^3 = J D`$. Frobenius mod 3 gives $`g^3 \equiv \sum_{x \ne 0} X^{3x}`$, so $`J \equiv -1 \pmod 3`$; Frobenius mod 2 gives $`g^2 \equiv \chi(2)\, \bar g`$, so $`J \equiv \chi(2) \pmod 2`$. The power sums $`\sum_t t^m (1-t)^m \equiv 0`$ give $`\pi \mid J`$, hence $`J = \pi \gamma`$ with $`\gamma`$ a unit, and $`\gamma = 1`$ when $`\pi \equiv 2 \pmod 3`$ is primary. So `J_eq_pi`: $`J(\chi, \chi) = \pi`$.

**Cubic reciprocity for 2.** `chi_two_iff`: for primary $`\pi = a + b\omega`$ (or $`-\pi`$), $`(2/\pi)_3 = 1`$ exactly when $`a`$ is odd and $`b`$ is even, that is when $`\pi \equiv 1 \pmod 2`$. `x27_iff`: this holds exactly when $`p = x^2 + 27y^2`$, using that a primary element of norm $`p`$ is $`\pi`$ or $`\bar\pi`$ (`primary_unique`).

| Theorem | Law910 | Hypotheses discharged | Left |
|---|---|---|---|
| `cubic_two_proved` | `cubic_two` | `hc` ($`(2/q)_3`$ is a cube root of 1), `hc2` ($`(2/q)_3 \equiv q \pmod 2`$) | $`q = u q^*`$ with $`u`$ a cube root of 1 and $`q^* \equiv 1 \pmod 2`$; $`q \equiv \pm 1 \pmod 3`$ of prime norm |
| `third_lines_proved` | `third_lines` | `hc`, `hc2`, `hcq` (the Euler congruence of $`(2/q)_3`$) | the Euler congruence of $`e`$, `heq`, and `he` |

**Frobenius.** `frobq`: for a prime $`q`$, $`(\sum_{x \lt n} F x)^q = \sum_{x \lt n} (F x)^q + q r`$ in any commutative ring. It is Pascal's triangle `bn`, the binomial theorem `binom_thm`, and $`q \mid \binom{q}{k}`$ for $`0 \lt k \lt q`$ from $`(k + 1) \binom{n+1}{k+1} = (n + 1) \binom{n}{k}`$.

**Cubic reciprocity.** Let $`\pi`$ be primary of prime norm $`p`$, and $`q \ne p`$ a prime $`\equiv 1 \pmod 3`$. From $`g^3 = \pi D`$ and $`D g = p g`$, $`g^{3k+1} = (\pi p)^k g`$. Frobenius at $`q`$ and $`\chi^q = \chi`$ give $`g^q = \overline{\chi(q)}\, g + q r`$, and the coefficient of $`X`$ gives, with $`m = (q-1)/3`$,

```math
\pi^m p^m = \overline{(q/\pi)_3} + q\, r \qquad (r \in \mathbb Z[\omega]).
```

At $`\lambda`$ of norm $`q`$, `half` reduces this by $`\varphi_\lambda`$ and applies Euler's criterion: $`(\pi/\lambda)_3 (p/\lambda)_3 = \overline{(q/\pi)_3}`$. For two primary primes it holds both ways, and `cubic_reciprocity` follows: $`(\pi/\lambda)_3 = (\lambda/\pi)_3`$.

**$`\varepsilon`$ in (11) and (12).** In [Law1112.lean](../lean/ThetaLaws/Congruent/Law1112.lean), $`\varepsilon = q^*/q = \bar u`$ where $`q = u q^*`$, and the chains used $`\omega^{e_3}`$ for its image at $`\mathfrak P`$ with $`\omega^{e_3} = 2^{4n}`$. `eps_value` proves that the image of $`\bar u`$ is $`2^{4n}`$: cubic reciprocity for 2 gives $`u = (2/q)_3`$, its Euler congruence conjugated gives $`\bar u \equiv 2^{4n} \pmod{\bar q}`$, and the reduction kills $`\bar q = \bar u\, \bar q^*`$. `eps_reading` states it as $`\varepsilon \mapsto \omega^e`$ for every $`e`$ with $`\omega^e = 2^{4n}`$, and `law11_eps` and `law12_eps` are `law11_classical` and `law12_classical` with the chains written in $`\varepsilon`$. [CubicModels.lean](../lean/ThetaLaws/Congruent/CubicModels.lean) applies `eps_reading` to `modelC13` ($`q = 1 - 3\omega`$) and `modelC73` ($`q = 1 + 9\omega`$).

**Stickelberger.** `Hyp15.step4b` of [Cubic1315.lean](../lean/ThetaLaws/Cubic1315.lean) is $`\ell!^3\, \bar\pi_1 = -1`$ in the residue ring at $`\mathfrak P \mid \pi_1`$, with $`p = 9k + 1`$, $`\ell = 3k`$ and $`\pi_1 = -\pi`$ for $`\pi`$ primary. `stick_int` proves $`\ell!^3 (2a - b) \equiv 1 \pmod p`$ for $`\pi = a + b\omega \equiv 2 \pmod 3`$ of prime norm $`p = 3\ell + 1`$. Modulo $`\bar\pi`$, $`\chi(x) \equiv x^{2\ell}`$, so $`J = \pi`$ gives $`2a - b \equiv \sum_t t^{2\ell} (1-t)^{2\ell}`$. The power sums $`\sum_{x\lt p} x^k`$ vanish mod $`p`$ for $`0 \lt k \lt p-1`$ and for $`p - 1 \lt k`$ with $`k - (p-1) \lt p - 1`$, and are $`-1`$ at $`k = p - 1`$, so `T_eval` gives $`(-1)^{\ell+1} \binom{2\ell}{\ell}`$. Then `bn_fac`, $`\binom{2\ell}{\ell}\, \ell!^2 = (2\ell)!`$, and Wilson's pairing `TheoremC.reflection`, $`\ell!\,(2\ell)! \equiv -(-1)^\ell`$, finish. `stick_ring` is the statement in any commutative ring with $`p = 0`$, `pib_eq` reads $`\bar\pi_1`$ there as $`-(2a - b)`$, and `Hyp15.ofStick` builds `Hyp15 R` with `lf` $`= (3k)!`$ and `step4b` proved from its other fields. `stick19` and `stick73` give the values of `lf` and `pib` in `model19` and `model73`.

**Models.** [CubicModels.lean](../lean/ThetaLaws/Congruent/CubicModels.lean) builds the settings $`2 + 3\omega`$, $`-4 - 3\omega`$, $`5 + 3\omega`$ and $`5 + 6\omega`$. `decide` gives $`(2/\pi)_3 = 1`$ at $`p = 31 = 2^2 + 27`$ and not at 7, 13 and 19, and `x27_iff` converts them. `cubic_reciprocity` applies at the pairs $`(7, 13)`$, $`(13, 19)`$ and $`(7, 31)`$, and at $`(7, 13)`$ the common value is not 1. `two13` and `two73` apply `cubic_two_proved` at $`q = 1 - 3\omega`$ and $`q = 1 + 9\omega`$, and `decide` gives the same value $`\omega^2`$ of $`(2/q)_3`$.

**The twelfth-power symbol of 2.** At $`q`$ of prime norm $`p = 12k + 1`$, $`e = (2/\mathfrak P_0)_{12}^2`$ is the sixth root of 1 in $`\mathbb Z[\omega]`$ with $`e \equiv 2^{(p-1)/6} = 2^{2k} \pmod q`$: the six units of norm 1 are distinct mod $`q`$ (`sext2_unique`). [SexticTwo.lean](../lean/ThetaLaws/Congruent/SexticTwo.lean) builds it as $`e = (2/p)\,(2/q)_3^2`$ from the Jacobi symbol and `CSym.model`, with $`N(e) = 1`$, $`e^3 = (2/p)`$ and $`e^2 = (2/q)_3`$ (`sext2_norm`, `sext2_cube`, `sext2_sq`). With $`N = 2^{2k}`$, Euler's criteria give $`(2/p) \equiv N^3 \pmod p`$ and $`(2/q)_3 \equiv N^2 \pmod q`$, so $`e \equiv N^7 = N \cdot N^6 \equiv N`$, since $`N^6 \equiv (2/p)^2 = 1 \pmod p`$ (`cong_core`, `sext2_euler`). `third_lines_sext` is `third_lines_proved` with `e`, `he` and `heq` gone: the symbol is `sext2`. `third_lines_13` applies it at $`q = 1 - 3\omega`$, $`u = \omega^2`$, $`q^* = 3 + 4\omega`$, where $`(2/q)_3 = \omega^2`$ and $`e = -\omega \equiv 4 \pmod q`$; two mutants fail at $`p = 13`$ (the sign of $`(2/p)`$ flipped, and the cubic symbol alone). The decomposition $`q = u q^*`$ is still a hypothesis.

**The supplement at 3.** For $`\pi = (3m - 1) + 3n\omega`$ primary of prime norm $`p`$, `supp_proved` of [CubicSuppProof.lean](../lean/ThetaLaws/Congruent/CubicSuppProof.lean) proves `Supp S m n`: $`((1-\omega)/\pi)_3 = \omega^{2m}`$ and $`(3/\pi)_3 = \omega^{2n}`$. The route is the coefficient of $`X^3`$ in $`g^3 = \pi D`$ taken modulo 9, with no sum over triples. Let $`\lambda = 1 - \omega`$, so $`\lambda^2 = 3(-\omega)`$, and $`\chi(x) = \omega^{e(x)}`$ with $`e(x) \in \{0, 1, 2\}`$. Since $`\omega^e = 1 - e\lambda + [e = 2]\lambda^2`$, in `GA p GW` $`g = E - \lambda H + 3V`$ with $`E = \sum_{x \ne 0} X^x`$ and $`H = \sum_x e(x) X^x`$ (`gauss_decomp`), and the cube expands to $`g^3 = E^3 - 3\lambda E^2 H - 3\lambda(-\omega) H^3 + 9T`$ (`expand`). The coefficient of $`X^3`$ in $`g^3`$ is $`-\pi`$. With $`E = N - 1`$, $`N = \sum_x X^x`$, $`N^2 = pN`$ and $`N H = (\sum_x e(x)) N`$, where $`\sum_x e(x) = p - 1`$ because $`\sum_x \chi(x) = 0`$ (`sum_eg`), the coefficient of $`E^3`$ is $`p^2 - 3p + 3`$ and that of $`E^2 H`$ is $`(p-2)(p-1) + e(3)`$. Frobenius at 3 gives $`H^3 = \sum_x e(x)^3 X^{3x} + 3r`$, whose coefficient at $`X^3`$ is $`e(1)^3 + 3r_3 = 3 r_3`$ (`cube_co3`). So
```math
-\pi = (p^2 - 3p + 3) - 3\lambda\, e(3) + 9t \qquad (t \in \mathbb Z[\omega]) \qquad (\texttt{main\_cong}).
```
The $`\omega`$-coordinate gives $`3 \mid n + e(3)`$ (`n_plus_e`), that is $`\chi(3) = \omega^{2n}`$ (`chi3_eq`). As $`(1-\omega)^2 = -3\omega`$ and $`(p-1)/3 \equiv m + n \pmod 3`$, $`\chi(1-\omega)^2 = \chi(3)\,\omega^{(p-1)/3}`$ leaves one cube root of 1, $`\omega^{2m}`$ (`chi_lam_sq`, `cube_sq`). `supp7_proved` and `supp127_proved` apply it at the first and last primes of the table above. The routes by Stickelberger's congruence with Gauss's multiplication formula and by an elementary proof were not needed.

## The converse of Euler's criterion

For an odd prime $`q`$ and $`a^{(q-1)/2} \equiv 1 \pmod q`$, $`a`$ is a square mod $`q`$. [EulerConverse.lean](../lean/ThetaLaws/Congruent/EulerConverse.lean) proves it in core Lean from Fermat's little theorem and Lagrange's bound, with no primitive root.

* Polynomials are lists of integer coefficients, constant term first. `pev` is Horner's rule and `pquo` divides by $`X - r`$: $`f(x) = f(r) + (x - r)\, (f/(X - r))(x)`$ (`pev_pquo`), and a list whose quotient and value at $`r`$ vanish mod $`q`$ vanishes (`zq_of_pquo`).
* `lagrange`: if $`q`$ is prime and a list $`f`$ has as many pairwise incongruent roots mod $`q`$ as its length, every coefficient of $`f`$ is divisible by $`q`$. The proof is by induction on the roots: a root $`r`$ gives the quotient $`f/(X - r)`$, which has one coefficient fewer and the other roots, since $`q \nmid s - r`$.
* `exists_sq_of_euler`: with $`m = (q-1)/2`$, the squares $`1^2, \dots, m^2`$ are incongruent (`squares_incongruent`, as $`0 \lt i + j + 2 \lt q`$) and are roots of $`X^m - 1`$ by Fermat. A root $`a`$ that is not a square mod $`q`$ would be a further root, so the list of $`X^m - 1`$, of length $`m + 1`$ with last coefficient 1, would vanish mod $`q`$.
* `euler_one_sq` is the same for naturals, $`a^m \bmod q = 1`$ gives $`x`$ with $`x^2 \bmod q = a \bmod q`$, and `leg_one_iff_sq`: $`(a/q) = 1`$ exactly when $`q \nmid a`$ and $`a`$ is a square mod $`q`$.

[Inert256Sq.lean](../lean/ThetaLaws/Ternary/Inert256Sq.lean) states these for the symbol `euler q a` $`= a^{(q-1)/2} \bmod q`$ of [Inert256.lean](../lean/ThetaLaws/Ternary/Inert256.lean), `twist_q` of which ends in `euler q (npart q m * npart q m₀) = 1`: `euler_one_sq` gives a square, and `sq_euler_one` and `euler_one_iff_sq` the converse for $`q \nmid a`$. That is the hypothesis "Euler's criterion that symbol 1 is a square" of the (256) row of [lean-ternary.md](lean-ternary.md). Inert256Sq.lean does not import Inert256.lean, so that it builds with the converse of Euler's criterion alone; [Inert256Square.lean](../lean/ThetaLaws/Ternary/Inert256Square.lean) imports both, and `twist_q_sq` is `twist_q` with a square: for $`m, m_0`$ in one class `cls8` with $`n`$ and $`n_0`$ prime to $`q`$, there is $`x`$ with $`x^2 \equiv n n_0 \pmod q`$ and $`q \nmid x`$.

## The gcd hypothesis of (3) and the sign of Lemma J

**The gcd hypothesis.** [SymbolModelsFree.lean](../lean/ThetaLaws/Congruent/SymbolModelsFree.lean) shows that the hypothesis $`\gcd(x, y) = 1`$, which [lean.md](lean.md#the-jacobi-symbol) says `GSym.model` needs, follows from the hypotheses that `law3_odd_symbol`, `law3_even_f` and `twist_f` already have. If $`\nu\bar\pi^2 = b + i`$ with $`\pi = x + yi`$ and $`g = \gcd(x, y)`$, then $`g^2`$ divides both parts of $`\nu\bar\pi^2`$, so $`g^2 \mid 1`$ (`coprime_of_nu`). In `twist_f`, $`\pi = \varpi\kappa`$, and a common factor of the parts of $`\varpi`$ divides $`x`$ and $`y`$, so $`\varpi`$ is coprime too (`coprime_of_dvd`). The statements are true as they stand, so no corrected form is needed.

| Theorem | Without the hypothesis, at `Jacobi.model` |
|---|---|
| `law3_odd_symbol_free` | `law3_odd_symbol_model` |
| `law3_even_f_free` | `law3_even_f_model` |
| `twist_f_free` | `twist_f_model`, with $`\gcd(\mathrm{Re}\,\varpi, \mathrm{Im}\,\varpi) = 1`$ proved |

**The sign of Lemma J.** [PropQSign.lean](../lean/ThetaLaws/Congruences/PropQSign.lean) proves the third claim of Lemma J of [root-numbers-higher.md](../proofs/root-numbers-higher.md) with no hypothesis on a symbol. `IsQuad π α s` is the quadratic residue symbol of $`\mathbb Z[i]`$ by Euler's criterion in $`\mathbb Z[i]/\pi`$: $`s \in \{0, 1, -1\}`$ and $`\alpha^{(N\pi - 1)/2} \equiv s \pmod \pi`$. It is unique when $`N\pi \ge 5`$ (`quad_unique`) and multiplicative (`quad_mul`).

* `quad_residue` is `irelandRosen_residue`: for $`\pi = A + Bi`$ of prime norm $`p \equiv 1 \pmod 4`$, $`-\bar\pi = -2A + \pi`$, so $`(-\bar\pi)^{(p-1)/2} \equiv (-2A)^{(p-1)/2} \equiv (-2A/p) \pmod \pi`$ by Euler's criterion for `leg` of [Legendre.lean](../lean/ThetaLaws/Congruent/Legendre.lean), since $`\pi \mid p`$.
* `sign_core` proves the remaining hypotheses of `lemmaJ_sign` with `leg` and `jac` of `Jacobi.model`: multiplicativity, $`(-1/p) = 1`$, the supplement for 2, reciprocity $`(\lvert A \rvert/p) = (p/\lvert A \rvert)`$ at $`p \equiv 1 \pmod 4`$ (`jac_recip`), the period of `jac`, and $`(B^2/\lvert A \rvert) = 1`$.
* `lemmaJ_sign_proved`: if `sym` is the symbol of $`-\bar\pi`$ at $`\pi`$ (`IsQuad`), then $`\mathrm{sym} = (-1)^{(p-1)/4}`$, for $`A`$ odd. `isQuad_five` and `sign_five` check it at $`\pi = 1 + 2i`$, where $`(-\bar\pi)^2 \equiv -1`$, and `not_isQuad_five` shows that the value 1 does not satisfy `IsQuad`.
* `quartic_neg_one`: $`\chi(-1) = (-1)^{(p-1)/4}`$ for the quartic symbol of [QSymModel.lean](../lean/ThetaLaws/Congruent/QSymModel.lean), as $`-1 = i^2`$.
* `lemmaP_split_proved` and `lemmaP_inert_proved` are `lemmaP_split` and `lemmaP_inert` without `euler_m1` ($`s_1 = s_D`$, from $`(-1/\pi)_2 = 1`$ at $`N\pi \equiv 1 \pmod 4`$, `quad_sign_free`), and, in the split case, without $`\mathrm{cm1} = s_2`$ and $`s_2^2 = 1`$: `s1`, `sD`, `s2` and `cm1` are images in the ring of `IsQuad` symbols and of $`\chi(-1)`$. `lemmaP_split_proved` still takes $`g^2`$ as `lemmaJ_gauss` gives it, Tate's formula, the tame formula and the trace of the character; `lemmaP_inert_proved` takes the same three.

PropQSign.lean does not import [PropQ.lean](../lean/ThetaLaws/Congruences/PropQ.lean), so that it builds without [Quartic.lean](../lean/ThetaLaws/Congruences/Quartic.lean), which PropQ imports. [PropQJoin.lean](../lean/ThetaLaws/Congruences/PropQJoin.lean) imports both and applies the PropQ theorems to the symbols of PropQSign.

* `lemmaJ_sign_joined` is `PropQ.lemmaJ_sign` at $`\mathrm{leg}\, x = (x/p)`$ and $`\mathrm{jac}\, x = (x/\lvert A \rvert)`$ of `Jacobi.model`. The seven hypotheses `irelandRosen_residue`, `legendre_mul`, `euler_m1`, `supplement_2`, `jacobi_reciprocity`, `jacobi_mod` and `jacobi_sq` are proved. `IsQuad` of $`-\bar\pi`$ at $`\pi`$ is the only input. `sign_joined_eq` says that its proof is that of `lemmaJ_sign_proved`, and `sign_five_joined` runs it at $`\pi = 1 + 2i`$.
* `lemmaP_split_joined` and `lemmaP_inert_joined` are `PropQ.lemmaP_split` and `PropQ.lemmaP_inert` with `euler_m1`, $`\mathrm{cm1} = s_2`$ and $`s_2^2 = 1`$ taken from the `IsQuad` symbols, from $`\chi(-1)`$ and from `lemmaJ_sign_joined`. Their conclusions are those of `lemmaP_split_proved` and `lemmaP_inert_proved`; the other hypotheses are as there.

[Quartic.lean](../lean/ThetaLaws/Congruences/Quartic.lean) keeps its statements and names. Its definitions are in [QuarticDef.lean](../lean/ThetaLaws/Congruences/QuarticDef.lean), the 2,048 triples in [QuarticM01.lean](../lean/ThetaLaws/Congruences/QuarticM01.lean) and [QuarticM23.lean](../lean/ThetaLaws/Congruences/QuarticM23.lean) ($`m = 0, 1`$ and $`m = 2, 3`$), and the two controls in [QuarticCtl1.lean](../lean/ThetaLaws/Congruences/QuarticCtl1.lean) and [QuarticCtl2.lean](../lean/ThetaLaws/Congruences/QuarticCtl2.lean), at one theorem per $`m`$. `quartic_control` adds their counts. No file peaks above 2.5 GB. PropQ, QuarticElemJoin, PropQJoin, Models and Axioms, which import Quartic, build.

[Inert255.lean](../lean/ThetaLaws/Ternary/Inert255.lean), [Models.lean](../lean/ThetaLaws/Congruences/Models.lean) and [RootInert.lean](../lean/ThetaLaws/Congruences/RootInert.lean) are split the same way, and keep their statements and names. Each new file ends with `#print axioms`.

* Inert255.lean: the definitions are in [Inert255Def.lean](../lean/ThetaLaws/Ternary/Inert255Def.lean), `group_ok` and `hcos_stab` are checked in [Inert255Grp0.lean](../lean/ThetaLaws/Ternary/Inert255Grp0.lean) and [Inert255Grp1.lean](../lean/ThetaLaws/Ternary/Inert255Grp1.lean) at 48 values of $`g`$ each, and `cup_eq_cor` in [Inert255Cup0.lean](../lean/ThetaLaws/Ternary/Inert255Cup0.lean) to [Inert255Cup5.lean](../lean/ThetaLaws/Ternary/Inert255Cup5.lean) at 16 values of $`g`$ and all 96 values of $`h`$ each. A block states its check as `∀ j, j < n → …` at `lo + j`, as core Lean has no decision procedure for `lo ≤ g < hi`. Inert255.lean proves the three theorems by cases on the block of $`g`$, with the statements unchanged, and keeps Step 7. [Inert256.lean](../lean/ThetaLaws/Ternary/Inert256.lean), which imports it, builds.
* Models.lean: the tables and the form of `symbol4` are in [ModelsDef.lean](../lean/ThetaLaws/Congruences/ModelsDef.lean). The test `homRange` of `hom0` to `hom3` is cut into 16 blocks of `homRangeN` at 64 values of $`y`$ ([ModelsHom0.lean](../lean/ThetaLaws/Congruences/ModelsHom0.lean) to [ModelsHom15.lean](../lean/ThetaLaws/Congruences/ModelsHom15.lean)), and `homRangeN_four` joins four of them into one `hom`. `pari_values` is in [ModelsPari.lean](../lean/ThetaLaws/Congruences/ModelsPari.lean).
* RootInert.lean: the definitions, the lemmas and the five fields are in [RootInertDef.lean](../lean/ThetaLaws/Congruences/RootInertDef.lean). `check_d11` to `check_d163` are in [RootInertC11.lean](../lean/ThetaLaws/Congruences/RootInertC11.lean) to [RootInertC163.lean](../lean/ThetaLaws/Congruences/RootInertC163.lean), one field per file, and the facts behind `data_inert` in [RootInertD11.lean](../lean/ThetaLaws/Congruences/RootInertD11.lean) to [RootInertD163.lean](../lean/ThetaLaws/Congruences/RootInertD163.lean), joined by [RootInertData.lean](../lean/ThetaLaws/Congruences/RootInertData.lean). `model_inert` is in [RootInertModel.lean](../lean/ThetaLaws/Congruences/RootInertModel.lean) and `law131_control` in [RootInertCtl.lean](../lean/ThetaLaws/Congruences/RootInertCtl.lean). RootInert.lean proves `law131_inert` and `symbol2_nonempty` from them; [SignsInert.lean](../lean/ThetaLaws/Congruences/SignsInert.lean) and [Axioms.lean](../lean/ThetaLaws/Congruences/Axioms.lean) build on it.

## Classical inputs in the law tables

[lean.md](lean.md#classical-inputs) and this page prove Euler's criterion, the Legendre and Jacobi symbols, reciprocity, the second supplement, Wilson's theorem, the quartic and cubic symbols and the twelfth-power symbol. The theorems below take those results from the repo instead of a hypothesis. Each file ends with `#print axioms` for each theorem; none uses `sorryAx`, `native_decide` or an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

| Row | File | Theorem | Classical input now proved | Left |
|---|---|---|---|---|
| (45), Step 5 | [Twists45Proved.lean](../lean/ThetaLaws/Ternary/Twists45Proved.lean) | `step5_proved`, from `reciprocity7`, `leg_seven` | quadratic reciprocity at 7 with Euler's criterion (`Reciprocity7`), the second supplement (`SecondSupplement`) | `h48`, the congruence (48) at $`p`$ |
| (48), (49) at split $`p`$ | [PAdicClassical.lean](../lean/ThetaLaws/Weights/PAdicClassical.lean) | `B_one_mod_four_proved`, `B_three_mod_four_proved` | Euler's criterion for $`c_p`$ and for 2, and the second supplement, with $`(c_p/p)`$ and $`(2/p)`$ the Legendre symbols | Tate's constants, (4.13) of Betina–Hsieh, the sign of the Gauss sum; $`b \mid p`$ and $`p \nmid c_p`$ |
| (52)–(63) | [TheoremCWilson.lean](../lean/ThetaLaws/Congruences/TheoremCWilson.lean) | `corollaryQ_sq_proved`, `wilson_half_ideal` | Wilson's theorem, as $`((p-1)/2)!^2 + (-1)^{(p-1)/2} \in I`$ | $`p \in I`$ (the ideal is $`p\mathfrak D`$), the other hypotheses of `corollaryQ_sq` |
| (7), two primes | [Law7Model.lean](../lean/ThetaLaws/Congruent/Law7Model.lean) | `sign_two_model`, `sign_two_wsym` | the Jacobi symbol, and the quadratic symbol mod $`\pi_p`$ (`WSym.model`) with its multiplicativity and its value on rational integers | $`\pi_p`$ of prime norm $`p \equiv 1 \pmod 4`$ |
| (16), Step 6 | [Law16Quartic.lean](../lean/ThetaLaws/Congruent/Law16Quartic.lean) | `law16_step6_quartic` | $`(i/\pi_n)_4\,(i/\pi_p)_4 = i^{(np-1)/4}`$ from `QSym.model`, so $`(i/\pi_N)_4 = (i/\pi_n)_4\, i^m`$ | $`\pi_n`$, $`\pi_p`$ of prime norm; for composite $`n`$ the symbol is the product over its prime factors by definition |
| (256), Step 7 | [Inert256Euler.lean](../lean/ThetaLaws/Ternary/Inert256Euler.lean) | `euler_eq_one_iff`, `euler_of_sq` | Inert256.lean's Euler symbol is `leg`, and a square has symbol 1 | none: symbol 1 gives a square by `euler_one_sq` ([The converse of Euler's criterion](#the-converse-of-eulers-criterion)), and `twist_q_sq` of [Inert256Square.lean](../lean/ThetaLaws/Ternary/Inert256Square.lean) states `twist_q` with it |
| (82) | [Law82Proved.lean](../lean/ThetaLaws/Pairing/Law82Proved.lean) | `law82_proved`, `theta_eq_proved` | Euler's criterion and the octic symbol: `SymbolsAtP` is built by `SymbolsAtP.model` from the roots $`r_{\mathrm I}`$, $`r_{\mathrm{II}}`$ | Hilbert reciprocity in $`L`$ and $`L'`$ (`ReciprocityL`), Fisher's formula and the rest of `Inputs82`; primality of $`p`$ |

**Theorems that were already stated at the model.** These rows needed only a new last cell:

| Row | Theorem |
|---|---|
| (2) | `law2_symbol_model`, `law2_multiplier_model` of [JacobiLaws.lean](../lean/ThetaLaws/Congruent/JacobiLaws.lean) |
| (3), odd line and even line | `law3_odd_symbol_model`, `law3_even_f_model` of [SymbolModels.lean](../lean/ThetaLaws/Congruent/SymbolModels.lean); `law3_even_symbol_model`, `law3_even_multiplier_model` |
| (3) $`\Leftrightarrow`$ (4) | `QSym.model_two_supp`, `model_one_sub_i_four`, `model_two_i`, `model_odd`, `model_even` of [QSymModel.lean](../lean/ThetaLaws/Congruent/QSymModel.lean) |
| (8) | `law8_multiplier_model`, `law8_half_model` |
| (9), (10) phases | `phase_f_model` of [WSymModel.lean](../lean/ThetaLaws/Congruent/WSymModel.lean) |
| (9), (10) third lines | `third_lines_sext` ([SexticTwo.lean](../lean/ThetaLaws/Congruent/SexticTwo.lean)) |
| (11), (12) | `law11_eps`, `law12_eps` ([Law1112Cubic.lean](../lean/ThetaLaws/Congruent/Law1112Cubic.lean)): Euler's criteria, Wilson and $`(2/q)_3 = q/q^*`$ |
| (16), Step 3 | `law16_dn_model` |
| (16), Step 6 | `law16_constants_leg` ([Law16Classical.lean](../lean/ThetaLaws/Congruent/Law16Classical.lean)) |
| (46) | `law46_classical` ([HexagonalClassical.lean](../lean/ThetaLaws/Congruences/HexagonalClassical.lean)) |
| (157) | `law157_q_symbol_model` and the others of [Sqrt2/JacobiLaws.lean](../lean/ThetaLaws/Sqrt2/JacobiLaws.lean) |
| (185), (24), (25) | `twist_f_model`, `twist_sign_model`, `cross_sym_model` |
| (188)–(197) | `lemmaM3_prime` ([QuarticLinesClassical.lean](../lean/ThetaLaws/Congruences/QuarticLinesClassical.lean)) |
| (220) | `quartic_eq_model`, `law220_model` ([AtkinLehnerJacobi.lean](../lean/ThetaLaws/AtkinLehnerJacobi.lean)): `Jacobi` and Euler's criterion |

**Why some inputs stay.** `Inert256.lean` writes its class function with the Euler symbol $`a^{(q-1)/2} \bmod q`$, so Lean takes no hypothesis on a square there; the page's step from symbol 1 to "a square mod $`q`$" is `euler_one_sq`, from the number of roots of $`z^{(q-1)/2} = 1`$ ([The converse of Euler's criterion](#the-converse-of-eulers-criterion)), and `twist_q_sq` of [Inert256Square.lean](../lean/ThetaLaws/Ternary/Inert256Square.lean) applies it to `twist_q`. In (82) the symbols $`(\sigma/\mathfrak P)`$ come from a root $`r^4 \equiv -2 \pmod p`$, which the page takes from the degree-1 prime $`\mathfrak P`$.

## Files

Each file was checked with `leancheck.sh` after `--build` of its imports. The cap of 4.5 GB counts every running Lean process, so the Quartic, Inert255, Models and RootInert files were checked one at a time. Before the split, `hom0` of Models.lean alone and RootInert.lean were killed at 4.4 GB, and Inert255.lean needs about 11 GB. A time of the first file of a group includes a rebuild of its imports. The monitor samples once a second, so a time of 1 s or 2 s means under that, and a peak of 0 MB means the run ended before the first sample.

| File | Time | Peak |
|---|---|---|
| GWRing.lean | 2 s | 505 MB |
| CharSumW.lean | 2 s | 517 MB |
| GaussSumW.lean | 1 s | not sampled |
| CSymModel.lean | 2 s | 550 MB |
| CubicGauss.lean | 2 s | 545 MB |
| CubicTwo.lean | 2 s | 555 MB |
| Frobenius.lean | 1 s | not sampled |
| CubicRecip.lean | 2 s | 539 MB |
| Law1112Cubic.lean | 1 s | not sampled |
| CubicModels.lean | 1 s | not sampled |
| CubicStick.lean | 2 s | 550 MB |
| SexticTwo.lean | 1 s | not sampled |
| CubicSupp.lean | 1 s | not sampled |
| CubicSuppProof.lean | 3 s | 575 MB |
| SymbolModelsFree.lean | 1 s | not sampled |
| PropQSign.lean | 2 s | 547 MB |
| Cubic1315Stick.lean | 1 s | not sampled |
| Twists45Proved.lean | 1 s | not sampled |
| PAdicClassical.lean | 1 s | not sampled |
| TheoremCWilson.lean | 1 s | not sampled |
| Law7Model.lean | 2 s | 1,083 MB |
| Law16Quartic.lean | 2 s | 1,350 MB |
| Inert256Euler.lean | 1 s | not sampled |
| Law82Proved.lean | 1 s | not sampled |
| EulerConverse.lean | 2 s | 514 MB |
| Inert256Sq.lean | 1 s | not sampled |
| QuarticDef.lean | 2 s | not sampled |
| QuarticM01.lean | 36 s | 2406 MB |
| QuarticM23.lean | 38 s | 2414 MB |
| QuarticCtl1.lean | 66 s | 2274 MB |
| QuarticCtl2.lean | 73 s | 2424 MB |
| Quartic.lean | 3 s | 561 MB |
| Inert255Def.lean | 1 s | not sampled |
| Inert255Grp0.lean, Inert255Grp1.lean | 6 s, 5 s | 912 MB, 911 MB |
| Inert255Cup0.lean to Inert255Cup5.lean | 19 s to 21 s | 2,286 MB to 2,291 MB |
| Inert255.lean | 2 s | 517 MB |
| Inert256.lean | 2 s | 564 MB |
| Inert256Square.lean | 2 s | 461 MB |
| ModelsDef.lean | 1 s | not sampled |
| ModelsHom0.lean to ModelsHom15.lean | 15 s to 18 s, 27 s with a rebuild of ModelsDef | 1,895 MB to 1,904 MB, 2,090 MB at ModelsHom2 |
| ModelsPari.lean | 1 s | not sampled |
| Models.lean | 3 s | 505 MB |
| RootInertDef.lean | 3 s | 497 MB |
| RootInertC11.lean to RootInertC163.lean | 4 s to 5 s | 814 MB to 851 MB |
| RootInertD11.lean to RootInertD163.lean | 8 s to 10 s | 1,366 MB to 1,368 MB |
| RootInertData.lean | 1 s | not sampled |
| RootInertModel.lean | 26 s | 2,802 MB |
| RootInertCtl.lean | 21 s | 2,466 MB |
| RootInert.lean | 2 s | not sampled |
| SignsInert.lean | 17 s | 1,194 MB |
| Axioms.lean | 1 s | not sampled |
| PropQ.lean | 2 s | 534 MB |
| PropQJoin.lean | 4 s | 569 MB |

## Not proved

Cubic reciprocity is proved for two primary primes of prime norm, and the supplement at 3 for every primary prime. The case of a rational prime $`q \equiv 2 \pmod 3`$, inert in $`\mathbb Z[\omega]`$ and of norm $`q^2`$, is not. The Euler congruence of the twelfth-power symbol $`e = (2/\mathfrak P_0)_{12}^2`$, `heq` of `third_lines_proved`, is proved in [SexticTwo.lean](../lean/ThetaLaws/Congruent/SexticTwo.lean) (`third_lines_sext`); $`q = u q^*`$ with $`u`$ a cube root of 1 and $`q^* \equiv 1 \pmod 2`$ stays a hypothesis. Of (15), only `step4b` is proved: the other steps of `Hyp15` are as in [lean.md](lean.md). Of Lemma J, the sign is proved; $`\lvert J \rvert^2 = p`$, $`\pi \mid J`$, $`g(\chi)^2 = J\, g(\rho)`$, Gauss's sign and the Tate and tame inputs of Lemma P stay hypotheses of [PropQ.lean](../lean/ThetaLaws/Congruences/PropQ.lean), of `lemmaP_split_proved` and `lemmaP_inert_proved`, and of their joined forms. PropQSign.lean is joined to PropQ.lean by [PropQJoin.lean](../lean/ThetaLaws/Congruences/PropQJoin.lean): the PropQ theorems hold with the symbol hypotheses discharged.

The rows of [Classical inputs in the law tables](#classical-inputs-in-the-law-tables) leave these open. Hilbert reciprocity in $`L`$ and $`L'`$ stays a hypothesis of (82). (48) of (45), Tate's constants and Betina–Hsieh's (4.13) stay hypotheses. `Law82Proved.lean` needs `lake build ThetaLaws.Pairing.Law82` first, which took about 8 minutes and a peak of 3.9 GB because of `Check82.lean`.

