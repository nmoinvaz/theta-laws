# Lean: the cubic character, cubic reciprocity and Stickelberger

This page continues [lean.md](lean.md), which states the conventions and the labels. It proves in core Lean, without Mathlib, the cubic inputs that [Classical inputs](lean.md#classical-inputs) left as hypotheses: the cubic residue symbol, cubic reciprocity for 2 and for two primary primes, the reading of $`\varepsilon`$ in (11) and (12), and Stickelberger's congruence of (15). Each file ends with `#print axioms` for each theorem and model; none uses `sorryAx`, `native_decide` or an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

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
| The supplement at 3, as data | [CubicSupp.lean](../lean/ThetaLaws/Congruent/CubicSupp.lean) | `Supp`, `supp7` to `supp127`: checked at 14 primes, not proved |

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

**The supplement at 3: not proved.** For $`\pi = (3m - 1) + 3n\omega`$ primary, the supplement is $`((1-\omega)/\pi)_3 = \omega^{2m}`$ and $`(3/\pi)_3 = \omega^{2n}`$. [CubicSupp.lean](../lean/ThetaLaws/Congruent/CubicSupp.lean) states it as `Supp` and checks it by `decide` at the 14 primary primes of norm $`p \equiv 1 \pmod 3`$ up to 127, with $`m`$ of both signs and $`n = 1, \dots, 4`$; two mutants (the exponent $`m`$ or $`n`$ for $`2m`$ or $`2n`$) fail at $`p = 7`$. The Gauss-sum route needs $`\pi`$ modulo 9. From $`g^3 = \pi D`$, the coefficient of $`X`$ gives $`-\pi = 1 + 3B + 6C`$, where $`B = -(2/\pi)_3 - 1`$ is computable from $`J(\bar\chi, \chi) = -1`$, and $`C`$ is a sum of $`\chi(xyw)`$ over unordered triples of distinct $`x, y, w`$ with $`x + y + w = 1`$. None of these identities is formalized, and $`-\pi = 1 + 3B + 6C`$ and $`B`$ were checked numerically at $`p = 7, 13, 19, 31`$. What is missing is $`C \bmod 3`$: the library proves $`J \equiv -1 \pmod 3`$ and $`J \equiv (2/\pi)_3 \pmod 2`$, and has no relation modulo 9.

## Files

Each file was checked with `leancheck.sh` after `--build` of its imports. The monitor samples once a second, so a time of 1 s or 2 s means under that, and a peak of 0 MB means the run ended before the first sample.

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
| Cubic1315Stick.lean | 1 s | not sampled |

## Not proved

Cubic reciprocity is proved for two primary primes of prime norm. The supplement at 3, $`(3/\pi)_3`$, and the case of a rational prime $`q \equiv 2 \pmod 3`$, inert in $`\mathbb Z[\omega]`$ and of norm $`q^2`$, are not. The Euler congruence of the twelfth-power symbol $`e = (2/\mathfrak P_0)_{12}^2`$, `heq` of `third_lines_proved`, stays a hypothesis, as do $`q = u q^*`$ with $`u`$ a cube root of 1 and $`q^* \equiv 1 \pmod 2`$. Of (15), only `step4b` is proved: the other steps of `Hyp15` are as in [lean.md](lean.md).

## Not proved, continued

The Euler congruence of the twelfth-power symbol, `heq` of `third_lines_proved`, is proved in [SexticTwo.lean](../lean/ThetaLaws/Congruent/SexticTwo.lean) (`third_lines_sext`), so the sentence above that it stays a hypothesis no longer holds; $`q = u q^*`$ with $`u`$ a cube root of 1 and $`q^* \equiv 1 \pmod 2`$ does. The supplement at 3 is checked at 14 primes and not proved.
