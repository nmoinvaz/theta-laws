import ThetaLaws.Congruent.Jacobi
import ThetaLaws.Congruent.Law2
import ThetaLaws.Congruent.Law3
import ThetaLaws.Congruent.Symbols
import ThetaLaws.Congruent.Law3Sym
import ThetaLaws.Congruent.Law34
import ThetaLaws.Congruent.Law910
import ThetaLaws.Congruent.Law7
import ThetaLaws.Congruent.Law8
import ThetaLaws.Congruent.Law16
import ThetaLaws.Congruent.TwistPhase

/-!
# Shimura's multipliers of laws (2), (3) and (8), the Fricke steps of (3), (9) and (10), the algebra of (7), and the matrix of (16)

Core Lean only, no Mathlib. `proofs/congruent-hexagonal.md` proves laws (2) and (8), and the even line of (3), by moving `τ` to a point where
`θ₀` is known, with a matrix `γ ∈ Γ₀(4)` and Shimura's multiplier `j(γ) = (c/d) ε_d⁻¹ √(cτ + d)`. Shimura's
transformation formula and the Jacobi symbol's laws are cited. This library proves the rest: the matrices, the
symbols by reciprocity, the branch of the root, and that the multiplier comes out as `π_n`, `(2/n) π_n`, `q*` and
`(-2/p) q*`. For law (3) it also proves the matrices of the Fricke step and the symbols `(d/n)` and `(f/n)`
they need, read through the quadratic symbol mod `π_n` in `ℤ[i]`, and the quartic-symbol identities to which
(3) ⇔ (4) reduces at primes. For (9) and (10) it proves the same Fricke step over `ℤ[ω]`, with the phase
`(2f/p) ≡ (-12)^{(p-1)/4}`, and the root-of-unity identities of the third lines. For (7) at composite `n` and the
sign of `Q_n` it proves the algebra that follows from the cited elliptic-function identities.

## Formalized, by step of the proof

**Law (2)** (`ThetaLaws/Congruent/Law2.lean`), `π_n = x + yi`, `x` odd, `x + y ≡ 1 (mod 4)`, `y ≠ 0`:

* `law2_matrix`: from `ν π̄_n² = b + i`, `Re ν` is even and `Im ν` odd, `γ = s (Im ν, Re ν / 2; 4sxy, s(x² - y²))`
  has determinant 1 and `c ≡ 0 (mod 4)`, and `cτ + d = s π_n²`.
* `law2_symbol`: `d = |x² - y²|` is `1 (mod 4)` where `|x| > |y|` and `3` where `|x| < |y|`, and
  `(4sxy/d) = sign x` or `-sign y`.
* `law2_root`: the root `sign(x) π_n` or `-sign(y) iπ_n` squares to `s π_n²` and has positive real part.
* `law2_multiplier`: `ε_d⁻¹ (c/d) √(s π_n²) = π_n`.

**Law (3), even, the second bullet** (`ThetaLaws/Congruent/Law3.lean`), at `w = τ_n + ½`, same `π_n`:

* `law3_even_matrix`: `γ' = T^{1/2} γ T^{-1/2}` is integral, of determinant 1, in `Γ₀(4)`.
* `law3_even_symbol`: `d' = s(x² - 2xy - y²) ≡ s (mod 8)`, Shimura's sign never applies (`d' < 0` forces `c > 0`),
  and `(c/|d'|)` is law (2)'s `(c/d)` times `-1` exactly when `y ≡ 2 (mod 4)`.
* `law3_even_multiplier`: `d' = d - c/2 ≡ d (mod 4)`, `c(1 + i)/2 + d' = s π_n²`, `(2/n) = -1` exactly when
  `y ≡ 2 (mod 4)`, and `ε_d⁻¹ (c/d') √(s π_n²) = (2/n) π_n`, so `θ₀(w) = (2/n) π_n θ₄(i)`.

**Law (3), odd** (`ThetaLaws/Congruent/Law3Sym.lean`), `ν π̄_n² = b + i`, `b` even, `X + iY = u ν̄`, `Y` even:

* `law3_odd_matrix`: `u = ±i`, `m n² = b² + 1` with `m = N(ν)`, `m ∣ X + bY`, and
  `γ = ((X + bY)/m, Y/2; -2n²Y, X - bY)` has determinant 1, so `γ ∈ Γ₀(4n²)`.
* `law3_odd_symbol`: `d = X - bY ≡ ū ν (mod π_n)` and `ν π̄_n² ≡ 2i`, so `(d/n) = (-1)^{(n-1)/4}`.
* `conj_coprime`: `π̄_n` is prime to `π_n`, by a Bézout identity from law (2)'s `ν`.

**Law (3), even, the first bullet** (`ThetaLaws/Congruent/Law3Sym.lean`), `b' = b + n²`, `m' = N(ν) + 2b + n²`,
`n²e² + 4b'ef + 4m'f² = 1`:

* `law3_even_M`: `m'n² = b'² + 1`, `det M = n²`, `M w = -w̄` cleared of denominators, and
  `n²e + 2f(b' + i) = π̄_n² v` with `v = ±1`.
* `law3_even_f`: `(f/n) = (i/π_n)₂ = (-1)^{(n-1)/4}` and `(2f/n) = 1`.

**Laws (3) and (4) at primes** (`ThetaLaws/Congruent/Law34.lean`), `π` a primary prime of norm `p ≡ 1 (mod 4)`:

* `QSym.two_supp`: `(-1)^{(p-1)/4} (2/p) = 1`.
* `QSym.one_sub_i_four`, `QSym.two_i`: `((1-i)/π)₄⁴ = (i/π)₄² (2/p)` and `(2i/π)₂ = (2/p) (-1)^{(p-1)/4}`.
* `QSym.odd`: `(i/π)₄ = (2i/π)₄ i^{(p-1)/4} ((1-i)/π)₂ (2/p)`.
* `QSym.even`: `(-2/π)₄ = (2i/π)₂ i^{(p-1)/4} ((1-i)/π)₂ (2/p)`.

**Laws (9) and (10), the phases** (`ThetaLaws/Congruent/Law910.lean`), `q` of norm `p = 12k + 1`,
`B + √-3 = λ q̄²`, `m p² = B² + 3`, `p²e² + 4Bef + 4mf² = 1`:

* `conj_coprime_w`: `q̄` is prime to `q`, from `1 = q̄ q + 2k √-3 (W - W̄)`.
* `phase_M`: `det M = p²`, `M w = -w̄` cleared of denominators, and `p²e + 2f(B + √-3) = q̄² u` with `N(u) = 1`.
* `phase_f`: `(f/p) = (√-3/q)₂ ≡ (-3)^{(p-1)/4}` and `(2f/p) ≡ (-12)^{(p-1)/4} (mod p)`.

**Laws (9) and (10), the third lines** (`ThetaLaws/Congruent/Law910.lean`):

* `cubic_two`: `(2/q)₃ = q/q*`, as distinct cube roots of unity differ mod 2.
* `sextic`: `e³ = (2/p)` and `e² = (2/q)₃`, as distinct sixth roots of unity differ by norm 3 or 4 `< p`.
* `third_lines`: with them, `e q/q* = (2/p)`, `(2/q)₃² q/q* = 1`, `(-2/p)(2/p) = 1`, and
  `e (-√-3/q)₂ q/q* ≡ (-12)^{(p-1)/4} (mod p)`.

**Law (7) at composite `n`, and the sign of `Q_n`** (`ThetaLaws/Congruent/Law7.lean`):

* `law7_mul`: from `Π_α/α · c'_α = g^{N(α)-1} c_α` and `c_{αβ} = c_α c_β^{N(α)}`,
  `Π_{αβ}/(αβ) = (Π_α/α)(Π_β/β)^{N(α)}`, in any field.
* `law7_sign`: with `Π_α/α = s_α`, `Π_β/β = s_β = ±1` and `N(α)` odd, `Π_{αβ}/(αβ) = s_α s_β`.
* `odd_prod`: an odd `f` of period `2m + 1` has `∏_{t=1}^{2m} f(t) = (-1)^m (∏_{k=1}^m f(k))²`, in any commutative
  ring; this is `Π_{π_n} = (-1)^{(n-1)/2} Q_n²`.
* `sign_two`: `(π̄_q/π_p)₂ V_{pq} = s_q^{(p-1)/2}`, by reciprocity and `π̄_q π_q = q`.

**Law (16), theta side, Steps 3 and 6** (`ThetaLaws/Congruent/Law16.lean`), `N = np`, `N² ∣ b² + 1`,
`π_p = x + yi`, `p ∣ x + by`, `e = ±1`:

* `law16_matrix`: `γ = (e a₀, -e xy k; 4e n² xy, e(x² - y² - 2bxy))` with `x² - y² + 2bxy = p² a₀` and
  `b² + 1 = n²p² k` is integral of determinant 1, `c ≡ 0 (mod 4n²)`, `cτ_n + d = e π_p²`, and `γτ_n = τ_n/p²`.
* `law16_dn`: `(d/n) = 1` for `n ≡ 1 (mod 4)` prime to `p`, as `d ≡ e(x - by)² (mod n)`.
* `law16_constants`: `2^m δ_p ≡ r^m (mod p)` from `r² ≡ -1`, Euler's criterion for `(1 + r)/p` and
  `2^{2m} ≡ (-1)^m`, all as stated congruences.
* `law16_quartic_i`: `(np - 1)/4 ≡ (n - 1)/4 + (p - 1)/4 (mod 4)`, so `(i/π_N)_4 = (i/π_n)_4 i^m`.

**The quartic twists, Lemma M and the sign of Corollary F** (`ThetaLaws/Congruent/TwistPhase.lean`,
`proofs/twist-phases.md`), `π_n = x + yi` primary, `ν π̄_n² = β + i` with `β` of either parity:

* `twist_M`: `N(ν) n² = β² + 1`, `M = (n²e, -mf - βe; 4n²f, n²e)` has determinant `n²` and maps `z` to `-z̄`, and
  `4n²fz + n²e = ±π̄_n²`.
* `twist_coprime`, `twist_f`: `π̄_n` is prime to each divisor `ϖ` of `π_n`, and `(f/p) = (2/p)`, `(2f/p) = 1` at
  `p = N(ϖ)`.
* `cross_sym`, `twist_sign`: `∏_{p ∣ n₁} ((n/p)/p) = (n₂/n₁)` by reciprocity in pairs, and the sign of `G(φ)²` is
  `(-1)^ω(n₁) (n₂/n₁)` where `φ(-1) = 1`.
* `twist_models`: the hypotheses of `twist_M` hold at both parities of `β` at `n = 5`, 13 and 65.

**Law (8)** (`ThetaLaws/Congruent/Law8.lean`), `q* = s + tω`, `s` odd, `t` even, `s + t ≡ 1 (mod 3)`, `t ≠ 0`:

* `law8_matrix`: from `2ν q̄*² = b + √-3`, `q*² = cτ₀ + d` with `c = t(2s - t) ≡ 0` and `d = s(s - 2t) ≡ 1 (mod 4)`,
  and `αd - δc = 1`.
* `law8_multiplier`: `(c/|d|) = sign s` by reciprocity at `|s|`, `|s - 2t|` and 3; the root `sign(2s - t) q*`
  squares to `q*²` and has positive real part; Shimura's `(c/d)`, negative where `c, d < 0`, times the root is `q*`.
* `law8_half_matrix`: `γ' = T^{1/2} γ T^{1/2}` is integral, of determinant 1, in `Γ₀(4)`.
* `half_even`, `half_odd`, `law8_half`: at `τ + ½`, `c = 4at₁`, `d' = a² - 3t₁² ≡ 1 (mod 4)`, `cz₁ + d' = q*²`,
  `N(q*) = a² + 3t₁²`, and Shimura's `(c/d') sign(a) = (-2/p)`, so the multiplier is `(-2/p) q*`. The two
  theorems split on which of `a`, `t₁` is even, and on the power of 2 in it.

**Jacobi-symbol lemmas** (`ThetaLaws/Congruent/Jacobi.lean`): `of_residue`, `of_residue_abs` (reciprocity read
as a residue), `of_residue_int`, `coprime_of_lin`, `three` (`(3/m)` from `m mod 12`), `two_pow_mul`, `split_sgn`,
`sgn_val`, `pow_two`, `sq`, and `shimura`, Shimura's `(c/d)` with its sign at `c, d < 0`.

## Hypotheses

`GSym S π` (`ThetaLaws/Congruent/Symbols.lean`) is the quadratic symbol `(α/π)₂` of `ℤ[i]` at a primary `π` of norm
`n ≡ 1 (mod 4)` with no rational prime factor: multiplicative, periodic mod `π`, `(a/π)₂ = (a/n)` on rational `a`,
and `(i/π)₂ = (-1)^{(n-1)/4}` (Ireland and Rosen, Ch. 9). `jacobi.py` builds it as `(Re α + r Im α / n)` with
`r ≡ -x/y (mod n)` and checks the four laws, each with a corrupted copy that fails.

`QSym S π` (`ThetaLaws/Congruent/Law34.lean`) is the quartic symbol `(α/π)₄` at a primary prime `π` of norm
`p ≡ 1 (mod 4)`: multiplicative, `(i/π)₄ = i^{(p-1)/4}`, and `(a/π)₄² = (a/p)` on rational `a` (Ireland and Rosen,
Ch. 9, §8). `jacobi.py` builds it from Euler's criterion, `i^k ≡ (Re α + r Im α)^{(p-1)/4} (mod p)`, at the 160
primary primes of norm below 1,000, and checks its laws and the two identities, each with a corrupted copy.

`WSym S q` (`ThetaLaws/Congruent/Law910.lean`) is the quadratic symbol `(α/q)₂` of `ℤ[ω]` at a prime `q` of norm
`p ≡ 1 (mod 4)`: multiplicative, periodic mod `q`, `(a/q)₂ = (a/p)` on rational `a`, and Euler's criterion where
`α²` is rational. `jacobi.py` builds it as `(α.a + w α.b / p)` with `w ≡ -a/b (mod p)` and checks the four laws. The
third lines also take cubic reciprocity for 2, `(2/q)₃ ≡ q (mod 2)`, and the Euler criteria `(2/q)₃ ≡ 2^{(p-1)/3}`
and `(2/𝔓)₁₂² ≡ 2^{(p-1)/6} (mod q)`, as stated congruences; `jacobi.py` confirms them, with `q/q*` a cube root of
unity, at the 60 primes `q ≡ 1 (mod 3)` of norm below 800. `Congruent/CubicTwo.lean` proves the first two
(`third_lines_proved`), so only the Euler criterion of `(2/𝔓)₁₂²` stays a hypothesis.

`Jacobi` collects the laws of `(a/n)` for odd `n > 0`: multiplicativity in `a` and in `n`, periodicity, the two
supplements, reciprocity, and `±1` on `a` prime to `n` (Ireland and Rosen, Ch. 5, §2). `Jacobi.model` in
`JacobiModel.lean` is a model: the product of Legendre symbols over the prime factors of `n`, with quadratic
reciprocity proved by Gauss's lemma and Eisenstein's lattice count, so the theorems of this library that take
`(S : Jacobi)` hold at it (`JacobiLaws.lean`). `proofs/multiplier/jacobi.py` checks each law against `(a/n)` defined
from Legendre symbols, with a corrupted copy of each that fails, and checks the five multiplier statements at
every primary `x + yi` and `q*` in a box, the matrix and constants of (16) at 784 and 74 cases, and the Fricke
matrices and symbols of (3) at 1,326 pairs `(π_n, b)`.

## Not formalized

* Shimura's formula `θ₀(γτ) = j(γ, τ) θ₀(τ)` (Shimura 1973, Proposition 2.2), and the values `θ₃(i)`,
  `θ₄(√-3)`, `θ₃(√-3)` the laws are stated with.
* That `γ` maps `i/2` to `τ_n` and `τ₀` to `τ`: Lean proves the integer identities the map rests on, not the
  Möbius action on `ℍ`.
* Of (7) at composite `n`: `Y(αu) = c_α ∏_t Y(u + t/α)` and `c_{αβ} = c_α c_β^{N(α)}`. Of the sign of `Q_n`: the
  split by `gcd(k, n)`, Möbius inversion, the reduction mod `𝔓`, the count by Gauss's lemma, and the product over
  pairs of primes.
* Of (9) and (10): that the form `p²e² + 4Bef + 4mf²` represents 1, which rests on the class group of
  discriminant `-48`; the theta values at `p²w`; and Burungale–Flach's Birch and Swinnerton-Dyer formula.
* Of (3) ⇔ (4): Matthews's formula for `G₄(π)`, Gauss's lemma on his product, and the step with `β² = -1`.
* The rest of law (3): Poisson summation, the Fricke relation, the Gauss sum `χ(2f)√n`, Guo–Ye–Yin's formula
  and Tunnell's theorem.
* The rest of law (16): Katz's comparison, the period step, and the lemma `P_{np} = (π_n(r)/p) P_n P_p`.
-/

namespace ThetaLaws.Congruent

#print axioms law2_matrix
#print axioms law2_symbol
#print axioms law2_root
#print axioms law2_multiplier
#print axioms law3_even_matrix
#print axioms law3_even_symbol
#print axioms law3_even_multiplier
#print axioms conj_coprime
#print axioms law3_odd_matrix
#print axioms law3_odd_symbol
#print axioms law3_even_M
#print axioms law3_even_f
#print axioms QSym.two_supp
#print axioms QSym.one_sub_i_four
#print axioms QSym.two_i
#print axioms QSym.odd
#print axioms QSym.even
#print axioms conj_coprime_w
#print axioms phase_M
#print axioms phase_f
#print axioms cubic_two
#print axioms sextic
#print axioms third_lines
#print axioms law7_mul
#print axioms law7_sign
#print axioms odd_prod
#print axioms sign_two
#print axioms law8_matrix
#print axioms law8_multiplier
#print axioms law8_half_matrix
#print axioms half_even
#print axioms half_odd
#print axioms law8_half
#print axioms law16_matrix
#print axioms law16_dn
#print axioms law16_constants
#print axioms law16_quartic_i
#print axioms twist_M
#print axioms twist_coprime
#print axioms twist_f
#print axioms cross_sym
#print axioms twist_sign
#print axioms twist_models

end ThetaLaws.Congruent
