import ThetaLaws.Sqrt2.Law157
import ThetaLaws.Sqrt2.Law158
import ThetaLaws.Sqrt2.Law158Three
import ThetaLaws.Sqrt2.Law158Line
import ThetaLaws.Sqrt2.Law165Line
import ThetaLaws.Sqrt2.Law159
import ThetaLaws.Sqrt2.Law160
import ThetaLaws.Sqrt2.Law161
import ThetaLaws.Sqrt2.Law162
import ThetaLaws.Sqrt2.Law163
import ThetaLaws.Sqrt2.Law164
import ThetaLaws.Sqrt2.Law166
import ThetaLaws.Sqrt2.Law165Int
import ThetaLaws.Sqrt2.Law168
import ThetaLaws.Sqrt2.Law172

/-!
# Law (157)'s multiplier, the phases of (158), (159), (163) and (164), the `L` line of (158), the sign of (160), the roots of (161) and (162)

Core Lean only, no Mathlib. `proofs/sqrt-2.md`, "## Law (157)", moves `τ = (b + √-2)/(2n²)` to `√-2/2` at `b` even and
to `(1 + √-2)/2` at `b` odd with a matrix `γ ∈ Γ₀(4)`, and reads `θ₀(τ)` from Shimura's multiplier
`j(γ) = ε_d⁻¹ (c/d) √(cz₀ + d)`. Shimura's transformation formula and the Jacobi symbol's laws are cited. This library
proves the rest at every `λ = x + y√-2` with `x` odd, `y ≠ 0` and `gcd(x, y) = 1`.

## Formalized, by step of the proof (`ThetaLaws/Sqrt2/Law157.lean`)

* `law157_matrix`: from `ν λ̄² = b + √-2`, `Re ν ≡ b` and `Im ν` is odd; both matrices are integral with determinant 1
  and `c ≡ 0 (mod 4)`, `cz₀ + d = s λ²`, and `γ z₀ = τ`.
* `signed_residue`, `sym157`: `(4sxy/d)` by reciprocity, from `Q ≡ -2y² (mod x)` and `Q ≡ x² (mod y)`.
* `law157_q_symbol`, `law157_even_symbol`, `law157_odd_symbol`: `d mod 4` and `(4sxy/d)` in closed form from `x mod 8`
  and `y mod 4`; `law157_q_symbol` takes any `Q ≡ 1, 7 (mod 8)` with the two residues, as the `θ₂` line needs.
* `law157_root`: `√(s λ²) = u λ` with `u = sign x` or `-i sign y` has positive real part.
* `law157_even_multiplier`, `law157_odd_multiplier`: `ε_d⁻¹ (c/d) u = ζ`, with `ζ` as in `zetaEven` and `zetaOdd`.
* `law157_theta2_matrix`, `law157_theta2_multiplier`: the `θ₂` line at `b ≡ 0 (mod 8)`, with `θ₂(w) = θ_odd(w/8)`,
  `γ ∈ Γ₀(16)` mapping `√-2/8` or `√-2/8 + 1/2` to `w/8`, and the unit `zetaTheta2`.

## The phase of (158) at `n ≡ 1 (mod 8)` (`ThetaLaws/Sqrt2/Law158.lean`), `y` even, `b` odd

* `law158_matrix`: with `e = Im ν`, `f = -xy` and `m n² = b² + 2`, `n²e² + 4bef + 4mf² = 1`, so
  `M = (n²e, -eb - fm; 4n²f, n²e)` has determinant `n²` and maps `τ` to `-τ̄`; and `n²e + 2f(b + √-2) = λ̄²`.
* `law158_symbol`: `(2f/n) = (-2xy/n) = χ₈(x)`.
* `law158_sigma`, `law158_phase`: `(2f/n) ζ = (-1)^{(n-1)/8}` at `x ≡ 1, 3 (mod 8)`.

## The phase of (158) at `n ≡ 3 (mod 8)` (`ThetaLaws/Sqrt2/Law158Three.lean`), `y` odd, `b ≡ 0 (mod 8)`

* `law158_three_e`, `law158_three_m`: `e ≡ 3` and `m ≡ 2 (mod 4)`.
* `law158_three_twoadic`: `16f ∣ e n² (ℓ²(e - ē b'²) - 4fℓ(ē b' + 1))`, so the sum mod `8f` of the Poisson step for
  `Σ χ(k) i^k e(k²z/4)` is `C₀ e(ℓ/4)`.
* `law158_three_phase`: `-i χ(2f) ζ = -i χ₋₄(y)`, so `Θ_n(w)² = -i χ₋₄(y) λ |Θ_n(w)|²/√n`.

## The `L` line of (158) (`ThetaLaws/Sqrt2/Law158Line.lean`), `proofs/sqrt-2-lines.md`

* `line_norm`, `line_phase`: `N(Mq + tγ₀) = nM² + 2bMt + nct²`, and `8m ∣ 4hn'Mt + xn'N(γ) - 4mMt` at `8 ∣ x`,
  so the phase of the Poisson step is `e(-xn'N(γ)/(8m)) (-1)^{Mt}`.
* `gamma0_mod2`, `line_classes`: `γ₀ ≡ b + (1 + bq₂)√-2 (mod 2)`; `γ ≡ 0 (mod 2)` exactly at `M, t` even, and at
  `b` odd `γ ≡ √-2` exactly at `M, t` odd.
* `line_weight`: `χ₋₈(mj + kn'x) = χ₋₈(j)` at `m ≡ 1, 3 (mod 8)` and `8 ∣ x`.
* `expansion_lines`, `weights_split`: both expansions `(√2m/π) E(𝔟) = conj G(z)` coefficient by coefficient for
  `N ≤ 300`, against the points of `a² + 2c² = N`.
* `tpp_sign`: `(-1)^{Mt + M + t} = 1` exactly at `M, t` even.

## The `L` lines of (159), (163)–(165) and (168) (`ThetaLaws/Sqrt2/Law165Line.lean`)

* `maass_laguerre`: `∂^r e(Aw) = r! (-4πv)^{-r} L_r^{(κ-1)}(4πAv) e(Aw)` at `κ = 1/2, 1, 3/2`, `r ≤ 12`.
* `hermite_laguerre`: `H_{2r}` and `H_{2r+1}` from `L_r^{(∓1/2)}`, `r ≤ 10`, so the weights are Hermite functions.
* `moment_r1`: the case `j = 2` by the moments of the shifted Gaussian.
* `exponent_line`, `exponent_168`: the constants `2^{(14j-3)/4}/(1 + δ)` and that of (168).

## The phase of (159) (`ThetaLaws/Sqrt2/Law159.lean`), `b` and `y` odd

* `law159_e`: `e = Im ν ≡ 1 (mod 4)`, so the cube of `θ₀`'s multiplier matches `T`'s.
* `law159_symbol`: `χ(2f) = (-2xy/n) = χ₋₈(x) χ₋₄(y)`.
* `law159_phase`: `i χ₋₄(y) · (-i χ(2f)) · ζ³ = 1`, so `T² = i χ₋₄(y) λ³ |T|²/n^{3/2}`.

## The sign of (160) (`ThetaLaws/Sqrt2/Law160.lean`)

* `law160_symbol`: `(-xy/n)` is `χ₈(x)` at `y` even and `-χ₋₈(x) χ₋₄(y)` at `y` odd.
* `law160_sigma`: `χ₋₄(n) ε(λ) (-xy/n)` is `χ₋₄(x) (-1)^{y/2}` at `y` even and `-χ₋₄(y)` at `y` odd, with `ε`
  of `eps160`.
* `law160_closed`: `χ₋₄(x) (-1)^{y/2} = (-1)^{(n-1)/8}` at `x ≡ 1, 3 (mod 8)`.

## The square of (162) (`ThetaLaws/Sqrt2/Law162.lean`)

* `law162_root_even`, `law162_root_odd`: `i^{xy}` is `(-1)^{y/2}` at `y` even and `i χ₋₄(y) χ₈(x)` at `y` odd, so
  `(-2)^m` times (160) times (161) is the square of (162).

## The roots of unity in (161) and (162) (`ThetaLaws/Sqrt2/Law161.lean`)

* `gam_tau`, `gam_kummer`, `del_tau`, `del_kummer`: `τ(γ)/γ³ = ((1 + i)/γ)⁴` and `τ(δ)/δ³ = ((1 + ζ₈)/2)⁸` in
  `ℤ[ζ₈]`, so `ℚ(ζ₈, γ^{1/4})` and `ℚ(ζ₈, δ^{1/8})` are abelian over `ℚ(√-2)`.
* `del_kappa`: `δ = ζ₈ κ³ τ(κ)`.
* `law161_composite`: the composite step's identities for `c` and `c₃` at all pairs of classes mod 16.

## The phase of (163) (`ThetaLaws/Sqrt2/Law163.lean`)

* `law163_e`: `e ≡ 1 (mod 4)` at `y` even; `law158_three_m` gives `m ≡ 2 (mod 4)` at `b ≡ 0 (mod 4)`.
* `law163_twoadic`: `16f ∣ e n² (e - ē b'²)` and `4 ∣ ē b' - 1`, so `S₈(ℓ) = S₈(0) e(-ℓ/4)`.
* `law163_phase`: the unit `χ(2f) ζ = (-1)^{(n-1)/8}`, as in `law158_phase`.

## The phase of (164) (`ThetaLaws/Sqrt2/Law164.lean`)

* `law164_j`: `j(τ)² = (ζ λ̄)² = n²e + 2f(b + √-2) = Cτ + A` at `ζ = ±1`, so `J² = (Cz + A)/n` exactly.
* `law164_phase`, `law164_three_phase`: the units of (158), `law158_phase` and `law158_three_phase` restated.

## Laws (166) and (170) mod `p` (`ThetaLaws/Sqrt2/Law166.lean`)

* `closed`: from `m(J + p + 1) = (J + 1) C m(J)` where `p = 0`, `m(j + t(p + 1)) = Cᵗ (j + 1) ⋯ (j + t) m(j)`.
* `vanish`: with `m(p) = 0`, `m(j + t(p + 1)) = 0` when `j ≤ p ≤ j + t`, where the bound of (166) is positive.
* `ratio`: `R(j + t(p + 1)) = Cᵗ R(j)` when `j + t < p`, which is (170) where its bound is 0.

## Laws (168) and (169) (`ThetaLaws/Sqrt2/Law168.lean`)

* `dd_eq`: `𝒟^[r] f = q_r(y) Gʳ f` at every `r`, for `f = θ₄` and `η³`, with the integer recursion of (168).
* `Law168.at_root`: `∂ʳ f(√−2) = q_r(1) G(√−2)ʳ f(√−2)`, through Eta27's `zagier`, where `y = 1` and `φ* = 0`.
* `table`: `q_r(1)` for `r ≤ 7` and `r ≤ 6`, as in `results/sqrt2_recursion.txt`.
* `za_closed`, `za_factor`, `par_zero`: Zagier's coefficients in closed form; `Dⁿ f − 𝒟^[n] f` has the factor
  `κ + 2n − 2`, which is `p` at `κ = 3`, `n = (p − 1)/2`.

## Laws (172) and (173) (`ThetaLaws/Sqrt2/Law172.lean`)

* `step`, `first`: the induction step of `𝒟^[M+h] f ≡ ε (𝒟^[M] f + (2M + δ − 1) P 𝒟^[M−1] f)` at `2h + 1 = 0`,
  `κ = 1 + 2δ`, `δ = 0, 1`, for any `P`.
* `base0`, `base1`: Fermat's `D^{h+1} f = ε Df` and `D^h f = ε f` give the bases through `par_zero`.
* `shift0`, `shift1`: the congruence for every `M ≥ 1`; `two_h_add_one`: `p = 0` gives `2h + 1 = 0`.

## The integrality of `m_{n,j}` (`ThetaLaws/Sqrt2/Law165Int.lean`)

* `mod3_unit`: where `3 = 0`, `m(j + 2) = m(j)` for `j ≥ 1` with `m(0) = m(1) = 1`, `m(2) = -1` gives `m(j)² = 1`, so
  `m_{1,j} ≠ 0` at every `j`.
* `gauss_power`: `n^(2j+1) (n s²) = (n^(j+1) s)²`, the rational factor of Theorem 2.
* `disc_point`, `disc_image`, `odd_m`: the CM point `z₀` of Theorem 3 and `64n² z₀` have forms of discriminant `-512`,
  primitive at 2.

## Not formalized

Shimura's transformation formula, Poisson summation, the sign of the Gauss sum, the laws of the Jacobi symbol (the
fields of `Jacobi`), for the `L` line of (158) Hecke's limit and expansion, Dirichlet's `r(N)`, the period and the
formula of Birch and Swinnerton-Dyer, for the `L` lines of (159) and (163)–(168) the raising operator on Hecke's
series and Groenewold's formula, for (160) the division polynomial, the formal group, Deuring's theorem and the Grössencharakter,
for (162) Vélu's formula for `x ∘ [√-2]`, for the roots of (161) and (162) Kummer theory, Artin reciprocity and the
prime case at one prime per class, for (164) the equivariance of the Maass derivative, and for (168) and (169)
the identities of Jacobi and Ramanujan, the values at `√−2`, and the congruences of Fermat, Lucas and Jacobi's `θ₃² =
₂F₁`, and for (172) and (173) the congruences of `E_{p±1}`, the division by the Hasse polynomial and Deuring's theorem, and
for (166) and (170) the shift itself, through the `q`-expansion principle at the CM points, and for the
integrality of `m_{n,j}` the `q`-expansion principle, Shimura's period theorem and Shimura reciprocity.
-/
