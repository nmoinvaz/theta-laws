import ThetaLaws.Sqrt2.Law157
import ThetaLaws.Sqrt2.Law158

/-!
# Shimura's multiplier of law (157) and the phase of law (158) over `ℚ(√-2)`

Core Lean only, no Mathlib. `proofs/sqrt-2.md`, "## Law (157)", moves `τ = (b + √-2)/(2n²)` to `√-2/2` at `b` even and
to `(1 + √-2)/2` at `b` odd with a matrix `γ ∈ Γ₀(4)`, and reads `θ₀(τ)` from Shimura's multiplier
`j(γ) = ε_d⁻¹ (c/d) √(cz₀ + d)`. Shimura's transformation formula and the Jacobi symbol's laws are cited. This library
proves the rest at every `λ = x + y√-2` with `x` odd, `y ≠ 0` and `gcd(x, y) = 1`.

## Formalized, by step of the proof (`ThetaLaws/Sqrt2/Law157.lean`)

* `law157_matrix`: from `ν λ̄² = b + √-2`, `Re ν ≡ b` and `Im ν` is odd; both matrices are integral with determinant 1
  and `c ≡ 0 (mod 4)`, `cz₀ + d = s λ²`, and `γ z₀ = τ`.
* `signed_residue`, `sym157`: `(4sxy/d)` by reciprocity, from `Q ≡ -2y² (mod x)` and `Q ≡ x² (mod y)`.
* `law157_even_symbol`, `law157_odd_symbol`: `d mod 4` and `(4sxy/d)` in closed form from `x mod 8` and `y mod 4`.
* `law157_root`: `√(s λ²) = u λ` with `u = sign x` or `-i sign y` has positive real part.
* `law157_even_multiplier`, `law157_odd_multiplier`: `ε_d⁻¹ (c/d) u = ζ`, with `ζ` as in `zetaEven` and `zetaOdd`.

## The phase of (158) at `n ≡ 1 (mod 8)` (`ThetaLaws/Sqrt2/Law158.lean`), `y` even, `b` odd

* `law158_matrix`: with `e = Im ν`, `f = -xy` and `m n² = b² + 2`, `n²e² + 4bef + 4mf² = 1`, so
  `M = (n²e, -eb - fm; 4n²f, n²e)` has determinant `n²` and maps `τ` to `-τ̄`; and `n²e + 2f(b + √-2) = λ̄²`.
* `law158_symbol`: `(2f/n) = (-2xy/n) = χ₈(x)`.
* `law158_sigma`, `law158_phase`: `(2f/n) ζ = (-1)^{(n-1)/8}` at `x ≡ 1, 3 (mod 8)`.

## Not formalized

Shimura's transformation formula, Poisson summation, the laws of the Jacobi symbol (the fields of `Jacobi`), the
`θ₂` line of (157), and (158) at `n ≡ 3 (mod 8)`.
-/
