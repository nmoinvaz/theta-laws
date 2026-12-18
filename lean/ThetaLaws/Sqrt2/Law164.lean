import ThetaLaws.Sqrt2.Law158Three

/-!
# Law (164): the phase

`proofs/sqrt-2.md`, "## The phases of laws (164) and (165)". The Poisson step of (158) gives
`ϑ(Mz) = κ J(z) ϑ(z)` for all `z`, with `J = j/√n`, `j` the ratio of `θ₀` or `G` at `Mz` and `n²z`, and `κ` the unit
of (158). As `j(τ) = ζ λ̄` with `ζ = ±1` and `Cτ + A = λ̄²`, the constant `j² / (Cz + A)` is 1, so `J² = (Cz + A)/n` is
the automorphy factor of `M/n ∈ SL₂(ℝ)`. The Maass derivative is equivariant, `∂(f|_k g) = (∂f)|_{k+2} g`, so
`(∂ϑ)(Mz) = κ J(z)⁵ (∂ϑ)(z)`, and at `τ` the unit of `(∂ϑ)²/λ⁵` is that of `ϑ²/λ`. Lean proves `j(τ)² = Cτ + A` and
restates the units. Poisson summation and the equivariance of `∂` are cited.
-/

namespace ThetaLaws.Sqrt2

open ThetaLaws.Congruent
open ThetaLaws.Congruent.GI

/-- **Law (164), the branch.** With `j(τ) = ζ λ̄`, `ζ = ±1`: `j(τ)² = n²e + 2f(b + √-2) = Cτ + A`, at any `y`. -/
theorem law164_j {x y b m ζ : Int} {ν : Z2} (hx : x % 2 = 1)
    (hν : (⟨b, 1⟩ : Z2) = ν * (Z2.conj ⟨x, y⟩ * Z2.conj ⟨x, y⟩))
    (hm : m * ((x * x + 2 * (y * y)) * (x * x + 2 * (y * y))) = b * b + 2) (hζ : ζ * ζ = 1) :
    let n := x * x + 2 * (y * y)
    let e := ν.im
    let f := -(x * y)
    (⟨ζ * x, -(ζ * y)⟩ : Z2) * ⟨ζ * x, -(ζ * y)⟩ = ⟨n * n * e + 2 * f * b, 2 * f⟩ := by
  intro n e f
  rw [(law158_matrix hx hν hm).2.2]
  apply Z2.ext' <;> simp only [Z2.conj, Z2.mul_re, Z2.mul_im]
  · have h : ζ * x * (ζ * x) - 2 * -(ζ * y) * -(ζ * y) = (ζ * ζ) * (x * x - 2 * (y * y)) := by grind
    rw [h, hζ]; grind
  · have h : ζ * x * -(ζ * y) + -(ζ * y) * (ζ * x) = (ζ * ζ) * (x * -y + -y * x) := by grind
    rw [h, hζ]; grind

/-- **Law (164), the phase at `n ≡ 1 (mod 8)`.** `(∂θ)(τ)² = χ(2f) ζ λ⁵ |∂θ|²/n^{5/2}`, with the unit of (158):
`law158_phase` restated. -/
theorem law164_phase (S : Jacobi) {x y : Int} (hx : x % 8 = 1 ∨ x % 8 = 3) (hy : y % 2 = 0)
    (hg : Nat.Coprime x.natAbs y.natAbs) (hy0 : y ≠ 0) :
    ofInt (S.J (2 * -(x * y)) (x * x + 2 * (y * y)).natAbs) * zetaOdd x y =
      ofInt (if (x * x + 2 * (y * y)) % 16 = 1 then 1 else -1) :=
  law158_phase S hx hy hg hy0

/-- **Law (164), the phase at `n ≡ 3 (mod 8)`.** `(∂Θ_n)(w)² = -iχ₋₄(y) λ⁵ |∂Θ_n|²/n^{5/2}`, with the unit of (158):
`law158_three_phase` restated. -/
theorem law164_three_phase (S : Jacobi) {x y : Int} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hg : Nat.Coprime x.natAbs y.natAbs) :
    (⟨0, -S.J (2 * -(x * y)) (x * x + 2 * (y * y)).natAbs⟩ : GI) * zetaOdd x y = ⟨0, -chi4 y⟩ :=
  law158_three_phase S hx hy hg

end ThetaLaws.Sqrt2
