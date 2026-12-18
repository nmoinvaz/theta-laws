import ThetaLaws.Sqrt2.Law160

/-!
# Law (159): the phase

`proofs/sqrt-2.md`, "## The phase of law (159)". At `n ≡ 3 (mod 8)` and `b` odd, `y` is odd, and the matrix `M` of
law158_matrix maps `τ` to `-τ̄`. The Poisson step for `T(z) = Σ k (k/n) e^{2πik²z}` gives
`T(Mz)/T(z) = -i χ(2f) n^{-3/2} (θ₀(Mz)/θ₀(n²z))³`, the cube being exact as `e = Im ν ≡ 1 (mod 4)`. With (157) at odd
`b`, `T(τ)² = i χ₋₄(y) λ³ |T(τ)|²/n^{3/2}`. Lean proves `e ≡ 1 (mod 4)`, `χ(2f) = χ₋₈(x) χ₋₄(y)` and that the unit
is `i χ₋₄(y)`. Poisson summation and the laws of the Jacobi symbol are cited.
-/

namespace ThetaLaws.Sqrt2

open ThetaLaws.Congruent
open ThetaLaws.Congruent.GI

/-- **Law (159), `e mod 4`.** At `b` and `y` odd, `e = Im ν ≡ 1 (mod 4)`: `1 = e (x² - 2y²) - 2xy Re ν` with
`x² - 2y² ≡ 3 (mod 4)` and `Re ν` odd. -/
theorem law159_e {x y b : Int} {ν : Z2} (hx : x % 2 = 1) (hy : y % 2 = 1) (hb : b % 2 = 1)
    (hν : (⟨b, 1⟩ : Z2) = ν * (Z2.conj ⟨x, y⟩ * Z2.conj ⟨x, y⟩)) : ν.im % 4 = 1 := by
  have hre := congrArg Z2.re hν
  have him := congrArg Z2.im hν
  simp only [Z2.conj, Z2.mul_re, Z2.mul_im] at hre him
  have e1 : ν.re * (x * x - 2 * -y * -y) - 2 * ν.im * (x * -y + -y * x) =
      ν.re * (x * x - 2 * (y * y)) + 4 * (ν.im * (x * y)) := by grind
  have e2 : ν.re * (x * -y + -y * x) + ν.im * (x * x - 2 * -y * -y) =
      ν.im * (x * x - 2 * (y * y)) - 2 * (ν.re * (x * y)) := by grind
  rw [e1] at hre; rw [e2] at him
  have hx8 := odd_sq_mod8 hx
  have hy8 := odd_sq_mod8 hy
  have hA : (x * x - 2 * (y * y)) % 4 = 3 := by omega
  have hR := Int.mul_emod ν.re (x * x - 2 * (y * y)) 2
  have hR2 : ν.re % 2 = 1 := by
    rw [show (x * x - 2 * (y * y)) % 2 = 1 by omega] at hR; omega
  have hxy : (x * y) % 2 = 1 := by
    have h := Int.mul_emod x y 2; rw [hx, hy] at h; omega
  have hP : (ν.re * (x * y)) % 2 = 1 := by
    have h := Int.mul_emod ν.re (x * y) 2; rw [hR2, hxy] at h; omega
  have hI := Int.mul_emod ν.im (x * x - 2 * (y * y)) 4
  rw [hA] at hI
  have : ν.im % 4 = 0 ∨ ν.im % 4 = 1 ∨ ν.im % 4 = 2 ∨ ν.im % 4 = 3 := by omega
  rcases this with h | h | h | h <;> rw [h] at hI <;> omega

/-- **Law (159), the symbol.** At `y` odd, `n ≡ 3 (mod 8)`, so `(2/n) = -1` and with law160_symbol
`χ(2f) = (-2xy/n) = χ₋₈(x) χ₋₄(y)`. -/
theorem law159_symbol (S : Jacobi) {x y : Int} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hg : Nat.Coprime x.natAbs y.natAbs) :
    S.J (2 * -(x * y)) (x * x + 2 * (y * y)).natAbs = chi8m x * chi4 y := by
  have h160 := law160_symbol S hx hg (by omega)
  have hx8 := odd_sq_mod8 hx
  have hy8 := odd_sq_mod8 hy
  have hxx : 0 ≤ x * x := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
  have hyy : 0 ≤ y * y := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
  simp only [show ¬(y % 2 = 0) by omega, ↓reduceIte] at h160
  generalize hN : (x * x + 2 * (y * y)).natAbs = N at h160 ⊢
  have hN8 : N % 8 = 3 := by omega
  have hNodd : N % 2 = 1 := by omega
  rw [S.mul _ _ _ hNodd, h160, S.two N hNodd]
  simp only [hN8]
  simp only [chi8m, chi4]
  repeat' split
  all_goals omega

/-- **Law (159), the phase.** With `κ = -i χ(2f)` and `ζ = χ₋₈(x)` of (157) at `b` and `y` odd,
`T(τ)/conj T(τ) = (κ ζ̄³)⁻¹ λ³/n^{3/2}`, and `(κ ζ̄³)⁻¹ = i χ₋₄(y)`: `i χ₋₄(y) · κ ζ³ = 1`. -/
theorem law159_phase (S : Jacobi) {x y : Int} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hg : Nat.Coprime x.natAbs y.natAbs) :
    (⟨0, chi4 y⟩ : GI) * (⟨0, -S.J (2 * -(x * y)) (x * x + 2 * (y * y)).natAbs⟩ *
      (zetaOdd x y * zetaOdd x y * zetaOdd x y)) = ⟨1, 0⟩ := by
  rw [law159_symbol S hx hy hg]
  have hz : zetaOdd x y = ofInt (chi8m x) := by
    simp only [zetaOdd, show ¬(y % 4 = 2) by omega, ↓reduceIte]
  rw [hz]
  have h4 : chi4 y * chi4 y = 1 := by simp only [chi4]; split <;> decide
  have h8 : chi8m x * chi8m x = 1 := by simp only [chi8m]; split <;> decide
  apply ext' <;> simp only [ofInt, mul_re, mul_im] <;> grind

end ThetaLaws.Sqrt2
