import ThetaLaws.Sqrt2.Law158

/-!
# Law (160): the sign of the product of the `λ`-division values

`proofs/sqrt-2.md`, "## Law (160)". On `E : y² = x³ + 4x² + 2x`, `R = Π x(P)` over `(E[λ] ∖ 0)/±` has
`R λ = σ (√-2)^m` with `m = (n - 1)/2` and `σ = ±1`. Reduction modulo a prime `λ`, Deuring's theorem and the
Grössencharakter `ψ(λ) = ε(λ) λ` of Hashimoto, Long and Yang give `σ = χ₋₄(n) ε(λ) (b/n)` with `b ≡ √-2 (mod λ)`, so
`(b/n) = (-xy/n)`, and the product over the primes of `n` keeps this form. Lean proves `(-xy/n)` in closed form and
`σ = χ₋₄(x) (-1)^{y/2}` at `y` even and `-χ₋₄(y)` at `y` odd, which is `(-1)^{(n-1)/8}` at `x ≡ 1, 3 (mod 8)`. The
formal group, Deuring's theorem, the character and the laws of the Jacobi symbol are cited.
-/

namespace ThetaLaws.Sqrt2

open ThetaLaws.Congruent

/-- `ε(λ) = ψ(λ)/λ` for the Grössencharakter `ψ` of `E`: `χ₋₈(x) (-1)^{y/2}` at `y` even, `-χ₋₈(x)` at `y` odd -/
def eps160 (x y : Int) : Int := chi8m x * (if y % 2 = 0 then (if y % 4 = 0 then 1 else -1) else -1)

/-- **Law (160), the symbol.** `(-xy/n)` at `n = x² + 2y²`: `χ₈(x)` at `y` even, by law158_symbol and `(2/n) = 1`;
`-χ₋₈(x) χ₋₄(y)` at `y` odd, from `(-1/n) = -1`, `(x/n) = ±(2y²/|x|)` and `(y/n) = ±(x²/|y|)`. -/
theorem law160_symbol (S : Jacobi) {x y : Int} (hx : x % 2 = 1) (hg : Nat.Coprime x.natAbs y.natAbs) (hy0 : y ≠ 0) :
    S.J (-(x * y)) (x * x + 2 * (y * y)).natAbs = if y % 2 = 0 then chi8 x else -(chi8m x * chi4 y) := by
  have hx8 := odd_sq_mod8 hx
  have hxx : 0 ≤ x * x := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
  have hyy0 : 0 ≤ y * y := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
  by_cases hy : y % 2 = 0
  · simp only [hy, ↓reduceIte]
    have h158 := law158_symbol S hx hy hg hy0
    have hyy := sq_even_mod4 hy
    generalize hN : (x * x + 2 * (y * y)).natAbs = N at h158 ⊢
    have hN8 : N % 8 = 1 := by omega
    have hNodd : N % 2 = 1 := by omega
    rw [show -2 * x * y = 2 * -(x * y) by grind, S.mul _ _ _ hNodd, S.two N hNodd] at h158
    simpa [hN8] using h158
  · have hy1 : y % 2 = 1 := by omega
    simp only [hy, ↓reduceIte]
    have hy8 := odd_sq_mod8 hy1
    generalize hN : (x * x + 2 * (y * y)).natAbs = N
    have hNi : (N : Int) = x * x + 2 * (y * y) := by omega
    have hN8 : N % 8 = 3 := by omega
    have hNodd : N % 2 = 1 := by omega
    have hX : x.natAbs % 2 = 1 := by omega
    have hX2 : Nat.Coprime x.natAbs 2 := by
      apply Nat.Coprime.symm; rw [Nat.Coprime, Nat.gcd_rec, hX]; rfl
    have hcX : Nat.Coprime x.natAbs N := by
      apply coprime_of (c := 2 * (y.natAbs * y.natAbs)) (Nat.Coprime.mul_right hX2 (Nat.Coprime.mul_right hg hg))
      intro g ga gd
      have h1 : (g : Int) ∣ x := Int.ofNat_dvd_left.mpr ga
      have h2 : (g : Int) ∣ (N : Int) := Int.natCast_dvd_natCast.mpr gd
      have h3 : (g : Int) ∣ 2 * (y * y) := by
        have := Int.dvd_sub h2 (Int.dvd_mul_of_dvd_right h1 : (g : Int) ∣ x * x)
        rwa [show (N : Int) - x * x = 2 * (y * y) by omega] at this
      simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp h3
    have hcY : Nat.Coprime y.natAbs N := by
      apply coprime_of (c := x.natAbs * x.natAbs) (Nat.Coprime.mul_right hg.symm hg.symm)
      intro g ga gd
      have h1 : (g : Int) ∣ y := Int.ofNat_dvd_left.mpr ga
      have h2 : (g : Int) ∣ (N : Int) := Int.natCast_dvd_natCast.mpr gd
      have h3 : (g : Int) ∣ x * x := by
        have := Int.dvd_sub h2 (Int.dvd_mul_of_dvd_right h1 : (g : Int) ∣ 2 * y * y)
        rwa [show (N : Int) - 2 * y * y = x * x by rw [hNi]; grind] at this
      simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp h3
    have hJX := signed_residue S hx hNodd hcX (k := 2) (t := y) (K := x) (by rw [hNi]; grind) hg.symm
    have hJY := signed_residue S hy1 hNodd hcY (k := 1) (t := x) (K := 2 * y) (by rw [hNi]; grind) hg
    have hsplit : S.J (-(x * y)) N = S.J (-1) N * S.J x N * S.J y N := by
      rw [show -(x * y) = (-1) * x * y by grind, S.mul _ _ _ hNodd, S.mul _ _ _ hNodd]
    rw [hsplit, hJX, hJY, S.neg_one N hNodd, S.two _ hX, S.one (by omega : y.natAbs % 2 = 1)]
    simp only [chi8m, chi4]
    repeat' split
    all_goals omega

/-- **Law (160), the sign.** `σ = χ₋₄(n) ε(λ) (-xy/n)` is `χ₋₄(x) (-1)^{y/2}` at `y` even and `-χ₋₄(y)` at `y` odd. -/
theorem law160_sigma (S : Jacobi) {x y : Int} (hx : x % 2 = 1) (hg : Nat.Coprime x.natAbs y.natAbs) (hy0 : y ≠ 0) :
    chi4 (x * x + 2 * (y * y)) * eps160 x y * S.J (-(x * y)) (x * x + 2 * (y * y)).natAbs =
      if y % 2 = 0 then chi4 x * (if y % 4 = 0 then 1 else -1) else -chi4 y := by
  rw [law160_symbol S hx hg hy0]
  have hx8 := odd_sq_mod8 hx
  simp only [chi4, chi8, chi8m, eps160]
  by_cases hy : y % 2 = 0
  · have hyy := sq_even_mod4 hy
    repeat' split
    all_goals omega
  · have hyy := odd_sq_mod8 (show y % 2 = 1 by omega)
    repeat' split
    all_goals omega

/-- **Law (160), the closed form.** At `x ≡ 1, 3 (mod 8)` and `y` even, `χ₋₄(x) (-1)^{y/2} = (-1)^{(n-1)/8}`. -/
theorem law160_closed {x y : Int} (hx : x % 8 = 1 ∨ x % 8 = 3) (hy : y % 2 = 0) :
    chi4 x * (if y % 4 = 0 then 1 else -1) = if (x * x + 2 * (y * y)) % 16 = 1 then 1 else -1 := by
  have hxx := sq_mod16 (show x % 2 = 1 by omega)
  have hyy := sq_even_mod16 hy
  simp only [chi4]
  split at hxx <;> split at hyy <;> repeat' split
  all_goals omega

end ThetaLaws.Sqrt2
