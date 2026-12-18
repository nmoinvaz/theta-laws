import ThetaLaws.Sqrt2.Law157

/-!
# Law (158): the phase at `n ≡ 1 (mod 8)`

`proofs/sqrt-2.md`, "## The phase of law (158) at n ≡ 1 (mod 8)". `λ = x + y√-2` with `x` odd and `y` even, `b` odd,
`b + √-2 = ν λ̄²`, `m n² = b² + 2`. With `e = Im ν` and `f = -xy`, `M = (n²e, -eb - fm; 4n²f, n²e)` has determinant
`n²` and maps `τ` to `-τ̄`. The Poisson step of law (3) then gives `θ̄(τ)/θ(τ) = (2f/n) θ̄₀(τ)/(√n θ₄(√-2))`, and with
(157) `θ(τ)² = (2f/n) ζ λ |θ(τ)|²/√n`. Lean proves the matrix, `(2f/n) = χ₈(x)` and `(2f/n) ζ = (-1)^{(n-1)/8}` at
`x ≡ 1, 3 (mod 8)`. Poisson summation and the laws of the Jacobi symbol are cited.
-/

namespace ThetaLaws.Sqrt2

open ThetaLaws.Congruent
open ThetaLaws.Congruent.GI

/-- **Law (158), the matrix.** With `e = Im ν`, `f = -xy` and `m n² = b² + 2`: `n²e² + 4bef + 4mf² = 1`, so
`M = (n²e, B; 4n²f, n²e)` with `B = -eb - fm` has determinant `n²`; `M τ = -τ̄` is `eb + B + fm = 0`, as
`τ + τ̄ = b/n²` and `τ τ̄ = m/(4n²)`. And `n²e + 2f(b + √-2) = λ̄²`. -/
theorem law158_matrix {x y b m : Int} {ν : Z2} (hx : x % 2 = 1)
    (hν : (⟨b, 1⟩ : Z2) = ν * (Z2.conj ⟨x, y⟩ * Z2.conj ⟨x, y⟩))
    (hm : m * ((x * x + 2 * (y * y)) * (x * x + 2 * (y * y))) = b * b + 2) :
    let n := x * x + 2 * (y * y)
    let e := ν.im
    let f := -(x * y)
    n * n * (e * e) + 4 * b * e * f + 4 * m * (f * f) = 1 ∧
      (n * n * e) * (n * n * e) - (-e * b - f * m) * (4 * (n * n) * f) = n * n ∧
      (⟨n * n * e + 2 * f * b, 2 * f⟩ : Z2) = Z2.conj ⟨x, y⟩ * Z2.conj ⟨x, y⟩ := by
  intro n e f
  have hre := congrArg Z2.re hν
  have him := congrArg Z2.im hν
  simp only [Z2.conj, Z2.mul_re, Z2.mul_im] at hre him
  have e1 : ν.re * (x * x - 2 * -y * -y) - 2 * ν.im * (x * -y + -y * x) =
      ν.re * (x * x - 2 * (y * y)) + 4 * (ν.im * (x * y)) := by grind
  have e2 : ν.re * (x * -y + -y * x) + ν.im * (x * x - 2 * -y * -y) =
      ν.im * (x * x - 2 * (y * y)) - 2 * (ν.re * (x * y)) := by grind
  rw [e1] at hre; rw [e2] at him
  have hC : ν.im * (x * x - 2 * (y * y)) - 2 * (ν.re * (x * y)) - 1 = 0 := by omega
  have hx8 := odd_sq_mod8 hx
  have hy0 : 0 ≤ y * y := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
  have hn0 : n * n ≠ 0 := by
    have : n ≠ 0 := by simp only [n]; omega
    exact Int.mul_ne_zero this this
  -- `n² (n²e² + 4bef) + 4f²(b² + 2) - n² = C (x² - 2y²)² (C + 2)`, with `C = 0` from `Im(ν λ̄²) = 1`
  have hfac : n * n * (n * n * (e * e)) + 4 * (n * n) * b * e * f + 4 * (f * f) * (b * b + 2) - n * n =
      (ν.im * (x * x - 2 * (y * y)) - 2 * (ν.re * (x * y)) - 1) * ((x * x - 2 * (y * y)) * (x * x - 2 * (y * y))) *
        (ν.im * (x * x - 2 * (y * y)) - 2 * (ν.re * (x * y)) + 1) := by
    simp only [n, e, f]; rw [hre]; grind
  rw [hC, Int.zero_mul, Int.zero_mul] at hfac
  have hform : n * n * (n * n * (e * e) + 4 * b * e * f + 4 * m * (f * f)) = n * n * 1 := by
    have : n * n * (n * n * (e * e) + 4 * b * e * f + 4 * m * (f * f)) =
        n * n * (n * n * (e * e)) + 4 * (n * n) * b * e * f + 4 * (f * f) * (m * (n * n)) := by grind
    rw [this, show m * (n * n) = b * b + 2 from hm]; omega
  have h1 := Int.eq_of_mul_eq_mul_left hn0 hform
  refine ⟨h1, ?_, ?_⟩
  · have : (n * n * e) * (n * n * e) - (-e * b - f * m) * (4 * (n * n) * f) =
        n * n * (n * n * (e * e) + 4 * b * e * f + 4 * m * (f * f)) := by grind
    rw [this, h1, Int.mul_one]
  · have hA := congrArg (fun t => (x * x - 2 * (y * y)) * t) him
    apply Z2.ext' <;> simp only [Z2.conj, Z2.mul_re, Z2.mul_im, n, e, f] <;> (try rw [hre]) <;> grind

theorem sq_mod16 {x : Int} (hx : x % 2 = 1) : x * x % 16 = if x % 8 = 1 ∨ x % 8 = 7 then 1 else 9 := by
  have h := Int.mul_emod x x 16
  have : x % 16 = 1 ∨ x % 16 = 3 ∨ x % 16 = 5 ∨ x % 16 = 7 ∨ x % 16 = 9 ∨ x % 16 = 11 ∨ x % 16 = 13 ∨
      x % 16 = 15 := by omega
  rcases this with h' | h' | h' | h' | h' | h' | h' | h' <;> rw [h'] at h <;> split <;> omega

/-- `y² mod 16` for even `y`: 4 at `y ≡ 2`, 0 at `y ≡ 0 (mod 4)` -/
theorem sq_even_mod16 {y : Int} (hy : y % 2 = 0) : y * y % 16 = if y % 4 = 2 then 4 else 0 := by
  have h := Int.mul_emod y y 16
  have : y % 16 = 0 ∨ y % 16 = 2 ∨ y % 16 = 4 ∨ y % 16 = 6 ∨ y % 16 = 8 ∨ y % 16 = 10 ∨ y % 16 = 12 ∨
      y % 16 = 14 := by omega
  rcases this with h' | h' | h' | h' | h' | h' | h' | h' <;> rw [h'] at h <;> split <;> omega

/-- **Law (158), the symbol.** At `n = x² + 2y² ≡ 1 (mod 8)`: `(2f/n) = (-2xy/n) = χ₈(x)`, from `(-1/n) = (2/n) = 1`,
`(x/n) = (n/|x|) = (2y²/|x|)` and `(y'/n) = (x²/|y'|) = 1`. -/
theorem law158_symbol (S : Jacobi) {x y : Int} (hx : x % 2 = 1) (hy : y % 2 = 0) (hg : Nat.Coprime x.natAbs y.natAbs)
    (hy0 : y ≠ 0) :
    S.J (-2 * x * y) (x * x + 2 * (y * y)).natAbs = chi8 x := by
  have hx8 := odd_sq_mod8 hx
  have hyy := sq_even_mod4 hy
  have hxx : 0 ≤ x * x := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
  have hyy0 : 0 ≤ y * y := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
  generalize hN : (x * x + 2 * (y * y)).natAbs = N
  have hNi : (N : Int) = x * x + 2 * (y * y) := by omega
  have hN8 : N % 8 = 1 := by omega
  have hNodd : N % 2 = 1 := by omega
  have hX : x.natAbs % 2 = 1 := by omega
  obtain ⟨e, y', hye, hy'⟩ := two_pow_mul_odd y.natAbs y (Nat.le_refl _) hy0
  have hY'Y : y'.natAbs ∣ y.natAbs := by rw [hye, Int.natAbs_mul]; exact Nat.dvd_mul_left _ _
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
  have hgY : Nat.Coprime y'.natAbs x.natAbs := Nat.Coprime.coprime_dvd_left hY'Y hg.symm
  have hcY : Nat.Coprime y'.natAbs N := by
    apply coprime_of (c := x.natAbs * x.natAbs) (Nat.Coprime.mul_right hgY hgY)
    intro g ga gd
    have h1 : (g : Int) ∣ y' := Int.ofNat_dvd_left.mpr ga
    have h2 : (g : Int) ∣ (N : Int) := Int.natCast_dvd_natCast.mpr gd
    have h3 : (g : Int) ∣ x * x := by
      have := Int.dvd_sub h2 (Int.dvd_mul_of_dvd_right h1 : (g : Int) ∣ 2 * y * 2 ^ e * y')
      rwa [show (N : Int) - 2 * y * 2 ^ e * y' = x * x by rw [hNi]; grind] at this
    simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp h3
  have hJX := signed_residue S hx hNodd hcX (k := 2) (t := y) (K := x) (by rw [hNi]; grind) hg.symm
  have hJY := signed_residue S hy' hNodd hcY (k := 1) (t := x) (K := 2 * y * 2 ^ e)
    (by rw [hNi]; grind) hgY.symm
  have hJ2 : S.J 2 N = 1 := by rw [S.two N hNodd]; simp [hN8]
  have hsplit : S.J (-2 * x * y) N = S.J (-1) N * S.J 2 N * S.J x N * (S.J 2 N ^ e * S.J y' N) := by
    rw [show -2 * x * y = (-1) * 2 * x * y by grind, S.mul _ _ _ hNodd, S.mul _ _ _ hNodd, S.mul _ _ _ hNodd,
      hye, S.two_pow_mul e y' hNodd]
  rw [hsplit, hJX, hJY, hJ2, S.neg_one N hNodd, S.two _ hX, S.one (by omega : y'.natAbs % 2 = 1)]
  simp only [show N % 4 = 1 by omega, ↓reduceIte, Int.one_pow, chi8]
  repeat' split
  all_goals omega

/-- **Law (158), the sign.** At `x ≡ 1, 3 (mod 8)` and `y` even, `χ₈(x) ζ = (-1)^{(n-1)/8}`: 1 exactly when
`n = x² + 2y² ≡ 1 (mod 16)`. -/
theorem law158_sigma {x y : Int} (hx : x % 8 = 1 ∨ x % 8 = 3) (hy : y % 2 = 0) :
    ofInt (chi8 x) * zetaOdd x y = ofInt (if (x * x + 2 * (y * y)) % 16 = 1 then 1 else -1) := by
  have hxx := sq_mod16 (show x % 2 = 1 by omega)
  have hyy := sq_even_mod16 hy
  have hof : ∀ a b : Int, ofInt a * ofInt b = ofInt (a * b) := by
    intro a b; apply ext' <;> simp [ofInt, mul_re, mul_im]
  have hz : zetaOdd x y = ofInt (if y % 4 = 2 then -chi8m x else chi8m x) := by
    simp only [zetaOdd]; split <;> rfl
  rw [hz, hof]
  congr 1
  simp only [chi8, chi8m]
  split at hxx <;> split at hyy <;> repeat' split
  all_goals omega

/-- **Law (158), the phase at `n ≡ 1 (mod 8)`.** `(2f/n) ζ = (-1)^{(n-1)/8}` with `f = -xy`: law158_symbol and
law158_sigma together. With the Poisson step, `θ(τ)² = (-1)^{(n-1)/8} λ |θ(τ)|²/√n`. -/
theorem law158_phase (S : Jacobi) {x y : Int} (hx : x % 8 = 1 ∨ x % 8 = 3) (hy : y % 2 = 0)
    (hg : Nat.Coprime x.natAbs y.natAbs) (hy0 : y ≠ 0) :
    ofInt (S.J (2 * -(x * y)) (x * x + 2 * (y * y)).natAbs) * zetaOdd x y =
      ofInt (if (x * x + 2 * (y * y)) % 16 = 1 then 1 else -1) := by
  rw [show 2 * -(x * y) = -2 * x * y by grind, law158_symbol S (by omega) hy hg hy0]
  exact law158_sigma hx hy

end ThetaLaws.Sqrt2
