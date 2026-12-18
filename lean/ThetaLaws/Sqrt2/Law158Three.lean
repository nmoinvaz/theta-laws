import ThetaLaws.Sqrt2.Law159

/-!
# Law (158): the phase at `n ≡ 3 (mod 8)`

`proofs/sqrt-2.md`, "## The phase of law (158) at n ≡ 3 (mod 8)". At `b ≡ 0 (mod 4)`, `y` odd, with
`F(z) = Σ χ(k) e(k²z/4 + k/4)` and `G(z) = Σ e(k²z/4 + k/4) = θ₀(z + 1/2)`, `Θ_n(w) = -i F(τ)`, and the matrix `M` of
law158_matrix gives `F(Mz)/G(Mz) = i χ(2f) n^{-1/2} F(z)/G(n²z)` by Poisson summation over `k mod 8fn`. Its part
mod `8f` is `C₀ e(ℓ/4)` at every `ℓ`, which needs `16f ∣ ℓ²(e - ē b'²) - 4fℓ(ē b' + 1)` with `ē e ≡ 1 (mod 64f)` and
`b' n ≡ 1 (mod 8f)`. With (157) at `τ + 1/2`, `Θ_n(w)² = -i χ₋₄(y) λ |Θ_n(w)|²/√n`. Lean proves `e ≡ 3`, `m ≡ 2`
`(mod 4)`, the congruence times the unit `e n²` mod `16f`, and that the unit is `-i χ₋₄(y)`. Poisson summation and the
Gauss sum mod `n` are cited.
-/

namespace ThetaLaws.Sqrt2

open ThetaLaws.Congruent
open ThetaLaws.Congruent.GI

/-- **Law (158) at `n ≡ 3 (mod 8)`, `e mod 4`.** At `b ≡ 0 (mod 4)` and `y` odd, `e = Im ν ≡ 3 (mod 4)`:
`1 = e (x² - 2y²) - 2xy Re ν` with `x² - 2y² ≡ 3 (mod 4)` and `Re ν` even. -/
theorem law158_three_e {x y b : Int} {ν : Z2} (hx : x % 2 = 1) (hy : y % 2 = 1) (hb : b % 4 = 0)
    (hν : (⟨b, 1⟩ : Z2) = ν * (Z2.conj ⟨x, y⟩ * Z2.conj ⟨x, y⟩)) : ν.im % 4 = 3 := by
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
  have hR2 : ν.re % 2 = 0 := by
    rw [show (x * x - 2 * (y * y)) % 2 = 1 by omega] at hR; omega
  have hP : (ν.re * (x * y)) % 2 = 0 := by
    have h := Int.mul_emod ν.re (x * y) 2; rw [hR2] at h; omega
  have hI := Int.mul_emod ν.im (x * x - 2 * (y * y)) 4
  rw [hA] at hI
  have : ν.im % 4 = 0 ∨ ν.im % 4 = 1 ∨ ν.im % 4 = 2 ∨ ν.im % 4 = 3 := by omega
  rcases this with h | h | h | h <;> rw [h] at hI <;> omega

/-- **`m mod 4`.** `m n² = b² + 2` with `b ≡ 0 (mod 4)` and `n` odd gives `m ≡ 2 (mod 4)`. -/
theorem law158_three_m {b m n : Int} (hb : b % 4 = 0) (hn : n % 2 = 1) (hm : m * (n * n) = b * b + 2) :
    m % 4 = 2 := by
  have hn8 := odd_sq_mod8 hn
  have hbb : (b * b) % 4 = 0 := by have h := Int.mul_emod b b 4; rw [hb] at h; omega
  have h := Int.mul_emod m (n * n) 4
  rw [show (n * n) % 4 = 1 by omega, hm] at h
  omega

/-- The ring step of the congruence mod `16f`: the two sides differ by `-8f (ℓ (ℓ + e n²) - 2r)`. -/
private theorem twoadic_ring (ℓ e n f k₁ k₂ q s r : Int) (hr : ℓ * (ℓ + e * (n * n)) = 2 * r) :
    ℓ * ℓ * (1 - 4 * f * (2 + 4 * q) - (1 + 64 * f * k₁) * ((1 + 8 * f * k₂) * (1 + 8 * f * k₂))) -
        4 * f * ℓ * (2 + 4 * s) * (e * (n * n)) =
      16 * f * (-r + ℓ * ℓ * (-q - k₂ - 4 * f * (k₂ * k₂) - 4 * k₁ * ((1 + 8 * f * k₂) * (1 + 8 * f * k₂))) -
        ℓ * s * (e * (n * n))) := by
  have h : ℓ * ℓ * (1 - 4 * f * (2 + 4 * q) - (1 + 64 * f * k₁) * ((1 + 8 * f * k₂) * (1 + 8 * f * k₂))) -
        4 * f * ℓ * (2 + 4 * s) * (e * (n * n)) =
      16 * f * (-r + ℓ * ℓ * (-q - k₂ - 4 * f * (k₂ * k₂) - 4 * k₁ * ((1 + 8 * f * k₂) * (1 + 8 * f * k₂))) -
        ℓ * s * (e * (n * n))) + -8 * f * (ℓ * (ℓ + e * (n * n)) - 2 * r) := by grind
  rw [h, hr, Int.sub_self, Int.mul_zero, Int.add_zero]

/-- **The congruence mod `16f`.** With `e ē = 1 + 64 f k₁`, `b' n = 1 + 8 f k₂`, `n²e² + 4bef + 4mf² = 1`, `b ≡ 0`,
`m ≡ 2`, `e ≡ n ≡ 3 (mod 4)` and `f` odd, `16f ∣ e n² (ℓ²(e - ē b'²) - 4fℓ(ē b' + 1))`. As `e n²` is prime to `16f`,
`16f` divides the second factor, so the part mod `8f` of the Poisson step is `C₀ e(ℓ/4)`. -/
theorem law158_three_twoadic {e eb bp n f b m k₁ k₂ : Int} (ℓ : Int) (hE : e * eb = 1 + 64 * f * k₁)
    (hB : bp * n = 1 + 8 * f * k₂) (hform : n * n * (e * e) + 4 * b * e * f + 4 * m * (f * f) = 1)
    (hb : b % 4 = 0) (hm : m % 4 = 2) (he : e % 4 = 3) (hn : n % 4 = 3) (hf : f % 2 = 1) :
    ∃ t, e * (n * n) * (ℓ * ℓ * (e - eb * bp * bp) - 4 * f * ℓ * (eb * bp + 1)) = 16 * f * t := by
  -- `ē ≡ b' ≡ 3`, so `ē b' + 1 = 2 + 4s`
  obtain ⟨t₁, ht₁⟩ : ∃ t, e * eb = 1 + 4 * t := ⟨16 * f * k₁, by rw [hE]; grind⟩
  obtain ⟨t₂, ht₂⟩ : ∃ t, bp * n = 1 + 4 * t := ⟨2 * f * k₂, by rw [hB]; grind⟩
  have hE4 : (e * eb) % 4 = 1 := by omega
  have hB4 : (bp * n) % 4 = 1 := by omega
  have hēm := Int.mul_emod e eb 4
  have hbm := Int.mul_emod bp n 4
  rw [he] at hēm; rw [hn] at hbm
  have hē4 : eb % 4 = 3 := by
    have : eb % 4 = 0 ∨ eb % 4 = 1 ∨ eb % 4 = 2 ∨ eb % 4 = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] at hēm <;> omega
  have hb4 : bp % 4 = 3 := by
    have : bp % 4 = 0 ∨ bp % 4 = 1 ∨ bp % 4 = 2 ∨ bp % 4 = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] at hbm <;> omega
  have hs := Int.mul_emod eb bp 4
  rw [hē4, hb4] at hs
  obtain ⟨s, hs'⟩ : ∃ s, eb * bp + 1 = 2 + 4 * s := ⟨(eb * bp + 1) / 4, by omega⟩
  -- `be + mf = 2 + 4q`
  have hbe := Int.mul_emod b e 4
  have hmf := Int.mul_emod m f 4
  rw [hb] at hbe; rw [hm] at hmf
  have hf4 : f % 4 = 1 ∨ f % 4 = 3 := by omega
  have hmf2 : (m * f) % 4 = 2 := by rcases hf4 with h | h <;> rw [h] at hmf <;> omega
  obtain ⟨q, hq⟩ : ∃ q, b * e + m * f = 2 + 4 * q := ⟨(b * e + m * f) / 4, by omega⟩
  -- `ℓ (ℓ + e n²)` is even
  have hen : (e * (n * n)) % 2 = 1 := by
    have hn2 : (n * n) % 2 = 1 := by have h := Int.mul_emod n n 2; rw [show n % 2 = 1 by omega] at h; omega
    have h := Int.mul_emod e (n * n) 2; rw [hn2, show e % 2 = 1 by omega] at h; omega
  obtain ⟨r, hr⟩ : ∃ r, ℓ * (ℓ + e * (n * n)) = 2 * r := by
    have h := Int.mul_emod ℓ (ℓ + e * (n * n)) 2
    have : ℓ % 2 = 0 ∨ ℓ % 2 = 1 := by omega
    have h0 : (ℓ * (ℓ + e * (n * n))) % 2 = 0 := by
      rcases this with h' | h'
      · rw [h'] at h; omega
      · rw [h', show (ℓ + e * (n * n)) % 2 = 0 by omega] at h; omega
    exact ⟨ℓ * (ℓ + e * (n * n)) / 2, by omega⟩
  have hL : e * (n * n) * (ℓ * ℓ * (e - eb * bp * bp) - 4 * f * ℓ * (eb * bp + 1)) =
      ℓ * ℓ * (n * n * (e * e) - (e * eb) * ((bp * n) * (bp * n))) -
        4 * f * ℓ * (eb * bp + 1) * (e * (n * n)) := by grind
  have h2 : n * n * (e * e) = 1 - 4 * f * (b * e + m * f) := by grind
  rw [hL, h2, hE, hB, hs', hq]
  exact ⟨_, twoadic_ring ℓ e n f k₁ k₂ q s r hr⟩

/-- **Law (158), the phase at `n ≡ 3 (mod 8)`.** `F(τ)² = i χ(2f) ζ λ |F|²/√n` with `ζ = χ₋₈(x)` of (157) at odd
`b`, and `Θ_n(w) = -i F(τ)`, so `Θ_n(w)² = -i χ(2f) ζ λ |Θ_n|²/√n`, and `-i χ(2f) ζ = -i χ₋₄(y)`. -/
theorem law158_three_phase (S : Jacobi) {x y : Int} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hg : Nat.Coprime x.natAbs y.natAbs) :
    (⟨0, -S.J (2 * -(x * y)) (x * x + 2 * (y * y)).natAbs⟩ : GI) * zetaOdd x y = ⟨0, -chi4 y⟩ := by
  rw [law159_symbol S hx hy hg]
  have hz : zetaOdd x y = ofInt (chi8m x) := by
    simp only [zetaOdd, show ¬(y % 4 = 2) by omega, ↓reduceIte]
  rw [hz]
  have h8 : chi8m x * chi8m x = 1 := by simp only [chi8m]; split <;> decide
  apply ext' <;> simp only [ofInt, mul_re, mul_im] <;> grind

end ThetaLaws.Sqrt2
