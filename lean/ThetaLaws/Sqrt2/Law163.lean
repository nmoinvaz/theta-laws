import ThetaLaws.Sqrt2.Law158Three

/-!
# Law (163): the phase

`proofs/sqrt-2.md`, "## The phase of law (163)". At `n ≡ 1 (mod 8)`, `b ≡ 0 (mod 8)` and `y` even, with
`F₁(z) = Σ k χ(k) e(k²z/4 + k/4)`, `G(z) = θ₀(z + 1/2)` and `j = G(Mz)/G(n²z)`, Poisson summation over `k mod 8fn` gives
`F₁(Mz)/F₁(z) = χ(2f) n^{-3/2} j³` and `j² = Cz + A`. Its part mod `8f` is `S₈(0) e(-ℓ/4)` at every `ℓ`, which needs
`16f ∣ e - ē b'²` and `4 ∣ ē b' - 1`, and `S₈(0)² = 8if` by the quadratic Gauss sum, which needs `e ≡ 1 (mod 4)` and `f`
even. With (157) at `τ + 1/2`, `T'(w)² = χ(2f) ζ λ³ |T'|²/n^{3/2}`, and `law158_phase` gives `χ(2f) ζ = (-1)^{(n-1)/8}`.
Lean proves `e ≡ 1 (mod 4)`, the two congruences, and the unit. Poisson summation and the Gauss sums are cited.
-/

namespace ThetaLaws.Sqrt2

open ThetaLaws.Congruent
open ThetaLaws.Congruent.GI

/-- **Law (163), `e mod 4`.** At `y` even, `e = Im ν ≡ 1 (mod 4)`: `1 = e (x² - 2y²) - 2xy Re ν` with
`x² - 2y² ≡ 1 (mod 8)` and `4 ∣ 2xy`. -/
theorem law163_e {x y b : Int} {ν : Z2} (hx : x % 2 = 1) (hy : y % 2 = 0)
    (hν : (⟨b, 1⟩ : Z2) = ν * (Z2.conj ⟨x, y⟩ * Z2.conj ⟨x, y⟩)) : ν.im % 4 = 1 := by
  have him := congrArg Z2.im hν
  simp only [Z2.conj, Z2.mul_re, Z2.mul_im] at him
  obtain ⟨t, rfl⟩ : ∃ t, y = 2 * t := ⟨y / 2, by omega⟩
  have e2 : ν.re * (x * -(2 * t) + -(2 * t) * x) + ν.im * (x * x - 2 * -(2 * t) * -(2 * t)) =
      ν.im * (x * x) - 8 * (ν.im * (t * t)) - 4 * (ν.re * (x * t)) := by grind
  rw [e2] at him
  have hx8 := odd_sq_mod8 hx
  obtain ⟨s, hs⟩ : ∃ s, x * x = 1 + 8 * s := ⟨(x * x) / 8, by omega⟩
  rw [hs, show ν.im * (1 + 8 * s) = ν.im + 8 * (ν.im * s) by grind] at him
  omega

/-- The ring step: `e n² (e - ē b'²) = 16f t` once `n²e² = 1 - 4f(be + mf)` and `be + mf = 4q`. -/
private theorem twoadic163_ring (f k₁ k₂ q : Int) :
    1 - 4 * f * (4 * q) - (1 + 64 * f * k₁) * ((1 + 8 * f * k₂) * (1 + 8 * f * k₂)) =
      16 * f * (-q - k₂ - 4 * f * (k₂ * k₂) - 4 * k₁ * ((1 + 8 * f * k₂) * (1 + 8 * f * k₂))) := by
  grind

/-- **Law (163), the part mod `8f`.** With `e ē = 1 + 64 f k₁`, `b' n = 1 + 8 f k₂`, `n²e² + 4bef + 4mf² = 1`,
`b ≡ 0`, `m ≡ 2`, `e ≡ n ≡ 1 (mod 4)` and `f` even: `16f ∣ e n² (e - ē b'²)` and `4 ∣ ē b' - 1`. As `e n²` is prime to
`16f`, `16f ∣ ℓ²(e - ē b'²) - 4fℓ(ē b' - 1)` at every `ℓ`, so `S₈(ℓ) = S₈(0) e(-ℓ/4)`. -/
theorem law163_twoadic {e eb bp n f b m k₁ k₂ : Int} (hE : e * eb = 1 + 64 * f * k₁)
    (hB : bp * n = 1 + 8 * f * k₂) (hform : n * n * (e * e) + 4 * b * e * f + 4 * m * (f * f) = 1)
    (hb : b % 4 = 0) (hm : m % 4 = 2) (he : e % 4 = 1) (hn : n % 4 = 1) (hf : f % 2 = 0) :
    (∃ t, e * (n * n) * (e - eb * bp * bp) = 16 * f * t) ∧ (eb * bp - 1) % 4 = 0 := by
  constructor
  · -- `be + mf = 4q`
    have hbe := Int.mul_emod b e 4
    rw [hb] at hbe
    obtain ⟨g, rfl⟩ : ∃ g, f = 2 * g := ⟨f / 2, by omega⟩
    have hmf : (m * (2 * g)) % 4 = 0 := by
      obtain ⟨h, hh⟩ : ∃ h, m = 2 + 4 * h := ⟨(m - 2) / 4, by omega⟩
      rw [hh, show (2 + 4 * h) * (2 * g) = 4 * (g + 2 * h * g) by grind]; omega
    obtain ⟨q, hq⟩ : ∃ q, b * e + m * (2 * g) = 4 * q := ⟨(b * e + m * (2 * g)) / 4, by omega⟩
    refine ⟨-q - k₂ - 4 * (2 * g) * (k₂ * k₂) - 4 * k₁ * ((1 + 8 * (2 * g) * k₂) * (1 + 8 * (2 * g) * k₂)), ?_⟩
    have hL : e * (n * n) * (e - eb * bp * bp) = n * n * (e * e) - (e * eb) * ((bp * n) * (bp * n)) := by grind
    have h2 : n * n * (e * e) = 1 - 4 * (2 * g) * (b * e + m * (2 * g)) := by grind
    rw [hL, h2, hE, hB, hq]
    exact twoadic163_ring (2 * g) k₁ k₂ q
  · -- `ē ≡ b' ≡ 1 (mod 4)`
    obtain ⟨t₁, ht₁⟩ : ∃ t, e * eb = 1 + 4 * t := ⟨16 * f * k₁, by rw [hE]; grind⟩
    obtain ⟨t₂, ht₂⟩ : ∃ t, bp * n = 1 + 4 * t := ⟨2 * f * k₂, by rw [hB]; grind⟩
    have hem := Int.mul_emod e eb 4
    have hbm := Int.mul_emod bp n 4
    rw [he] at hem; rw [hn] at hbm
    have he4 : eb % 4 = 1 := by
      have : eb % 4 = 0 ∨ eb % 4 = 1 ∨ eb % 4 = 2 ∨ eb % 4 = 3 := by omega
      rcases this with h | h | h | h <;> rw [h] at hem <;> omega
    have hb4 : bp % 4 = 1 := by
      have : bp % 4 = 0 ∨ bp % 4 = 1 ∨ bp % 4 = 2 ∨ bp % 4 = 3 := by omega
      rcases this with h | h | h | h <;> rw [h] at hbm <;> omega
    have hs := Int.mul_emod eb bp 4
    rw [he4, hb4] at hs
    omega

/-- **Law (163), the phase.** `F₁(τ)² = -χ(2f) ζ λ³ |F₁|²/n^{3/2}` with `ζ` of (157) at the odd `b + n²`, and
`T'(w) = -i F₁(τ)`, so `T'(w)² = χ(2f) ζ λ³ |T'|²/n^{3/2}`. The unit `χ(2f) ζ` is that of (158) at `n ≡ 1 (mod 8)`, so
this is `law158_phase` restated: `(-1)^{(n-1)/8}`. -/
theorem law163_phase (S : Jacobi) {x y : Int} (hx : x % 8 = 1 ∨ x % 8 = 3) (hy : y % 2 = 0)
    (hg : Nat.Coprime x.natAbs y.natAbs) (hy0 : y ≠ 0) :
    ofInt (S.J (2 * -(x * y)) (x * x + 2 * (y * y)).natAbs) * zetaOdd x y =
      ofInt (if (x * x + 2 * (y * y)) % 16 = 1 then 1 else -1) :=
  law158_phase S hx hy hg hy0

end ThetaLaws.Sqrt2
