import ThetaLaws.Congruent.Law2

/-!
# Law (16) on the theta side: the matrix of Step 3 and the constants of Step 6

`proofs/congruent-hexagonal.md`, "## Law (16) on the theta side". `p ≡ 1 (mod 4)` is prime with `p ∤ n`, `N = np`,
`b` is even with `N² ∣ b² + 1`, and `π_p = x + yi` with `p ∣ x + by`. For `e = ±1`,

`γ = (e(x² - y² + 2bxy)/p², -e xy (b² + 1)/(n²p²); 4e n² xy, e(x² - y² - 2bxy))`

has integer entries, determinant 1 and `c ≡ 0 (mod 4n²)`; it maps `τ_n` to `τ_N = τ_n/p²` with `cτ_n + d = e π_p²`,
and `(d/n) = 1`. Step 6 reduces the constants with `(1 + r)² = 2r` and `(2/p) = (-1)^m`, and `(i/π_N)_4` splits as
`(i/π_n)_4 i^m`.
-/

namespace ThetaLaws.Congruent

open GI

/-- **Law (16), Step 3, the matrix.** With `x + by = pu` and `b² + 1 = n²p² k`: `x² - y² + 2bxy = p² a₀` with
`a₀ = u² - n² k y²`, so `γ = (e a₀, -e xy k; 4e n² xy, e(x² - y² - 2bxy))` is integral; `det γ = 1`;
`c = 2n² (2exy)`, so `cτ_n + d = 2exy (b + i) + d = e π_p²` with `τ_n = (b + i)/(2n²)`; and
`p² (a (b + i) + 2n² β) = e π_p² (b + i)`, which is `γτ_n = τ_n/p²` cleared of denominators. -/
theorem law16_matrix {n p : Nat} {x y b e u k : Int} (he : e * e = 1) (hp : (p : Int) = x * x + y * y)
    (hu : x + b * y = p * u) (hk : b * b + 1 = (n * p : Int) ^ 2 * k) :
    let a₀ := u * u - n * n * k * (y * y)
    let a := e * a₀
    let β := -(e * x * y * k)
    let c := 4 * e * (n * n) * x * y
    let d := e * (x * x - y * y - 2 * b * x * y)
    x * x - y * y + 2 * b * x * y = (p : Int) ^ 2 * a₀ ∧ a * d - β * c = 1 ∧
      c = 4 * (n * n : Int) * (e * x * y) ∧ c = 2 * (n * n : Int) * (2 * e * x * y) ∧
      (⟨2 * e * x * y * b + d, 2 * e * x * y⟩ : GI) = ofInt e * (⟨x, y⟩ * ⟨x, y⟩) ∧
      ofInt ((p : Int) ^ 2) * ⟨a * b + 2 * (n * n) * β, a⟩ = ofInt e * (⟨x, y⟩ * ⟨x, y⟩) * ⟨b, 1⟩ := by
  intro a₀ a β c d
  have hA : x * x - y * y + 2 * b * x * y = (p : Int) ^ 2 * a₀ := by
    simp only [a₀]
    have : x * x - y * y + 2 * b * x * y = (x + b * y) * (x + b * y) - (b * b + 1) * (y * y) := by grind
    rw [this, hu, hk]; grind
  have hp2 : (p : Int) ^ 2 = (x * x + y * y) * (x * x + y * y) := by rw [hp]; grind
  -- `p² det γ = p²`, with `p² a₀ = A` and `n² p² k = b² + 1`
  have hdet : (p : Int) ^ 2 * (a * d - β * c) = (p : Int) ^ 2 := by
    have h1 : (p : Int) ^ 2 * (a * d - β * c) =
        (e * e) * ((x * x - y * y + 2 * b * x * y) * (x * x - y * y - 2 * b * x * y) +
          4 * (x * y) * (x * y) * ((n * p : Int) ^ 2 * k)) := by
      simp only [a, d, β, c]; rw [hA]; grind
    rw [h1, he, ← hk, hp2]; grind
  have hp0 : (p : Int) ^ 2 ≠ 0 := by
    intro h0
    have : (n * p : Int) ^ 2 = 0 := by
      rw [show (n * p : Int) ^ 2 = (n : Int) ^ 2 * (p : Int) ^ 2 by grind, h0]; simp
    have : 0 ≤ b * b := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
    have := hk; simp_all; omega
  refine ⟨hA, ?_, by simp only [c]; grind, by simp only [c]; grind, ?_, ?_⟩
  · have := Int.eq_of_mul_eq_mul_left hp0 (hdet.trans (Int.mul_one _).symm)
    exact this
  · apply ext' <;> simp only [ofInt, mul_re, mul_im, d] <;> grind
  · apply ext' <;> simp only [ofInt, mul_re, mul_im]
    · have : (p : Int) ^ 2 * (a * b + 2 * (n * n) * β) =
          e * ((x * x - y * y + 2 * b * x * y) * b - 2 * x * y * (b * b + 1)) := by
        simp only [a, β]; rw [hA, hk]; grind
      rw [show (p : Int) ^ 2 * (a * b + 2 * (n * n) * β) - 0 * a = (p : Int) ^ 2 * (a * b + 2 * (n * n) * β) by
        grind, this]; grind
    · have : (p : Int) ^ 2 * a = e * (x * x - y * y + 2 * b * x * y) := by simp only [a]; rw [hA]; grind
      rw [show (p : Int) ^ 2 * a + 0 * (a * b + 2 * (n * n) * β) = (p : Int) ^ 2 * a by grind, this]; grind

/-- **Law (16), Step 3, `(d/n) = 1`.** `d - e(x - by)² = -e (b² + 1) y² ≡ 0 (mod n)`, and `x - by` is prime to
`n`, as `(x - by)(x + by) ≡ p (mod n)` and `p ∤ n`. With `n ≡ 1 (mod 4)`, `(e/n) = 1`. -/
theorem law16_dn (S : Jacobi) {n p : Nat} {x y b e k : Int} (hn : n % 2 = 1) (hn4 : n % 4 = 1)
    (he : e = 1 ∨ e = -1) (hp : (p : Int) = x * x + y * y) (hnp : Nat.Coprime n p)
    (hk : b * b + 1 = (n * p : Int) ^ 2 * k) :
    S.J (e * (x * x - y * y - 2 * b * x * y)) n = 1 := by
  have hper : e * (x * x - y * y - 2 * b * x * y) =
      e * ((x - b * y) * (x - b * y)) + (-(e * n * (p * p) * k * (y * y))) * n := by
    have : x * x - y * y - 2 * b * x * y = (x - b * y) * (x - b * y) - (b * b + 1) * (y * y) := by grind
    rw [this, hk]; grind
  have hcop : Nat.Coprime (x - b * y).natAbs n := by
    apply Nat.Coprime.symm
    apply coprime_of (c := p) hnp
    intro g gn gx
    have h1 : (g : Int) ∣ n := Int.natCast_dvd_natCast.mpr gn
    have h2 : (g : Int) ∣ x - b * y := Int.ofNat_dvd_left.mpr gx
    have hpx : (p : Int) = (x - b * y) * (x + b * y) + n * (n * (p * p) * k * (y * y)) := by
      have : (x - b * y) * (x + b * y) = x * x + y * y - (b * b + 1) * (y * y) := by grind
      rw [this, hk, ← hp]; grind
    have : (g : Int) ∣ p := by
      rw [hpx]; exact Int.dvd_add (Int.dvd_mul_of_dvd_left h2) (Int.dvd_mul_of_dvd_left h1)
    exact Int.natCast_dvd_natCast.mp this
  rw [hper, S.period _ _ _ hn, S.mul _ _ _ hn, S.sq hn hcop]
  rcases he with h | h <;> rw [h]
  · rw [S.one hn]; rfl
  · rw [S.neg_one _ hn]; simp [hn4]

/-- `a ≡ b (mod q)` gives `a^m ≡ b^m (mod q)` -/
theorem pow_dvd_sub {q a b : Int} (h : q ∣ a - b) : ∀ m : Nat, q ∣ a ^ m - b ^ m
  | 0 => by simp
  | m + 1 => by
    have := pow_dvd_sub h m
    rw [show a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + b ^ m * (a - b) by rw [Int.pow_succ, Int.pow_succ]; grind]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right this) (Int.dvd_mul_of_dvd_right h)

/-- **Law (16), Step 6, the constants.** With `r² ≡ -1 (mod p)`, Euler's `((1 + r)/p) ≡ (1 + r)^{2m}` and the second
supplement `2^{2m} ≡ (2/p) = (-1)^m`: `2^m δ_p ≡ r^m (mod p)` for `δ_p = (-1)^m ((1 + r)/p)`, as `(1 + r)² = 2r`. -/
theorem law16_constants {q r ε : Int} {m : Nat} (hr : q ∣ r * r + 1)
    (heuler : q ∣ ε - (1 + r) ^ (2 * m)) (h2 : q ∣ (2 : Int) ^ (2 * m) - (-1) ^ m) :
    q ∣ 2 ^ m * ((-1) ^ m * ε) - r ^ m := by
  -- `(1 + r)^{2m} ≡ (2r)^m`
  have h1 : q ∣ (1 + r) ^ (2 * m) - (2 * r) ^ m := by
    rw [Int.pow_mul]
    exact pow_dvd_sub (by rw [show (1 + r) ^ 2 - 2 * r = r * r + 1 by grind]; exact hr) m
  have hm : ((-1 : Int) ^ m) * ((-1) ^ m) = 1 := by
    rw [← Int.mul_pow, show (-1 : Int) * -1 = 1 from rfl, Int.one_pow]
  -- `2^m (-1)^m ε - r^m = 2^m (-1)^m (ε - (1+r)^{2m}) + 2^m (-1)^m ((1+r)^{2m} - (2r)^m) + r^m ((-1)^m (2^{2m} - (-1)^m))`
  have e1 : 2 ^ m * ((-1) ^ m * ε) - r ^ m =
      2 ^ m * (-1) ^ m * (ε - (1 + r) ^ (2 * m)) + 2 ^ m * (-1) ^ m * ((1 + r) ^ (2 * m) - (2 * r) ^ m) +
        r ^ m * (-1) ^ m * ((2 : Int) ^ (2 * m) - (-1) ^ m) := by
    rw [Int.mul_pow, show (2 : Int) ^ (2 * m) = 2 ^ m * 2 ^ m by rw [Nat.two_mul, Int.pow_add]]
    have := hm; grind
  rw [e1]
  exact Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_right heuler) (Int.dvd_mul_of_dvd_right h1))
    (Int.dvd_mul_of_dvd_right h2)

/-- **Law (16), Step 6, `(i/π_N)_4 = (i/π_n)_4 i^m`.** With `(i/π)_4 = i^{(N π - 1)/4}` for primary `π`,
`(np - 1)/4 ≡ (n - 1)/4 + (p - 1)/4 (mod 4)` for `n ≡ p ≡ 1 (mod 4)`. -/
theorem law16_quartic_i {n p : Nat} (hn : n % 4 = 1) (hp : p % 4 = 1) :
    (n * p - 1) / 4 % 4 = ((n - 1) / 4 + (p - 1) / 4) % 4 := by
  obtain ⟨a, rfl⟩ : ∃ a, n = 4 * a + 1 := ⟨n / 4, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, p = 4 * c + 1 := ⟨p / 4, by omega⟩
  rw [show (4 * a + 1) * (4 * c + 1) - 1 = 4 * (4 * (a * c) + a + c) by grind]
  omega

end ThetaLaws.Congruent
