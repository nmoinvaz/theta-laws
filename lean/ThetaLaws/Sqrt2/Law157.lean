import ThetaLaws.Congruent.Law2

/-!
# Law (157): Shimura's multiplier over `ℚ(√-2)`

`proofs/sqrt-2.md`, "## Law (157)". `λ = x + y√-2` with `x` odd, `y ≠ 0` and `gcd(x, y) = 1`, so `n = x² + 2y²`;
`b + √-2 = ν λ̄²` and `τ = (b + √-2)/(2n²)`. At `b` even, `γ = s (Im ν, Re ν/2; 4xy, Q)` with `Q = x² - 2y²` maps
`z₀ = √-2/2` to `τ`. At `b` odd, `γ = s (Im ν, (Re ν - Im ν)/2; 4xy, Q)` with `Q = x² - 2xy - 2y²` maps
`z₀ = (1 + √-2)/2` to `τ`. Here `s = sign Q`, and `cz₀ + d = s λ²` in both. Shimura's multiplier
`j(γ) = ε_d⁻¹ (c/d) √(s λ²)` is `ζ λ`, with `ζ` a fourth root of unity read from `x mod 8`, `y mod 4` and the parity
of `b`. So `θ₀(τ) = ζ λ θ₀(z₀)`, where `θ₀(z₀)` is `θ₃(√-2)` at `b` even and `θ₄(√-2)` at `b` odd.

Lean proves the matrices, the symbols and the multiplier at every `x, y`, with the Jacobi symbol through `Jacobi`.
Shimura's formula `θ₀(γz) = j(γ, z) θ₀(z)` itself is cited, not formalized. `s` and `d` enter as `s = ±1` with
`d = s Q`, which makes `d = |Q|` and `s = sign Q`.
-/

namespace ThetaLaws.Sqrt2

open ThetaLaws.Congruent
open ThetaLaws.Congruent.GI

/-- `ℤ[√-2]`: `re + im √-2` -/
structure Z2 where
  re : Int
  im : Int
deriving DecidableEq

namespace Z2

instance : Mul Z2 := ⟨fun x y => ⟨x.re * y.re - 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] theorem mul_re (x y : Z2) : (x * y).re = x.re * y.re - 2 * x.im * y.im := rfl
@[simp] theorem mul_im (x y : Z2) : (x * y).im = x.re * y.im + x.im * y.re := rfl

theorem ext' {x y : Z2} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

/-- the rational integer `n` -/
def ofInt (n : Int) : Z2 := ⟨n, 0⟩

/-- the conjugate -/
def conj (x : Z2) : Z2 := ⟨x.re, -x.im⟩

end Z2

/-! ## Characters and units -/

/-- `χ₋₄` at odd `x` -/
def chi4 (x : Int) : Int := if x % 4 = 1 then 1 else -1

/-- `χ₈` at odd `x` -/
def chi8 (x : Int) : Int := if x % 8 = 1 ∨ x % 8 = 7 then 1 else -1

/-- `χ₋₈` at odd `x` -/
def chi8m (x : Int) : Int := if x % 8 = 1 ∨ x % 8 = 3 then 1 else -1

/-- `ζ` at `b` even: `χ₋₈(x)` at `y` even, `-i χ₈(x) χ₋₄(y)` at `y` odd -/
def zetaEven (x y : Int) : GI := if y % 2 = 0 then ofInt (chi8m x) else ⟨0, -(chi8 x * chi4 y)⟩

/-- `ζ` at `b` odd: `-χ₋₈(x)` at `y ≡ 2 (mod 4)`, `χ₋₈(x)` otherwise -/
def zetaOdd (x y : Int) : GI := if y % 4 = 2 then ofInt (-chi8m x) else ofInt (chi8m x)

/-- `u` with `√(s λ²) = u λ`: `sign x` at `s = 1`, `-i sign y` at `s = -1` -/
def rootUnit (s x y : Int) : GI := if s = 1 then ofInt (sgn x) else ⟨0, -sgn y⟩

theorem chi_id {x : Int} (hx : x % 2 = 1) :
    chi4 x * chi8m x = chi8 x ∧ chi4 x * chi8 x = chi8m x ∧ chi4 x * chi4 x = 1 ∧ chi8m x * chi8m x = 1 := by
  simp only [chi4, chi8, chi8m]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> repeat' split
  all_goals omega

theorem sgn_sq (x : Int) : sgn x * sgn x = 1 := by
  simp only [sgn]; split <;> decide

theorem sq_even_mod4 {y : Int} (hy : y % 2 = 0) : y * y % 4 = 0 := by
  have h := Int.mul_emod y y 4
  have : y % 4 = 0 ∨ y % 4 = 2 := by omega
  rcases this with h' | h' <;> rw [h'] at h <;> omega

theorem neg_one_ne : ¬ ((-1 : Int) = 1) := by decide

/-! ## The matrix -/

/-- **Law (157), the matrix.** From `b + √-2 = ν λ̄²`: `Re ν ≡ b` and `Im ν` odd. At `b` even,
`γ = s (Im ν, Re ν/2; 4xy, x² - 2y²)`; at `b` odd, `γ = s (Im ν, (Re ν - Im ν)/2; 4xy, x² - 2xy - 2y²)`. Both have
determinant 1 and `c ≡ 0 (mod 4)`. With `z₀ = √-2/2` or `(1 + √-2)/2`, `cz₀ + d = s λ²`, and `γ z₀ = τ` in the form
`2n² (a z₀ + b') = (b + √-2)(c z₀ + d)`. -/
theorem law157_matrix {x y b : Int} {ν : Z2} (hx : x % 2 = 1)
    (hν : (⟨b, 1⟩ : Z2) = ν * (Z2.conj ⟨x, y⟩ * Z2.conj ⟨x, y⟩)) (s : Int) (hs : s * s = 1) :
    let n := x * x + 2 * (y * y)
    ν.re % 2 = b % 2 ∧ ν.im % 2 = 1 ∧ (s * (4 * x * y)) % 4 = 0 ∧
    (b % 2 = 0 →
      (s * ν.im) * (s * (x * x - 2 * (y * y))) - (s * (ν.re / 2)) * (s * (4 * x * y)) = 1 ∧
      (⟨s * (x * x - 2 * (y * y)), s * (2 * x * y)⟩ : Z2) = Z2.ofInt s * (⟨x, y⟩ * ⟨x, y⟩) ∧
      Z2.ofInt (n * n) * ⟨2 * (s * (ν.re / 2)), s * ν.im⟩ =
        (⟨b, 1⟩ : Z2) * ⟨s * (x * x - 2 * (y * y)), s * (2 * x * y)⟩) ∧
    (b % 2 = 1 →
      (s * ν.im) * (s * (x * x - 2 * (x * y) - 2 * (y * y))) - (s * ((ν.re - ν.im) / 2)) * (s * (4 * x * y)) = 1 ∧
      (⟨s * (2 * x * y) + s * (x * x - 2 * (x * y) - 2 * (y * y)), s * (2 * x * y)⟩ : Z2) =
        Z2.ofInt s * (⟨x, y⟩ * ⟨x, y⟩) ∧
      Z2.ofInt (n * n) * ⟨2 * (s * ((ν.re - ν.im) / 2)) + s * ν.im, s * ν.im⟩ =
        (⟨b, 1⟩ : Z2) * ⟨s * (2 * x * y) + s * (x * x - 2 * (x * y) - 2 * (y * y)), s * (2 * x * y)⟩) := by
  intro n
  have hre := congrArg Z2.re hν
  have him := congrArg Z2.im hν
  simp only [Z2.conj, Z2.mul_re, Z2.mul_im] at hre him
  have e1 : ν.re * (x * x - 2 * -y * -y) - 2 * ν.im * (x * -y + -y * x) =
      ν.re * (x * x - 2 * (y * y)) + 4 * (ν.im * (x * y)) := by grind
  have e2 : ν.re * (x * -y + -y * x) + ν.im * (x * x - 2 * -y * -y) =
      ν.im * (x * x - 2 * (y * y)) - 2 * (ν.re * (x * y)) := by grind
  rw [e1] at hre; rw [e2] at him
  have hx8 := odd_sq_mod8 hx
  have hA : (x * x - 2 * (y * y)) % 2 = 1 := by omega
  have r1 : (ν.re * (x * x - 2 * (y * y))) % 2 = ν.re % 2 := by simp [Int.mul_emod, hA]
  have r2 : (ν.im * (x * x - 2 * (y * y))) % 2 = ν.im % 2 := by simp [Int.mul_emod, hA]
  have hre2 : ν.re % 2 = b % 2 := by omega
  have him2 : ν.im % 2 = 1 := by omega
  -- `ν λ̄² · s λ² = s n² ν`
  have hsq : (⟨b, 1⟩ : Z2) * (Z2.ofInt s * (⟨x, y⟩ * ⟨x, y⟩)) = Z2.ofInt (n * n) * ⟨s * ν.re, s * ν.im⟩ := by
    rw [hν]; apply Z2.ext' <;> simp only [Z2.conj, Z2.ofInt, Z2.mul_re, Z2.mul_im, n] <;> grind
  have hcz : (⟨s * (x * x - 2 * (y * y)), s * (2 * x * y)⟩ : Z2) = Z2.ofInt s * (⟨x, y⟩ * ⟨x, y⟩) := by
    apply Z2.ext' <;> simp only [Z2.ofInt, Z2.mul_re, Z2.mul_im] <;> grind
  have hcz' : (⟨s * (2 * x * y) + s * (x * x - 2 * (x * y) - 2 * (y * y)), s * (2 * x * y)⟩ : Z2) =
      Z2.ofInt s * (⟨x, y⟩ * ⟨x, y⟩) := by
    apply Z2.ext' <;> simp only [Z2.ofInt, Z2.mul_re, Z2.mul_im] <;> grind
  refine ⟨hre2, him2, by rw [show s * (4 * x * y) = 4 * (s * x * y) by grind]; simp, ?_, ?_⟩
  · intro hb
    have hν2 : ν.re = 2 * (ν.re / 2) := by omega
    refine ⟨?_, hcz, ?_⟩
    · have h2 : (s * ν.im) * (s * (x * x - 2 * (y * y))) - (s * (ν.re / 2)) * (s * (4 * x * y)) =
          (s * s) * (ν.im * (x * x - 2 * (y * y)) - 2 * ((2 * (ν.re / 2)) * (x * y))) := by grind
      rw [h2, hs, ← hν2, ← him]; decide
    · rw [hcz, hsq, show 2 * (s * (ν.re / 2)) = s * ν.re by grind]
  · intro hb
    have hν2 : ν.re - ν.im = 2 * ((ν.re - ν.im) / 2) := by omega
    refine ⟨?_, hcz', ?_⟩
    · have h2 : (s * ν.im) * (s * (x * x - 2 * (x * y) - 2 * (y * y))) -
            (s * ((ν.re - ν.im) / 2)) * (s * (4 * x * y)) =
          (s * s) * (ν.im * (x * x - 2 * (y * y)) - 2 * (((2 * ((ν.re - ν.im) / 2)) + ν.im) * (x * y))) := by grind
      rw [h2, hs, ← hν2, show ν.re - ν.im + ν.im = ν.re by omega, ← him]; decide
    · rw [hcz', hsq, show 2 * (s * ((ν.re - ν.im) / 2)) + s * ν.im = s * ν.re by grind]

/-! ## The symbols -/

/-- `(a/d)` for odd `a` of either sign, from `d ≡ k t² (mod a)`: `(-1)^{(a-1)(d-1)/4} (k/|a|)` -/
theorem signed_residue (S : Jacobi) {a : Int} {d : Nat} (ha : a % 2 = 1) (hd : d % 2 = 1)
    (hc : Nat.Coprime a.natAbs d) {k t K : Int} (hdk : (d : Int) = k * (t * t) + K * a)
    (ht : Nat.Coprime t.natAbs a.natAbs) :
    S.J a d = (if a % 4 = 3 ∧ d % 4 = 3 then -1 else 1) * S.J k a.natAbs := by
  have hA : a.natAbs % 2 = 1 := by omega
  have h := S.of_residue hA hd hc (ε := k) (t := t) (k := K * sgn a)
    (by rw [hdk, Int.mul_assoc K, ← sgn_mul_natAbs a]) ht
  rw [S.split_sgn a hd, h, S.sgn_val a hd]
  generalize S.J k a.natAbs = V
  by_cases P : 0 < a <;> simp only [P, ↓reduceIte] <;> repeat' split
  all_goals omega

/-- `(4sxy/d)` with `d = sQ`, `s = ±1`, from `Q ≡ -2y² (mod x)` and `Q ≡ x² (mod y)`, `y = 2^e y'`:
`(s/d) · (-1)^{[x ≡ d ≡ 3 (4)]} (-2s/|x|) · (2/d)^e · (-1)^{[y' ≡ d ≡ 3 (4)]} (s/|y'|)` -/
theorem sym157 (S : Jacobi) {x y Q K₁ K₂ y' : Int} {e : Nat} (hx : x % 2 = 1)
    (hg : Nat.Coprime x.natAbs y.natAbs) (hQodd : Q % 2 = 1) (hQ1 : Q = -2 * (y * y) + K₁ * x)
    (hQ2 : Q = x * x + K₂ * y) (hye : y = 2 ^ e * y') (hy' : y' % 2 = 1) {s : Int} {d : Nat}
    (hs : s = 1 ∨ s = -1) (hsd : (d : Int) = s * Q) :
    S.J (4 * s * x * y) d = S.J s d * ((if x % 4 = 3 ∧ d % 4 = 3 then -1 else 1) * S.J (-2 * s) x.natAbs) *
      S.J 2 d ^ e * ((if y' % 4 = 3 ∧ d % 4 = 3 then -1 else 1) * S.J s y'.natAbs) := by
  have hss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> decide
  have hQs : Q = s * d := by rw [hsd, ← Int.mul_assoc, hss, Int.one_mul]
  have hdodd : d % 2 = 1 := by rcases hs with h | h <;> rw [h] at hsd <;> omega
  have hX : x.natAbs % 2 = 1 := by omega
  have hY'Y : y'.natAbs ∣ y.natAbs := by rw [hye, Int.natAbs_mul]; exact Nat.dvd_mul_left _ _
  have hX2 : Nat.Coprime x.natAbs 2 := by
    apply Nat.Coprime.symm; rw [Nat.Coprime, Nat.gcd_rec, hX]; rfl
  have hcX : Nat.Coprime x.natAbs d := by
    apply coprime_of (c := 2 * (y.natAbs * y.natAbs)) (Nat.Coprime.mul_right hX2 (Nat.Coprime.mul_right hg hg))
    intro g ga gd
    have h1 : (g : Int) ∣ x := Int.ofNat_dvd_left.mpr ga
    have h2 : (g : Int) ∣ Q := by rw [hQs]; exact Int.dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr gd)
    have h3 : (g : Int) ∣ 2 * (y * y) := by
      have := Int.dvd_sub (Int.dvd_mul_of_dvd_right h1 : (g : Int) ∣ K₁ * x) h2
      rwa [show K₁ * x - Q = 2 * (y * y) by omega] at this
    simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp h3
  have hgY : Nat.Coprime y'.natAbs x.natAbs := Nat.Coprime.coprime_dvd_left hY'Y hg.symm
  have hcY : Nat.Coprime y'.natAbs d := by
    apply coprime_of (c := x.natAbs * x.natAbs) (Nat.Coprime.mul_right hgY hgY)
    intro g ga gd
    have h1 : (g : Int) ∣ y' := Int.ofNat_dvd_left.mpr ga
    have h2 : (g : Int) ∣ Q := by rw [hQs]; exact Int.dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr gd)
    have h3 : (g : Int) ∣ x * x := by
      have := Int.dvd_sub h2 (Int.dvd_mul_of_dvd_right h1 : (g : Int) ∣ K₂ * 2 ^ e * y')
      rwa [show Q - K₂ * 2 ^ e * y' = x * x by rw [hQ2, hye]; grind] at this
    simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp h3
  have hJX := signed_residue S hx hdodd hcX (k := -2 * s) (t := y) (K := s * K₁)
    (by rw [hsd, hQ1]; grind) hg.symm
  have hJY := signed_residue S hy' hdodd hcY (k := s) (t := x) (K := s * K₂ * 2 ^ e)
    (by rw [hsd, hQ2, hye]; grind) hgY.symm
  have hJ2e : S.J (2 ^ e) d = S.J 2 d ^ e := by
    have := S.pow_two hdodd e; simpa [S.one hdodd] using this
  have hsplit : S.J (4 * s * x * y) d =
      (S.J 2 d * S.J 2 d) * S.J s d * S.J x d * (S.J 2 d ^ e * S.J y' d) := by
    rw [show 4 * s * x * y = (2 * 2) * s * x * (2 ^ e * y') by rw [hye]; grind]
    simp only [S.mul _ _ _ hdodd, hJ2e]
  rw [hsplit, S.two_sq hdodd, hJX, hJY]
  simp only [Int.one_mul, Int.mul_assoc]

theorem spart (S : Jacobi) {s : Int} {d : Nat} (hd : d % 2 = 1) (hs : s = 1 ∨ s = -1) :
    S.J s d = if s = 1 then 1 else (if d % 4 = 1 then 1 else -1) := by
  rcases hs with rfl | rfl
  · simp [S.one hd]
  · simp only [neg_one_ne, ↓reduceIte]; exact S.neg_one _ hd

theorem xpart (S : Jacobi) {x s : Int} {d : Nat} (hx : x % 2 = 1) (hs : s = 1 ∨ s = -1) :
    (if x % 4 = 3 ∧ d % 4 = 3 then -1 else 1) * S.J (-2 * s) x.natAbs =
      (if d % 4 = 3 then chi4 x else 1) * (if s = 1 then sgn x * chi8m x else chi8 x) := by
  have hX : x.natAbs % 2 = 1 := by omega
  have h2 := S.two _ hX
  rcases hs with rfl | rfl
  · rw [show (-2 * 1 : Int) = -1 * 2 by decide, S.mul _ _ _ hX, S.neg_one _ hX, h2]
    simp only [chi4, chi8m, sgn, ↓reduceIte]
    repeat' split
    all_goals omega
  · rw [show (-2 * -1 : Int) = 2 by decide, h2]
    simp only [chi4, chi8, neg_one_ne, ↓reduceIte]
    repeat' split
    all_goals omega

theorem ypart (S : Jacobi) {y s : Int} {d : Nat} (hy : y % 2 = 1) (hs : s = 1 ∨ s = -1) :
    (if y % 4 = 3 ∧ d % 4 = 3 then -1 else 1) * S.J s y.natAbs =
      (if d % 4 = 3 then chi4 y else 1) * (if s = 1 then 1 else sgn y * chi4 y) := by
  have hY : y.natAbs % 2 = 1 := by omega
  rcases hs with rfl | rfl
  · rw [S.one hY]; simp only [chi4, ↓reduceIte]
    repeat' split
    all_goals omega
  · rw [S.neg_one _ hY]; simp only [chi4, sgn, neg_one_ne, ↓reduceIte]
    repeat' split
    all_goals omega

/-- `sign y = sign y'` for `y = 2^e y'` -/
theorem sgn_two_pow {y y' : Int} {e : Nat} (hye : y = 2 ^ e * y') : sgn y = sgn y' := by
  simp only [sgn]; rw [hye]
  have hp : (0 : Int) < 2 ^ e := Int.pow_pos (by decide)
  by_cases h : 0 < y'
  · simp [h, Int.mul_pos hp h]
  · have : ¬ 0 < 2 ^ e * y' := by
      have : 2 ^ e * y' ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hp) (by omega)
      omega
    simp [h, this]

/-- `e = 0` and `y' = y` when `y = 2^e y'` is odd -/
theorem odd_two_pow {y y' : Int} {e : Nat} (hye : y = 2 ^ e * y') (hy : y % 2 = 1) : e = 0 ∧ y' = y := by
  rcases e with _ | e
  · simp at hye; exact ⟨rfl, hye.symm⟩
  · rw [show (2 : Int) ^ (e + 1) * y' = 2 * (2 ^ e * y') by rw [Int.pow_succ]; grind] at hye; omega

set_option maxHeartbeats 1000000 in
/-- **Law (157), the symbol at `Q ≡ 1, 7 (mod 8)`.** For `Q ≡ -2y² (mod x)` and `Q ≡ x² (mod y)` that is `1` or
`7 (mod 8)` as `y` is even or odd, `(2/d) = 1`, and `(4sxy/d)` is `sign x` or `∓sign y` times `χ₋₈(x)` at `y` even
and `χ₈(x) χ₋₄(y)` at `y` odd. -/
theorem law157_q_symbol (S : Jacobi) {x y Q K₁ K₂ : Int} (hx : x % 2 = 1) (hg : Nat.Coprime x.natAbs y.natAbs)
    (hy0 : y ≠ 0) (hQ1 : Q = -2 * (y * y) + K₁ * x) (hQ2 : Q = x * x + K₂ * y)
    (hQ8 : Q % 8 = if y % 2 = 0 then 1 else 7) {s : Int} {d : Nat} (hs : s = 1 ∨ s = -1) (hsd : (d : Int) = s * Q) :
    (d % 4 = if s = 1 then (if y % 2 = 0 then 1 else 3) else (if y % 2 = 0 then 3 else 1)) ∧
      S.J (4 * s * x * y) d =
        (if s = 1 then sgn x else if y % 2 = 0 then -sgn y else sgn y) *
          (if y % 2 = 0 then chi8m x else chi8 x * chi4 y) := by
  have hd8 : (d : Int) % 8 = if s = 1 then (if y % 2 = 0 then 1 else 7) else (if y % 2 = 0 then 7 else 1) := by
    rw [hsd]
    rcases hs with h | h <;> rw [h] <;> by_cases Y : y % 2 = 0 <;>
      simp only [Y, neg_one_ne, ↓reduceIte] at hQ8 ⊢ <;> omega
  have hd4 : d % 4 = if s = 1 then (if y % 2 = 0 then 1 else 3) else (if y % 2 = 0 then 3 else 1) := by
    rcases hs with h | h <;> rw [h] at hd8 ⊢ <;> by_cases Y : y % 2 = 0 <;>
      simp only [Y, neg_one_ne, ↓reduceIte] at hd8 ⊢ <;> omega
  have hdodd : d % 2 = 1 := by split at hd4 <;> split at hd4 <;> omega
  obtain ⟨e, y', hye, hy'⟩ := two_pow_mul_odd y.natAbs y (Nat.le_refl _) hy0
  have hsym := sym157 S hx hg (by split at hQ8 <;> omega) hQ1 hQ2 hye hy' hs hsd
  have h2d : S.J 2 d = 1 := by
    rw [S.two d hdodd]
    rcases hs with h | h <;> rw [h] at hd8 <;> by_cases Y : y % 2 = 0 <;>
      simp only [Y, neg_one_ne, ↓reduceIte] at hd8 <;> simp only [show d % 8 = 1 ∨ d % 8 = 7 by omega, ↓reduceIte]
  rw [spart S hdodd hs, xpart S hx hs, ypart S hy' hs, h2d, Int.one_pow] at hsym
  refine ⟨hd4, ?_⟩
  rw [hsym]
  have hc := chi_id hx
  have hcy := chi_id hy'
  have hsx := sgn_sq x
  have hsg := sgn_two_pow hye
  rcases hs with h | h <;> rw [h] at hd4 ⊢ <;> by_cases Y : y % 2 = 0 <;>
    simp only [Y, neg_one_ne, ↓reduceIte] at hd4 ⊢
  · simp only [eq_false (show ¬ d % 4 = 3 by omega), ↓reduceIte]; grind
  · obtain ⟨_, rfl⟩ := odd_two_pow hye (by omega)
    simp only [eq_true (show d % 4 = 3 by omega), ↓reduceIte]; grind
  · simp only [eq_true (show d % 4 = 3 by omega), eq_false (show ¬ d % 4 = 1 by omega), ↓reduceIte]; grind
  · obtain ⟨_, rfl⟩ := odd_two_pow hye (by omega)
    simp only [eq_false (show ¬ d % 4 = 3 by omega), eq_true (show d % 4 = 1 by omega), ↓reduceIte]; grind

/-- **Law (157), the symbol at `b` even.** `Q = x² - 2y²` is `1` or `7 (mod 8)` as `y` is even or odd. -/
theorem law157_even_symbol (S : Jacobi) {x y : Int} (hx : x % 2 = 1) (hg : Nat.Coprime x.natAbs y.natAbs)
    (hy0 : y ≠ 0) {s : Int} {d : Nat} (hs : s = 1 ∨ s = -1) (hsd : (d : Int) = s * (x * x - 2 * (y * y))) :
    (d % 4 = if s = 1 then (if y % 2 = 0 then 1 else 3) else (if y % 2 = 0 then 3 else 1)) ∧
      S.J (4 * s * x * y) d =
        (if s = 1 then sgn x else if y % 2 = 0 then -sgn y else sgn y) *
          (if y % 2 = 0 then chi8m x else chi8 x * chi4 y) := by
  have hx8 := odd_sq_mod8 hx
  refine law157_q_symbol S hx hg hy0 (K₁ := x) (K₂ := -2 * y) (by omega) (by grind) ?_ hs hsd
  split
  · have := sq_even_mod4 (by assumption : y % 2 = 0); omega
  · have := odd_sq_mod8 (by omega : y % 2 = 1); omega

set_option maxHeartbeats 1000000 in
/-- **Law (157), the symbol at `b` odd.** `Q = x² - 2xy - 2y² ≡ 1 (mod 4)`, so `d ≡ s (mod 4)`; `Q ≡ 5 (mod 8)` exactly
when `y ≡ 2 (mod 4)`, where `(2/d)^e = -1`. `(4sxy/d)` is `sign x` or `-sign y` times `∓χ₋₈(x)`. -/
theorem law157_odd_symbol (S : Jacobi) {x y : Int} (hx : x % 2 = 1) (hg : Nat.Coprime x.natAbs y.natAbs)
    (hy0 : y ≠ 0) {s : Int} {d : Nat} (hs : s = 1 ∨ s = -1)
    (hsd : (d : Int) = s * (x * x - 2 * (x * y) - 2 * (y * y))) :
    (d % 4 = if s = 1 then 1 else 3) ∧
      S.J (4 * s * x * y) d = (if s = 1 then sgn x else -sgn y) * (if y % 4 = 2 then -chi8m x else chi8m x) := by
  have hx8 := odd_sq_mod8 hx
  have hxy := Int.mul_emod x y 4
  have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
  -- `Q mod 8`: 5 at `y ≡ 2 (mod 4)`, 1 at `y ≡ 0 (mod 4)`, and 1 or 5 at `y` odd
  have hyy16 : y % 4 = 0 → y * y % 8 = 0 := by
    intro h0
    rw [show y = 4 * (y / 4) by omega, show 4 * (y / 4) * (4 * (y / 4)) = 8 * (2 * ((y / 4) * (y / 4))) by grind]
    simp
  have hyy8 : y % 4 = 2 → y * y % 8 = 4 := by
    intro h2
    have hk := odd_sq_mod8 (show (y / 2) % 2 = 1 by omega)
    rw [show y = 2 * (y / 2) by omega, show 2 * (y / 2) * (2 * (y / 2)) = 4 * ((y / 2) * (y / 2)) by grind]
    omega
  have hQ : (y % 4 = 2 → (x * x - 2 * (x * y) - 2 * (y * y)) % 8 = 5) ∧
      (y % 4 = 0 → (x * x - 2 * (x * y) - 2 * (y * y)) % 8 = 1) ∧
      (x * x - 2 * (x * y) - 2 * (y * y)) % 4 = 1 := by
    have : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases this with h | h | h | h <;> rcases hx4 with h' | h' <;> rw [h, h'] at hxy <;>
      first
      | (have := hyy16 (by omega); omega)
      | (have := hyy8 (by omega); omega)
      | (have := odd_sq_mod8 (show y % 2 = 1 by omega); omega)
  have hd4 : d % 4 = if s = 1 then 1 else 3 := by
    rcases hs with h | h <;> rw [h] at hsd ⊢ <;> simp only [neg_one_ne, ↓reduceIte] <;> omega
  have hdodd : d % 2 = 1 := by split at hd4 <;> omega
  obtain ⟨e, y', hye, hy'⟩ := two_pow_mul_odd y.natAbs y (Nat.le_refl _) hy0
  have hsym := sym157 S hx hg (Q := x * x - 2 * (x * y) - 2 * (y * y)) (K₁ := x - 2 * y) (K₂ := -2 * x - 2 * y)
    (by omega) (by grind) (by grind) hye hy' hs hsd
  -- `(2/d)^e`: `e = 0` at `y` odd, `e = 1` at `y ≡ 2`, `e ≥ 2` at `y ≡ 0 (mod 4)`
  have hD : S.J 2 d ^ e = if y % 4 = 2 then -1 else 1 := by
    rw [S.two d hdodd]
    rcases e with _ | _ | e
    · have : y % 2 = 1 := by simp at hye; omega
      simp only [show ¬ y % 4 = 2 by omega, ↓reduceIte, Int.pow_zero]
    · rw [show (2 : Int) ^ (0 + 1) * y' = 2 * y' by grind] at hye
      have hy2 : y % 4 = 2 := by omega
      have hQ5 := hQ.1 hy2
      have : ¬ (d % 8 = 1 ∨ d % 8 = 7) := by rcases hs with h | h <;> rw [h] at hsd <;> omega
      simp only [this, hy2, ↓reduceIte]; decide
    · rw [show (2 : Int) ^ (e + 1 + 1) * y' = 4 * (2 ^ e * y') by rw [Int.pow_succ, Int.pow_succ]; grind] at hye
      have hQ1 := hQ.2.1 (by omega)
      have : d % 8 = 1 ∨ d % 8 = 7 := by rcases hs with h | h <;> rw [h] at hsd <;> omega
      simp only [this, show ¬ y % 4 = 2 by omega, ↓reduceIte, Int.one_pow]
  rw [spart S hdodd hs, xpart S hx hs, ypart S hy' hs, hD] at hsym
  refine ⟨hd4, ?_⟩
  rw [hsym]
  have hc := chi_id hx
  have hcy := chi_id hy'
  have hsg := sgn_two_pow hye
  rcases hs with h | h <;> rw [h] at hd4 ⊢ <;> simp only [neg_one_ne, ↓reduceIte] at hd4 ⊢
  · simp only [eq_false (show ¬ d % 4 = 3 by omega), ↓reduceIte]
    by_cases Y : y % 4 = 2 <;> simp only [Y, ↓reduceIte] <;> grind
  · simp only [eq_true (show d % 4 = 3 by omega), eq_false (show ¬ d % 4 = 1 by omega), ↓reduceIte]
    by_cases Y : y % 4 = 2 <;> simp only [Y, ↓reduceIte] <;> grind

/-! ## The branch and the multiplier -/

/-- **Law (157), the branch.** `u² = s`, and `u λ = u x + (u i y) √2` has positive real part: at `s = 1`,
`Re(u x) = |x|` and `Re(u i y) = 0`; at `s = -1`, `Re(u x) = 0` and `Re(u i y) = |y|`. So `u λ` is the principal
`√(s λ²)` of Shimura's multiplier. -/
theorem law157_root {x y s : Int} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hs : s = 1 ∨ s = -1) :
    rootUnit s x y * rootUnit s x y = ofInt s ∧
      (s = 1 → 0 < (rootUnit s x y * ofInt x).re ∧ (rootUnit s x y * (I * ofInt y)).re = 0) ∧
      (s = -1 → (rootUnit s x y * ofInt x).re = 0 ∧ 0 < (rootUnit s x y * (I * ofInt y)).re) := by
  rcases hs with rfl | rfl <;> simp only [rootUnit, sgn, neg_one_ne, ↓reduceIte] <;>
    by_cases P1 : 0 < x <;> by_cases P2 : 0 < y <;> simp only [P1, P2, ↓reduceIte] <;>
    refine ⟨ext' ?_ ?_, ?_, ?_⟩ <;>
    simp only [ofInt, I, mul_re, mul_im, show ¬ ((1 : Int) = -1) by decide, true_implies, false_implies] <;>
    first | omega | (constructor <;> omega) | trivial

/-- **Law (157), the multiplier at `Q ≡ 1, 7 (mod 8)`.** `ε_d⁻¹ (4sxy/d) u = ζ` of `zetaEven`. -/
theorem law157_q_multiplier (S : Jacobi) {x y Q K₁ K₂ : Int} (hx : x % 2 = 1) (hg : Nat.Coprime x.natAbs y.natAbs)
    (hy0 : y ≠ 0) (hQ1 : Q = -2 * (y * y) + K₁ * x) (hQ2 : Q = x * x + K₂ * y)
    (hQ8 : Q % 8 = if y % 2 = 0 then 1 else 7) {s : Int} {d : Nat} (hs : s = 1 ∨ s = -1) (hsd : (d : Int) = s * Q) :
    epsInv d * ofInt (S.J (4 * s * x * y) d) * rootUnit s x y = zetaEven x y := by
  have ⟨hd4, hJ⟩ := law157_q_symbol S hx hg hy0 hQ1 hQ2 hQ8 hs hsd
  have hsx := sgn_sq x
  have hsy := sgn_sq y
  rw [hJ]
  simp only [epsInv, rootUnit, zetaEven]
  rcases hs with rfl | rfl <;> by_cases Y : y % 2 = 0 <;> simp only [Y, neg_one_ne, ↓reduceIte] at hd4 ⊢ <;>
    simp only [hd4, show ¬ ((3 : Nat) = 1) by decide, ↓reduceIte] <;>
    apply ext' <;> simp only [ofInt, mul_re, mul_im] <;> grind

/-- **Law (157), the multiplier at `b` even.** `ε_d⁻¹ (4sxy/d) u = ζ`, so with `law157_matrix` Shimura's formula at
`z₀ = √-2/2` gives `θ₀(τ) = ζ λ θ₀(√-2/2) = ζ λ θ₃(√-2)`. -/
theorem law157_even_multiplier (S : Jacobi) {x y : Int} (hx : x % 2 = 1) (hg : Nat.Coprime x.natAbs y.natAbs)
    (hy0 : y ≠ 0) {s : Int} {d : Nat} (hs : s = 1 ∨ s = -1) (hsd : (d : Int) = s * (x * x - 2 * (y * y))) :
    epsInv d * ofInt (S.J (4 * s * x * y) d) * rootUnit s x y = zetaEven x y := by
  have hx8 := odd_sq_mod8 hx
  refine law157_q_multiplier S hx hg hy0 (K₁ := x) (K₂ := -2 * y) (by omega) (by grind) ?_ hs hsd
  split
  · have := sq_even_mod4 (by assumption : y % 2 = 0); omega
  · have := odd_sq_mod8 (by omega : y % 2 = 1); omega

/-- **Law (157), the multiplier at `b` odd.** `ε_d⁻¹ (4sxy/d) u = ζ`, so Shimura's formula at `z₀ = (1 + √-2)/2` gives
`θ₀(τ) = ζ λ θ₀((1 + √-2)/2) = ζ λ θ₄(√-2)`. -/
theorem law157_odd_multiplier (S : Jacobi) {x y : Int} (hx : x % 2 = 1) (hg : Nat.Coprime x.natAbs y.natAbs)
    (hy0 : y ≠ 0) {s : Int} {d : Nat} (hs : s = 1 ∨ s = -1)
    (hsd : (d : Int) = s * (x * x - 2 * (x * y) - 2 * (y * y))) :
    epsInv d * ofInt (S.J (4 * s * x * y) d) * rootUnit s x y = zetaOdd x y := by
  have ⟨hd4, hJ⟩ := law157_odd_symbol S hx hg hy0 hs hsd
  have hsx := sgn_sq x
  have hsy := sgn_sq y
  rw [hJ]
  simp only [epsInv, rootUnit, zetaOdd]
  rcases hs with rfl | rfl <;> by_cases Y : y % 4 = 2 <;> simp only [Y, neg_one_ne, ↓reduceIte] at hd4 ⊢ <;>
    simp only [hd4, show ¬ ((3 : Nat) = 1) by decide, ↓reduceIte] <;>
    apply ext' <;> simp only [ofInt, mul_re, mul_im] <;> grind

/-! ## The `θ₂` line -/

/-- the unit of the `θ₂` line: `χ₋₈(x)` at `y` even, `i χ₈(x) χ₋₄(y)` at `y` odd -/
def zetaTheta2 (x y : Int) : GI := if y % 2 = 0 then ofInt (chi8m x) else ⟨0, chi8 x * chi4 y⟩

theorem j16 (S : Jacobi) {s x y : Int} {d : Nat} (hd : d % 2 = 1) : S.J (16 * s * x * y) d = S.J (4 * s * x * y) d := by
  rw [show 16 * s * x * y = (2 * 2) * (4 * s * x * y) by grind, S.mul (2 * 2) _ d hd, S.mul 2 2 d hd, S.two_sq hd,
    Int.one_mul]

/-- **Law (157), the `θ₂` line, the matrix.** At `b ≡ 0 (mod 8)`, `Re ν ≡ 4xy (mod 8)`. At `y` even,
`γ = s (Im ν, Re ν/8; 16xy, x² - 2y²)` maps `z₁ = √-2/8` to `w/8`; at `y` odd,
`γ = s (Im ν, (Re ν - 4 Im ν)/8; 16xy, x² - 8xy - 2y²)` maps `z₁ + 1/2` to `w/8`. Both have determinant 1,
`c ≡ 0 (mod 16)` and `cz + d = s λ²`, and `γ z = w/8` in the form `n² · 8(az + b') = (b + √-2)(cz + d)`. -/
theorem law157_theta2_matrix {x y b : Int} {ν : Z2} (hx : x % 2 = 1) (hb : b % 8 = 0)
    (hν : (⟨b, 1⟩ : Z2) = ν * (Z2.conj ⟨x, y⟩ * Z2.conj ⟨x, y⟩)) (s : Int) (hs : s * s = 1) :
    let n := x * x + 2 * (y * y)
    (s * (16 * x * y)) % 16 = 0 ∧
    (y % 2 = 0 →
      ν.re % 8 = 0 ∧
      (s * ν.im) * (s * (x * x - 2 * (y * y))) - (s * (ν.re / 8)) * (s * (16 * x * y)) = 1 ∧
      (⟨s * (x * x - 2 * (y * y)), s * (2 * x * y)⟩ : Z2) = Z2.ofInt s * (⟨x, y⟩ * ⟨x, y⟩) ∧
      Z2.ofInt (n * n) * ⟨8 * (s * (ν.re / 8)), s * ν.im⟩ =
        (⟨b, 1⟩ : Z2) * ⟨s * (x * x - 2 * (y * y)), s * (2 * x * y)⟩) ∧
    (y % 2 = 1 →
      (ν.re - 4 * ν.im) % 8 = 0 ∧
      (s * ν.im) * (s * (x * x - 8 * (x * y) - 2 * (y * y))) -
          (s * ((ν.re - 4 * ν.im) / 8)) * (s * (16 * x * y)) = 1 ∧
      (⟨s * (8 * x * y) + s * (x * x - 8 * (x * y) - 2 * (y * y)), s * (2 * x * y)⟩ : Z2) =
        Z2.ofInt s * (⟨x, y⟩ * ⟨x, y⟩) ∧
      Z2.ofInt (n * n) * ⟨4 * (s * ν.im) + 8 * (s * ((ν.re - 4 * ν.im) / 8)), s * ν.im⟩ =
        (⟨b, 1⟩ : Z2) * ⟨s * (8 * x * y) + s * (x * x - 8 * (x * y) - 2 * (y * y)), s * (2 * x * y)⟩) := by
  intro n
  have hre := congrArg Z2.re hν
  have him := congrArg Z2.im hν
  simp only [Z2.conj, Z2.mul_re, Z2.mul_im] at hre him
  have e1 : ν.re * (x * x - 2 * -y * -y) - 2 * ν.im * (x * -y + -y * x) =
      ν.re * (x * x - 2 * (y * y)) + 4 * (ν.im * (x * y)) := by grind
  have e2 : ν.re * (x * -y + -y * x) + ν.im * (x * x - 2 * -y * -y) =
      ν.im * (x * x - 2 * (y * y)) - 2 * (ν.re * (x * y)) := by grind
  rw [e1] at hre; rw [e2] at him
  have hx8 := odd_sq_mod8 hx
  -- `Im ν` odd, and `Im ν · xy ≡ y (mod 2)`
  have hA2 : (x * x - 2 * (y * y)) % 2 = 1 := by omega
  have r2 : (ν.im * (x * x - 2 * (y * y))) % 2 = ν.im % 2 := by simp [Int.mul_emod, hA2]
  have hνi : ν.im % 2 = 1 := by omega
  have hxy2 : (x * y) % 2 = y % 2 := by
    have h := Int.mul_emod x y 2; rw [hx] at h; omega
  have hP2 : (ν.im * (x * y)) % 2 = y % 2 := by
    have h := Int.mul_emod ν.im (x * y) 2; rw [hνi, hxy2] at h; omega
  -- `Re ν (x² - 2y²) ≡ ±Re ν (mod 8)`
  have hR := Int.mul_emod ν.re (x * x - 2 * (y * y)) 8
  have hsq : (⟨b, 1⟩ : Z2) * (Z2.ofInt s * (⟨x, y⟩ * ⟨x, y⟩)) = Z2.ofInt (n * n) * ⟨s * ν.re, s * ν.im⟩ := by
    rw [hν]; apply Z2.ext' <;> simp only [Z2.conj, Z2.ofInt, Z2.mul_re, Z2.mul_im, n] <;> grind
  refine ⟨by rw [show s * (16 * x * y) = 16 * (s * x * y) by grind]; simp, ?_, ?_⟩
  · intro hy
    have hA : (x * x - 2 * (y * y)) % 8 = 1 := by have := sq_even_mod4 hy; omega
    rw [hA] at hR
    have hr8 : ν.re % 8 = 0 := by omega
    have hν8 : ν.re = 8 * (ν.re / 8) := by omega
    have hcz : (⟨s * (x * x - 2 * (y * y)), s * (2 * x * y)⟩ : Z2) = Z2.ofInt s * (⟨x, y⟩ * ⟨x, y⟩) := by
      apply Z2.ext' <;> simp only [Z2.ofInt, Z2.mul_re, Z2.mul_im] <;> grind
    refine ⟨hr8, ?_, hcz, ?_⟩
    · have h2 : (s * ν.im) * (s * (x * x - 2 * (y * y))) - (s * (ν.re / 8)) * (s * (16 * x * y)) =
          (s * s) * (ν.im * (x * x - 2 * (y * y)) - 2 * ((8 * (ν.re / 8)) * (x * y))) := by grind
      rw [h2, hs, ← hν8, ← him]; decide
    · rw [hcz, hsq, show 8 * (s * (ν.re / 8)) = s * ν.re by grind]
  · intro hy
    have hA : (x * x - 2 * (y * y)) % 8 = 7 := by have := odd_sq_mod8 hy; omega
    rw [hA] at hR
    have hr8 : (ν.re - 4 * ν.im) % 8 = 0 := by omega
    have hν8 : ν.re - 4 * ν.im = 8 * ((ν.re - 4 * ν.im) / 8) := by omega
    have hcz : (⟨s * (8 * x * y) + s * (x * x - 8 * (x * y) - 2 * (y * y)), s * (2 * x * y)⟩ : Z2) =
        Z2.ofInt s * (⟨x, y⟩ * ⟨x, y⟩) := by
      apply Z2.ext' <;> simp only [Z2.ofInt, Z2.mul_re, Z2.mul_im] <;> grind
    refine ⟨hr8, ?_, hcz, ?_⟩
    · have h2 : (s * ν.im) * (s * (x * x - 8 * (x * y) - 2 * (y * y))) -
            (s * ((ν.re - 4 * ν.im) / 8)) * (s * (16 * x * y)) =
          (s * s) * (ν.im * (x * x - 2 * (y * y)) -
            2 * ((8 * ((ν.re - 4 * ν.im) / 8) + 4 * ν.im) * (x * y))) := by grind
      rw [h2, hs, ← hν8, show ν.re - 4 * ν.im + 4 * ν.im = ν.re by omega, ← him]; decide
    · rw [hcz, hsq, show 4 * (s * ν.im) + 8 * (s * ((ν.re - 4 * ν.im) / 8)) = s * ν.re by grind]

/-- **Law (157), the `θ₂` line, the multiplier.** With `Q = x² - 2y²` at `y` even and `x² - 8xy - 2y²` at `y` odd,
`ε_d⁻¹ (16sxy/d) u` is `ζ` of `zetaEven`, as `(16sxy/d) = (4sxy/d)` and `Q ≡ 1` or `7 (mod 8)`. With
`θ_odd(z₁) = θ₂(√-2)` and `θ_odd(z₁ + 1/2) = -θ₂(√-2)`, Shimura's formula gives `θ₂(w) = θ_odd(w/8) = ζ₂ λ θ₂(√-2)`,
with `ζ₂` of `zetaTheta2`. -/
theorem law157_theta2_multiplier (S : Jacobi) {x y : Int} (hx : x % 2 = 1) (hg : Nat.Coprime x.natAbs y.natAbs)
    (hy0 : y ≠ 0) {s : Int} {d : Nat} (hs : s = 1 ∨ s = -1)
    (hsd : (d : Int) = s * (if y % 2 = 0 then x * x - 2 * (y * y) else x * x - 8 * (x * y) - 2 * (y * y))) :
    ofInt (if y % 2 = 0 then 1 else -1) * (epsInv d * ofInt (S.J (16 * s * x * y) d) * rootUnit s x y) =
      zetaTheta2 x y := by
  have hx8 := odd_sq_mod8 hx
  by_cases Y : y % 2 = 0 <;> simp only [Y, ↓reduceIte] at hsd ⊢
  · have hd : d % 2 = 1 := by
      have := sq_even_mod4 Y; rcases hs with h | h <;> rw [h] at hsd <;> omega
    rw [j16 S hd, law157_even_multiplier S hx hg hy0 hs hsd]
    simp only [zetaEven, zetaTheta2, Y, ↓reduceIte]
    apply ext' <;> simp [ofInt, mul_re, mul_im]
  · have hy8 := odd_sq_mod8 (show y % 2 = 1 by omega)
    have hd : d % 2 = 1 := by rcases hs with h | h <;> rw [h] at hsd <;> omega
    rw [j16 S hd, law157_q_multiplier S hx hg hy0 (K₁ := x - 8 * y) (K₂ := -8 * x - 2 * y) (by grind) (by grind)
      (by simp only [Y, ↓reduceIte]; omega) hs hsd]
    simp only [zetaEven, zetaTheta2, Y, ↓reduceIte]
    apply ext' <;> simp [ofInt, mul_re, mul_im]

end ThetaLaws.Sqrt2
