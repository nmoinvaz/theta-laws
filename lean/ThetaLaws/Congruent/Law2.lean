import ThetaLaws.Congruent.Jacobi

/-!
# Law (2): Shimura's multiplier at `τ_n`

`proofs/congruent-hexagonal.md`, "## Law (2)". `π_n = x + yi` with `x` odd and `x + y ≡ 1 (mod 4)`, so `y` is even;
`s = sign(x² - y²)`. With `b` even and `ν = (b + i)/π̄_n²`, the matrix
`γ = s (Im ν, Re ν / 2; 2 Im π_n², Re π_n²)` lies in `Γ₀(4)`, has determinant 1, and maps `i/2` to
`τ_n = (b + i)/(2n²)` with `cτ + d = s π_n²`. Shimura's multiplier `j(γ) = (c/d) ε_d⁻¹ √(s π_n²)` is `π_n`.

Lean proves the matrix facts and the multiplier at every `x, y`, with the Jacobi symbol through `Jacobi`. Shimura's
formula `θ₀(γτ) = j(γ, τ) θ₀(τ)` itself is cited, not formalized.
-/

namespace ThetaLaws.Congruent

/-- `ℤ[i]`: `re + im·i` -/
structure GI where
  re : Int
  im : Int
deriving DecidableEq

namespace GI

instance : Mul GI := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] theorem mul_re (x y : GI) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem mul_im (x y : GI) : (x * y).im = x.re * y.im + x.im * y.re := rfl

theorem ext' {x y : GI} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

/-- the rational integer `n` -/
def ofInt (n : Int) : GI := ⟨n, 0⟩

/-- `i` -/
def I : GI := ⟨0, 1⟩

/-- the conjugate -/
def conj (x : GI) : GI := ⟨x.re, -x.im⟩

end GI

open GI

/-- `ε_d⁻¹`: 1 at `d ≡ 1`, `-i` at `d ≡ 3 (mod 4)` -/
def epsInv (d : Nat) : GI := if d % 4 = 1 then ofInt 1 else ⟨0, -1⟩

/-- the square root of `s π²` with positive real part: `sign(x) π` where `|x| > |y|`, `-sign(y) i π` where `|x| < |y|` -/
def root (x y : Int) : GI :=
  if y.natAbs < x.natAbs then ofInt (sgn x) * ⟨x, y⟩ else ofInt (-sgn y) * (I * ⟨x, y⟩)

/-! ## The matrix -/

/-- **Law (2), the matrix.** With `b` even and `b + i = ν π̄²`: `ν ≡ i (mod 2)`, so
`γ = s (Im ν, Re ν / 2; 4xy, x² - y²)` has integer entries; `det γ = Im(ν π̄²) = 1`; `c = 4sxy ≡ 0 (mod 4)`; and
`c (i/2) + d = s π²`, here as `(d, c/2) = s π²`. -/
theorem law2_matrix {x y b : Int} {ν : GI} (hx : x % 2 = 1) (hxy : (x + y) % 4 = 1) (hb : b % 2 = 0)
    (hν : (⟨b, 1⟩ : GI) = ν * (conj ⟨x, y⟩ * conj ⟨x, y⟩)) (s : Int) (hs : s * s = 1) :
    ν.re % 2 = 0 ∧ ν.im % 2 = 1 ∧
      (s * ν.im) * (s * (x * x - y * y)) - (s * (ν.re / 2)) * (s * (4 * x * y)) = 1 ∧
      (s * (4 * x * y)) % 4 = 0 ∧
      (⟨s * (x * x - y * y), s * (2 * x * y)⟩ : GI) = ofInt s * (⟨x, y⟩ * ⟨x, y⟩) := by
  have hcτd : (⟨s * (x * x - y * y), s * (2 * x * y)⟩ : GI) = ofInt s * (⟨x, y⟩ * ⟨x, y⟩) := by
    apply ext' <;> simp only [ofInt, mul_re, mul_im] <;> grind
  have hre := congrArg GI.re hν
  have him := congrArg GI.im hν
  simp only [conj, mul_re, mul_im] at hre him
  have hy : y % 2 = 0 := by omega
  have hx2 : x * x % 2 = 1 := by simp [Int.mul_emod, hx]
  have hy2 : y * y % 2 = 0 := by simp [Int.mul_emod, hy]
  have hA : (x * x - y * y) % 2 = 1 := by omega
  have e1 : ν.re * (x * x - (-y) * (-y)) - ν.im * (x * -y + -y * x) =
      ν.re * (x * x - y * y) + ν.im * (2 * (x * y)) := by grind
  have e2 : ν.re * (x * -y + -y * x) + ν.im * (x * x - (-y) * (-y)) =
      ν.im * (x * x - y * y) - ν.re * (2 * (x * y)) := by grind
  rw [e1] at hre; rw [e2] at him
  have r1 : (ν.re * (x * x - y * y)) % 2 = ν.re % 2 := by simp [Int.mul_emod, hA]
  have r2 : (ν.im * (x * x - y * y)) % 2 = ν.im % 2 := by simp [Int.mul_emod, hA]
  have r3 : (ν.im * (2 * (x * y))) % 2 = 0 := by simp [Int.mul_emod]
  have r4 : (ν.re * (2 * (x * y))) % 2 = 0 := by simp [Int.mul_emod]
  have hre2 : ν.re % 2 = 0 := by omega
  refine ⟨hre2, by omega, ?_, ?_, hcτd⟩
  · have hν2 : ν.re = 2 * (ν.re / 2) := by omega
    have h2 : (s * ν.im) * (s * (x * x - y * y)) - (s * (ν.re / 2)) * (s * (4 * x * y)) =
        (s * s) * (ν.im * (x * x - y * y) - (2 * (ν.re / 2)) * (2 * (x * y))) := by grind
    rw [h2, hs, ← hν2, ← him]; decide
  · rw [show s * (4 * x * y) = 4 * (s * x * y) by grind]; simp

/-! ## Shimura's sign -/

theorem natAbs_mod4 {x : Int} (hx : x % 2 = 1) :
    (x.natAbs % 4 = 1 ↔ (0 < x ↔ x % 4 = 1)) := by omega

set_option maxHeartbeats 1000000 in
/-- **Law (2), Shimura's symbol.** With `ε = s = sign(x² - y²)` and `d = |x² - y²|`:
`(c/d) = (4sxy/d)` is `sign x` where `|x| > |y|` (then `d ≡ 1 (mod 4)`), and `-sign y` where `|x| < |y|`
(then `d ≡ 3 (mod 4)`). -/
theorem law2_symbol (S : Jacobi) {x y : Int} (hx : x % 2 = 1) (hxy : (x + y) % 4 = 1)
    (hg : Nat.Coprime x.natAbs y.natAbs) (hy0 : y ≠ 0) :
    let s : Int := if y.natAbs < x.natAbs then 1 else -1
    let d : Nat := (x * x - y * y).natAbs
    (d % 4 = if y.natAbs < x.natAbs then 1 else 3) ∧
      S.J (4 * s * x * y) d = if y.natAbs < x.natAbs then sgn x else -sgn y := by
  intro s d
  have hy : y % 2 = 0 := by omega
  -- `d = s (x² - y²)`
  have hsd : (d : Int) = s * (x * x - y * y) := by
    have h1 := sq_natAbs x; have h2 := sq_natAbs y
    have : (x.natAbs * x.natAbs < y.natAbs * y.natAbs ↔ x.natAbs < y.natAbs) :=
      Nat.mul_self_lt_mul_self_iff
    have : (y.natAbs * y.natAbs < x.natAbs * x.natAbs ↔ y.natAbs < x.natAbs) :=
      Nat.mul_self_lt_mul_self_iff
    simp only [d, s]; split <;> omega
  have hs2 : s = 1 ∨ s = -1 := by simp only [s]; split <;> simp
  have hx8 := odd_sq_mod8 hx
  -- `y = 2^e y'`
  obtain ⟨e, y', hye, hy'⟩ := two_pow_mul_odd y.natAbs y (Nat.le_refl _) hy0
  have he : 1 ≤ e := by
    rcases e with _ | e
    · simp at hye; omega
    · omega
  have hyy : y * y = 4 ^ e * (y' * y') := by rw [hye, show (4 : Int) = 2 * 2 from rfl]; rw [Int.mul_pow]; grind
  have hy'8 := odd_sq_mod8 hy'
  -- `y² mod 8`: 4 at `e = 1`, 0 at `e ≥ 2`
  have hyy8 : y * y % 8 = if e = 1 then 4 else 0 := by
    rw [hyy]
    rcases e with _ | _ | e
    · omega
    · simp [Int.mul_emod, hy'8]
    · simp only [show e + 1 + 1 ≠ 1 by omega, ↓reduceIte]
      rw [show (4 : Int) ^ (e + 1 + 1) * (y' * y') = 8 * (2 * 4 ^ e * (y' * y')) by
        rw [Int.pow_succ, Int.pow_succ]; grind]
      simp
  have hy4 : (y % 4 = 2 ↔ e = 1) := by
    rw [hye]; rcases e with _ | _ | e
    · omega
    · simp; omega
    · simp only [Int.pow_succ]; constructor
      · intro h; exfalso; have : (2 : Int) ^ e * 2 * 2 * y' % 4 = 0 := by
          rw [show (2 : Int) ^ e * 2 * 2 * y' = 4 * (2 ^ e * y') by grind]; simp
        omega
      · omega
  have hd8 : (d : Int) % 8 = if s = 1 then (if e = 1 then 5 else 1) else (if e = 1 then 3 else 7) := by
    rw [hsd]
    generalize x * x = P at hx8 ⊢
    generalize y * y = Q at hyy8 ⊢
    rcases hs2 with h | h <;> rw [h] <;> split at hyy8 <;> simp_all <;> omega
  have hdodd : d % 2 = 1 := by split at hd8 <;> split at hd8 <;> omega
  -- coprimality
  have hX : x.natAbs % 2 = 1 := by omega
  have hY' : y'.natAbs % 2 = 1 := by omega
  have hY'Y : y'.natAbs ∣ y.natAbs := by
    rw [hye, Int.natAbs_mul]; exact Nat.dvd_mul_left _ _
  have hdX : (d : Int) + s * (y * y) = s * (x * x) := by rw [hsd]; grind
  have hcX : Nat.Coprime x.natAbs d := by
    apply coprime_of (Nat.Coprime.mul_right hg hg); intro g ga gd
    have h1 : (g : Int) ∣ (d : Int) := Int.natCast_dvd_natCast.mpr gd
    have h2 : (g : Int) ∣ x * x := by
      rw [← sq_natAbs]; exact Int.natCast_dvd_natCast.mpr (Nat.dvd_trans ga (Nat.dvd_mul_right _ _))
    have h3 : (g : Int) ∣ s * (y * y) := by
      have := Int.dvd_sub (Int.dvd_trans h2 (Int.dvd_mul_left s (x * x))) h1
      rwa [show s * (x * x) - d = s * (y * y) by omega] at this
    have h4 : (g : Int) ∣ y * y := by
      rcases hs2 with h | h <;> rw [h] at h3
      · simpa using h3
      · simpa using (Int.dvd_neg.mpr h3)
    rw [← sq_natAbs] at h4; exact Int.natCast_dvd_natCast.mp h4
  have hcY' : Nat.Coprime y'.natAbs d := by
    have hg' : Nat.Coprime y'.natAbs x.natAbs := Nat.Coprime.coprime_dvd_left hY'Y hg.symm
    apply coprime_of (Nat.Coprime.mul_right hg' hg'); intro g ga gd
    have h1 : (g : Int) ∣ (d : Int) := Int.natCast_dvd_natCast.mpr gd
    have h2 : (g : Int) ∣ y * y := by
      rw [← sq_natAbs]
      exact Int.natCast_dvd_natCast.mpr (Nat.dvd_trans (Nat.dvd_trans ga hY'Y) (Nat.dvd_mul_right _ _))
    have h3 : (g : Int) ∣ s * (x * x) := by
      rw [← hdX]; exact Int.dvd_add h1 (Int.dvd_mul_of_dvd_right h2)
    have h4 : (g : Int) ∣ x * x := by
      rcases hs2 with h | h <;> rw [h] at h3
      · simpa using h3
      · simpa using (Int.dvd_neg.mpr h3)
    rw [← sq_natAbs] at h4; exact Int.natCast_dvd_natCast.mp h4
  -- the symbol of `|x|`: `d ≡ -s y² (mod |x|)`
  have hJX := S.of_residue hX hdodd hcX (ε := -s) (t := y) (k := s * x.natAbs)
    (by have := sq_natAbs x; rw [Int.mul_assoc, ← Int.natCast_mul, this] at *; grind) hg.symm
  -- the symbol of `|y'|`: `d ≡ s x² (mod |y'|)`
  have hJY := S.of_residue hY' hdodd hcY' (ε := s) (t := x) (k := -(s * 4 ^ e * y'.natAbs))
    (by
      have := sq_natAbs y'
      have h5 : -(s * 4 ^ e * (y'.natAbs : Int)) * (y'.natAbs : Int) = -(s * 4 ^ e * (y' * y')) := by
        rw [← this, Int.natCast_mul]; grind
      rw [h5, hsd, hyy]; grind)
    (Nat.Coprime.coprime_dvd_left hY'Y hg.symm).symm
  -- split `4 s x y`
  have hx' : x = sgn x * x.natAbs := by simp only [sgn]; split <;> omega
  have hy'' : y' = sgn y' * y'.natAbs := by simp only [sgn]; split <;> omega
  have hsy : sgn y = sgn y' := by
    simp only [sgn]; rw [hye]
    have hp : (0 : Int) < 2 ^ e := Int.pow_pos (by decide)
    by_cases h : 0 < y'
    · simp [h, Int.mul_pos hp h]
    · have : ¬ 0 < 2 ^ e * y' := by
        have : 2 ^ e * y' ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hp) (by omega)
        omega
      simp [h, this]
  have hsplit : S.J (4 * s * x * y) d =
      (S.J 2 d * S.J 2 d) * S.J s d * (S.J (sgn x) d * S.J x.natAbs d) *
        (S.J 2 d ^ e * (S.J (sgn y') d * S.J y'.natAbs d)) := by
    have hJ2e : S.J (2 ^ e) d = S.J 2 d ^ e := by
      have := S.pow_two hdodd e; simpa [S.one hdodd] using this
    rw [show 4 * s * x * y = (2 * 2) * s * (sgn x * x.natAbs) * (2 ^ e * (sgn y' * y'.natAbs)) by
      rw [← hx', ← hy'', ← hye]; grind]
    simp only [S.mul _ _ _ hdodd, hJ2e]
  rw [hsplit, S.two_sq hdodd, hJX, hJY, hsy]
  have hN := S.neg_one d hdodd
  have h2d := S.two d hdodd
  have hNX := S.neg_one _ hX
  have hNY := S.neg_one _ hY'
  have hmX := natAbs_mod4 hx
  have hmY := natAbs_mod4 hy'
  have hsv : s = if y.natAbs < x.natAbs then 1 else -1 := rfl
  have hpow : S.J 2 d ^ e = if e = 1 then S.J 2 d else 1 := by
    rcases Nat.lt_or_ge e 2 with he2 | he2
    · have : e = 1 := by omega
      rw [this, Int.pow_one]; rfl
    · have h21 : S.J 2 d = 1 := by
        rw [h2d]; simp only [show e ≠ 1 by omega, ↓reduceIte] at hd8; split at hd8 <;> split <;> omega
      rw [h21, Int.one_pow]; simp [show e ≠ 1 by omega]
  rw [hpow]
  by_cases hlt : y.natAbs < x.natAbs <;> by_cases P1 : 0 < x <;> by_cases P2 : 0 < y' <;>
    by_cases E1 : e = 1 <;>
    simp only [hsv, hlt, P1, P2, E1, sgn, ↓reduceIte, Int.neg_neg, S.one hdodd, S.one hX, S.one hY', hN, hNX, hNY,
      h2d, iff_true, iff_false, show ¬ ((-1 : Int) = 1) by decide] at hd8 hy4 ⊢ <;>
    refine ⟨by omega, ?_⟩ <;>
    repeat' split
  all_goals first | omega | (fail "left")

/-- **Law (2), the branch.** `root x y` squares to `s π²` and has positive real part, so it is the principal
`√(s π²)` that Shimura's multiplier takes. -/
theorem law2_root {x y : Int} (hx : x % 2 = 1) (hy0 : y ≠ 0) :
    let s : Int := if y.natAbs < x.natAbs then 1 else -1
    root x y * root x y = ofInt s * (⟨x, y⟩ * ⟨x, y⟩) ∧ 0 < (root x y).re := by
  intro s
  simp only [s, root, sgn]
  by_cases hlt : y.natAbs < x.natAbs <;> by_cases P1 : 0 < x <;> by_cases P2 : 0 < y <;>
    simp only [hlt, P1, P2, ↓reduceIte] <;>
    refine ⟨ext' ?_ ?_, ?_⟩ <;> simp only [ofInt, I, mul_re, mul_im] <;> first | grind | omega

/-- **Law (2), the multiplier.** `j(γ) = ε_d⁻¹ (c/d) √(s π²) = π_n`, with `c = 4sxy`, `d = |x² - y²|` and the branch of
`law2_root`. With `law2_matrix`, Shimura's `θ₀(γτ) = j(γ, τ) θ₀(τ)` at `τ = i/2` gives (2):
`θ₀(τ_n) = π_n θ₀(i/2) = π_n θ₃(i)`. -/
theorem law2_multiplier (S : Jacobi) {x y : Int} (hx : x % 2 = 1) (hxy : (x + y) % 4 = 1)
    (hg : Nat.Coprime x.natAbs y.natAbs) (hy0 : y ≠ 0) :
    let s : Int := if y.natAbs < x.natAbs then 1 else -1
    let d : Nat := (x * x - y * y).natAbs
    epsInv d * ofInt (S.J (4 * s * x * y) d) * root x y = ⟨x, y⟩ := by
  intro s d
  have ⟨hd4, hJ⟩ := law2_symbol S hx hxy hg hy0
  simp only [epsInv, root, sgn] at hd4 hJ ⊢
  rw [hJ]
  by_cases hlt : y.natAbs < x.natAbs <;> by_cases P1 : 0 < x <;> by_cases P2 : 0 < y <;>
    simp only [hlt, ↓reduceIte] at hd4 <;>
    simp only [hlt, P1, P2, ↓reduceIte] <;>
    apply ext' <;> simp only [ofInt, I, mul_re, mul_im] <;> grind

end ThetaLaws.Congruent
