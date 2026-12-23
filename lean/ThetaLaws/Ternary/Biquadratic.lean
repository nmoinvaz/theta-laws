import ThetaLaws.Ternary.Prime
import ThetaLaws.Ternary.Orbit

/-!
# The first line of (26): `twists-28.md`, Step 3

`(J - 2K)/4` is odd exactly when `3 ∣ a`, for `p = a² + b²` with `a` odd (`Orbit.lean`). This file joins that to
the quartic symbol: `(-3/p)₄ = -1` exactly when `3 ∣ a`, by biquadratic reciprocity for `λ = -3` and the primary
`π` of norm `p`, and `(-3/p)₄ = (2h/p)` for `p = h² + 3v²`. `ℤ[i]` is modeled as integer pairs.

The cited theorems are hypotheses, collected in `Law26Hyp`: Euler's criterion, Jacobi reciprocity, the second
supplement and biquadratic reciprocity. The Legendre and quartic symbols are read through their congruences:
`(x/p) ≡ x^{(p-1)/2}` and `(-3/p)₄ ≡ (-3)^{(p-1)/4} (mod p)`. `BiquadraticNeg3.lean` proves all four for the case the
theorems use, `λ = -3` and `π` of prime norm, and restates the theorems with `Law26HypB`, which has no fourth field.
-/

namespace ThetaLaws.Ternary

/-! ## Congruences mod `n` -/

theorem dvd_sub_mul {n x y u v : Int} (h1 : n ∣ x - y) (h2 : n ∣ u - v) : n ∣ x * u - y * v := by
  obtain ⟨k, hk⟩ := h1; obtain ⟨l, hl⟩ := h2
  exact ⟨k * u + y * l, by rw [Int.sub_eq_iff_eq_add] at hk hl; rw [hk, hl]; grind⟩

theorem dvd_sub_pow {n x y : Int} (h : n ∣ x - y) (k : Nat) : n ∣ x ^ k - y ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Int.pow_succ, Int.pow_succ]; exact dvd_sub_mul ih h

theorem dvd_sub_trans {n x y z : Int} (h1 : n ∣ x - y) (h2 : n ∣ y - z) : n ∣ x - z := by
  have := Int.dvd_add h1 h2; rwa [show x - y + (y - z) = x - z by omega] at this

theorem dvd_sub_symm {n x y : Int} (h : n ∣ x - y) : n ∣ y - x := by
  have := Int.dvd_neg.2 h; rwa [show -(x - y) = y - x by omega] at this

/-- a sign `±1` -/
def IsSign (e : Int) : Prop := e = 1 ∨ e = -1

theorem IsSign.mul_self {e : Int} (h : IsSign e) : e * e = 1 := by rcases h with rfl | rfl <;> rfl

theorem IsSign.mul {e f : Int} (he : IsSign e) (hf : IsSign f) : IsSign (e * f) := by
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> unfold IsSign <;> decide

/-- `1 ≢ -1 (mod p)` for `p > 2`, so a sign is fixed by its residue -/
theorem IsSign.eq_of_dvd {p : Nat} (hp : 2 < p) {e f : Int} (he : IsSign e) (hf : IsSign f)
    (h : (p : Int) ∣ e - f) : e = f := by
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl
  all_goals first
    | rfl
    | (exfalso; have := Int.le_of_dvd (by decide) h; omega)
    | (exfalso; have := Int.le_of_dvd (by decide) (dvd_sub_symm h); omega)

/-! ## The cited theorems -/

/-- **Euler's criterion** (Ireland and Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., GTM 84,
Ch. 5, §1): for an odd prime `p` and `p ∤ x`, `x^{(p-1)/2} ≡ (x/p) = ±1 (mod p)`. -/
def EulerCriterion : Prop :=
  ∀ (p : Nat) (x : Int), IsPrime p → p % 2 = 1 → ¬ (p : Int) ∣ x → ∃ e, IsSign e ∧ (p : Int) ∣ x ^ ((p - 1) / 2) - e

/-- **Jacobi reciprocity** (Ireland and Rosen, Ch. 5, §2), as used in Step 3: for a prime `p ≡ 1 (mod 4)` and an
odd `n > 0` with `p ≡ h² (mod n)` and `gcd(h, n) = 1`, `(n/p) = (p/n) = (h²/n) = 1`, so `n^{(p-1)/2} ≡ 1 (mod p)`
by Euler's criterion. -/
def JacobiReciprocity : Prop :=
  ∀ (p n : Nat) (h : Int), IsPrime p → p % 4 = 1 → n % 2 = 1 → (n : Int) ∣ (p : Int) - h * h →
    Nat.gcd h.natAbs n = 1 → (p : Int) ∣ (n : Int) ^ ((p - 1) / 2) - 1

/-- **The second supplement** (Ireland and Rosen, Ch. 5, §1): `(2/p) = (-1)^{(p²-1)/8}`, which is `1` at
`p ≡ ±1` and `-1` at `p ≡ ±3 (mod 8)`, and `2^{(p-1)/2} ≡ (2/p) (mod p)` by Euler's criterion. -/
def SecondSupplement : Prop := ∀ p : Nat, IsPrime p → p % 2 = 1 →
  (p : Int) ∣ 2 ^ ((p - 1) / 2) - (if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1)

/-! ## `ℤ[i]` -/

/-- `re + im·i` -/
structure ZI where
  re : Int
  im : Int
deriving DecidableEq

namespace ZI

instance : Mul ZI := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : Sub ZI := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩

@[simp] theorem mul_re (x y : ZI) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem mul_im (x y : ZI) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem sub_re (x y : ZI) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : ZI) : (x - y).im = x.im - y.im := rfl

theorem ext' {x y : ZI} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

/-- the rational integer `n` -/
def ofInt (n : Int) : ZI := ⟨n, 0⟩

/-- `x^k` -/
def pow (x : ZI) : Nat → ZI
  | 0 => ofInt 1
  | k + 1 => pow x k * x

/-- `N(x) = x x̄` -/
def norm (x : ZI) : Int := x.re * x.re + x.im * x.im

/-- a unit: `±1, ±i` -/
def IsUnit (u : ZI) : Prop := u.norm = 1

/-- `x ≡ y (mod m)` -/
def ModEq (m x y : ZI) : Prop := ∃ g, x - y = m * g

/-- a prime of `ℤ[i]`: a nonzero nonunit with no factorization into nonunits. `ℤ[i]` is a principal ideal domain,
so these are its primes (Ireland and Rosen, Ch. 1, §4). -/
def Irred (x : ZI) : Prop := x ≠ ofInt 0 ∧ ¬ IsUnit x ∧ ∀ y z, x = y * z → IsUnit y ∨ IsUnit z

/-- primary: a nonunit `≡ 1 (mod (1 + i)³)`, with `(1 + i)³ = -2 + 2i` (Ireland and Rosen, Ch. 9, §7) -/
def Primary (x : ZI) : Prop := ¬ IsUnit x ∧ ModEq ⟨-2, 2⟩ x (ofInt 1)

theorem norm_mul (x y : ZI) : (x * y).norm = x.norm * y.norm := by
  simp only [norm, mul_re, mul_im]; grind

theorem norm_nonneg (x : ZI) : 0 ≤ x.norm := by
  have := sq_nonneg x.re; have := sq_nonneg x.im; unfold norm; omega

theorem pow_ofInt (n : Int) (k : Nat) : (ofInt n).pow k = ofInt (n ^ k) := by
  induction k with
  | zero => rw [pow, Int.pow_zero]
  | succ k ih => rw [pow, ih, Int.pow_succ]; apply ext' <;> simp [ofInt]

/-- an element of prime norm is a prime of `ℤ[i]` -/
theorem irred_of_norm {x : ZI} {p : Nat} (hp : IsPrime p) (hx : x.norm = p) : Irred x := by
  have hp2 := hp.1
  refine ⟨fun h => ?_, fun h => ?_, fun y z hyz => ?_⟩
  · rw [h] at hx; simp [norm, ofInt] at hx; omega
  · unfold IsUnit at h; omega
  · have hn := norm_mul y z; rw [← hyz, hx] at hn
    have hy := norm_nonneg y; have hz := norm_nonneg z
    have hd : y.norm.natAbs ∣ p := ⟨z.norm.natAbs, by rw [← Int.natAbs_mul, ← hn, Int.natAbs_natCast]⟩
    have ey := Int.natAbs_of_nonneg hy
    rcases hp.2 _ hd with h | h
    · left; unfold IsUnit; omega
    · right; unfold IsUnit
      have e : y.norm = p := by omega
      rw [e] at hn
      have : (p : Int) * z.norm = p * 1 := by omega
      exact Int.eq_of_mul_eq_mul_left (by omega) this

/-- `-3` is a prime of `ℤ[i]`: a factor of norm 3 would make 3 a sum of two squares -/
theorem irred_neg3 : Irred ⟨-3, 0⟩ := by
  refine ⟨by decide, by unfold IsUnit norm; decide, fun y z hyz => ?_⟩
  have hn := norm_mul y z; rw [← hyz] at hn
  have hn' : y.norm * z.norm = 9 := by rw [← hn]; rfl
  have hy := norm_nonneg y; have hz := norm_nonneg z
  have h3 : y.norm ≠ 3 := by
    intro h; unfold norm at h
    have := sq_mod4 y.re; have := sq_mod4 y.im
    split at * <;> split at * <;> omega
  have hle : y.norm ≤ 9 := by
    rcases (by omega : z.norm = 0 ∨ 1 ≤ z.norm) with h | h
    · rw [h] at hn'; omega
    · have := Int.mul_le_mul_of_nonneg_left h hy; omega
  unfold IsUnit
  rcases (by omega : y.norm = 0 ∨ y.norm = 1 ∨ y.norm = 2 ∨ y.norm = 3 ∨ y.norm = 4 ∨ y.norm = 5 ∨
    y.norm = 6 ∨ y.norm = 7 ∨ y.norm = 8 ∨ y.norm = 9) with h | h | h | h | h | h | h | h | h | h <;>
    rw [h] at hn' <;> omega

/-- `-3 ≡ 1 (mod (1 + i)³)`: `-4 = (-2 + 2i)(1 + i)` -/
theorem primary_neg3 : Primary ⟨-3, 0⟩ := ⟨by unfold IsUnit norm; decide, ⟨⟨1, 1⟩, by decide⟩⟩

/-- for `a` odd and `b` even, `a + bi` or `-a - bi` is primary: the one with `a + b ≡ 1 (mod 4)` -/
theorem primary_assoc {a b : Int} (ha : a % 2 = 1) (hb : b % 2 = 0) (hn : (⟨a, b⟩ : ZI).norm ≠ 1) :
    (a + b) % 4 = 1 ∧ Primary ⟨a, b⟩ ∨ (a + b) % 4 = 3 ∧ Primary ⟨-a, -b⟩ := by
  rcases (by omega : (a + b) % 4 = 1 ∨ (a + b) % 4 = 3) with h | h
  · refine Or.inl ⟨h, hn, ⟨(1 - a + b) / 4, (1 - a - b) / 4⟩, ?_⟩
    apply ext' <;> simp [ofInt] <;> omega
  · refine Or.inr ⟨h, fun hu => hn ?_, ?_⟩
    · unfold IsUnit norm at hu; unfold norm; simp only [Int.neg_mul_neg] at hu; exact hu
    refine ⟨⟨(1 + a - b) / 4, (1 + a + b) / 4⟩, ?_⟩
    apply ext' <;> simp [ofInt] <;> omega

end ZI

/-- **Biquadratic reciprocity** (Ireland and Rosen, Ch. 9, §9, Theorem 2): for distinct primary primes `λ, π` of
`ℤ[i]`, `χ_π(λ) = χ_λ(π) (-1)^{((Nλ - 1)/4)((Nπ - 1)/4)}`. The character `χ_π(α)` is the unit
`≡ α^{(Nπ - 1)/4} (mod π)` (Ch. 9, §8). The units are distinct mod an odd prime, so any units `u, w` with those
congruences are the two characters. Primes with distinct norms are distinct. -/
def BiquadraticReciprocity : Prop :=
  ∀ lam pi u w : ZI, ZI.Irred lam → ZI.Irred pi → ZI.Primary lam → ZI.Primary pi → lam.norm ≠ pi.norm →
    ZI.IsUnit u → ZI.IsUnit w →
    ZI.ModEq pi (lam.pow ((pi.norm - 1) / 4).toNat) u → ZI.ModEq lam (pi.pow ((lam.norm - 1) / 4).toNat) w →
    u = w * ZI.ofInt ((-1) ^ (((lam.norm - 1) / 4) * ((pi.norm - 1) / 4)).toNat)

/-- the cited theorems of Step 3 -/
structure Law26Hyp : Prop where
  euler : EulerCriterion
  jacobi : JacobiReciprocity
  second : SecondSupplement
  bqr : BiquadraticReciprocity

/-! ## The 𝔽₉ step and reciprocity -/

/-- In `ℤ[i]/3 = 𝔽₉`, `χ_{-3}(π) ≡ π^{(9-1)/4} = π² = a² - b² + 2abi`, which is `1` if `3 ∣ b` and `-1` if `3 ∣ a`. -/
theorem f9_step (a b : Int) (h : (a % 3 = 0 ∧ b % 3 ≠ 0) ∨ (a % 3 ≠ 0 ∧ b % 3 = 0)) :
    ZI.ModEq ⟨-3, 0⟩ ((⟨a, b⟩ : ZI).pow 2) (ZI.ofInt (if a % 3 = 0 then -1 else 1)) := by
  have ha := sq_mod3 a; have hb := sq_mod3 b
  have hab : (a * b) % 3 = 0 := by
    rw [Int.mul_emod]; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · simp [h1]
    · simp [h2]
  have hre : (a * a - b * b - (if a % 3 = 0 then -1 else 1)) % 3 = 0 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2, ↓reduceIte] at ha hb ⊢ <;> omega
  obtain ⟨q, hq⟩ : ∃ q, a * a - b * b - (if a % 3 = 0 then -1 else 1) = 3 * q := ⟨_, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hre)).symm⟩
  obtain ⟨r, hr⟩ : ∃ r, a * b = 3 * r := ⟨_, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hab)).symm⟩
  refine ⟨⟨-q, -(2 * r)⟩, ZI.ext' ?_ ?_⟩
  · simp only [ZI.pow, ZI.ofInt, ZI.mul_re, ZI.mul_im, ZI.sub_re]; grind
  · simp only [ZI.pow, ZI.ofInt, ZI.mul_re, ZI.mul_im, ZI.sub_im]; grind

/-- a rational congruence mod `p = N(π)` holds mod `π`: `p = π π̄` -/
theorem ZI.modEq_of_dvd {π : ZI} {p : Nat} (hπ : π.norm = p) {x y : Int} (h : (p : Int) ∣ x - y) :
    ZI.ModEq π (ZI.ofInt x) (ZI.ofInt y) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨⟨π.re * k, -(π.im * k)⟩, ZI.ext' ?_ ?_⟩
  · simp only [ZI.ofInt, ZI.sub_re, ZI.mul_re]; unfold ZI.norm at hπ; rw [hk, ← hπ]; grind
  · simp only [ZI.ofInt, ZI.sub_im, ZI.mul_im]; grind

theorem neg_one_pow_even (k : Nat) : (-1 : Int) ^ (2 * k) = 1 := by
  rw [Int.pow_mul]; simp [Int.one_pow]

theorem TwoSquares.ofPrime {p : Nat} (hp : IsPrime p) {a b : Int} (h : a * a + b * b = p) (ha : 0 < a)
    (hb : 0 < b) (ha2 : a % 2 = 1) (hb2 : b % 2 = 0) : TwoSquares p a b :=
  ⟨h.symm, ha, hb, ha2, hb2, fun _ _ hx hy hx2 _ hxy =>
    (two_squares_unique hp hx hy ha hb hx2 hb2 hxy h).imp id id⟩

/-- **Step 3, the symbol.** If `(-3)^{(p-1)/4} ≡ s = ±1 (mod p)`, biquadratic reciprocity for `λ = -3` and the
primary `π = ±(a + bi)` gives `s = χ_π(-3) = χ_{-3}(π) (-1)^{2(p-1)/4} = χ_{-3}(π)`, which the 𝔽₉ step reads off:
`s = -1` exactly when `3 ∣ a`. -/
theorem quartic_neg3 (bqr : BiquadraticReciprocity) {p : Nat} (hp : IsPrime p) (h12 : p % 12 = 1) {a b : Int}
    (T : TwoSquares p a b) {s : Int} (hs : IsSign s) (hd : (p : Int) ∣ (-3) ^ ((p - 1) / 4) - s) :
    s = if a % 3 = 0 then -1 else 1 := by
  have h3 := T.three (by omega)
  have hp2 := hp.1
  have hn : (⟨a, b⟩ : ZI).norm = p := by unfold ZI.norm; exact T.eq.symm
  have hexp : (((p : Int) - 1) / 4).toNat = (p - 1) / 4 := by omega
  have hexp9 : ((((⟨-3, 0⟩ : ZI).norm - 1) / 4).toNat) = 2 := by decide
  have hw : ZI.IsUnit (ZI.ofInt (if a % 3 = 0 then -1 else 1)) := by
    unfold ZI.IsUnit ZI.norm ZI.ofInt; split <;> decide
  have hu : ZI.IsUnit (ZI.ofInt s) := by unfold ZI.IsUnit ZI.norm ZI.ofInt; rcases hs with rfl | rfl <;> decide
  have key : ∀ π : ZI, π.norm = p → ZI.Primary π →
      ZI.ModEq ⟨-3, 0⟩ (π.pow 2) (ZI.ofInt (if a % 3 = 0 then -1 else 1)) → s = if a % 3 = 0 then -1 else 1 := by
    intro π hπ hpr hf
    have c1 : ZI.ModEq π ((⟨-3, 0⟩ : ZI).pow ((π.norm - 1) / 4).toNat) (ZI.ofInt s) := by
      rw [hπ, hexp, show (⟨-3, 0⟩ : ZI) = ZI.ofInt (-3) from rfl, ZI.pow_ofInt]
      exact ZI.modEq_of_dvd hπ hd
    have c2 : ZI.ModEq ⟨-3, 0⟩ (π.pow (((⟨-3, 0⟩ : ZI).norm - 1) / 4).toNat)
        (ZI.ofInt (if a % 3 = 0 then -1 else 1)) := by rw [hexp9]; exact hf
    have := bqr _ π _ _ ZI.irred_neg3 (ZI.irred_of_norm hp hπ) ZI.primary_neg3 hpr
      (by rw [hπ]; unfold ZI.norm; simp; omega) hu hw c1 c2
    have e : ((((⟨-3, 0⟩ : ZI).norm - 1) / 4) * ((π.norm - 1) / 4)).toNat = 2 * ((p - 1) / 4) := by
      rw [hπ]; unfold ZI.norm; simp; omega
    rw [e, neg_one_pow_even] at this
    have := congrArg ZI.re this
    simp [ZI.ofInt] at this
    split at * <;> omega
  rcases ZI.primary_assoc T.a_odd T.b_even (by rw [hn]; omega) with ⟨_, hpr⟩ | ⟨_, hpr⟩
  · exact key _ hn hpr (f9_step a b h3)
  · have hn' : (⟨-a, -b⟩ : ZI).norm = p := by rw [← hn]; unfold ZI.norm; simp only [Int.neg_mul_neg]
    have hf := f9_step (-a) (-b) (by omega)
    have e : (if (-a) % 3 = 0 then (-1 : Int) else 1) = (if a % 3 = 0 then -1 else 1) := by
      by_cases h : a % 3 = 0
      · simp [h, show (-a) % 3 = 0 by omega]
      · simp [h, show (-a) % 3 ≠ 0 by omega]
    rw [e] at hf
    exact key _ hn' hpr hf

/-! ## `(-3/p)₄ = (2h/p)` -/

theorem two_adic : ∀ n : Nat, 0 < n → ∃ e m : Nat, n = 2 ^ e * m ∧ m % 2 = 1
  | n, hn => by
    by_cases h : n % 2 = 1
    · exact ⟨0, n, by simp, h⟩
    · obtain ⟨e, m, h1, h2⟩ := two_adic (n / 2) (by omega)
      refine ⟨e + 1, m, ?_, h2⟩
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc, ← h1]; omega
termination_by n => n
decreasing_by omega

theorem sq_mod8_odd {x : Int} (h : x % 2 = 1) : (x * x) % 8 = 1 := by
  rw [Int.mul_emod]
  rcases (by omega : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7) with h | h | h | h <;> rw [h] <;> decide

theorem pow_two_mul (x : Int) (m : Nat) : (x * x) ^ m = x ^ (2 * m) := by
  rw [Int.pow_mul, Int.pow_succ, Int.pow_one]

section reduction

variable {p : Nat} (hp : IsPrime p) (h12 : p % 12 = 1) {h v : Int} (hhv : h * h + 3 * (v * v) = p)
include hp h12 hhv

omit hp in
/-- `p ≡ 1 (mod 4)` makes `h` odd and `v` even -/
theorem hv_parity : h % 2 = 1 ∧ v % 2 = 0 := by
  have e1 := sq_mod4 h; have e2 := sq_mod4 v
  have : (p : Int) % 4 = 1 := by omega
  by_cases a : h % 2 = 0 <;> by_cases b : v % 2 = 0 <;> simp only [a, b, ↓reduceIte] at e1 e2 <;> omega

omit h12 in
theorem v_ne_zero : v ≠ 0 := by
  intro hv; subst hv; exact hp.not_sq h (by rw [← hhv]; simp)

omit hp in
theorem h_ne_zero : h ≠ 0 := by
  intro hh; subst hh; omega

omit hhv in
theorem not_dvd_of_le {x : Int} (hx : x ≠ 0) (hle : x * x ≤ p) : ¬ (p : Int) ∣ x := by
  intro hd
  have hp2 := hp.1
  have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 hx) (natCast_dvd_iff.1 hd)
  have h2 := Nat.mul_le_mul h1 h1
  have h3 := Nat.mul_le_mul_right p hp2
  have e : ((x.natAbs * x.natAbs : Nat) : Int) = x * x := Int.natAbs_mul_self
  have e' : ((p * p : Nat) : Int) = (p : Int) * p := Int.natCast_mul p p
  omega

omit h12 in
/-- `gcd(h, v') = 1` for `v' ∣ v`: a common factor `g` has `g² ∣ h² + 3v² = p` -/
theorem gcd_h {v' : Nat} (hv' : 0 < v') (hd : (v' : Int) ∣ v) : Nat.gcd h.natAbs v' = 1 := by
  have hp2 := hp.1
  have g1 := Nat.gcd_dvd_left h.natAbs v'
  have g2 := Nat.gcd_dvd_right h.natAbs v'
  have gh : ((Nat.gcd h.natAbs v' : Nat) : Int) ∣ h := natCast_dvd_iff.2 g1
  have gv : ((Nat.gcd h.natAbs v' : Nat) : Int) ∣ v := Int.dvd_trans (Int.natCast_dvd_natCast.2 g2) hd
  have gg : ((Nat.gcd h.natAbs v' : Nat) : Int) * (Nat.gcd h.natAbs v' : Nat) ∣ (p : Int) := by
    rw [← hhv]
    exact Int.dvd_add (Int.mul_dvd_mul gh gh) (Int.dvd_mul_of_dvd_right (Int.mul_dvd_mul gv gv))
  rw [← Int.natCast_mul, Int.natCast_dvd_natCast] at gg
  have gpos := Nat.gcd_pos_of_pos_right h.natAbs hv'
  rcases hp.2 _ gg with e | e
  · have := Nat.le_mul_self (Nat.gcd h.natAbs v'); omega
  · exact absurd (by rw [← Int.natCast_mul, e]) (hp.not_sq (Nat.gcd h.natAbs v' : Nat))

/-- `(v/p) = (2/p)`: `v = ±2^e v'` with `v'` odd and `e ≥ 1`, `(v'/p) = 1` by Jacobi reciprocity, and `e ≥ 2`
forces `p ≡ 1 (mod 8)`, where `(2/p) = 1`. -/
theorem v_symbol (H : Law26Hyp) : (p : Int) ∣ v ^ ((p - 1) / 2) - 2 ^ ((p - 1) / 2) := by
  have hp2 := hp.1
  obtain ⟨hh2, hv2⟩ := hv_parity h12 hhv
  have hv0 := v_ne_zero hp hhv
  obtain ⟨e, v', he, hv'⟩ := two_adic v.natAbs (Int.natAbs_pos.2 hv0)
  have hm : (p - 1) / 2 = 2 * ((p - 1) / 4) := by omega
  generalize (p - 1) / 4 = m at hm
  rw [hm]
  have hvv : v ^ (2 * m) = ((2 : Int) ^ (2 * m)) ^ e * (v' : Int) ^ (2 * m) := by
    rw [← pow_two_mul, ← Int.natAbs_mul_self' v, pow_two_mul, he, Int.natCast_mul, Int.natCast_pow, Int.mul_pow,
      ← Int.pow_mul, ← Int.pow_mul, Nat.mul_comm e]
    rfl
  have hv'd : (v' : Int) ∣ v := natCast_dvd_iff.2 ⟨2 ^ e, by rw [he, Nat.mul_comm]⟩
  have jac := H.jacobi p v' h hp (by omega) hv'
    (by rw [show (p : Int) - h * h = 3 * (v * v) by omega]; exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_left hv'd))
    (gcd_h hp hhv (by omega) hv'd)
  rw [hm] at jac
  rw [hvv]
  have he1 : 1 ≤ e := by
    rcases (by omega : e = 0 ∨ 1 ≤ e) with e0 | e0
    · subst e0; simp at he; omega
    · exact e0
  rcases (by omega : e = 1 ∨ 2 ≤ e) with e1 | e2
  · subst e1
    have := dvd_sub_mul (⟨0, by simp⟩ : (p : Int) ∣ (2 : Int) ^ (2 * m) - 2 ^ (2 * m)) jac
    rw [Int.mul_one] at this; rwa [Int.pow_one]
  · have h8 : p % 8 = 1 := by
      have h4 : v % 4 = 0 := by
        have : 4 ∣ v.natAbs := ⟨2 ^ (e - 2) * v', by
          rw [he, show e = 2 + (e - 2) by omega, Nat.pow_add]; simp [Nat.mul_assoc]⟩
        have := natCast_dvd_iff.2 this; omega
      obtain ⟨w, rfl⟩ : ∃ w, v = 4 * w := ⟨v / 4, by omega⟩
      have := sq_mod8_odd hh2
      have : (p : Int) = h * h + 48 * (w * w) := by rw [← hhv]; grind
      omega
    have sec := H.second p hp (by omega)
    simp only [show p % 8 = 1 ∨ p % 8 = 7 from Or.inl h8, ↓reduceIte] at sec
    rw [hm] at sec
    have t1 : (p : Int) ∣ ((2 : Int) ^ (2 * m)) ^ e - 1 := by
      have := dvd_sub_pow sec e; rwa [Int.one_pow] at this
    have t2 := dvd_sub_mul t1 jac
    rw [Int.mul_one] at t2
    exact dvd_sub_trans t2 (dvd_sub_symm sec)

/-- **Step 3, the doc's form.** `(-3/p)₄ = (h/p)(v/p) = (2h/p)`: there is a sign `s` with
`(-3)^{(p-1)/4} ≡ s ≡ (2h)^{(p-1)/2} (mod p)`. -/
theorem quartic_eq_two_h (H : Law26Hyp) :
    ∃ s, IsSign s ∧ (p : Int) ∣ (-3) ^ ((p - 1) / 4) - s ∧ (p : Int) ∣ (2 * h) ^ ((p - 1) / 2) - s := by
  have hp2 := hp.1
  have hodd : p % 2 = 1 := by omega
  have hle_h : h * h ≤ p := by have := sq_nonneg v; omega
  have hle_v : v * v ≤ p := by have := sq_nonneg h; omega
  obtain ⟨sh, hsh, eh⟩ := H.euler p h hp hodd (not_dvd_of_le hp h12 (h_ne_zero h12 hhv) hle_h)
  obtain ⟨sv, hsv, ev⟩ := H.euler p v hp hodd (not_dvd_of_le hp h12 (v_ne_zero hp hhv) (by omega))
  have e2 := v_symbol hp h12 hhv H
  have hm : (p - 1) / 2 = 2 * ((p - 1) / 4) := by omega
  rw [hm] at eh ev e2 ⊢
  generalize (p - 1) / 4 = m at eh ev e2 ⊢
  have base : (p : Int) ∣ h * h - (-3) * (v * v) := ⟨1, by omega⟩
  have k1 := dvd_sub_pow base m
  rw [pow_two_mul, Int.mul_pow, pow_two_mul] at k1
  -- k1 : (-3)^m v^{2m} ≡ h^{2m}
  refine ⟨sh * sv, hsh.mul hsv, ?_, ?_⟩
  · have a1 := dvd_sub_mul (dvd_sub_symm k1) (show (p : Int) ∣ sv - sv from ⟨0, by simp⟩)
    have a2 := dvd_sub_mul eh (show (p : Int) ∣ sv - sv from ⟨0, by simp⟩)
    have a4 := dvd_sub_mul (dvd_sub_mul (show (p : Int) ∣ (-3) ^ m - (-3) ^ m from ⟨0, by simp⟩) ev)
      (show (p : Int) ∣ sv - sv from ⟨0, by simp⟩)
    -- a4 : (-3)^m v^{2m} sv ≡ (-3)^m sv sv
    rw [Int.mul_assoc ((-3) ^ m) sv sv, hsv.mul_self, Int.mul_one] at a4
    have := dvd_sub_trans (dvd_sub_symm a4) (dvd_sub_trans a1 a2)
    rwa [Int.mul_comm sh sv] at this ⊢
  · rw [Int.mul_pow]
    have := dvd_sub_mul (dvd_sub_trans (dvd_sub_symm e2) ev) eh
    rwa [Int.mul_comm sv sh] at this

end reduction

/-! ## The first line of (26) -/

/-- **The first line of (26), Step 3** (`twists-28.md`): for a prime `p ≡ 1 (mod 12)`, `p = a² + b²` with `a` odd
and `a, b > 0`, and `p = h² + 3v²`:

* `(J - 2K)/4` is an integer, and it is odd exactly when `3 ∣ a`;
* `3 ∣ a` exactly when `(-3/p)₄ = -1`, read as `(-3)^{(p-1)/4} ≡ -1 (mod p)`;
* `(-3/p)₄ = -1` exactly when `(2h/p) = -1`, read as `(2h)^{(p-1)/2} ≡ -1 (mod p)`.

Weaker than Step 3 in one way: the link `M_p/√c₂ = ±(J - 2K)/4` is Step 2, which rests on Waldspurger and is not
formalized; `law26_first_line_M` takes it as a hypothesis. The sign of `h` does not matter, so `h ≡ 1 (mod 3)` is
not assumed. -/
theorem law26_first_line (H : Law26Hyp) {p : Nat} (hp : IsPrime p) (h12 : p % 12 = 1) {a b h v : Int}
    (hab : a * a + b * b = p) (ha : 0 < a) (hb : 0 < b) (ha2 : a % 2 = 1) (hb2 : b % 2 = 0)
    (hhv : h * h + 3 * (v * v) = p) :
    (J p - 2 * K p) % 4 = 0 ∧ (((J p - 2 * K p) / 4) % 2 = 1 ↔ a % 3 = 0) ∧
      (a % 3 = 0 ↔ (p : Int) ∣ (-3) ^ ((p - 1) / 4) + 1) ∧
      ((p : Int) ∣ (-3) ^ ((p - 1) / 4) + 1 ↔ (p : Int) ∣ (2 * h) ^ ((p - 1) / 2) + 1) := by
  have T := TwoSquares.ofPrime hp hab ha hb ha2 hb2
  have hp2 := hp.1
  have hp3 : 2 < p := by omega
  obtain ⟨hJ, hpar⟩ := T.parity (by omega) (hp.not_sq)
  obtain ⟨s, hs, e1, e2⟩ := quartic_eq_two_h hp h12 hhv H
  have hq := quartic_neg3 H.bqr hp h12 T hs e1
  -- `p ∣ x + 1` exactly when `x ≡ s` with `s = -1`
  have conv : ∀ x : Int, (p : Int) ∣ x - s → ((p : Int) ∣ x + 1 ↔ s = -1) := fun x hx => by
    constructor
    · intro h1
      exact IsSign.eq_of_dvd hp3 hs (Or.inr rfl) (by
        have := dvd_sub_trans (dvd_sub_symm hx) (show (p : Int) ∣ x - (-1) by rwa [Int.sub_neg])
        exact this)
    · intro h1; rw [h1] at hx; rwa [Int.sub_neg] at hx
  refine ⟨hJ, ?_, ?_, ?_⟩
  · rw [hpar]; split <;> simp_all
  · rw [conv _ e1, hq]; split <;> simp_all
  · rw [conv _ e1, conv _ e2]

/-- the same with Step 2 as a hypothesis: if `M = ±(J - 2K)/4`, which Step 2 proves for `M = M_p/√c₂`, then `M` is
odd exactly when `(2h)^{(p-1)/2} ≡ -1 (mod p)`.
Weaker: Step 2 enters as the hypothesis `step2`, `M = ±(J - 2K)/4`, with `M` an integer. -/
theorem law26_first_line_M (H : Law26Hyp) {p : Nat} (hp : IsPrime p) (h12 : p % 12 = 1) {a b h v M : Int}
    (hab : a * a + b * b = p) (ha : 0 < a) (hb : 0 < b) (ha2 : a % 2 = 1) (hb2 : b % 2 = 0)
    (hhv : h * h + 3 * (v * v) = p) (step2 : M = (J p - 2 * K p) / 4 ∨ M = -((J p - 2 * K p) / 4)) :
    (M % 2 = 1 ↔ (p : Int) ∣ (2 * h) ^ ((p - 1) / 2) + 1) := by
  obtain ⟨_, h1, h2, h3⟩ := law26_first_line H hp h12 hab ha hb ha2 hb2 hhv
  rw [← h3, ← h2, ← h1]
  rcases step2 with rfl | rfl <;> omega

/-- the control at `p = 13 = 3² + 2² = 1² + 3·2²`: `J = 12`, `K = 4`, so `(J - 2K)/4 = 1` is odd with `3 ∣ a`,
and `(-3)³ ≡ -1`, `(2·1)⁶ ≡ -1 (mod 13)`. Weaker: a check at the one prime 13. -/
theorem law26_control : J 13 = 12 ∧ K 13 = 4 ∧ ((-3 : Int) ^ 3 + 1) % 13 = 0 ∧ ((2 : Int) ^ 6 + 1) % 13 = 0 := by
  decide +kernel

end ThetaLaws.Ternary
