/-!
# The Jacobi symbol, as cited laws

`(a/n)` for odd `n > 0` enters through the laws the proofs of `proofs/congruent-hexagonal.md` use, collected in
`Jacobi`. The lemmas here split off powers of 2 and signs and turn reciprocity into residues, as the symbols of
laws (2) and (8) need.
-/

namespace ThetaLaws.Congruent

/-- **The Jacobi symbol** `(a/n)`, `n > 0` odd (Ireland and Rosen, *A Classical Introduction to Modern Number
Theory*, 2nd ed., GTM 84, Ch. 5, §2, Proposition 5.2.2 and Theorem 2): periodic in `a`, multiplicative in `a` and in
`n`, with the supplements and reciprocity, and `±1` on `a` prime to `n`. -/
structure Jacobi where
  J : Int → Nat → Int
  mul : ∀ a b n, n % 2 = 1 → J (a * b) n = J a n * J b n
  mul_mod : ∀ a (m n : Nat), m % 2 = 1 → n % 2 = 1 → J a (m * n) = J a m * J a n
  period : ∀ (a k : Int) (n : Nat), n % 2 = 1 → J (a + k * n) n = J a n
  neg_one : ∀ n, n % 2 = 1 → J (-1) n = if n % 4 = 1 then 1 else -1
  two : ∀ n, n % 2 = 1 → J 2 n = if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1
  recip : ∀ m n : Nat, m % 2 = 1 → n % 2 = 1 → Nat.Coprime m n →
    J m n * J n m = if m % 4 = 3 ∧ n % 4 = 3 then -1 else 1
  sign : ∀ a n, n % 2 = 1 → Nat.Coprime a.natAbs n → J a n = 1 ∨ J a n = -1

namespace Jacobi

variable (S : Jacobi)

theorem sq {a : Int} {n : Nat} (hn : n % 2 = 1) (h : Nat.Coprime a.natAbs n) : S.J (a * a) n = 1 := by
  rw [S.mul a a n hn]; rcases S.sign a n hn h with h | h <;> rw [h] <;> decide

theorem two_sq {n : Nat} (hn : n % 2 = 1) : S.J 2 n * S.J 2 n = 1 := by
  rw [S.two n hn]; split <;> decide

theorem pow_two {n : Nat} (hn : n % 2 = 1) : ∀ e : Nat, S.J (2 ^ e * 1) n = S.J 2 n ^ e * S.J 1 n
  | 0 => by simp
  | e + 1 => by
    rw [show (2 : Int) ^ (e + 1) * 1 = 2 * (2 ^ e * 1) by rw [Int.pow_succ]; omega, S.mul _ _ n hn,
      pow_two hn e, Int.pow_succ]
    grind

theorem one {n : Nat} (hn : n % 2 = 1) : S.J 1 n = 1 := by
  have := S.sq (a := 1) hn (by simp [Nat.Coprime]); simpa using this

/-- `(m/d)` from `d ≡ ε t² (mod m)`, by reciprocity. -/
theorem of_residue {m d : Nat} (hm : m % 2 = 1) (hd : d % 2 = 1) (hc : Nat.Coprime m d) {ε t k : Int}
    (hdm : (d : Int) = ε * (t * t) + k * m) (ht : Nat.Coprime t.natAbs m) :
    S.J m d = (if m % 4 = 3 ∧ d % 4 = 3 then -1 else 1) * S.J ε m := by
  have hr := S.recip m d hm hd hc
  have h2 : S.J d m = S.J ε m := by
    rw [hdm, S.period _ _ _ hm, S.mul _ _ _ hm, S.sq hm ht, Int.mul_one]
  rw [h2] at hr
  rcases S.sign m d hd (by simpa using hc) with h | h <;> rw [h] at hr ⊢ <;> split at hr <;> grind

end Jacobi

/-! ## Integer facts -/

theorem odd_sq_mod8 {x : Int} (hx : x % 2 = 1) : x * x % 8 = 1 := by
  have : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases this with h | h | h | h <;> simp [Int.mul_emod, h]

/-- every nonzero integer is `2^e y'` with `y'` odd -/
theorem two_pow_mul_odd : ∀ (n : Nat) (y : Int), y.natAbs ≤ n → y ≠ 0 → ∃ e : Nat, ∃ y' : Int,
    y = 2 ^ e * y' ∧ y' % 2 = 1
  | 0, y, h, h0 => absurd (Int.natAbs_eq_zero.mp (by omega)) h0
  | n + 1, y, h, h0 => by
    by_cases hy : y % 2 = 1
    · exact ⟨0, y, by simp, hy⟩
    · have h2 : y = 2 * (y / 2) := by omega
      obtain ⟨e, y', he, hy'⟩ := two_pow_mul_odd n (y / 2) (by omega) (by omega)
      exact ⟨e + 1, y', by rw [h2, he, Int.pow_succ]; grind, hy'⟩

theorem neg_one_pow (n : Nat) : (-1 : Int) ^ n = if n % 2 = 0 then 1 else -1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ, ih]; split <;> split <;> omega

theorem two_pow_mod3 (n : Nat) : (2 : Int) ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ, Int.mul_emod, ih]; split <;> split <;> omega

/-- `x = 2^e x'` with `e ≥ 1`: `x² mod 32` is `4` at `e = 1`, and `16 ∣ x²` at `e ≥ 2`, for odd `x'` -/
theorem sq_two_pow_mod {e : Nat} {x' : Int} (hx : x' % 2 = 1) (he : 1 ≤ e) :
    (2 ^ e * x') * (2 ^ e * x') % 16 = if e = 1 then 4 else 0 := by
  have h8 := odd_sq_mod8 hx
  rcases e with _ | _ | e
  · omega
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ (0 + 1) * x' * (2 ^ (0 + 1) * x') = 4 * (x' * x') by grind]; omega
  · simp only [show e + 1 + 1 ≠ 1 by omega, ↓reduceIte]
    rw [show (2 : Int) ^ (e + 1 + 1) * x' * (2 ^ (e + 1 + 1) * x') = 16 * (2 ^ e * x' * (2 ^ e * x')) by
      rw [Int.pow_succ, Int.pow_succ]; grind]
    simp

/-- `2^e y' mod 4` for odd `y'` and `e ≥ 1` -/
theorem two_pow_mul_mod4 {e : Nat} {y' : Int} (hy' : y' % 2 = 1) (he : 1 ≤ e) :
    (2 ^ e * y') % 4 = if e = 1 then 2 else 0 := by
  rcases e with _ | _ | e
  · omega
  · simp only [↓reduceIte]; rw [show (2 : Int) ^ (0 + 1) * y' = 2 * y' by grind]; omega
  · simp only [show e + 1 + 1 ≠ 1 by omega, ↓reduceIte]
    rw [show (2 : Int) ^ (e + 1 + 1) * y' = 4 * (2 ^ e * y') by rw [Int.pow_succ, Int.pow_succ]; grind]
    simp

/-- `sign x` for `x ≠ 0` -/
def sgn (x : Int) : Int := if 0 < x then 1 else -1

theorem sgn_mul_natAbs (x : Int) : x = sgn x * x.natAbs := by
  simp only [sgn]; split <;> omega

theorem coprime_of {a b c : Nat} (h : Nat.Coprime a c) (hd : ∀ g, g ∣ a → g ∣ b → g ∣ c) : Nat.Coprime a b := by
  have := hd _ (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  have : Nat.gcd a b ∣ Nat.gcd a c := Nat.dvd_gcd (Nat.gcd_dvd_left a b) this
  rw [h.gcd_eq_one] at this
  exact Nat.eq_one_of_dvd_one this

theorem sq_natAbs (x : Int) : ((x.natAbs * x.natAbs : Nat) : Int) = x * x := by
  rw [Int.natCast_mul, Int.natAbs_mul_self']

/-- the sign of a product -/
theorem mul_neg_iff' {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a * b < 0 ↔ (a < 0 ↔ ¬ b < 0) := by
  rcases Int.lt_or_gt_of_ne ha with ha | ha <;> rcases Int.lt_or_gt_of_ne hb with hb | hb
  · have := Int.mul_pos_of_neg_of_neg ha hb; omega
  · have := Int.mul_neg_of_neg_of_pos ha hb; omega
  · have := Int.mul_neg_of_pos_of_neg ha hb; omega
  · have := Int.mul_pos ha hb; omega

namespace Jacobi

variable (S : Jacobi)

theorem split_sgn (x : Int) {n : Nat} (hn : n % 2 = 1) :
    S.J x n = S.J (sgn x) n * S.J x.natAbs n := by
  conv => lhs; rw [sgn_mul_natAbs x]
  exact S.mul _ _ _ hn

theorem sgn_val (x : Int) {n : Nat} (hn : n % 2 = 1) :
    S.J (sgn x) n = if 0 < x then 1 else (if n % 4 = 1 then 1 else -1) := by
  simp only [sgn]; split
  · exact S.one hn
  · exact S.neg_one n hn

/-- `(m/3)`: 1 at `m ≡ 1`, -1 at `m ≡ 2 (mod 3)` -/
theorem at_three (m : Nat) (hm : m % 3 ≠ 0) : S.J m 3 = if m % 3 = 1 then 1 else -1 := by
  have h3 : (3 : Nat) % 2 = 1 := rfl
  have hm' : (m : Int) = ((m % 3 : Nat) : Int) + ((m / 3 : Nat) : Int) * (3 : Nat) := by omega
  rw [hm', S.period _ _ _ h3]
  have : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases this with h | h <;> rw [h]
  · simpa using S.one h3
  · simpa using S.two 3 h3

/-- `(2^e u'/n) = (2/n)^e (u'/n)` -/
theorem two_pow_mul (e : Nat) (u : Int) {n : Nat} (hn : n % 2 = 1) :
    S.J (2 ^ e * u) n = S.J 2 n ^ e * S.J u n := by
  induction e with
  | zero => simp
  | succ e ih => rw [Int.pow_succ, show (2 : Int) ^ e * 2 * u = 2 * (2 ^ e * u) by grind, S.mul _ _ _ hn, ih,
      Int.pow_succ]; grind

/-- `(|u|/|d₀|)` by reciprocity, from `d₀ ≡ k w² (mod |u|)` with `d₀` of any sign -/
theorem of_residue_abs {u d₀ k w K : Int} (hu : u.natAbs % 2 = 1) (hd : d₀.natAbs % 2 = 1)
    (hc : Nat.Coprime u.natAbs d₀.natAbs) (hd₀ : d₀ = k * (w * w) + K * u.natAbs)
    (hw : Nat.Coprime w.natAbs u.natAbs) (hd0 : d₀ ≠ 0) :
    S.J u.natAbs d₀.natAbs =
      (if u.natAbs % 4 = 3 ∧ d₀.natAbs % 4 = 3 then -1 else 1) * (S.J (sgn d₀) u.natAbs * S.J k u.natAbs) := by
  have h := S.of_residue hu hd hc (ε := sgn d₀ * k) (t := w) (k := sgn d₀ * K)
    (by
      have : (d₀.natAbs : Int) = sgn d₀ * d₀ := by simp only [sgn]; split <;> omega
      rw [this, hd₀]; grind) hw
  rw [h, S.mul _ _ _ hu]

theorem coprime_three {m : Nat} (hm3 : m % 3 ≠ 0) : Nat.Coprime 3 m := by
  have g3 : Nat.gcd 3 m ∣ 3 := Nat.gcd_dvd_left _ _
  have gm : Nat.gcd 3 m ∣ m := Nat.gcd_dvd_right _ _
  have hle := Nat.le_of_dvd (by decide) g3
  have hpos : 0 < Nat.gcd 3 m := Nat.gcd_pos_of_pos_left _ (by decide)
  have : Nat.gcd 3 m = 1 ∨ Nat.gcd 3 m = 2 ∨ Nat.gcd 3 m = 3 := by omega
  rcases this with h | h | h
  · exact h
  · rw [h] at g3; exact absurd g3 (by decide)
  · rw [h] at gm; exact absurd (Nat.mod_eq_zero_of_dvd gm) hm3

/-- `(3/m) = (-1)^{(m-1)/2} (m/3)` -/
theorem three {m : Nat} (hm : m % 2 = 1) (hm3 : m % 3 ≠ 0) :
    S.J 3 m = (if m % 4 = 3 then -1 else 1) * (if m % 3 = 1 then 1 else -1) := by
  have hr := S.recip 3 _ rfl hm (coprime_three hm3)
  rw [show ((3 : Nat) : Int) = 3 from rfl, S.at_three _ hm3] at hr
  simp only [show (3 : Nat) % 4 = 3 from rfl, true_and] at hr
  have := S.sign 3 m hm (by simpa using coprime_three hm3)
  by_cases A : m % 4 = 3 <;> by_cases B : m % 3 = 1 <;>
    simp only [A, B, ↓reduceIte] at hr ⊢ <;> rcases this with h | h <;> rw [h] at hr ⊢ <;> omega

/-- `Coprime |u| |d|` from `d = k v² + K u` with `k = ±1` and `Coprime |u| |v|` -/
theorem coprime_of_lin {u v d : Int} (k K : Int) (hk : k * k = 1) (h : d = k * (v * v) + K * u)
    (huv : Nat.Coprime u.natAbs v.natAbs) : Nat.Coprime u.natAbs d.natAbs := by
  apply coprime_of (c := v.natAbs * v.natAbs) (Nat.Coprime.mul_right huv huv)
  intro g gu gd
  have h1 : (g : Int) ∣ u := Int.ofNat_dvd_left.mpr gu
  have h2 : (g : Int) ∣ d := Int.ofNat_dvd_left.mpr gd
  have : (g : Int) ∣ v * v := by
    have h3 : (g : Int) ∣ k * (d - K * u) := Int.dvd_mul_of_dvd_right (Int.dvd_sub h2 (Int.dvd_mul_of_dvd_right h1))
    rwa [show k * (d - K * u) = v * v by rw [h]; grind] at h3
  rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp this

/-- `of_residue_abs` with `d₀ ≡ k w² (mod u)` written as `d₀ = k w² + K u` -/
theorem of_residue_int {u d₀ k w K : Int} (hu : u.natAbs % 2 = 1) (hd : d₀.natAbs % 2 = 1)
    (hc : Nat.Coprime u.natAbs d₀.natAbs) (hd₀ : d₀ = k * (w * w) + K * u)
    (hw : Nat.Coprime w.natAbs u.natAbs) (hd0 : d₀ ≠ 0) :
    S.J u.natAbs d₀.natAbs =
      (if u.natAbs % 4 = 3 ∧ d₀.natAbs % 4 = 3 then -1 else 1) * (S.J (sgn d₀) u.natAbs * S.J k u.natAbs) :=
  S.of_residue_abs hu hd hc (K := K * sgn u) (by have := sgn_mul_natAbs u; rw [hd₀]; grind) hw hd0

end Jacobi

/-- Shimura's `(c/d)` for odd `d`: the Jacobi symbol at `|d|`, negated where `c < 0` and `d < 0` -/
def shimura (S : Jacobi) (c d : Int) : Int := S.J c d.natAbs * (if c < 0 ∧ d < 0 then -1 else 1)

end ThetaLaws.Congruent
