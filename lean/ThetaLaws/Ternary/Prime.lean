/-!
# Primes, Euclid's lemma and the uniqueness of `p = a² + b²`

Core Lean has no primes, so `IsPrime` is defined here. Euclid's lemma comes from `Nat.Coprime`, and it gives the
classical proof that a prime is a sum of two squares in at most one way, up to order and signs.
-/

namespace ThetaLaws.Ternary

/-- `p` is prime -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem IsPrime.dvd_mul {p m n : Nat} (hp : IsPrime p) (h : p ∣ m * n) : p ∣ m ∨ p ∣ n := by
  by_cases hm : p ∣ m
  · exact Or.inl hm
  · right
    have hg : Nat.gcd p m = 1 := by
      rcases hp.2 _ (Nat.gcd_dvd_left p m) with h1 | h1
      · exact h1
      · exact absurd (h1 ▸ Nat.gcd_dvd_right p m) hm
    exact Nat.Coprime.dvd_of_dvd_mul_left hg h

theorem natCast_dvd_iff {p : Nat} {x : Int} : (p : Int) ∣ x ↔ p ∣ x.natAbs := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]

/-- Euclid's lemma over `ℤ` -/
theorem IsPrime.int_dvd_mul {p : Nat} {x y : Int} (hp : IsPrime p) (h : (p : Int) ∣ x * y) :
    (p : Int) ∣ x ∨ (p : Int) ∣ y := by
  rw [natCast_dvd_iff, Int.natAbs_mul] at h
  rcases hp.dvd_mul h with h | h
  · exact Or.inl (natCast_dvd_iff.2 h)
  · exact Or.inr (natCast_dvd_iff.2 h)

/-- a prime is not a square -/
theorem IsPrime.not_sq {p : Nat} (hp : IsPrime p) (x : Int) : x * x ≠ p := by
  intro h
  have e : x.natAbs * x.natAbs = p := by
    have := Int.natAbs_mul_self (a := x); omega
  rcases hp.2 x.natAbs ⟨x.natAbs, e.symm⟩ with h1 | h1
  · rw [h1] at e; have := hp.1; omega
  · rw [h1] at e
    have : p * p = p * 1 := by omega
    have := Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) this
    have := hp.1; omega

theorem sq_eq_sq {x y : Int} (hx : 0 < x) (hy : 0 < y) (h : x * x = y * y) : x = y := by
  have : (x - y) * (x + y) = 0 := by grind
  rcases Int.mul_eq_zero.1 this with h | h <;> omega

theorem mul_self_le {x y : Int} (h : x * x ≤ y * y) (hy : 0 ≤ y) : x ≤ y := by
  rcases Int.lt_or_le y x with hc | hc
  · have := Int.mul_self_lt_mul_self hy hc; omega
  · exact hc

theorem sq_nonneg' (x : Int) : 0 ≤ x * x := by rw [← Int.natAbs_mul_self]; exact Int.natCast_nonneg _

/-- If `p` divides `s` with `0 < s` and `s² ≤ p²`, then `s = p`. -/
theorem eq_of_dvd_of_sq_le {p s : Int} (hp : 0 < p) (hs : 0 < s) (hd : p ∣ s) (h : s * s ≤ p * p) : s = p := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 0 < k := by
    rcases (by omega : k ≤ 0 ∨ 0 < k) with hk | hk
    · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ p) hk; omega
    · exact hk
  have := mul_self_le h (by omega)
  have h2 : p * k ≤ p * 1 := by omega
  have := Int.le_of_mul_le_mul_left h2 hp
  have : k = 1 := by omega
  subst this; omega

/-- **Uniqueness of `p = a² + b²`** with `a` odd, `b` even and `a, b > 0`. From
`(ac + bd)(ad + bc) = p(ab + cd)`, `p` divides one factor; with `(ac + bd)² + (ad - bc)² = p²` that factor is
`p`, and then `(a, b) = (c, d)` or `(a, b) = (d, c)`; the second is ruled out by parity. -/
theorem two_squares_unique {p : Nat} (hp : IsPrime p) {a b c d : Int} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (ha2 : a % 2 = 1) (hd2 : d % 2 = 0) (h1 : a * a + b * b = p) (h2 : c * c + d * d = p) :
    a = c ∧ b = d := by
  have hp0 : (0 : Int) < p := by have := hp.1; omega
  have key : (a * c + b * d) * (a * d + b * c) = (p : Int) * (a * b + c * d) := by
    have : (a * c + b * d) * (a * d + b * c) = (a * a + b * b) * (c * d) + (c * c + d * d) * (a * b) := by grind
    rw [this, h1, h2]; grind
  have s1 : (a * c + b * d) * (a * c + b * d) + (a * d - b * c) * (a * d - b * c) = (p : Int) * p := by
    have : (a * c + b * d) * (a * c + b * d) + (a * d - b * c) * (a * d - b * c) =
      (a * a + b * b) * (c * c + d * d) := by grind
    rw [this, h1, h2]
  have s2 : (a * d + b * c) * (a * d + b * c) + (a * c - b * d) * (a * c - b * d) = (p : Int) * p := by
    have : (a * d + b * c) * (a * d + b * c) + (a * c - b * d) * (a * c - b * d) =
      (a * a + b * b) * (c * c + d * d) := by grind
    rw [this, h1, h2]
  have pos1 : 0 < a * c + b * d := by
    have := Int.mul_pos ha hc; have := Int.mul_pos hb hd; omega
  have pos2 : 0 < a * d + b * c := by
    have := Int.mul_pos ha hd; have := Int.mul_pos hb hc; omega
  have sq1 := sq_nonneg' (a * d - b * c)
  have sq2 := sq_nonneg' (a * c - b * d)
  rcases hp.int_dvd_mul ⟨_, key⟩ with h | h
  · have e := eq_of_dvd_of_sq_le hp0 pos1 h (by omega)
    have z : (a * d - b * c) * (a * d - b * c) = 0 := by rw [e] at s1; omega
    have z' : a * d = b * c := by rcases Int.mul_eq_zero.1 z with z | z <;> omega
    have : a * a * p = c * c * p := by
      have : a * a * (c * c + d * d) = c * c * (a * a + b * b) := by
        have : a * a * (d * d) = (a * d) * (a * d) := by grind
        rw [Int.mul_add, this, z']; grind
      rw [h1, h2] at this; exact this
    have hac := sq_eq_sq ha hc (Int.eq_of_mul_eq_mul_right (by omega) this)
    subst hac
    exact ⟨rfl, sq_eq_sq hb hd (by omega)⟩
  · have e := eq_of_dvd_of_sq_le hp0 pos2 h (by omega)
    have z : (a * c - b * d) * (a * c - b * d) = 0 := by rw [e] at s2; omega
    have z' : a * c = b * d := by rcases Int.mul_eq_zero.1 z with z | z <;> omega
    have : a * a * p = d * d * p := by
      have : a * a * (c * c + d * d) = d * d * (a * a + b * b) := by
        have : a * a * (c * c) = (a * c) * (a * c) := by grind
        rw [Int.mul_add, this, z']; grind
      rw [h1, h2] at this; exact this
    have had := sq_eq_sq ha hd (Int.eq_of_mul_eq_mul_right (by omega) this)
    omega

end ThetaLaws.Ternary
