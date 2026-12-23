import ThetaLaws.Congruent.Jacobi

namespace ThetaLaws.Congruent.Law1112

open Lean.Grind

instance instIntCastR {R : Type} [CommRing R] : IntCast R := Ring.intCast

instance instNatCastR {R : Type} [CommRing R] : NatCast R := Semiring.natCast

section Pow

variable {R : Type} [CommRing R]

theorem pw (a : R) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp [Semiring.pow_zero]
  | succ n ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]

theorem pk (a : R) (k n : Nat) : a ^ (k * n) = (a ^ n) ^ k := by rw [Nat.mul_comm]; exact pw a n k

theorem mpow (a b : R) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := CommSemiring.mul_pow a b n

theorem neg_one_pow_R (n : Nat) : (-1 : R) ^ n = if n % 2 = 0 then 1 else -1 := by
  induction n with
  | zero => simp [Semiring.pow_zero]
  | succ n ih =>
    rw [Semiring.pow_succ, ih]
    by_cases h : n % 2 = 0
    · have : (n + 1) % 2 ≠ 0 := by omega
      simp [h, this]; grind
    · have : (n + 1) % 2 = 0 := by omega
      simp [h, this]; grind

theorem one_pow_R (n : Nat) : (1 : R) ^ n = 1 := by
  induction n with
  | zero => simp [Semiring.pow_zero]
  | succ n ih => rw [Semiring.pow_succ, ih]; grind

end Pow


/-! ## The data at a prime `𝔓 ∣ q̄` -/

/-- the residue ring at `𝔓 ∣ q̄`, `p = 12 n + 1`: the images of `ι = i`, `β = ((p-1)/2)!`, `ω`, `√3` and of `R⁶`, with
`q* = s + tω` and `√-3 ↦ -b`, and the facts the proof uses -/
structure Base (R : Type) [CommRing R] where
  n : Nat
  s : Int
  t : Int
  b : Int
  iu : R
  be : R
  om : R
  sg : R
  Q : R
  j12 : Nat
  e3 : Nat
  s_odd : s % 2 = 1
  t_even : t % 2 = 0
  norm : s * s - s * t + t * t = 12 * (n : Int) + 1
  om_rel : om * om + om + 1 = 0
  hb : 2 * om + 1 = ((-b : Int) : R)
  hq : (s : R) + (t : R) * (om * om) = 0
  iu_sq : iu * iu = -1
  be_sq : be * be = -1
  sg_rel : iu * sg = 2 * om + 1
  hQ : (2 : R) ^ 10 * Q = -27 * iu
  hE12 : (-be * (om * om)) ^ j12 = (2 : R) ^ n
  hE3 : om ^ e3 = (2 : R) ^ (4 * n)
  fer2 : (2 : R) ^ (12 * n) = 1
  eu3 : (3 : R) ^ (6 * n) = 1
  ht6 : (t : R) ^ (6 * n) = 1

variable {R : Type} [CommRing R]

namespace Base

variable (B : Base R)

theorem om_cube : B.om * B.om * B.om = 1 := by have := B.om_rel; grind

theorem sg_sq : B.sg * B.sg = 3 := by
  have h1 := B.sg_rel
  have h2 := B.om_rel
  have h3 := B.iu_sq
  have : (B.iu * B.sg) * (B.iu * B.sg) = (2 * B.om + 1) * (2 * B.om + 1) := by rw [h1]
  grind

/-- `w = 2s - t = -t b` in `R` -/
theorem w_eq : (((2 * B.s - B.t : Int)) : R) = (B.t : R) * (((-B.b : Int)) : R) := by
  have h := B.hq
  have hb := B.hb
  have h2 := B.om_rel
  simp only [Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_ofNat]
  grind

end Base

end ThetaLaws.Congruent.Law1112
