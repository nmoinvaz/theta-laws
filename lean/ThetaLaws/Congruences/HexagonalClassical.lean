import ThetaLaws.Congruences.Hexagonal
import ThetaLaws.Congruences.Wilson
import ThetaLaws.Congruent.Reciprocity

/-!
# (46): the classical inputs of `Hexagonal.lean` proved

`law46_sq1`, `law46_sq2`, `lambda1_sq` and `law46_of_48_29_42` take Ireland and Rosen's Euler criteria as the
hypotheses `irelandRosen_euler2 : p ∣ 4^m - (2/p)` and `irelandRosen_euler3_reciprocity : p ∣ 3^{2m} - (p/3)`, for
a prime `p = 4m + 1`. This file proves both from `leg_euler`, `leg_two` and `leg_recip`
(`ThetaLaws.Congruent.Legendre`, `Reciprocity`), and applies the four theorems without them:

* `euler2`: `p ∣ 4^m - leg2 p`;
* `euler3`: `p ∣ 3^{2m} - leg3 p`, with `(3/p) = (p/3)` from reciprocity;
* `wilson_root`: `r = (2m)!` has `p ∣ r² + 1` (Wilson's theorem, `ThetaLaws.Congruences.wilson_half`), the root the
  theorems take as `hr`.

See the section `Classical inputs` of `docs/lean.md`.
-/

namespace ThetaLaws.Congruences.Hexagonal

open ThetaLaws.Congruent ThetaLaws.Congruences.TheoremC Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

theorem isPrime_three' : IsPrime 3 :=
  ⟨by decide, fun g hg => by
    have := Nat.le_of_dvd (by decide) hg
    rcases (by omega : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3) with h | h | h | h <;> subst h <;> first | omega | simp_all | (exfalso; revert hg; decide)⟩

theorem leg_two_three : leg 2 3 = -1 := by
  apply leg_unique isPrime_three' (by decide) (by decide)
  decide

/-- `(3/p) = (p/3)` for a prime `p ≡ 1 (mod 4)` -/
theorem leg_three_eq {p : Nat} (hp : IsPrime p) (h4 : p % 4 = 1) : leg 3 p = leg3 p := by
  have hodd : p % 2 = 1 := by omega
  have hp3 : p ≠ 3 := by omega
  have hr := leg_recip hp isPrime_three' hodd (by decide) hp3
  have e2 : ¬ (p % 4 = 3) := by omega
  simp only [e2, false_and, ↓reduceIte] at hr
  have hmod : leg (p : Int) 3 = leg3 p := by
    have h3 : (p : Int) % 3 = 1 ∨ (p : Int) % 3 = 2 := by
      have : ¬ (3 ∣ p) := fun hd => by
        rcases hp.2 3 hd with h | h <;> omega
      omega
    rcases h3 with h | h
    · have e : (p : Int) = 1 + ((p : Int) / 3) * ((3 : Nat) : Int) := by push_cast; omega
      calc leg (p : Int) 3 = leg (1 + ((p : Int) / 3) * ((3 : Nat) : Int)) 3 := congrArg (fun x => leg x 3) e
        _ = leg 1 3 := leg_period isPrime_three' (by decide) 1 _
        _ = 1 := leg_one isPrime_three' (by decide)
        _ = leg3 p := by unfold leg3; simp [h]
    · have e : (p : Int) = 2 + ((p : Int) / 3) * ((3 : Nat) : Int) := by push_cast; omega
      calc leg (p : Int) 3 = leg (2 + ((p : Int) / 3) * ((3 : Nat) : Int)) 3 := congrArg (fun x => leg x 3) e
        _ = leg 2 3 := leg_period isPrime_three' (by decide) 2 _
        _ = -1 := leg_two_three
        _ = leg3 p := by unfold leg3; simp [h]
  rw [hmod] at hr
  have hs : leg3 p = 1 ∨ leg3 p = -1 := leg3_cases (three_ne_dvd (by have := hp.two_le; omega) hp)
  have h1 : leg ((3 : Nat) : Int) p = leg 3 p := rfl
  rw [h1] at hr
  rcases hs with h | h <;> rw [h] at hr ⊢ <;> omega

/-- `p ∣ 4^m - (2/p)` for `p = 4m + 1` -/
theorem euler2 {p : Nat} (hp : IsPrime p) {m : Nat} (hpm : p = 4 * m + 1) : (p : Int) ∣ 4 ^ m - leg2 p := by
  have hodd : p % 2 = 1 := by omega
  have h := leg_euler hp hodd 2
  rw [leg_two hp hodd] at h
  have e : (p - 1) / 2 = 2 * m := by omega
  rw [e, Int.pow_mul] at h
  exact h

/-- `p ∣ 3^{2m} - (p/3)` for `p = 4m + 1` -/
theorem euler3 {p : Nat} (hp : IsPrime p) {m : Nat} (hpm : p = 4 * m + 1) :
    (p : Int) ∣ 3 ^ (2 * m) - leg3 p := by
  have hodd : p % 2 = 1 := by omega
  have h := leg_euler hp hodd 3
  rw [leg_three_eq hp (by omega)] at h
  have e : (p - 1) / 2 = 2 * m := by omega
  rw [e] at h
  exact h

/-- `((p-1)/2)!² + 1 ≡ 0 (mod p)` for `p = 4m + 1` -/
theorem wilson_root {p : Nat} (hp : IsPrime p) {m : Nat} (hpm : p = 4 * m + 1) :
    (p : Int) ∣ ((fac (2 * m) : Nat) : Int) ^ 2 + 1 := by
  have hodd : p % 2 = 1 := by omega
  have h := wilson_half hp hodd
  have e : (p - 1) / 2 = 2 * m := by omega
  rw [e] at h
  have e2 : (-1 : Int) ^ (2 * m) = 1 := by
    rw [Int.pow_mul]
    have : (-1 : Int) ^ 2 = 1 := by decide
    rw [this, Int.one_pow]
  rw [e2, Int.natCast_mul] at h
  have e3 : ((fac (2 * m) : Nat) : Int) ^ 2 = ((fac (2 * m) : Nat) : Int) * ((fac (2 * m) : Nat) : Int) := by
    rw [Int.pow_succ, Int.pow_one]
  rw [e3]
  exact h

theorem law46_sq1_classical {R : Type} [Field R] [IsCharP R 0] {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) (S : Reals R p)
    (m : Nat) (hpm : p = 4 * m + 1) (I J v : Int) (Lpsi : R)
    (law39 : CongP p (X S (2 * m + 1) S.r3 Lpsi) (((I : R) - J) ^ 2 / (3 ^ m * (4 * (3 - (leg3 p : R))))))
    (rodriguezVillegasZagier_42 : X S (2 * m + 1) S.r3 Lpsi = (v : R) ^ 2 / (2 * 4 ^ m)) :
    (p : Int) ∣ (I - J) ^ 2 - 2 * (3 - leg3 p) * leg2 p * 3 ^ m * v ^ 2 :=
  law46_sq1 hp hp5 S m hpm I J v Lpsi law39 rodriguezVillegasZagier_42 (euler2 hp hpm)

theorem law46_sq2_classical {R : Type} [Field R] [IsCharP R 0] {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (S : Reals R p) (m : Nat) (hpm : p = 4 * m + 1) (I2 J2 s : Int) (Lpsi : R)
    (law39 : CongP p (X S (2 * m + 1) (S.r2 * S.r3) Lpsi)
      (((I2 : R) - J2) ^ 2 / (3 ^ m * (4 * (3 - (leg3 (2 * p) : R))))))
    (rodriguezVillegasZagier_42 : X S (2 * m + 1) (S.r2 * S.r3) Lpsi = (s : R) ^ 2 / 4 ^ m) :
    (p : Int) ∣ (I2 - J2) ^ 2 - 4 * (3 + leg3 p) * leg2 p * 3 ^ m * s ^ 2 :=
  law46_sq2 hp hp5 S m hpm I2 J2 s Lpsi law39 rodriguezVillegasZagier_42 (euler2 hp hpm)

theorem lambda1_sq_classical {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) (m : Nat) (hpm : p = 4 * m + 1) (r : Int)
    (hr : (p : Int) ∣ r ^ 2 + 1) (i : Fin 4) (hi : (p : Int) ∣ leg2 p * 3 ^ m - caseValue r i) :
    (p : Int) ∣ lambda1 r i ^ 2 - 2 * (3 - leg3 p) * leg2 p * 3 ^ m :=
  lambda1_sq hp hp5 m hpm r hr i hi (euler3 hp hpm)

/-- (46), the first two lines squared, with `r = (2m)!` and without the two Euler criteria -/
theorem law46_classical {R : Type} [Field R] [IsCharP R 0] {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (S : Reals R p) (m : Nat) (hpm : p = 4 * m + 1)
    (I J I2 J2 v s Δ : Int) (hΔ : Δ * Δ = 1) (i : Fin 4)
    (Lpsi4 Lpsi8 Lmp Lm2p c4 c8 : R)
    (birch_maninDrinfeld_period4 : PUnit p c4) (birch_maninDrinfeld_period8 : PUnit p c8)
    (hidaTilouine_betinaHsieh_48_m4 :
      CongP p (V S (2 * m + 1) (c4 * (S.om / S.r3)) Lpsi4) (S.rp * Lmp / (c4 * (S.om / S.r3))))
    (hidaTilouine_betinaHsieh_48_m8 : CongP p (V S (2 * m + 1) (c8 * (S.om / (S.r2 * S.r3))) Lpsi8)
      (S.rp * Lm2p / (c8 * (S.om / (S.r2 * S.r3)))))
    (waldspurger_purkait_29_mp : Lmp = S.r3 * S.pi * S.th * S.th / (2 * S.sq) * ((I : R) - J) ^ 2 /
      ((3 - (leg3 p : R)) * S.rp))
    (waldspurger_purkait_29_m2p : Lm2p = S.r3 * S.pi * S.th * S.th / (2 * S.sq) * ((I2 : R) - J2) ^ 2 /
      ((3 - (leg3 (2 * p) : R)) * (S.r2 * S.rp)))
    (rodriguezVillegasZagier_42_m4 : X S (2 * m + 1) S.r3 Lpsi4 = (v : R) ^ 2 / (2 * 4 ^ m))
    (rodriguezVillegasZagier_42_m8 : X S (2 * m + 1) (S.r2 * S.r3) Lpsi8 = (s : R) ^ 2 / 4 ^ m)
    (hi : (p : Int) ∣ leg2 p * 3 ^ m - caseValue (fac (2 * m) : Nat) i) :
    (p : Int) ∣ (I - J) ^ 2 - (leg2 p * Δ * lambda1 (fac (2 * m) : Nat) i * v) ^ 2 ∧
    (p : Int) ∣ (I2 - J2) ^ 2 - (leg3 p * Δ * ((3 + leg3 p) / 2 * lambda1 (fac (2 * m) : Nat) i) * s) ^ 2 :=
  law46_of_48_29_42 hp hp5 S m hpm I J I2 J2 v s _ Δ hΔ i Lpsi4 Lpsi8 Lmp Lm2p c4 c8 birch_maninDrinfeld_period4
    birch_maninDrinfeld_period8 hidaTilouine_betinaHsieh_48_m4 hidaTilouine_betinaHsieh_48_m8
    waldspurger_purkait_29_mp waldspurger_purkait_29_m2p rodriguezVillegasZagier_42_m4
    rodriguezVillegasZagier_42_m8 (euler2 hp hpm) (euler3 hp hpm) (by simpa using wilson_root hp hpm) hi

end ThetaLaws.Congruences.Hexagonal

#print axioms ThetaLaws.Congruences.Hexagonal.isPrime_three'
#print axioms ThetaLaws.Congruences.Hexagonal.leg_two_three
#print axioms ThetaLaws.Congruences.Hexagonal.leg_three_eq
#print axioms ThetaLaws.Congruences.Hexagonal.euler2
#print axioms ThetaLaws.Congruences.Hexagonal.euler3
#print axioms ThetaLaws.Congruences.Hexagonal.wilson_root
#print axioms ThetaLaws.Congruences.Hexagonal.law46_sq1_classical
#print axioms ThetaLaws.Congruences.Hexagonal.law46_sq2_classical
#print axioms ThetaLaws.Congruences.Hexagonal.lambda1_sq_classical
#print axioms ThetaLaws.Congruences.Hexagonal.law46_classical
