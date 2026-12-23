import ThetaLaws.Congruences.Prime
import ThetaLaws.Congruent.Jacobi

/-!
# The Legendre symbol

For an odd prime `p` the symbol `(a/p)` is defined by Euler's criterion: `0` if `p ∣ a`, `1` if
`a^((p-1)/2) ≡ 1 (mod p)`, and `-1` otherwise. This file proves from Fermat's little theorem
(`ThetaLaws.Congruences.fermat_int_unit`) that

* `leg_euler`: `(a/p) ≡ a^((p-1)/2) (mod p)`, Euler's criterion;
* `leg_unique`: a value in `{-1, 0, 1}` congruent to `a^((p-1)/2)` is `(a/p)`;
* `leg_mul`, `leg_period`: multiplicative in `a` and periodic mod `p`;
* `leg_neg_one`: `(-1/p) = 1` iff `p ≡ 1 (mod 4)`.

Gauss's lemma is in `ThetaLaws.Congruent.Gauss`, reciprocity in `ThetaLaws.Congruent.Reciprocity`, and the
Jacobi symbol built from these in `ThetaLaws.Congruent.JacobiModel`; see the section `The Jacobi symbol` of
`docs/lean.md`.
-/

namespace ThetaLaws.Congruent

open ThetaLaws.Congruences

/-- the Legendre symbol `(a/p)` by Euler's criterion, for `p` an odd prime -/
def leg (a : Int) (p : Nat) : Int :=
  if a % p = 0 then 0 else if a ^ ((p - 1) / 2) % p = 1 then 1 else -1

theorem leg_cases (a : Int) (p : Nat) : leg a p = 0 ∨ leg a p = 1 ∨ leg a p = -1 := by
  unfold leg; split
  · simp
  · split <;> simp

theorem leg_zero_iff (a : Int) (p : Nat) : leg a p = 0 ↔ a % p = 0 := by
  unfold leg; split
  · simp_all
  · split <;> simp_all

theorem leg_sq_cases {a : Int} {p : Nat} (h : ¬ (p : Int) ∣ a) : leg a p = 1 ∨ leg a p = -1 := by
  have : a % p ≠ 0 := fun h0 => h (Int.dvd_of_emod_eq_zero h0)
  unfold leg; simp only [this, ↓reduceIte]; split <;> simp

theorem pow_sub_pow_dvd (x y : Int) : ∀ k : Nat, (x - y) ∣ x ^ k - y ^ k
  | 0 => ⟨0, by simp⟩
  | k + 1 => by
    have e : x ^ (k + 1) - y ^ (k + 1) = x * (x ^ k - y ^ k) + y ^ k * (x - y) := by
      rw [Int.pow_succ, Int.pow_succ]; grind
    rw [e]
    exact Int.dvd_add (Int.dvd_trans (pow_sub_pow_dvd x y k) (Int.dvd_mul_left x _)) (Int.dvd_mul_left _ _)

theorem three_le {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) : 3 ≤ p := by
  have := hp.two_le; omega

/-- **Euler's criterion**: `(a/p) ≡ a^((p-1)/2) (mod p)` -/
theorem leg_euler {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (a : Int) :
    (p : Int) ∣ a ^ ((p - 1) / 2) - leg a p := by
  have hp3 := three_le hp hodd
  by_cases h0 : a % p = 0
  · have hd : (p : Int) ∣ a := Int.dvd_of_emod_eq_zero h0
    have : leg a p = 0 := (leg_zero_iff a p).2 h0
    rw [this, Int.sub_zero]
    obtain ⟨k, hk⟩ : ∃ k, (p - 1) / 2 = k + 1 := ⟨(p - 1) / 2 - 1, by omega⟩
    rw [hk, Int.pow_succ]
    exact Int.dvd_mul_of_dvd_right hd
  · have hnd : ¬ (p : Int) ∣ a := fun h => h0 (Int.emod_eq_zero_of_dvd h)
    have hf := fermat_int_unit hp hnd
    have hk : (p - 1) / 2 + (p - 1) / 2 = p - 1 := by omega
    have e : a ^ (p - 1) - 1 = (a ^ ((p - 1) / 2) - 1) * (a ^ ((p - 1) / 2) + 1) := by
      rw [← hk, Int.pow_add]; grind
    rw [e] at hf
    unfold leg
    simp only [h0, ↓reduceIte]
    split
    · rename_i h1
      have := Int.mul_ediv_add_emod (a ^ ((p - 1) / 2)) p
      exact ⟨a ^ ((p - 1) / 2) / p, by grind⟩
    · rename_i h1
      rcases hp.int_dvd_mul hf with h | h
      · exfalso
        obtain ⟨c, hc⟩ := h
        have : a ^ ((p - 1) / 2) = 1 + p * c := by grind
        rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)] at h1
        exact h1 rfl
      · simpa using h

theorem leg_unique {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) {a v : Int} (hv : v = 0 ∨ v = 1 ∨ v = -1)
    (h : (p : Int) ∣ a ^ ((p - 1) / 2) - v) : leg a p = v := by
  have hp3 := three_le hp hodd
  have h1 := Int.dvd_sub h (leg_euler hp hodd a)
  have h2 : (p : Int) ∣ leg a p - v := by
    have e : a ^ ((p - 1) / 2) - v - (a ^ ((p - 1) / 2) - leg a p) = leg a p - v := by grind
    rw [← e]; exact h1
  have h3 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h2 (by
    rcases leg_cases a p with h | h | h <;> rcases hv with hv | hv | hv <;> rw [h, hv] <;> simp <;> omega)
  omega

theorem leg_mul {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (a b : Int) :
    leg (a * b) p = leg a p * leg b p := by
  apply leg_unique hp hodd
  · rcases leg_cases a p with h | h | h <;> rcases leg_cases b p with h' | h' | h' <;> rw [h, h'] <;> simp
  · rw [Int.mul_pow]
    have e : a ^ ((p - 1) / 2) * b ^ ((p - 1) / 2) - leg a p * leg b p =
        a ^ ((p - 1) / 2) * (b ^ ((p - 1) / 2) - leg b p) + leg b p * (a ^ ((p - 1) / 2) - leg a p) := by grind
    rw [e]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right (leg_euler hp hodd b))
      (Int.dvd_mul_of_dvd_right (leg_euler hp hodd a))

theorem leg_period {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (a k : Int) : leg (a + k * p) p = leg a p := by
  apply leg_unique hp hodd (leg_cases a p)
  have h1 := pow_sub_pow_dvd (a + k * p) a ((p - 1) / 2)
  have h2 : (p : Int) ∣ a + k * p - a := ⟨k, by grind⟩
  have h3 := Int.dvd_trans h2 h1
  have := Int.dvd_add h3 (leg_euler hp hodd a)
  rwa [show (a + k * p) ^ ((p - 1) / 2) - a ^ ((p - 1) / 2) + (a ^ ((p - 1) / 2) - leg a p) =
    (a + k * p) ^ ((p - 1) / 2) - leg a p by grind] at this

theorem leg_one {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) : leg 1 p = 1 := by
  apply leg_unique hp hodd (Or.inr (Or.inl rfl))
  rw [Int.one_pow, Int.sub_self]; exact Int.dvd_zero _

/-- `(-1/p) = 1` iff `p ≡ 1 (mod 4)` -/
theorem leg_neg_one {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    leg (-1) p = if p % 4 = 1 then 1 else -1 := by
  have hk := neg_one_pow ((p - 1) / 2)
  apply leg_unique hp hodd
  · split <;> simp
  · rw [hk]
    have : ((p - 1) / 2 % 2 = 0) ↔ p % 4 = 1 := by omega
    by_cases h : p % 4 = 1
    · simp [h, this.2 h]
    · simp [h, show ¬ ((p - 1) / 2 % 2 = 0) by omega]

end ThetaLaws.Congruent

#print axioms ThetaLaws.Congruent.leg_cases
#print axioms ThetaLaws.Congruent.leg_zero_iff
#print axioms ThetaLaws.Congruent.leg_sq_cases
#print axioms ThetaLaws.Congruent.pow_sub_pow_dvd
#print axioms ThetaLaws.Congruent.three_le
#print axioms ThetaLaws.Congruent.leg_euler
#print axioms ThetaLaws.Congruent.leg_unique
#print axioms ThetaLaws.Congruent.leg_mul
#print axioms ThetaLaws.Congruent.leg_period
#print axioms ThetaLaws.Congruent.leg_one
#print axioms ThetaLaws.Congruent.leg_neg_one
