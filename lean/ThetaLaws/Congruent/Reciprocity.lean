import ThetaLaws.Congruent.Gauss
import ThetaLaws.Congruent.Lattice

/-!
# The supplement at 2 and quadratic reciprocity for two odd primes

* `leg_two`: `(2/p) = 1` iff `p ≡ ±1 (mod 8)`, from Gauss's lemma (`leg_gauss`) with `a = 2`: for
  `x ≤ (p-1)/2` the residue of `2x` is `2x`, so `μ = (p-1)/2 - (p-1)/4`.
* `leg_recip`: `(q/p)(p/q) = (-1)^{(p-1)(q-1)/4}` for distinct odd primes. Eisenstein's form of Gauss's lemma
  (`leg_eisenstein`) writes each symbol as `(-1)^E`, and the lattice count (`lattice_count`) gives
  `E + E' = (p-1)(q-1)/4`.

The proof uses Gauss's lemma with Eisenstein's lattice count, which needs no permutation sign or Gauss sum.
See the section `The Jacobi symbol` of `docs/lean.md`.
-/

namespace ThetaLaws.Congruent

open ThetaLaws.Congruences

/-- the number of `x ∈ [1, n]` with `t < x` is `n - t` -/
theorem lsum_gt_count (t n : Nat) :
    lsum ((List.range' 1 n).map (fun x => if t < x then 1 else 0)) = n - t := by
  have h1 := lsum_le_count t n
  have h2 : lsum ((List.range' 1 n).map (fun x => (if x ≤ t then 1 else 0) + (if t < x then 1 else 0))) = n := by
    rw [lsum_map_congr (g := fun _ => 1), lsum_map_const, List.length_range']
    · simp
    · intro x _
      by_cases h : x ≤ t
      · simp [h, Nat.not_lt.2 h]
      · simp [h, Nat.lt_of_not_le h]
  rw [lsum_map_add, h1] at h2
  omega

theorem not_dvd_of_prime_ne {p q : Nat} (hq : IsPrime q) (hp2 : 2 ≤ p) (hpq : p ≠ q) : ¬ p ∣ q := by
  intro h
  rcases hq.2 p h with h | h <;> omega

/-- **The supplement at 2**: `(2/p) = 1` iff `p ≡ ±1 (mod 8)` -/
theorem leg_two {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    leg 2 p = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
  have hp3 := three_le hp hodd
  have hnd : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have h := leg_gauss hp hodd hnd
  have hmu : gMu 2 p = (p - 1) / 2 - (p - 1) / 2 / 2 := by
    unfold gMu
    rw [lsum_map_congr (g := fun x => if (p - 1) / 2 / 2 < x then 1 else 0), lsum_gt_count]
    intro x hx
    rw [List.mem_range'_1] at hx
    unfold gUp
    rw [Nat.mod_eq_of_lt (by omega)]
    by_cases c : (p - 1) / 2 / 2 < x
    · simp [c, show (p - 1) / 2 < 2 * x by omega]
    · simp [c, show ¬ (p - 1) / 2 < 2 * x by omega]
  rw [hmu, neg_one_pow] at h
  have e : ((2 : Nat) : Int) = 2 := rfl
  rw [e] at h
  rw [h]
  by_cases c : p % 8 = 1 ∨ p % 8 = 7
  · simp only [c, ↓reduceIte]
    split <;> omega
  · simp only [c, ↓reduceIte]
    split <;> omega

/-- **Quadratic reciprocity for two distinct odd primes**: `(q/p)(p/q) = (-1)^{(p-1)(q-1)/4}` -/
theorem leg_recip {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hpo : p % 2 = 1) (hqo : q % 2 = 1)
    (hpq : p ≠ q) :
    leg (q : Int) p * leg (p : Int) q = if p % 4 = 3 ∧ q % 4 = 3 then -1 else 1 := by
  have hp3 := three_le hp hpo
  have hq3 := three_le hq hqo
  have h1 := leg_eisenstein hp hpo hqo (not_dvd_of_prime_ne hq hp.two_le hpq)
  have h2 := leg_eisenstein hq hqo hpo (not_dvd_of_prime_ne hp hq.two_le (Ne.symm hpq))
  have hl := lattice_count hp hq hpo hqo hpq
  rw [h1, h2, ← Int.pow_add, hl, neg_one_pow, Nat.mul_mod]
  have : (p - 1) / 2 % 2 = if p % 4 = 3 then 1 else 0 := by split <;> omega
  have : (q - 1) / 2 % 2 = if q % 4 = 3 then 1 else 0 := by split <;> omega
  by_cases a : p % 4 = 3 <;> by_cases b : q % 4 = 3 <;> simp_all

end ThetaLaws.Congruent

#print axioms ThetaLaws.Congruent.lsum_gt_count
#print axioms ThetaLaws.Congruent.not_dvd_of_prime_ne
#print axioms ThetaLaws.Congruent.leg_two
#print axioms ThetaLaws.Congruent.leg_recip
