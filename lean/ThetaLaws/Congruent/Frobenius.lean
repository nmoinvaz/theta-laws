import ThetaLaws.Congruent.RSum
import ThetaLaws.Congruences.Prime

/-!
# `(a + b)^q ≡ a^q + b^q (mod q)` in a commutative ring

For a prime `q` and elements `a`, `b` of a `Lean.Grind.CommRing`, `add_pow_prime` gives `r` with
`(a + b)^q = a^q + b^q + q r`, and `frobq` gives the same for `(Σ_{x<n} F x)^q`. The proof is the binomial theorem
(`binom_thm`, with Pascal's coefficients `bn`) and `q ∣ bn q k` for `0 < k < q`, from `k · bn q k = q · bn (q-1) (k-1)`
(`bn_absorb`). See `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruent.Frobenius

open Lean.Grind ThetaLaws.Congruent.RSum ThetaLaws.Congruences

/-- Pascal's triangle -/
def bn : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => bn n k + bn n (k + 1)

theorem bn_zero (n : Nat) : bn n 0 = 1 := by cases n <;> rfl

theorem bn_succ (n k : Nat) : bn (n + 1) (k + 1) = bn n k + bn n (k + 1) := rfl

theorem bn_gt : ∀ n k, n < k → bn n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [bn_succ, bn_gt n k (by omega), bn_gt n (k + 1) (by omega)]
  | _, 0, h => by omega

theorem bn_self : ∀ n, bn n n = 1
  | 0 => rfl
  | n + 1 => by rw [bn_succ, bn_self n, bn_gt n (n + 1) (by omega)]

theorem bn_absorb : ∀ n k, (k + 1) * bn (n + 1) (k + 1) = (n + 1) * bn n k
  | 0, 0 => by decide
  | 0, k + 1 => by rw [bn_gt 1 (k + 2) (by omega), bn_gt 0 (k + 1) (by omega)]; rfl
  | n + 1, 0 => by
    have h := bn_absorb n 0
    rw [bn_zero] at h
    rw [bn_succ (n + 1) 0, bn_zero (n + 1)]
    grind
  | n + 1, k + 1 => by
    have h1 := bn_absorb n k
    have h2 := bn_absorb n (k + 1)
    have hB := bn_succ n k
    rw [bn_succ (n + 1) (k + 1)]
    grind

theorem prime_dvd_bn {q : Nat} (hq : IsPrime q) {k : Nat} (h1 : 1 ≤ k) (h2 : k < q) : q ∣ bn q k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by have := hq.two_le; omega⟩
  have h := bn_absorb n j
  have hd : (n + 1) ∣ (j + 1) * bn (n + 1) (j + 1) := ⟨bn n j, h⟩
  rcases hq.dvd_mul hd with h' | h'
  · have := Nat.le_of_dvd (by omega) h'; omega
  · exact h'

section

variable {R : Type} [CommRing R]

local instance instNatCastFr : NatCast R := Semiring.natCast

theorem rsum_shift' (F : Nat → R) (n : Nat) : rsum F (n + 1) = F 0 + rsum (fun j => F (j + 1)) n := by
  induction n with
  | zero => rw [rsum_succ, rsum_zero, rsum_zero]; grind
  | succ n ih => rw [rsum_succ, ih, rsum_succ]; grind

/-- the term `C(n, k) a^k b^{n-k}` -/
def term (a b : R) (n k : Nat) : R := (bn n k : R) * (a ^ k * b ^ (n - k))

theorem term_succ (a b : R) (n k : Nat) :
    term a b (n + 1) (k + 1) = term a b n k * a + (bn n (k + 1) : R) * (a ^ (k + 1) * b ^ (n - k)) := by
  unfold term
  rw [bn_succ, Nat.add_sub_add_right, Semiring.natCast_add]
  simp only [Semiring.pow_succ]
  grind

theorem binom_thm (a b : R) : ∀ n, (a + b) ^ n = rsum (fun k => term a b n k) (n + 1)
  | 0 => by
    simp only [rsum_succ, rsum_zero, term, bn_zero, Semiring.pow_zero]
    grind
  | n + 1 => by
    have ih := binom_thm a b n
    rw [Semiring.pow_succ, ih, rsum_shift' (fun k => term a b (n + 1) k) (n + 1)]
    simp only [term_succ]
    rw [rsum_add, rsum_mul_right]
    have hb : term a b (n + 1) 0 + rsum (fun k => (bn n (k + 1) : R) * (a ^ (k + 1) * b ^ (n - k))) (n + 1) =
        rsum (fun k => term a b n k) (n + 1) * b := by
      have e1 := rsum_shift' (fun k => term a b n k * b) n
      have e2 := rsum_succ (fun k => (bn n (k + 1) : R) * (a ^ (k + 1) * b ^ (n - k))) n
      rw [← rsum_mul_right, e1, e2]
      have hU : (bn n (n + 1) : R) * (a ^ (n + 1) * b ^ (n - n)) = 0 := by
        rw [bn_gt n (n + 1) (by omega)]
        have : ((0 : Nat) : R) = 0 := Semiring.natCast_zero
        rw [this]; grind
      have hT : term a b (n + 1) 0 = term a b n 0 * b := by
        unfold term
        rw [bn_zero, bn_zero]
        simp only [Nat.sub_zero, Semiring.pow_succ, Semiring.pow_zero, Semiring.natCast_one]
        grind
      have hmid : rsum (fun k => (bn n (k + 1) : R) * (a ^ (k + 1) * b ^ (n - k))) n =
          rsum (fun k => term a b n (k + 1) * b) n := by
        apply rsum_congr; intro k hk
        unfold term
        have e : n - k = (n - (k + 1)) + 1 := by omega
        rw [e, Semiring.pow_succ]
        grind
      rw [hU, hT, hmid]
      grind
    grind

theorem add_pow_prime {q : Nat} (hq : IsPrime q) (a b : R) : ∃ r : R, (a + b) ^ q = a ^ q + b ^ q + (q : R) * r := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by have := hq.two_le; omega⟩
  have h := binom_thm a b (n + 1)
  rw [rsum_shift', rsum_succ] at h
  have hT0 : term a b (n + 1) 0 = b ^ (n + 1) := by
    unfold term; rw [bn_zero, Nat.sub_zero]; simp only [Semiring.natCast_one, Semiring.pow_zero]; grind
  have hTn : term a b (n + 1) (n + 1) = a ^ (n + 1) := by
    unfold term; rw [bn_self, Nat.sub_self]; simp only [Semiring.natCast_one, Semiring.pow_zero]; grind
  have hdiv : ∀ j, j < n → (bn (n + 1) (j + 1) : R) * (a ^ (j + 1) * b ^ (n + 1 - (j + 1))) =
      ((n + 1 : Nat) : R) * ((bn (n + 1) (j + 1) / (n + 1) : Nat) : R) * (a ^ (j + 1) * b ^ (n + 1 - (j + 1))) := by
    intro j hj
    have hd := prime_dvd_bn hq (k := j + 1) (by omega) (by omega)
    rw [← Semiring.natCast_mul, Nat.mul_div_cancel' hd]
  refine ⟨rsum (fun j => ((bn (n + 1) (j + 1) / (n + 1) : Nat) : R) * (a ^ (j + 1) * b ^ (n + 1 - (j + 1)))) n, ?_⟩
  rw [← rsum_mul_left]
  have hs : rsum (fun j => term a b (n + 1) (j + 1)) n =
      rsum (fun j => ((n + 1 : Nat) : R) * (((bn (n + 1) (j + 1) / (n + 1) : Nat) : R) *
        (a ^ (j + 1) * b ^ (n + 1 - (j + 1))))) n := by
    apply rsum_congr; intro j hj
    unfold term
    rw [hdiv j hj]
    grind
  rw [hs, hT0, hTn] at h
  rw [h]
  grind

theorem frobq {q : Nat} (hq : IsPrime q) (F : Nat → R) (n : Nat) :
    ∃ r : R, (rsum F n) ^ q = rsum (fun x => F x ^ q) n + (q : R) * r := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [rsum_zero, rsum_zero]
    obtain ⟨k, hk⟩ : ∃ k, q = k + 1 := ⟨q - 1, by have := hq.two_le; omega⟩
    rw [hk]
    simp only [Semiring.pow_succ]
    grind
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨r', hr'⟩ := add_pow_prime hq (rsum F n) (F n)
    refine ⟨r + r', ?_⟩
    rw [rsum_succ, rsum_succ, hr', hr]
    grind

end

end ThetaLaws.Congruent.Frobenius

#print axioms ThetaLaws.Congruent.Frobenius.bn
#print axioms ThetaLaws.Congruent.Frobenius.bn_zero
#print axioms ThetaLaws.Congruent.Frobenius.bn_succ
#print axioms ThetaLaws.Congruent.Frobenius.bn_gt
#print axioms ThetaLaws.Congruent.Frobenius.bn_self
#print axioms ThetaLaws.Congruent.Frobenius.bn_absorb
#print axioms ThetaLaws.Congruent.Frobenius.prime_dvd_bn
#print axioms ThetaLaws.Congruent.Frobenius.rsum_shift'
#print axioms ThetaLaws.Congruent.Frobenius.term
#print axioms ThetaLaws.Congruent.Frobenius.term_succ
#print axioms ThetaLaws.Congruent.Frobenius.binom_thm
#print axioms ThetaLaws.Congruent.Frobenius.add_pow_prime
#print axioms ThetaLaws.Congruent.Frobenius.frobq
