import ThetaLaws.Congruent.RSum
import ThetaLaws.Congruences.Prime
import ThetaLaws.Congruent.Legendre

/-!
# Power sums mod `p`

`Σ_{x<p} x^k ≡ 0 (mod p)` for `0 ≤ k ≤ p - 2` (`power_sum`), by falling factorials: `(j + 1) Σ_{x<n} x^{(j)} =
n^{(j+1)}` (`hockey`), `p ∣ p^{(j+1)}`, and every `x^k` is an integer combination of `x^{(j)}`, `j ≤ k`
(`monomial_ff`). Then `Σ_{x<p} x^a (1 - x)^b ≡ 0` for `a + b ≤ p - 2` (`beta_sum`), and a quadratic nonresidue
exists (`exists_nonresidue`).

The sums are `RSum.rsum` in `ℤ`.
-/

namespace ThetaLaws.Congruent

open ThetaLaws.Congruences Lean.Grind ThetaLaws.Congruent.RSum

/-- the falling factorial `x (x-1) ⋯ (x-j+1)` -/
def ff (x : Int) : Nat → Int
  | 0 => 1
  | j + 1 => ff x j * (x - j)

theorem ff_zero_succ (j : Nat) : ff 0 (j + 1) = 0 := by
  induction j with
  | zero => simp [ff]
  | succ j ih => rw [ff, ih]; simp

/-- `Δ x^{(j+1)} = (j+1) x^{(j)}` -/
theorem ff_diff (j : Nat) : ∀ n : Int, ff (n + 1) (j + 1) - ff n (j + 1) = ((j : Int) + 1) * ff n j := by
  induction j with
  | zero => intro n; simp [ff]; omega
  | succ j ih =>
    intro n
    have h := ih n
    have hB : ff n (j + 1) = ff n j * (n - j) := rfl
    have e1 : ff (n + 1) (j + 1 + 1) = ff (n + 1) (j + 1) * (n + 1 - ((j + 1 : Nat) : Int)) := rfl
    have e2 : ff n (j + 1 + 1) = ff n (j + 1) * (n - ((j + 1 : Nat) : Int)) := rfl
    rw [e1, e2]
    push_cast
    generalize ff (n + 1) (j + 1) = A at *
    generalize ff n (j + 1) = B at *
    generalize ff n j = D at *
    grind

/-- `(j + 1) Σ_{x<n} x^{(j)} = n^{(j+1)}` -/
theorem hockey (j n : Nat) : rsum (fun x => ((j : Int) + 1) * ff x j) n = ff n (j + 1) := by
  induction n with
  | zero => rw [rsum_zero]; exact (ff_zero_succ j).symm
  | succ n ih =>
    rw [rsum_succ, rsum_congr (g := fun x => ((j : Int) + 1) * ff x j) (fun _ _ => rfl), ih]
    have := ff_diff j n
    push_cast
    grind

theorem rsum_dvd {m : Int} {F : Nat → Int} {n : Nat} (h : ∀ j, j < n → m ∣ F j) : m ∣ rsum F n := by
  induction n with
  | zero => rw [rsum_zero]; exact Int.dvd_zero m
  | succ n ih => rw [rsum_succ]; exact Int.dvd_add (ih (fun j hj => h j (by omega))) (h n (by omega))

theorem rsum_shift (F : Nat → Int) (n : Nat) : rsum F (n + 1) = F 0 + rsum (fun j => F (j + 1)) n := by
  induction n with
  | zero => rw [rsum_succ, rsum_zero, rsum_zero]; grind
  | succ n ih => rw [rsum_succ, ih, rsum_succ (fun j => F (j + 1)) n]; grind

theorem p_dvd_ff {p : Nat} : ∀ j, (p : Int) ∣ ff p (j + 1)
  | 0 => ⟨1, by simp [ff]⟩
  | j + 1 => by
    rw [ff]
    exact Int.dvd_mul_of_dvd_left (p_dvd_ff j)

theorem ff_sum_dvd {p : Nat} (hp : IsPrime p) {j : Nat} (hj : j + 1 < p) :
    (p : Int) ∣ rsum (fun x => ff x j) p := by
  have h := hockey j p
  rw [rsum_mul_left] at h
  have hd : (p : Int) ∣ ((j : Int) + 1) * rsum (fun x => ff x j) p := by rw [h]; exact p_dvd_ff j
  rcases hp.int_dvd_mul hd with h1 | h1
  · exfalso
    have := Int.le_of_dvd (by omega) h1
    omega
  · exact h1

/-- every `x^k` is an integer combination of `x^{(0)}, …, x^{(k)}` -/
theorem monomial_ff (k : Nat) : ∃ c : Nat → Int, (∀ j, k < j → c j = 0) ∧
    ∀ x : Int, x ^ k = rsum (fun j => c j * ff x j) (k + 1) := by
  induction k with
  | zero =>
    refine ⟨fun j => if j = 0 then 1 else 0, fun j hj => by simp [show j ≠ 0 by omega], fun x => ?_⟩
    simp [rsum_succ, rsum_zero, ff]
  | succ k ih =>
    obtain ⟨c, hc0, hc⟩ := ih
    refine ⟨fun j => (if j = 0 then 0 else c (j - 1)) + j * c j, fun j hj => ?_, fun x => ?_⟩
    · have h1 : c j = 0 := hc0 j (by omega)
      have h2 : j ≠ 0 := by omega
      have h3 : c (j - 1) = 0 := hc0 (j - 1) (by omega)
      simp [h1, h2, h3]
    · rw [Int.pow_succ, hc x, ← rsum_mul_right]
      have h1 : rsum (fun j => ((if j = 0 then 0 else c (j - 1)) + (j : Int) * c j) * ff x j) (k + 1 + 1) =
          rsum (fun j => (if j = 0 then 0 else c (j - 1)) * ff x j) (k + 1 + 1) +
            rsum (fun j => (j : Int) * c j * ff x j) (k + 1 + 1) := by
        rw [← rsum_add]; apply rsum_congr; intro j _; grind
      rw [h1, rsum_shift (fun j => (if j = 0 then 0 else c (j - 1)) * ff x j) (k + 1),
        rsum_succ (fun j => (j : Int) * c j * ff x j) (k + 1)]
      have h2 : c (k + 1) = 0 := hc0 (k + 1) (by omega)
      rw [h2]
      have h3 : ∀ j, ¬ (j + 1 = 0) := fun j => by omega
      have e : (0 : Int) * ff x 0 + rsum (fun j => (if j + 1 = 0 then 0 else c (j + 1 - 1)) * ff x (j + 1)) (k + 1) +
          (rsum (fun j => (j : Int) * c j * ff x j) (k + 1) + ((k + 1 : Nat) : Int) * 0 * ff x (k + 1)) =
          rsum (fun j => c j * ff x (j + 1) + (j : Int) * c j * ff x j) (k + 1) := by
        rw [rsum_add]
        rw [rsum_congr (g := fun j => c j * ff x (j + 1)) (fun j _ => by simp [h3])]
        grind
      rw [show (if (0 : Nat) = 0 then (0 : Int) else c (0 - 1)) = 0 by simp, e]
      apply rsum_congr; intro j _
      have : ff x (j + 1) = ff x j * (x - j) := rfl
      rw [this]; grind

/-- `Σ_{x<p} x^k ≡ 0 (mod p)` for `k ≤ p - 2` -/
theorem power_sum {p : Nat} (hp : IsPrime p) {k : Nat} (hk : k + 2 ≤ p) :
    (p : Int) ∣ rsum (fun x => ((x : Nat) : Int) ^ k) p := by
  obtain ⟨c, _, hc⟩ := monomial_ff k
  rw [rsum_congr (g := fun x => rsum (fun j => c j * ff (x : Int) j) (k + 1)) (fun x _ => hc x)]
  rw [rsum_swap (fun x j => c j * ff (x : Int) j) p (k + 1)]
  apply rsum_dvd; intro j hj
  rw [rsum_mul_left]
  exact Int.dvd_mul_of_dvd_right (ff_sum_dvd hp (j := j) (by omega))

/-- `Σ_{x<p} x^a (1 - x)^b ≡ 0 (mod p)` for `a + b ≤ p - 2` -/
theorem beta_sum {p : Nat} (hp : IsPrime p) :
    ∀ b a : Nat, a + b + 2 ≤ p → (p : Int) ∣ rsum (fun x => ((x : Nat) : Int) ^ a * (1 - ((x : Nat) : Int)) ^ b) p
  | 0, a, h => by
    rw [rsum_congr (g := fun x => ((x : Nat) : Int) ^ a) (fun x _ => by simp)]
    exact power_sum hp (by omega)
  | b + 1, a, h => by
    have h1 := beta_sum hp b a (by omega)
    have h2 := beta_sum hp b (a + 1) (by omega)
    have := Int.dvd_sub h1 h2
    rw [← rsum_sub] at this
    rw [rsum_congr (g := fun x => ((x : Nat) : Int) ^ a * (1 - ((x : Nat) : Int)) ^ b -
        ((x : Nat) : Int) ^ (a + 1) * (1 - ((x : Nat) : Int)) ^ b) (fun x _ => by
      rw [Int.pow_succ (1 - ((x : Nat) : Int)) b, Int.pow_succ ((x : Nat) : Int) a]; grind)]
    exact this

theorem rsum_nonzero (n : Nat) : rsum (fun x => if x = 0 then (0 : Int) else 1) (n + 1) = n := by
  induction n with
  | zero => simp [rsum_succ, rsum_zero]
  | succ n ih => rw [rsum_succ, ih]; simp

/-- a quadratic nonresidue exists -/
theorem exists_nonresidue {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    ∃ a : Nat, 1 ≤ a ∧ a < p ∧ leg a p = -1 := by
  have hp3 := three_le hp hodd
  refine Classical.byContradiction fun hne => ?_
  have hall : ∀ x, x < p → (p : Int) ∣ ((x : Nat) : Int) ^ ((p - 1) / 2) - (if x = 0 then 0 else 1) := by
    intro x hx
    by_cases h0 : x = 0
    · subst h0
      obtain ⟨k, hk⟩ : ∃ k, (p - 1) / 2 = k + 1 := ⟨(p - 1) / 2 - 1, by omega⟩
      rw [hk, Int.pow_succ]; simp
    · simp only [h0, ↓reduceIte]
      have hnd : ¬ (p : Int) ∣ (x : Int) := fun hd => by
        have := Int.le_of_dvd (by omega) hd; omega
      have hl : leg (x : Int) p = 1 := by
        rcases leg_sq_cases hnd with h | h
        · exact h
        · exact absurd ⟨x, by omega, by omega, h⟩ hne
      have := leg_euler hp hodd x
      rw [hl] at this
      exact this
  have h1 := power_sum hp (k := (p - 1) / 2) (by omega)
  have h2 : (p : Int) ∣ rsum (fun x => ((x : Nat) : Int) ^ ((p - 1) / 2) - (if x = 0 then (0 : Int) else 1)) p :=
    rsum_dvd (fun x hx => hall x hx)
  rw [rsum_sub] at h2
  have h3 := Int.dvd_sub h1 h2
  rw [show rsum (fun x => ((x : Nat) : Int) ^ ((p - 1) / 2)) p - (rsum (fun x => ((x : Nat) : Int) ^ ((p - 1) / 2)) p -
      rsum (fun x => if x = 0 then (0 : Int) else 1) p) = rsum (fun x => if x = 0 then (0 : Int) else 1) p by grind] at h3
  have hs := rsum_nonzero (p - 1)
  rw [show p - 1 + 1 = p by omega] at hs
  rw [hs] at h3
  have h4 : (p : Int) ∣ 1 := by
    have := Int.dvd_sub (Int.dvd_refl (p : Int)) h3
    rwa [show (p : Int) - ((p - 1 : Nat) : Int) = 1 by omega] at this
  have := Int.le_of_dvd (by omega) h4
  omega

end ThetaLaws.Congruent

#print axioms ThetaLaws.Congruent.ff
#print axioms ThetaLaws.Congruent.ff_zero_succ
#print axioms ThetaLaws.Congruent.ff_diff
#print axioms ThetaLaws.Congruent.hockey
#print axioms ThetaLaws.Congruent.rsum_dvd
#print axioms ThetaLaws.Congruent.rsum_shift
#print axioms ThetaLaws.Congruent.p_dvd_ff
#print axioms ThetaLaws.Congruent.ff_sum_dvd
#print axioms ThetaLaws.Congruent.monomial_ff
#print axioms ThetaLaws.Congruent.power_sum
#print axioms ThetaLaws.Congruent.beta_sum
#print axioms ThetaLaws.Congruent.rsum_nonzero
#print axioms ThetaLaws.Congruent.exists_nonresidue
