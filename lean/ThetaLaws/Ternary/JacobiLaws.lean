import ThetaLaws.Congruent.JacobiModel
import ThetaLaws.Ternary.Biquadratic

/-!
# Jacobi reciprocity and the second supplement for `Law26Hyp`

`Law26Hyp` of `ThetaLaws.Ternary.Biquadratic` collects four cited theorems. Two of them follow from the model of
the Jacobi symbol in `ThetaLaws.Congruent.JacobiModel`:

* `jacobiReciprocity`: `JacobiReciprocity`, from `(n/p) = (p/n)` for `p ≡ 1 (mod 4)`, `p ≡ h² (mod n)` and
  `(h²/n) = 1`, then Euler's criterion for the prime `p`;
* `secondSupplement`: `SecondSupplement`, from Euler's criterion and `leg_two`;
* `eulerCriterion_leg`: `EulerCriterion` again, with the Legendre symbol as the sign.

`BiquadraticReciprocity` stays a hypothesis of `Law26Hyp`; its case `λ = -3` with `π` of prime norm, the only case the theorems
use, is proved in `BiquadraticNeg3.lean`. See the section `The Jacobi symbol` of `docs/lean.md`.
-/

namespace ThetaLaws.Ternary

open ThetaLaws.Congruent

theorem coprime_of_dvd_sub_sq {p n : Nat} {h : Int} (hdvd : (n : Int) ∣ (p : Int) - h * h)
    (hg : Nat.gcd h.natAbs n = 1) : Nat.Coprime n p := by
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.gcd n p := ⟨_, rfl⟩
  have h1 : g ∣ n := hgdef ▸ Nat.gcd_dvd_left n p
  have h2 : g ∣ p := hgdef ▸ Nat.gcd_dvd_right n p
  have h3 : (g : Int) ∣ (p : Int) - h * h := Int.dvd_trans (Int.ofNat_dvd.2 h1) hdvd
  have h4 : (g : Int) ∣ h * h := by
    have := Int.dvd_sub (Int.ofNat_dvd.2 h2) h3
    rwa [show (p : Int) - ((p : Int) - h * h) = h * h by omega] at this
  have h5 : g ∣ h.natAbs * h.natAbs := by
    rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.1 h4
  have h6 : Nat.Coprime g h.natAbs := by
    have : Nat.Coprime h.natAbs n := hg
    exact (this.symm).coprime_dvd_left h1
  show Nat.gcd n p = 1
  rw [← hgdef]
  exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.mul_right h6 h6) h5

/-- **Jacobi reciprocity** (`JacobiReciprocity`) from the model of the Jacobi symbol -/
theorem jacobiReciprocity : JacobiReciprocity := by
  intro p n h hp hp4 hn hdvd hg
  have hp' : Congruences.IsPrime p := hp
  have hpo : p % 2 = 1 := by omega
  have hc := coprime_of_dvd_sub_sq hdvd hg
  have hr := jac_recip hn hpo hc
  have hr' : jac (n : Int) p * jac (p : Int) n = 1 := by rw [hr]; simp [hp4]
  obtain ⟨k, hk⟩ := hdvd
  have hpn : jac (p : Int) n = 1 := by
    have e : (p : Int) = h * h + k * n := by grind
    rw [e, jac_period hn, jac_mul_left hn]
    rcases jac_sign hn h hg with h1 | h1 <;> rw [h1] <;> rfl
  rw [hpn, Int.mul_one] at hr'
  have := jac_euler hp' hpo (n : Int)
  rwa [hr'] at this

/-- **The second supplement** (`SecondSupplement`) from the model of the Legendre symbol -/
theorem secondSupplement : SecondSupplement := by
  intro p hp hpo
  have hp' : Congruences.IsPrime p := hp
  have := leg_euler hp' hpo 2
  rwa [leg_two hp' hpo] at this

/-- **Euler's criterion** (`EulerCriterion`), with the Legendre symbol as the sign -/
theorem eulerCriterion_leg : EulerCriterion := by
  intro p x hp hpo hx
  have hp' : Congruences.IsPrime p := hp
  refine ⟨leg x p, ?_, leg_euler hp' hpo x⟩
  exact (leg_sq_cases hx).elim Or.inl Or.inr

end ThetaLaws.Ternary

#print axioms ThetaLaws.Ternary.coprime_of_dvd_sub_sq
#print axioms ThetaLaws.Ternary.jacobiReciprocity
#print axioms ThetaLaws.Ternary.secondSupplement
#print axioms ThetaLaws.Ternary.eulerCriterion_leg
