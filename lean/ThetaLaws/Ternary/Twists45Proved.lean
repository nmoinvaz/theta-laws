import ThetaLaws.Ternary.Twists45
import ThetaLaws.Ternary.JacobiLaws

/-!
# (45), Step 5: quadratic reciprocity at 7 and the second supplement proved

`step5` of `Twists45.lean` takes `Reciprocity7`, `(7/p) = -(p/7)` with Euler's criterion for 7 at a prime
`p ≡ 3 (mod 4)`, and `SecondSupplement`. Both follow from the Legendre symbol of `Legendre.lean` and the reciprocity of
`Reciprocity.lean`:

* `leg_seven`: `leg7 p` is the Legendre symbol `(p/7)` of `Legendre.lean` at every `p` prime to 7;
* `reciprocity7`: `Reciprocity7`, from `leg_recip` with `p ≡ 7 ≡ 3 (mod 4)` and `leg_euler`;
* `step5_proved`: `step5` with only `h48`, the congruence (48) at this `p`, left.

See `docs/lean-2.md`, the section "Classical inputs in the ternary rows".
-/

namespace ThetaLaws.Ternary

open ThetaLaws.Congruent ThetaLaws.Congruences

theorem isPrime_seven : IsPrime 7 :=
  ⟨by decide, fun g hg => by
    have := Nat.le_of_dvd (by decide) hg
    rcases (by omega : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7) with
      h | h | h | h | h | h | h | h <;> subst h <;> first | omega | simp_all | (exfalso; revert hg; decide)⟩

theorem leg_seven {p : Nat} (h : p % 7 ≠ 0) : leg (p : Int) 7 = leg7 p := by
  have hodd : 7 % 2 = 1 := by decide
  have e : (p : Int) = ((p % 7 : Nat) : Int) + ((p / 7 : Nat) : Int) * ((7 : Nat) : Int) := by omega
  rw [e, leg_period isPrime_seven hodd]
  have hr : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 3 ∨ p % 7 = 4 ∨ p % 7 = 5 ∨ p % 7 = 6 := by omega
  unfold leg7
  rcases hr with hr | hr | hr | hr | hr | hr <;> rw [hr] <;> decide

/-- **Quadratic reciprocity at 7** with Euler's criterion, as `Reciprocity7` takes it -/
theorem reciprocity7 : Reciprocity7 := by
  intro p hp h4 h7
  have hodd : p % 2 = 1 := by omega
  have hp7 : p % 7 ≠ 0 := prime_mod7 hp h7
  have hne : p ≠ 7 := h7
  have hr := leg_recip hp isPrime_seven hodd (by decide) hne
  have hcond : p % 4 = 3 ∧ 7 % 4 = 3 := ⟨h4, by decide⟩
  simp only [hcond, and_self, ↓reduceIte] at hr
  have e7 : ((7 : Nat) : Int) = 7 := rfl
  have hE := leg_euler hp hodd ((7 : Nat) : Int)
  have hs := leg_seven hp7
  rw [hs, e7] at hr
  rw [e7] at hE
  have hv : leg 7 p = -leg7 p := by
    rcases leg7_sign hp7 with h | h <;> rw [h] at hr ⊢ <;> omega
  rw [hv] at hE
  rwa [Int.sub_neg] at hE

/-- **Step 5 of (45)** with quadratic reciprocity at 7, Euler's criterion and the second supplement proved: only
(48) at this `p` is left -/
theorem step5_proved {p : Nat} (hp : IsPrime p) (h4 : p % 4 = 3) (h7 : p ≠ 7) {Z L : Int}
    (h48 : (p : Int) ∣ 7 ^ ((p - 3) / 4 + 1) * Z ^ 2 - 2 ^ (6 * ((p - 3) / 4) + 3) * L) :
    (p : Int) ∣ Z ^ 2 - leg7 p * (-7) ^ ((p - 3) / 4) * L :=
  step5 reciprocity7 secondSupplement hp h4 h7 h48

end ThetaLaws.Ternary

#print axioms ThetaLaws.Ternary.isPrime_seven
#print axioms ThetaLaws.Ternary.leg_seven
#print axioms ThetaLaws.Ternary.reciprocity7
#print axioms ThetaLaws.Ternary.step5_proved
