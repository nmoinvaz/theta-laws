import ThetaLaws.Weights.PAdic
import ThetaLaws.Congruent.Reciprocity

/-!
# (48) and (49) at split `p`: Euler's criterion and the second supplement proved

`B_one_mod_four` and `B_three_mod_four` of `PAdic.lean` take, for the sign `B ≡ (-1/p)`, Euler's criterion for `c_p`
and for 2 as congruences `c_p^h ≡ lc`, `2^h ≡ l2` mod `b`, with `lc`, `l2` any elements, and the second supplement as
`(-1)^{(p-1)/4} = l2` or `l2 (-1)^{(p-3)/4} = -1`. Here `lc` and `l2` are the Legendre symbols `(c_p/p)` and `(2/p)`
of `Legendre.lean`, in a commutative ring where `b ∣ p`:

* `dv_of_int`: `p ∣ k` in `ℤ` gives `Dv b 1 k`;
* `B_one_mod_four_proved`, `B_three_mod_four_proved`: the sign with `lc = (c_p/p)`, `l2 = (2/p)`, and no hypothesis
  on either symbol; `c_p` is an integer prime to `p`.

See `docs/lean-2.md`, the section "Classical inputs in the weights rows".
-/

namespace ThetaLaws.Weights.PAdic

open Lean.Grind ThetaLaws.Weights ThetaLaws.Congruences ThetaLaws.Congruent

local instance instIntCastPC {α : Type} [CommRing α] : IntCast α := Ring.intCast

variable {α : Type} [CommRing α]

theorem dv_of_int {b : α} {p : Nat} (hpb : Dv b 1 ((p : Int) : α)) {k : Int} (hk : (p : Int) ∣ k) :
    Dv b 1 ((k : Int) : α) := by
  obtain ⟨m, hm⟩ := hk
  obtain ⟨y, hy⟩ := hpb
  refine ⟨y * (m : α), ?_⟩
  rw [hm, Ring.intCast_mul, hy, Semiring.pow_one]
  grind

theorem sym_sq {a : Int} (h : a = 1 ∨ a = -1) : ((a : Int) : α) * ((a : Int) : α) = 1 := by
  rcases h with rfl | rfl
  · rw [Ring.intCast_one]; grind
  · rw [Ring.intCast_neg, Ring.intCast_one]; grind

theorem euler_dv {b : α} {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hpb : Dv b 1 ((p : Int) : α)) (c : Int) :
    Dv b 1 ((c : α) ^ ((p - 1) / 2) - ((leg c p : Int) : α)) := by
  have h := dv_of_int hpb (leg_euler hp hodd c)
  rwa [Ring.intCast_sub, Ring.intCast_pow] at h

theorem two_euler_dv {b : α} {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hpb : Dv b 1 ((p : Int) : α)) :
    Dv b 1 ((2 : α) ^ ((p - 1) / 2) - ((leg 2 p : Int) : α)) := by
  have h := euler_dv hp hodd hpb 2
  rwa [Ring.intCast_ofNat] at h

theorem leg_two_sq {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) : leg 2 p = 1 ∨ leg 2 p = -1 := by
  rw [leg_two hp hodd]
  split <;> simp

/-- **The sign `B ≡ (-1/p) = 1` at `p ≡ 1 (mod 4)`**, with `lc = (c_p/p)` and `l2 = (2/p)` Legendre symbols -/
theorem B_one_mod_four_proved {b : α} (i h2 : α) (cp : Int) (p : Nat) (hp : IsPrime p) (hp4 : p % 4 = 1)
    (hi : i * i = -1) (h2inv : 2 * h2 = 1) (hpb : Dv b 1 ((p : Int) : α)) (hcp : ¬ (p : Int) ∣ cp) :
    Dv b 1 ((-i * (cp : α) * h2) ^ ((p - 1) / 2) * ((leg cp p : Int) : α) - 1) := by
  have hodd : p % 2 = 1 := by omega
  refine B_one_mod_four i (cp : α) ((leg cp p : Int) : α) ((leg 2 p : Int) : α) h2 p hp4 hi
    (sym_sq (leg_sq_cases hcp)) (sym_sq (leg_two_sq hp hodd)) h2inv (euler_dv hp hodd hpb cp)
    (two_euler_dv hp hodd hpb) ?_
  have e : leg 2 p = (-1) ^ ((p - 1) / 4) := by
    rw [leg_two hp hodd, neg_one_pow]
    by_cases h8 : ((p - 1) / 4) % 2 = 0
    · have : p % 8 = 1 := by omega
      simp [this, h8]
    · have : ¬ (p % 8 = 1 ∨ p % 8 = 7) := by omega
      simp [this, h8]
  rw [e, Ring.intCast_pow, Ring.intCast_neg, Ring.intCast_one]

/-- **The sign `B ≡ (-1/p) = -1` at `p ≡ 3 (mod 4)`**, with `lc = (c_p/p)` and `l2 = (2/p)` Legendre symbols -/
theorem B_three_mod_four_proved {b : α} (i h2 : α) (cp : Int) (p : Nat) (hp : IsPrime p) (hp4 : p % 4 = 3)
    (hi : i * i = -1) (h2inv : 2 * h2 = 1) (hpb : Dv b 1 ((p : Int) : α)) (hcp : ¬ (p : Int) ∣ cp) :
    Dv b 1 ((-i * (cp : α) * h2) ^ ((p - 1) / 2) * ((leg cp p : Int) : α) * i - (-1)) := by
  have hodd : p % 2 = 1 := by omega
  refine B_three_mod_four i (cp : α) ((leg cp p : Int) : α) ((leg 2 p : Int) : α) h2 p hp4 hi
    (sym_sq (leg_sq_cases hcp)) (sym_sq (leg_two_sq hp hodd)) h2inv (euler_dv hp hodd hpb cp)
    (two_euler_dv hp hodd hpb) ?_
  have e : leg 2 p * (-1) ^ ((p - 3) / 4) = -1 := by
    rw [leg_two hp hodd, neg_one_pow]
    by_cases h8 : ((p - 3) / 4) % 2 = 0
    · have : ¬ (p % 8 = 1 ∨ p % 8 = 7) := by omega
      simp [this, h8]
    · have : p % 8 = 7 := by omega
      simp [this, h8]
  have e' := congrArg (fun x : Int => (x : α)) e
  simp only [Ring.intCast_mul, Ring.intCast_pow, Ring.intCast_neg, Ring.intCast_one] at e'
  exact e'

end ThetaLaws.Weights.PAdic

#print axioms ThetaLaws.Weights.PAdic.dv_of_int
#print axioms ThetaLaws.Weights.PAdic.euler_dv
#print axioms ThetaLaws.Weights.PAdic.two_euler_dv
#print axioms ThetaLaws.Weights.PAdic.B_one_mod_four_proved
#print axioms ThetaLaws.Weights.PAdic.B_three_mod_four_proved
