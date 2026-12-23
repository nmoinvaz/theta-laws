import ThetaLaws.Congruent.Reciprocity

/-!
# Law (256): the Euler symbol of Step 7 is the Legendre symbol

`Inert256.lean` writes the class of `-n` at `q` with the Euler symbol `a^{(q-1)/2} mod q` (`euler q a`, in `Nat`) and
reads `euler q a = 1` as "`a` is a square mod `q`". This file proves both readings against `leg` of `Legendre.lean`,
without importing `Inert256.lean`:

* `euler_eq_one_iff`: for `q ∤ a`, `euler q a = 1` exactly when `leg a q = 1`;
* `euler_of_sq`: if `a ≡ s²` and `q ∤ a`, then `euler q a = 1`, so `leg` and `euler` agree on squares.

The converse of `euler_of_sq`, that `euler q a = 1` gives a root of `s² ≡ a`, is `euler_one_sq` of `Inert256Sq.lean`.

See `docs/lean-2.md`, the section "Classical inputs in the law tables".
-/

namespace ThetaLaws.Ternary.Inert256Euler

open ThetaLaws.Congruences ThetaLaws.Congruent

/-- the Euler symbol of `Inert256.lean` -/
def euler (q a : Nat) : Nat := a ^ ((q - 1) / 2) % q

theorem euler_eq_one_iff {q a : Nat} (ha : ¬ q ∣ a) : euler q a = 1 ↔ leg (a : Int) q = 1 := by
  have h0 : (a : Int) % (q : Int) ≠ 0 := fun h => ha (Int.natCast_dvd_natCast.1 (Int.dvd_of_emod_eq_zero h))
  have e : ((a ^ ((q - 1) / 2) % q : Nat) : Int) = (a : Int) ^ ((q - 1) / 2) % (q : Int) := by
    rw [Int.natCast_emod, Int.natCast_pow]
  unfold euler leg
  simp only [h0, ↓reduceIte]
  constructor
  · intro h
    have : (a : Int) ^ ((q - 1) / 2) % (q : Int) = 1 := by rw [← e, h]; rfl
    simp only [this, ↓reduceIte]
  · intro h
    by_cases hc : (a : Int) ^ ((q - 1) / 2) % (q : Int) = 1
    · rw [← e] at hc; exact_mod_cast hc
    · simp only [hc, ↓reduceIte] at h; omega

theorem euler_of_sq {q a : Nat} (hq : IsPrime q) (hodd : q % 2 = 1) (ha : ¬ q ∣ a) {s : Int}
    (hs : (q : Int) ∣ s * s - a) : euler q a = 1 := by
  rw [euler_eq_one_iff ha]
  have hsa : leg (a : Int) q = leg (s * s) q := by
    have := leg_period hq hodd (s * s) (-(hs.choose))
    have e : (s * s : Int) + -hs.choose * q = a := by have := hs.choose_spec; grind
    rwa [e] at this
  have hs0 : ¬ (q : Int) ∣ s := by
    intro h
    exact ha (Int.natCast_dvd_natCast.1 (by
      have := Int.dvd_sub (Int.dvd_trans h (Int.dvd_mul_right s s)) hs
      rwa [show s * s - (s * s - (a : Int)) = a by omega] at this))
  rw [hsa, leg_mul hq hodd]
  rcases leg_sq_cases hs0 with h | h <;> rw [h] <;> rfl

end ThetaLaws.Ternary.Inert256Euler

#print axioms ThetaLaws.Ternary.Inert256Euler.euler_eq_one_iff
#print axioms ThetaLaws.Ternary.Inert256Euler.euler_of_sq
