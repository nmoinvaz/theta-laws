import ThetaLaws.Congruent.Law16
import ThetaLaws.Congruent.Reciprocity

/-!
# Law (16), Step 6: Euler's criterion and the second supplement proved

`law16_constants` takes `heuler : p ∣ ε - (1 + r)^{2m}` for `ε = ((1 + r)/p)` and `h2 : p ∣ 2^{2m} - (-1)^m`, which
are Euler's criterion and the second supplement at `p = 4m + 1`. This file proves both for the Legendre symbol
`leg` of `Legendre.lean` and `Reciprocity.lean`, and applies `law16_constants`:

* `two_pow_quarter`: `p ∣ 2^{2m} - (-1)^m` for a prime `p = 4m + 1`;
* `law16_constants_leg`: with `ε = (1 + r)/p` and `p ∣ r² + 1`, `p ∣ 2^m ((-1)^m ε) - r^m`.

See the section `Classical inputs` of `docs/lean.md`.
-/

namespace ThetaLaws.Congruent

open ThetaLaws.Congruences

/-- the second supplement at `p = 4m + 1`: `2^{2m} ≡ (-1)^m` -/
theorem two_pow_quarter {p m : Nat} (hp : IsPrime p) (hpm : p = 4 * m + 1) :
    (p : Int) ∣ (2 : Int) ^ (2 * m) - (-1) ^ m := by
  have hodd : p % 2 = 1 := by omega
  have h := leg_euler hp hodd 2
  rw [leg_two hp hodd] at h
  have e : (p - 1) / 2 = 2 * m := by omega
  rw [e] at h
  have hv : (if p % 8 = 1 ∨ p % 8 = 7 then (1 : Int) else -1) = (-1) ^ m := by
    rw [neg_one_pow]
    by_cases h8 : m % 2 = 0
    · have : p % 8 = 1 := by omega
      simp [this, h8]
    · have : ¬ (p % 8 = 1 ∨ p % 8 = 7) := by omega
      simp [this, h8]
  rwa [hv] at h

/-- **Law (16), Step 6, the constants,** with `ε = (1 + r)/p` and no hypothesis on `ε` -/
theorem law16_constants_leg {p m : Nat} (hp : IsPrime p) (hpm : p = 4 * m + 1) {r : Int}
    (hr : (p : Int) ∣ r * r + 1) :
    (p : Int) ∣ 2 ^ m * ((-1) ^ m * leg (1 + r) p) - r ^ m := by
  have hodd : p % 2 = 1 := by omega
  have hE := leg_euler hp hodd (1 + r)
  have e : (p - 1) / 2 = 2 * m := by omega
  rw [e] at hE
  have hE' : (p : Int) ∣ leg (1 + r) p - (1 + r) ^ (2 * m) := by
    have := Int.dvd_neg.2 hE
    rwa [show -((1 + r) ^ (2 * m) - leg (1 + r) p) = leg (1 + r) p - (1 + r) ^ (2 * m) by omega] at this
  exact law16_constants hr hE' (two_pow_quarter hp hpm)

end ThetaLaws.Congruent

#print axioms ThetaLaws.Congruent.two_pow_quarter
#print axioms ThetaLaws.Congruent.law16_constants_leg
