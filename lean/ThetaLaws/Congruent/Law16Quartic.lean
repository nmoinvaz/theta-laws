import ThetaLaws.Congruent.Law16
import ThetaLaws.Congruent.QSymModel
import ThetaLaws.Congruent.GIRing

/-!
# Law (16), Step 6: `(i/π_N)_4 = (i/π_n)_4 i^m` with the quartic symbol proved

Step 6 of the theta side of (16) reads `(i/π_N)_4 = (i/π_n)_4\, i^m` for `N = np` and `m = (p - 1)/4`, with
`(i/π)_4 = i^{(Nπ - 1)/4}`. `QSym.model` of `QSymModel.lean` proves `(i/π)_4 = i^{(p-1)/4}` for `π` of prime norm
`p ≡ 1 (mod 4)`. `law16_step6_quartic` multiplies two such symbols, of norms `n` and `p`, and shows that the product is
`i^{(np - 1)/4}`, by `law16_quartic_i`; so the symbol of the composite is `(i/π_n)_4 (i/π_p)_4 = (i/π_n)_4 i^m`.

See `docs/lean-2.md`, the section "Classical inputs in the congruence rows".
-/

namespace ThetaLaws.Congruent

open ThetaLaws.Congruences GI

theorem I_pow_add (a : Nat) : ∀ b : Nat, (I : GI) ^ (a + b) = I ^ a * I ^ b
  | 0 => by
    show I ^ a = I ^ a * 1
    rw [Lean.Grind.Semiring.mul_one]
  | b + 1 => by
    rw [← Nat.add_assoc, GI.pow_succ, I_pow_add a b, GI.pow_succ, Lean.Grind.Semiring.mul_assoc]

/-- **`(i/π_n)_4 (i/π_p)_4 = i^{(np - 1)/4}`** for primary primes of norms `n` and `p`, both `≡ 1 (mod 4)` -/
theorem law16_step6_quartic {πn πp : GI} {n p : Nat} (hn : IsPrime n) (hp : IsPrime p) (hnn : πn.norm = n)
    (hpn : πp.norm = p) (hn4 : n % 4 = 1) (hp4 : p % 4 = 1) :
    (QSym.model hn hnn hn4).χ I * (QSym.model hp hpn hp4).χ I = I ^ ((n * p - 1) / 4) := by
  have e1 : πn.norm.natAbs = n := by rw [hnn]; rfl
  have e2 : πp.norm.natAbs = p := by rw [hpn]; rfl
  rw [(QSym.model hn hnn hn4).unit_i, (QSym.model hp hpn hp4).unit_i, e1, e2, ← I_pow_add,
    I_pow ((n - 1) / 4 + (p - 1) / 4), I_pow ((n * p - 1) / 4), law16_quartic_i hn4 hp4]

end ThetaLaws.Congruent

#print axioms ThetaLaws.Congruent.I_pow_add
#print axioms ThetaLaws.Congruent.law16_step6_quartic
