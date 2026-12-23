import ThetaLaws.Congruent.Law7
import ThetaLaws.Congruent.WSymModel

/-!
# Law (7), the sign of `Q_n` for two primes, with the symbols proved

`sign_two` of `Law7.lean` takes the Jacobi symbol `S : Jacobi` and the quadratic symbol `χ = (·/π_p)₂` as a function
with its multiplicativity and its value `(a/p)` on rational `a`.

* `sign_two_model`: `sign_two` at `Jacobi.model`;
* `sign_two_wsym`: `sign_two` at `Jacobi.model` and the quadratic symbol `WSym.model` of a prime `π_p` of prime norm
  `p ≡ 1 (mod 4)`, so that neither symbol is a hypothesis.

See `docs/lean-2.md`, the section "Classical inputs in the congruence rows".
-/

set_option linter.defProp false

namespace ThetaLaws.Congruent

open ThetaLaws.Congruences GW

/-- **The sign of `Q_n`, two primes,** at `Jacobi.model` -/
def sign_two_model := @sign_two Jacobi.model

/-- **The sign of `Q_n`, two primes,** with `(π̄_q/π_p)₂` the symbol of `WSym.model` and `(p/q)` the Jacobi symbol -/
theorem sign_two_wsym {πp πq : GW} (hπp : IsPrime πp.norm.natAbs) (h4 : πp.norm % 4 = 1) {q : Nat} {s : Int}
    (hq : q % 2 = 1) (hpq : Nat.Coprime πp.norm.natAbs q) (hπ : πq.norm = q) (hs : s = 1 ∨ s = -1) :
    (WSym.model πp hπp h4).χ (conj πq) *
        ((if πp.norm.natAbs % 4 = 3 ∧ q % 4 = 3 then -1 else 1) * Jacobi.model.J πp.norm.natAbs q *
          (WSym.model πp hπp h4).χ (ofInt s * πq)) =
      if s = 1 ∨ πp.norm.natAbs % 4 = 1 then 1 else -1 :=
  sign_two Jacobi.model _ (WSym.model πp hπp h4).mul (WSym.model πp hπp h4).rat (WSym.model πp hπp h4).odd hq hpq
    hπ hs

end ThetaLaws.Congruent

#print axioms ThetaLaws.Congruent.sign_two_model
#print axioms ThetaLaws.Congruent.sign_two_wsym
