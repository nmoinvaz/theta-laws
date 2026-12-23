import ThetaLaws.Congruent.JacobiModel
import ThetaLaws.ClassOne.Law187

/-!
# Law (187) with the Jacobi symbol proved

Each theorem here is a theorem of `Law187` that takes `(S : Jacobi)`, at `Jacobi.model`
(`ThetaLaws.Congruent.JacobiModel`). See the section `The Jacobi symbol` of `docs/lean.md`.

The statements are the types of the cited theorems at the model, so each is a `def` of that proof.
-/

set_option linter.defProp false

namespace ThetaLaws.ClassOne

open ThetaLaws.Congruent ThetaLaws.Sqrt2

/-- **Reciprocity at `d ≡ 3 (mod 4)`**, with the Jacobi symbol proved -/
def d_sym_model := @d_sym Congruent.Jacobi.model

/-- **`(-d/N) = 1`**, with the Jacobi symbol proved -/
def neg_d_model := @neg_d Congruent.Jacobi.model

/-- **The symbol at `(x, y)`**, with the Jacobi symbol proved -/
def symbol_xy_model := @symbol_xy Congruent.Jacobi.model

/-- **Law (187), even**, with the Jacobi symbol proved -/
def law187_even_model := @law187_even Congruent.Jacobi.model

/-- **Law (187), odd**, with the Jacobi symbol proved -/
def law187_odd_model := @law187_odd Congruent.Jacobi.model


end ThetaLaws.ClassOne

#print axioms ThetaLaws.ClassOne.d_sym_model
#print axioms ThetaLaws.ClassOne.neg_d_model
#print axioms ThetaLaws.ClassOne.symbol_xy_model
#print axioms ThetaLaws.ClassOne.law187_even_model
#print axioms ThetaLaws.ClassOne.law187_odd_model
