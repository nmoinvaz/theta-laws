import ThetaLaws.Congruent.JacobiModel
import ThetaLaws.Sqrt7.Law186

/-!
# Law (186) with the Jacobi symbol proved

Each theorem here is a theorem of `Law186` that takes `(S : Jacobi)`, at `Jacobi.model`
(`ThetaLaws.Congruent.JacobiModel`). See the section `The Jacobi symbol` of `docs/lean.md`.

The statements are the types of the cited theorems at the model, so each is a `def` of that proof.
-/

set_option linter.defProp false

namespace ThetaLaws.Sqrt7

open ThetaLaws.Congruent ThetaLaws.Sqrt2

/-- **The residues mod 7**: `(a/7) = 1` at `a ≡ 1, 2, 4`, with the Jacobi symbol proved -/
def qr7_model := @qr7 Congruent.Jacobi.model

/-- **`(7/a) = χ₋₄(a)`**, with the Jacobi symbol proved -/
def seven_sym_model := @seven_sym Congruent.Jacobi.model

/-- **Law (186), the symbol**, with the Jacobi symbol proved -/
def law186_symbol_model := @law186_symbol Congruent.Jacobi.model


end ThetaLaws.Sqrt7

#print axioms ThetaLaws.Sqrt7.qr7_model
#print axioms ThetaLaws.Sqrt7.seven_sym_model
#print axioms ThetaLaws.Sqrt7.law186_symbol_model
