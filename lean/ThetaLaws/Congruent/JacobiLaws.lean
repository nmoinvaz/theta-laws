import ThetaLaws.Congruent.JacobiModel
import ThetaLaws.Congruent.Law16
import ThetaLaws.Congruent.Law3
import ThetaLaws.Congruent.Law8
import ThetaLaws.Congruent.Law1112

/-!
# The laws of (2), (3), (8), (11), (12) and (16) with the Jacobi symbol proved

Each theorem here is a theorem of `Law2`, `Law3`, `Law8`, `Law16` or `Law1112` that takes `(S : Jacobi)`, at
`Jacobi.model` (`ThetaLaws.Congruent.JacobiModel`). The only hypotheses left are the arithmetic ones of the
original statement. `GSym`, `QSym` and `WSym` are not modeled here; they are in
`ThetaLaws.Congruent.SymbolModels`, `QSymModel` and `WSymModel`. See the section `The Jacobi symbol` of `docs/lean.md`.

The statements are the types of the cited theorems at the model, so each is a `def` of that proof.
-/

set_option linter.defProp false

namespace ThetaLaws.Congruent

/-- **Law (2), Shimura's symbol**, unconditionally -/
def law2_symbol_model := @law2_symbol Jacobi.model

/-- **Law (2), the multiplier**, unconditionally -/
def law2_multiplier_model := @law2_multiplier Jacobi.model

/-- **Law (3), even, Shimura's symbol**, unconditionally -/
def law3_even_symbol_model := @law3_even_symbol Jacobi.model

/-- **Law (3), even, the multiplier**, unconditionally -/
def law3_even_multiplier_model := @law3_even_multiplier Jacobi.model

/-- **Law (8), the multiplier**, unconditionally -/
def law8_multiplier_model := @law8_multiplier Jacobi.model

/-- **Law (8), the second line**, unconditionally -/
def law8_half_model := @law8_half Jacobi.model

/-- **Law (16), Step 3, `(d/n) = 1`**, unconditionally -/
def law16_dn_model := @law16_dn Jacobi.model

/-- the second supplement at `12 n + 1`, unconditionally -/
def second_supp_model := Law1112.second_supp Jacobi.model

/-- **Laws (11) and (12), `(t/p) = 1`**, unconditionally -/
def t_residue_model := Law1112.t_residue Jacobi.model

end ThetaLaws.Congruent

#print axioms ThetaLaws.Congruent.law2_symbol_model
#print axioms ThetaLaws.Congruent.law2_multiplier_model
#print axioms ThetaLaws.Congruent.law3_even_symbol_model
#print axioms ThetaLaws.Congruent.law3_even_multiplier_model
#print axioms ThetaLaws.Congruent.law8_multiplier_model
#print axioms ThetaLaws.Congruent.law8_half_model
#print axioms ThetaLaws.Congruent.law16_dn_model
#print axioms ThetaLaws.Congruent.second_supp_model
#print axioms ThetaLaws.Congruent.t_residue_model
