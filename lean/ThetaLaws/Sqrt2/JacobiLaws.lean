import ThetaLaws.Congruent.JacobiModel
import ThetaLaws.Sqrt2.Law157
import ThetaLaws.Sqrt2.Law158
import ThetaLaws.Sqrt2.Law158Three
import ThetaLaws.Sqrt2.Law159
import ThetaLaws.Sqrt2.Law160
import ThetaLaws.Sqrt2.Law163
import ThetaLaws.Sqrt2.Law164

/-!
# The laws (157)–(160), (163) and (164) with the Jacobi symbol proved

Each theorem here is a theorem of `Law157`, `Law158`, `Law158Three`, `Law159`, `Law160`, `Law163` or `Law164` that takes
`(S : Jacobi)`, at `Jacobi.model` (`ThetaLaws.Congruent.JacobiModel`). The hypotheses left are the arithmetic ones of
the original statements. See the section `The Jacobi symbol` of `docs/lean.md`.

The statements are the types of the cited theorems at the model, so each is a `def` of that proof.
-/

set_option linter.defProp false

namespace ThetaLaws.Sqrt2

open ThetaLaws.Congruent

/-- **Law (157), the symbol at `Q`**, with the Jacobi symbol proved -/
def law157_q_symbol_model := @law157_q_symbol Congruent.Jacobi.model

/-- **Law (157), the even symbol**, with the Jacobi symbol proved -/
def law157_even_symbol_model := @law157_even_symbol Congruent.Jacobi.model

/-- **Law (157), the odd symbol**, with the Jacobi symbol proved -/
def law157_odd_symbol_model := @law157_odd_symbol Congruent.Jacobi.model

/-- **Law (157), the multiplier at `Q`**, with the Jacobi symbol proved -/
def law157_q_multiplier_model := @law157_q_multiplier Congruent.Jacobi.model

/-- **Law (157), the even multiplier**, with the Jacobi symbol proved -/
def law157_even_multiplier_model := @law157_even_multiplier Congruent.Jacobi.model

/-- **Law (157), the odd multiplier**, with the Jacobi symbol proved -/
def law157_odd_multiplier_model := @law157_odd_multiplier Congruent.Jacobi.model

/-- **Law (157), the multiplier of `θ₂`**, with the Jacobi symbol proved -/
def law157_theta2_multiplier_model := @law157_theta2_multiplier Congruent.Jacobi.model

/-- **Law (158), the symbol**, with the Jacobi symbol proved -/
def law158_symbol_model := @law158_symbol Congruent.Jacobi.model

/-- **Law (158), the phase**, with the Jacobi symbol proved -/
def law158_phase_model := @law158_phase Congruent.Jacobi.model

/-- **Law (158), the three-line phase**, with the Jacobi symbol proved -/
def law158_three_phase_model := @law158_three_phase Congruent.Jacobi.model

/-- **Law (159), the symbol**, with the Jacobi symbol proved -/
def law159_symbol_model := @law159_symbol Congruent.Jacobi.model

/-- **Law (159), the phase**, with the Jacobi symbol proved -/
def law159_phase_model := @law159_phase Congruent.Jacobi.model

/-- **Law (160), the symbol**, with the Jacobi symbol proved -/
def law160_symbol_model := @law160_symbol Congruent.Jacobi.model

/-- **Law (160), the sign `σ`**, with the Jacobi symbol proved -/
def law160_sigma_model := @law160_sigma Congruent.Jacobi.model

/-- **Law (163), the phase**, with the Jacobi symbol proved -/
def law163_phase_model := @law163_phase Congruent.Jacobi.model

/-- **Law (164), the phase**, with the Jacobi symbol proved -/
def law164_phase_model := @law164_phase Congruent.Jacobi.model

/-- **Law (164), the three-line phase**, with the Jacobi symbol proved -/
def law164_three_phase_model := @law164_three_phase Congruent.Jacobi.model


end ThetaLaws.Sqrt2

#print axioms ThetaLaws.Sqrt2.law157_q_symbol_model
#print axioms ThetaLaws.Sqrt2.law157_even_symbol_model
#print axioms ThetaLaws.Sqrt2.law157_odd_symbol_model
#print axioms ThetaLaws.Sqrt2.law157_q_multiplier_model
#print axioms ThetaLaws.Sqrt2.law157_even_multiplier_model
#print axioms ThetaLaws.Sqrt2.law157_odd_multiplier_model
#print axioms ThetaLaws.Sqrt2.law157_theta2_multiplier_model
#print axioms ThetaLaws.Sqrt2.law158_symbol_model
#print axioms ThetaLaws.Sqrt2.law158_phase_model
#print axioms ThetaLaws.Sqrt2.law158_three_phase_model
#print axioms ThetaLaws.Sqrt2.law159_symbol_model
#print axioms ThetaLaws.Sqrt2.law159_phase_model
#print axioms ThetaLaws.Sqrt2.law160_symbol_model
#print axioms ThetaLaws.Sqrt2.law160_sigma_model
#print axioms ThetaLaws.Sqrt2.law163_phase_model
#print axioms ThetaLaws.Sqrt2.law164_phase_model
#print axioms ThetaLaws.Sqrt2.law164_three_phase_model
