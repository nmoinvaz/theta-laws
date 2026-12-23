import ThetaLaws.Congruences.RootInertDef

/-!
# (131) and (136) at the inert fields: the control

`law131_control` of `RootInert.lean`, by kernel evaluation, at the five fields.
-/

namespace ThetaLaws.Congruences.RootInert

/-- The control: without `(-1)^{[d ∣ N(D)]}` the identity holds at 288 of the 1,152 cases, as in `local.py`. -/
theorem law131_control :
    [F11, F19, F43, F67, F163].map Inert.control1 = [288, 288, 288, 288, 288] := by decide +kernel

end ThetaLaws.Congruences.RootInert

#print axioms ThetaLaws.Congruences.RootInert.law131_control
