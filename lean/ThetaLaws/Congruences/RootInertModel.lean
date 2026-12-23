import ThetaLaws.Congruences.RootInertDef

/-!
# (131) and (136) at the inert fields: the models

`model_inert` of `RootInert.lean`, by kernel evaluation, at the five fields.
-/

namespace ThetaLaws.Congruences.RootInert

/-- `Symbol2` has a model at each of the five fields, the Gram form of `Inert.model`, so `law131_inert` is not
vacuous. -/
theorem model_inert : [F11, F19, F43, F67, F163].all Inert.modelOK = true := by decide +kernel

end ThetaLaws.Congruences.RootInert

#print axioms ThetaLaws.Congruences.RootInert.model_inert
