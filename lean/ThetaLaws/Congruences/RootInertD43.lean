import ThetaLaws.Congruences.RootInertDef

/-!
# (131) and (136) at `d = 43`: the data

`data_d43`, the coordinates, the Gram form and the classes of `RootInert.lean` at the field `F43`, by kernel
evaluation. `RootInertData.lean` joins the five fields into `data_inert`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruences.RootInert

theorem data_d43 : F43.coordOK && F43.gramOK && F43.unitsOK && F43.domOK = true := by decide +kernel

end ThetaLaws.Congruences.RootInert

#print axioms ThetaLaws.Congruences.RootInert.data_d43
