import ThetaLaws.Congruences.RootInertDef

/-!
# (131) and (136) at `d = 163`: the data

`data_d163`, the coordinates, the Gram form and the classes of `RootInert.lean` at the field `F163`, by kernel
evaluation. `RootInertData.lean` joins the five fields into `data_inert`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruences.RootInert

theorem data_d163 : F163.coordOK && F163.gramOK && F163.unitsOK && F163.domOK = true := by decide +kernel

end ThetaLaws.Congruences.RootInert

#print axioms ThetaLaws.Congruences.RootInert.data_d163
