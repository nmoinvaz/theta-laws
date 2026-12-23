import ThetaLaws.Congruences.RootInertDef

/-!
# (131) and (136) at `d = 19`: the data

`data_d19`, the coordinates, the Gram form and the classes of `RootInert.lean` at the field `F19`, by kernel
evaluation. `RootInertData.lean` joins the five fields into `data_inert`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruences.RootInert

theorem data_d19 : F19.coordOK && F19.gramOK && F19.unitsOK && F19.domOK = true := by decide +kernel

end ThetaLaws.Congruences.RootInert

#print axioms ThetaLaws.Congruences.RootInert.data_d19
