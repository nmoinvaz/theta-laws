import ThetaLaws.Congruences.RootInertDef

/-!
# (131) and (136) at `d = 67`: the data

`data_d67`, the coordinates, the Gram form and the classes of `RootInert.lean` at the field `F67`, by kernel
evaluation. `RootInertData.lean` joins the five fields into `data_inert`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruences.RootInert

theorem data_d67 : F67.coordOK && F67.gramOK && F67.unitsOK && F67.domOK = true := by decide +kernel

end ThetaLaws.Congruences.RootInert

#print axioms ThetaLaws.Congruences.RootInert.data_d67
