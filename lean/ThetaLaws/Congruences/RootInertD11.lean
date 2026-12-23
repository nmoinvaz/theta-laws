import ThetaLaws.Congruences.RootInertDef

/-!
# (131) and (136) at `d = 11`: the data

`data_d11`, the coordinates, the Gram form and the classes of `RootInert.lean` at the field `F11`, by kernel
evaluation. `RootInertData.lean` joins the five fields into `data_inert`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruences.RootInert

theorem data_d11 : F11.coordOK && F11.gramOK && F11.unitsOK && F11.domOK = true := by decide +kernel

end ThetaLaws.Congruences.RootInert

#print axioms ThetaLaws.Congruences.RootInert.data_d11
