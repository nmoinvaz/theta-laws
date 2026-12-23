import ThetaLaws.Congruences.RootInertDef

/-!
# (131) and (136) at `d = 163`: the class check

`check_d163`, the check of `RootInert.lean` at the field `F163`, by kernel evaluation. `RootInert.lean` joins it with the
other fields; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruences.RootInert

theorem check_d163 : F163.check = true := by decide +kernel

end ThetaLaws.Congruences.RootInert

#print axioms ThetaLaws.Congruences.RootInert.check_d163
