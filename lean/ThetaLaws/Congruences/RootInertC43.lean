import ThetaLaws.Congruences.RootInertDef

/-!
# (131) and (136) at `d = 43`: the class check

`check_d43`, the check of `RootInert.lean` at the field `F43`, by kernel evaluation. `RootInert.lean` joins it with the
other fields; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruences.RootInert

theorem check_d43 : F43.check = true := by decide +kernel

end ThetaLaws.Congruences.RootInert

#print axioms ThetaLaws.Congruences.RootInert.check_d43
