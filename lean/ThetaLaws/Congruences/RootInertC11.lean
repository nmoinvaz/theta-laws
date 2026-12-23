import ThetaLaws.Congruences.RootInertDef

/-!
# (131) and (136) at `d = 11`: the class check

`check_d11`, the check of `RootInert.lean` at the field `F11`, by kernel evaluation. `RootInert.lean` joins it with the
other fields; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruences.RootInert

theorem check_d11 : F11.check = true := by decide +kernel

end ThetaLaws.Congruences.RootInert

#print axioms ThetaLaws.Congruences.RootInert.check_d11
