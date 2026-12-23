import ThetaLaws.Congruences.QuarticDef

/-!
# (127): control 2 of the finite check of Proposition Q

The identity of `QuarticDef.lean` without `(-1)^{log₂ c + k}` holds at 640 of the 2,048 triples. `control2_m0` to
`control2_m3` count the triples at each `m`, and Quartic.lean adds them in `quartic_control`. The count is split over four
theorems so that the file stays under 3 GB; see `docs/lean.md`, the (127) rows of the Congruences section.
-/

namespace ThetaLaws.Congruences.Quartic

open PropTEval Local2

theorem control2_m0 : (checkM 2 0 rowSym colSym symQ tateBit).countP id = 96 := by
  decide +kernel
theorem control2_m1 : (checkM 2 1 rowSym colSym symQ tateBit).countP id = 256 := by
  decide +kernel
theorem control2_m2 : (checkM 2 2 rowSym colSym symQ tateBit).countP id = 160 := by
  decide +kernel
theorem control2_m3 : (checkM 2 3 rowSym colSym symQ tateBit).countP id = 128 := by
  decide +kernel

end ThetaLaws.Congruences.Quartic

#print axioms ThetaLaws.Congruences.Quartic.control2_m0
#print axioms ThetaLaws.Congruences.Quartic.control2_m1
#print axioms ThetaLaws.Congruences.Quartic.control2_m2
#print axioms ThetaLaws.Congruences.Quartic.control2_m3
