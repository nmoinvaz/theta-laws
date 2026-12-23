import ThetaLaws.Congruences.QuarticDef

/-!
# (127): control 1 of the finite check of Proposition Q

The identity of `QuarticDef.lean` without `(u, P)_{𝔮,2}` holds at 1280 of the 2,048 triples. `control1_m0` to
`control1_m3` count the triples at each `m`, and Quartic.lean adds them in `quartic_control`. The count is split over four
theorems so that the file stays under 3 GB; see `docs/lean.md`, the (127) rows of the Congruences section.
-/

namespace ThetaLaws.Congruences.Quartic

open PropTEval Local2

theorem control1_m0 : (checkM 1 0 rowSym colSym symQ tateBit).countP id = 384 := by
  decide +kernel
theorem control1_m1 : (checkM 1 1 rowSym colSym symQ tateBit).countP id = 256 := by
  decide +kernel
theorem control1_m2 : (checkM 1 2 rowSym colSym symQ tateBit).countP id = 384 := by
  decide +kernel
theorem control1_m3 : (checkM 1 3 rowSym colSym symQ tateBit).countP id = 256 := by
  decide +kernel

end ThetaLaws.Congruences.Quartic

#print axioms ThetaLaws.Congruences.Quartic.control1_m0
#print axioms ThetaLaws.Congruences.Quartic.control1_m1
#print axioms ThetaLaws.Congruences.Quartic.control1_m2
#print axioms ThetaLaws.Congruences.Quartic.control1_m3
