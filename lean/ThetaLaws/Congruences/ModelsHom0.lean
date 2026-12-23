import ThetaLaws.Congruences.ModelsDef

/-!
# Models of the hypotheses: the exponents of `chi` are characters, `0 ≤ y < 64`

`homRangeN 0 64`, the test of `homAt` at the units `y` of the block, by kernel evaluation. `Models.lean`
joins the blocks into `hom0` to `hom3`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruences.Models

theorem homBlk_0 : homRangeN 0 64 = true := by decide +kernel

end ThetaLaws.Congruences.Models

#print axioms ThetaLaws.Congruences.Models.homBlk_0
