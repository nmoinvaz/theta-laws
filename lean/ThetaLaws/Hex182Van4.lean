import ThetaLaws.Hex182Def

/-!
# Law (182): `vanishing` for `201 ≤ N ≤ 250`

`vanOk` at the 50 values of `N`, by kernel evaluation. `Hex182.lean` joins the blocks into `vanishing`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Hex182

open ThetaLaws (ZW)

theorem van_blk_4 : ∀ j, j < 50 → vanOk (200 + j) = true := by decide +kernel

end ThetaLaws.Hex182

#print axioms ThetaLaws.Hex182.van_blk_4
