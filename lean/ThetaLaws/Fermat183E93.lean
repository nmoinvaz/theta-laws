import ThetaLaws.Fermat183Def

/-!
# Law (183): `expansion9` for `151 ≤ N ≤ 200`

`exp9Ok` at the 50 values of `N`, by kernel evaluation. `Fermat183.lean` joins the blocks into `expansion9`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Fermat183

open ThetaLaws (ZW)
open ThetaLaws.Hex182 (wpow bTwice)

theorem exp9_blk_3 : ∀ j, j < 50 → exp9Ok (150 + j) = true := by decide +kernel

end ThetaLaws.Fermat183

#print axioms ThetaLaws.Fermat183.exp9_blk_3
