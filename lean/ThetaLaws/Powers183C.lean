import ThetaLaws.PowersDef

/-!
# Law (180): the models of (183), `N = 343`, `u > 172`

`line183At` at the 171 units `u = 173` to `343` of `(N, b, W, y) = (343, 165363, 18, 324)`, by kernel evaluation. `Powers.lean` joins the blocks into `models183`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Powers

theorem ok183_343_1 : ∀ j, j < 171 → line183At 343 165363 324 (172 + j) = true := by decide +kernel

end ThetaLaws.Powers

#print axioms ThetaLaws.Powers.ok183_343_1
