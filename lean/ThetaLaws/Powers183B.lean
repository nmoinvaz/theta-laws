import ThetaLaws.PowersDef

/-!
# Law (180): the models of (183), `N = 343`, `u ≤ 172`

`line183At` at the 172 units `u = 1` to `172` of `(N, b, W, y) = (343, 165363, 18, 324)`, and the conditions on `b` and `W`, by kernel evaluation. `Powers.lean` joins the blocks into `models183`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Powers

theorem ok183_343_prefix : (165363 % 6 == 3 && (165363 * 165363 + 3) % (4 * 343 * 343) == 0 &&
    18 == (165363 - 1) / 2 % 343 && (18 * 18 + 18 + 1) % 343 == 0 && 324 == 18 * 18 % 343) = true := by
  decide +kernel

theorem ok183_343_0 : ∀ j, j < 172 → line183At 343 165363 324 (0 + j) = true := by decide +kernel

end ThetaLaws.Powers

#print axioms ThetaLaws.Powers.ok183_343_prefix
#print axioms ThetaLaws.Powers.ok183_343_0
