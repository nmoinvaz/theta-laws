import ThetaLaws.PowersDef

/-!
# Law (180): the recipe at the lines of (19), `N = 343`, `u > 172`

`lineAt` at the 171 units `u = 173` to `343` of `(N, b, y) = (343, 165363, 18)`, by kernel evaluation. `Powers.lean` joins the blocks into `models`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Powers

theorem models19_343_1 : ∀ j, j < 171 → lineAt 343 3 2 (fun u => (u * 18 : Int) - 18 * 18)
      (fun n' _ a w => ((n' : Int) - 2 * a) * 165363 + 3 * (2 * w + n')) (172 + j) = true := by
  decide +kernel

end ThetaLaws.Powers

#print axioms ThetaLaws.Powers.models19_343_1
