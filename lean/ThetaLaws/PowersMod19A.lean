import ThetaLaws.PowersDef

/-!
# Law (180): the recipe at the lines of (19), `N = 49` and 169

`allLines` at every line of `(N, b, y) = (49, 2095, 18)` and `(169, 15255, 22)`, by kernel evaluation. `Powers.lean` joins them into `models`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Powers

theorem models19_49 : allLines 49 3 2 (fun u => (u * 18 : Int) - 18 * 18)
      (fun n' _ a w => ((n' : Int) - 2 * a) * 2095 + 3 * (2 * w + n')) = true := by
  decide +kernel

theorem models19_169 : allLines 169 3 2 (fun u => (u * 22 : Int) - 22 * 22)
      (fun n' _ a w => ((n' : Int) - 2 * a) * 15255 + 3 * (2 * w + n')) = true := by
  decide +kernel

end ThetaLaws.Powers

#print axioms ThetaLaws.Powers.models19_49
#print axioms ThetaLaws.Powers.models19_169
