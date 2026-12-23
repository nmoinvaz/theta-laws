import ThetaLaws.PowersDef

/-!
# Law (180): the models of (183), `N = 49` and 169

`ok183` at `(N, b, W, y) = (49, 6897, 18, 30)` and `(169, 15255, 22, 146)`, by kernel evaluation. `Powers.lean` joins them into `models183`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Powers

theorem ok183_49 : ok183 49 6897 18 30 = true := by decide +kernel

theorem ok183_169 : ok183 169 15255 22 146 = true := by decide +kernel

end ThetaLaws.Powers

#print axioms ThetaLaws.Powers.ok183_49
#print axioms ThetaLaws.Powers.ok183_169
