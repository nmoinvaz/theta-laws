import ThetaLaws.Composite19Def

/-!
# The fourth line at `p = 13`: lines `none`, 2, 5

`checkTw2` at `M ≤ 200` on three lines of `p = 13`, by kernel evaluation. `Composite19.lean` joins the nine
lines of `p = 13` into `expansion_twist2_13`; see `docs/lean-2.md`.
-/

namespace ThetaLaws

theorem comp19_13_a :
    checkTw2 none 13 200 = true ∧ checkTw2 (some 2) 13 200 = true ∧ checkTw2 (some 5) 13 200 = true := by
  decide +kernel

end ThetaLaws

#print axioms ThetaLaws.comp19_13_a
