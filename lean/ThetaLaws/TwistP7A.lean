import ThetaLaws.TwistDef

/-!
# The twisted expansion at `p = 7`: lines `none`, 2, 5

`checkTw` at `M ≤ 200` on three lines of `p = 7`, by kernel evaluation. `Twist.lean` joins the nine lines of
`p = 7` into `expansion_twist_7`; see `docs/lean-2.md`.
-/

namespace ThetaLaws

theorem twist_7_a :
    checkTw none 7 200 = true ∧ checkTw (some 2) 7 200 = true ∧ checkTw (some 5) 7 200 = true := by
  decide +kernel

end ThetaLaws

#print axioms ThetaLaws.twist_7_a
