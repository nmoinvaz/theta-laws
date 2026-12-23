import ThetaLaws.TwistDef

/-!
# The twisted expansion at `p = 13`: lines `none`, 2, 5

`checkTw` at `M ≤ 200` on three lines of `p = 13`, by kernel evaluation. `Twist.lean` joins the nine lines of
`p = 13` into `expansion_twist_13`; see `docs/lean-2.md`.
-/

namespace ThetaLaws

theorem twist_13_a :
    checkTw none 13 200 = true ∧ checkTw (some 2) 13 200 = true ∧ checkTw (some 5) 13 200 = true := by
  decide +kernel

end ThetaLaws

#print axioms ThetaLaws.twist_13_a
