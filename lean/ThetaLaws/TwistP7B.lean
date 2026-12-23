import ThetaLaws.TwistDef

/-!
# The twisted expansion at `p = 7`: lines 8, 11, 14

`checkTw` at `M ≤ 200` on three lines of `p = 7`, by kernel evaluation. `Twist.lean` joins the nine lines of
`p = 7` into `expansion_twist_7`; see `docs/lean-2.md`.
-/

namespace ThetaLaws

theorem twist_7_b :
    checkTw (some 8) 7 200 = true ∧ checkTw (some 11) 7 200 = true ∧ checkTw (some 14) 7 200 = true := by
  decide +kernel

end ThetaLaws

#print axioms ThetaLaws.twist_7_b
