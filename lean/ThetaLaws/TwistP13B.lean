import ThetaLaws.TwistDef

/-!
# The twisted expansion at `p = 13`: lines 8, 11, 14

`checkTw` at `M ≤ 200` on three lines of `p = 13`, by kernel evaluation. `Twist.lean` joins the nine lines of
`p = 13` into `expansion_twist_13`; see `docs/lean-2.md`.
-/

namespace ThetaLaws

theorem twist_13_b :
    checkTw (some 8) 13 200 = true ∧ checkTw (some 11) 13 200 = true ∧ checkTw (some 14) 13 200 = true := by
  decide +kernel

end ThetaLaws

#print axioms ThetaLaws.twist_13_b
