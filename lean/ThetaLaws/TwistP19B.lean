import ThetaLaws.TwistDef

/-!
# The twisted expansion at `p = 19`: lines 8, 11, 14

`checkTw` at `M ≤ 200` on three lines of `p = 19`, by kernel evaluation. `Twist.lean` joins the nine lines of
`p = 19` into `expansion_twist_19`; see `docs/lean-2.md`.
-/

namespace ThetaLaws

theorem twist_19_b :
    checkTw (some 8) 19 200 = true ∧ checkTw (some 11) 19 200 = true ∧ checkTw (some 14) 19 200 = true := by
  decide +kernel

end ThetaLaws

#print axioms ThetaLaws.twist_19_b
