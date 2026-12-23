import ThetaLaws.TwistDef

/-!
# The twisted expansion at `p = 73`: lines 8, 11, 14

`checkTw` at `M ≤ 200` on three lines of `p = 73`, by kernel evaluation. `Twist.lean` joins the nine lines of
`p = 73` into `expansion_twist_73`; see `docs/lean-2.md`.
-/

namespace ThetaLaws

theorem twist_73_b :
    checkTw (some 8) 73 200 = true ∧ checkTw (some 11) 73 200 = true ∧ checkTw (some 14) 73 200 = true := by
  decide +kernel

end ThetaLaws

#print axioms ThetaLaws.twist_73_b
