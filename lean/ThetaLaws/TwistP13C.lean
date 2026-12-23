import ThetaLaws.TwistDef

/-!
# The twisted expansion at `p = 13`: lines 17, 20, 23

`checkTw` at `M ≤ 200` on three lines of `p = 13`, by kernel evaluation. `Twist.lean` joins the nine lines of
`p = 13` into `expansion_twist_13`; see `docs/lean-2.md`.
-/

namespace ThetaLaws

theorem twist_13_c :
    checkTw (some 17) 13 200 = true ∧ checkTw (some 20) 13 200 = true ∧ checkTw (some 23) 13 200 = true := by
  decide +kernel

end ThetaLaws

#print axioms ThetaLaws.twist_13_c
