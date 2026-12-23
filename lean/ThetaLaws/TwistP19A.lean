import ThetaLaws.TwistDef

/-!
# The twisted expansion at `p = 19`: lines `none`, 2, 5

`checkTw` at `M ≤ 200` on three lines of `p = 19`, by kernel evaluation. `Twist.lean` joins the nine lines of
`p = 19` into `expansion_twist_19`; see `docs/lean-2.md`.
-/

namespace ThetaLaws

theorem twist_19_a :
    checkTw none 19 200 = true ∧ checkTw (some 2) 19 200 = true ∧ checkTw (some 5) 19 200 = true := by
  decide +kernel

end ThetaLaws

#print axioms ThetaLaws.twist_19_a
