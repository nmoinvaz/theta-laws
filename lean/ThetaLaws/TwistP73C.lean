import ThetaLaws.TwistDef

/-!
# The twisted expansion at `p = 73`: lines 17, 20, 23

`checkTw` at `M ≤ 200` on three lines of `p = 73`, by kernel evaluation. `Twist.lean` joins the nine lines of
`p = 73` into `expansion_twist_73`; see `docs/lean-2.md`.
-/

namespace ThetaLaws

theorem twist_73_c :
    checkTw (some 17) 73 200 = true ∧ checkTw (some 20) 73 200 = true ∧ checkTw (some 23) 73 200 = true := by
  decide +kernel

end ThetaLaws

#print axioms ThetaLaws.twist_73_c
