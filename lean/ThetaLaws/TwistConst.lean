import ThetaLaws.TwistDef

/-!
# The twisted expansion: the constant term and the control

`constTwOK` at every line of `p = 7, 13, 19, 73`, and the control `coefTw (some 2) 7 4 ≠ -expectedTw (some 2) 7 4`,
by kernel evaluation. `Twist.lean` states them as `expansion_twist_constant` and `expansion_twist_control`; see
`docs/lean-2.md`.
-/

namespace ThetaLaws

theorem twist_const :
    [7, 13, 19, 73].all fun p => constTwOK none p && [2, 5, 8, 11, 14, 17, 20, 23].all fun x =>
      constTwOK (some x) p := by
  decide +kernel

theorem twist_ctl : coefTw (some 2) 7 4 ≠ (-1 : Int) • expectedTw (some 2) 7 4 := by
  decide +kernel

end ThetaLaws

#print axioms ThetaLaws.twist_const
#print axioms ThetaLaws.twist_ctl
