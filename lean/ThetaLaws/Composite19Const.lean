import ThetaLaws.Composite19Def

/-!
# The fourth line: the constant term and the control

`constTw2OK` at every line of `p = 7, 13, 19, 73`, and the control `coefTw2 (some 2) 7 4 ≠ expectedTw (some 2) 7 4`,
by kernel evaluation. `Composite19.lean` states them as `expansion_twist2_constant` and `expansion_twist2_control`;
see `docs/lean-2.md`.
-/

namespace ThetaLaws

theorem comp19_const :
    [7, 13, 19, 73].all fun p => constTw2OK none p && [2, 5, 8, 11, 14, 17, 20, 23].all fun x =>
      constTw2OK (some x) p := by
  decide +kernel

theorem comp19_ctl : coefTw2 (some 2) 7 4 ≠ expectedTw (some 2) 7 4 := by
  decide +kernel

end ThetaLaws

#print axioms ThetaLaws.comp19_const
#print axioms ThetaLaws.comp19_ctl
