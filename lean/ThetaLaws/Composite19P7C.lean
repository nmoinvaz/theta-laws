import ThetaLaws.Composite19Def

/-!
# The fourth line at `p = 7`: lines 17, 20, 23

`checkTw2` at `M ≤ 200` on three lines of `p = 7`, by kernel evaluation. `Composite19.lean` joins the nine
lines of `p = 7` into `expansion_twist2_7`; see `docs/lean-2.md`.
-/

namespace ThetaLaws

theorem comp19_7_c :
    checkTw2 (some 17) 7 200 = true ∧ checkTw2 (some 20) 7 200 = true ∧ checkTw2 (some 23) 7 200 = true := by
  decide +kernel

end ThetaLaws

#print axioms ThetaLaws.comp19_7_c
