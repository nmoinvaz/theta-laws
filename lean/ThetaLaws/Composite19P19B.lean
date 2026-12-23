import ThetaLaws.Composite19Def

/-!
# The fourth line at `p = 19`: lines 8, 11, 14

`checkTw2` at `M ≤ 200` on three lines of `p = 19`, by kernel evaluation. `Composite19.lean` joins the nine
lines of `p = 19` into `expansion_twist2_19`; see `docs/lean-2.md`.
-/

namespace ThetaLaws

theorem comp19_19_b :
    checkTw2 (some 8) 19 200 = true ∧ checkTw2 (some 11) 19 200 = true ∧ checkTw2 (some 14) 19 200 = true := by
  decide +kernel

end ThetaLaws

#print axioms ThetaLaws.comp19_19_b
