import ThetaLaws.Composite19Def

/-!
# The fourth line at `p = 73`: lines 8, 11, 14

`checkTw2` at `M ≤ 200` on three lines of `p = 73`, by kernel evaluation. `Composite19.lean` joins the nine
lines of `p = 73` into `expansion_twist2_73`; see `docs/lean-2.md`.
-/

namespace ThetaLaws

theorem comp19_73_b :
    checkTw2 (some 8) 73 200 = true ∧ checkTw2 (some 11) 73 200 = true ∧ checkTw2 (some 14) 73 200 = true := by
  decide +kernel

end ThetaLaws

#print axioms ThetaLaws.comp19_73_b
