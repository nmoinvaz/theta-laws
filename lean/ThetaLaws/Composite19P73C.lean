import ThetaLaws.Composite19Def

/-!
# The fourth line at `p = 73`: lines 17, 20, 23

`checkTw2` at `M ≤ 200` on three lines of `p = 73`, by kernel evaluation. `Composite19.lean` joins the nine
lines of `p = 73` into `expansion_twist2_73`; see `docs/lean-2.md`.
-/

namespace ThetaLaws

theorem comp19_73_c :
    checkTw2 (some 17) 73 200 = true ∧ checkTw2 (some 20) 73 200 = true ∧ checkTw2 (some 23) 73 200 = true := by
  decide +kernel

end ThetaLaws

#print axioms ThetaLaws.comp19_73_c
