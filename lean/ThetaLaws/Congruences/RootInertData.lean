import ThetaLaws.Congruences.RootInertD11
import ThetaLaws.Congruences.RootInertD19
import ThetaLaws.Congruences.RootInertD43
import ThetaLaws.Congruences.RootInertD67
import ThetaLaws.Congruences.RootInertD163

/-!
# (131) and (136) at the inert fields: the data

`data_inert` of `RootInert.lean`: the coordinates, the Gram form and the classes at the five fields, from
`data_d11` to `data_d163` of `RootInertD11.lean` to `RootInertD163.lean`, one field per file. See `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruences.RootInert

/-- The finite facts behind `Symbol2.checkWith_eq`, at the five fields: the coordinates, the Gram form, and the
classes the check uses. -/
theorem data_inert :
    [F11, F19, F43, F67, F163].all (fun F => F.coordOK && F.gramOK && F.unitsOK && F.domOK) = true := by
  rw [List.all_eq_true]
  intro F hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact data_d11
  · exact data_d19
  · exact data_d43
  · exact data_d67
  · exact data_d163

end ThetaLaws.Congruences.RootInert

#print axioms ThetaLaws.Congruences.RootInert.data_inert
