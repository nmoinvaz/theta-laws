import ThetaLaws.Hex182Def

/-!
# Law (182): Lipschitz's table and Hecke's constants

`table` and `hecke_constant`, by kernel evaluation. `Hex182.lean` states them as `table` and `hecke_constant`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Hex182

open ThetaLaws (ZW)

theorem table_blk : [0, 1, 2].all (fun c => [1, 2].all fun e => [0, 1].all fun x =>
    (List.range 6).all fun r => (List.range 6).all fun k =>
      (3 : Int) • hform c e x r k == -((⟨1, 2⟩ : ZW) * tab c e x r k)) = true := by decide +kernel

theorem hecke_blk :
    [0, 1, 2].all (fun c => [1, 2].all fun e => [0, 1].all fun x =>
      (List.range 6).all fun a => weight c e x a 0 == (if a = 1 then ⟨1, 0⟩ else ⟨0, 0⟩)) = true ∧
    [1, 2].all (fun c => [0, 1].all fun x => -((⟨1, 2⟩ : ZW) * heckeSum c 1 x) == ⟨9, 0⟩) = true ∧
    [0, 1].all (fun x => -((⟨1, 2⟩ : ZW) * heckeSum 0 1 x) == ⟨-9, 0⟩ &&
      -((⟨1, 2⟩ : ZW) * heckeSum 1 2 x) == ⟨-9, 0⟩ && -((⟨1, 2⟩ : ZW) * heckeSum 2 2 x) == ⟨-9, 0⟩) = true := by
  decide +kernel

end ThetaLaws.Hex182

#print axioms ThetaLaws.Hex182.table_blk
#print axioms ThetaLaws.Hex182.hecke_blk
