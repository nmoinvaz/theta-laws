import ThetaLaws.Hex182Def
namespace ThetaLaws.Hex182
open ThetaLaws (ZW)
theorem vanishing : (List.range 300).all (fun N =>
    [0, 1].all fun x => lip 0 1 x (N + 1) == ⟨0, 0⟩ && lip 1 2 x (N + 1) == ⟨0, 0⟩ &&
      lip 2 2 x (N + 1) == ⟨0, 0⟩) = true := by decide +kernel
end ThetaLaws.Hex182
