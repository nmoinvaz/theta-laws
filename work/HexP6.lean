import ThetaLaws.Hex182Def
namespace ThetaLaws.Hex182
theorem e : ∀ j, j < 50 → vanOk (250 + j) = true := by decide +kernel
end ThetaLaws.Hex182
