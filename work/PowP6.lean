import ThetaLaws.PowersDef
namespace ThetaLaws.Powers
theorem a : ∀ j, j < 115 → lineAt 343 3 2 (fun u => (u * 18 : Int) - 18 * 18) (fun n' _ a w => ((n' : Int) - 2 * a) * 165363 + 3 * (2 * w + n')) (228 + j) = true := by decide +kernel
end ThetaLaws.Powers
