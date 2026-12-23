import ThetaLaws.PowersDef
namespace ThetaLaws.Powers
theorem a : allLines 169 3 2 (fun u => (u * 22 : Int) - 22 * 22) (fun n' _ a w => ((n' : Int) - 2 * a) * 15255 + 3 * (2 * w + n')) = true := by decide +kernel
theorem b : allLines 343 3 2 (fun u => (u * 18 : Int) - 18 * 18) (fun n' _ a w => ((n' : Int) - 2 * a) * 165363 + 3 * (2 * w + n')) = true := by decide +kernel
end ThetaLaws.Powers
