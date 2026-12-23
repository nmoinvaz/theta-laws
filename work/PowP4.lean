import ThetaLaws.PowersDef
namespace ThetaLaws.Powers
theorem a : t177.all (fun (d, N, b) => allLines N (2 * d) d (fun u => (b * (1 + u) : Nat))
      (fun n' _ a w => ((a / d) * b : Int) - 2 * w - n')) = true := by decide +kernel
end ThetaLaws.Powers
