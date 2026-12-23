import ThetaLaws.PowersDef
namespace ThetaLaws.Powers
theorem a :
    t178.all (fun (N, b) => allLines N 2 1 (fun u => (b * (1 + u) : Nat))
      (fun n' _ a w => (a * b : Int) - 2 * w - n')) = true ∧
    t158.all (fun (N, b) => allLines N 8 0 (fun u => (b * (1 + u) : Nat))
      (fun n' _ a w => (a * b : Int) - 2 * (2 * w + n'))) = true := by decide +kernel
end ThetaLaws.Powers
