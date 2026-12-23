import ThetaLaws.PowersDef
namespace ThetaLaws.Powers
theorem roots : t177.all (fun (d, N, b) => b % 2 == 1 && (b * b + d) % (4 * N * N) == 0) = true ∧
    t178.all (fun (N, b) => (b * b + 1) % (N * N) == 0) = true ∧
    t158.all (fun (N, b) => (b * b + 2) % (N * N) == 0) = true ∧
    t19.all (fun (N, b, y) => b % 2 == 1 && (b * b + 3) % (4 * N * N) == 0 && y == (b - 1) / 2 % N) = true := by
  decide


end ThetaLaws.Powers
