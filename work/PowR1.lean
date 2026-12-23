import ThetaLaws.PowersDef
namespace ThetaLaws.Powers
theorem roots182 : t182.all (fun (N, b, b3) => b3 % 6 == 3 && (b3 - b) % (N * N) == 0 && (b3 / 3) % 2 == 1 &&
    (3 * (b3 / 3) * (b3 / 3) + 1) % (4 * N * N) == 0) = true ∧
    t182.map (fun (N, b, _) => (N.toNat, b.toNat)) = t19.map (fun (N, b, _) => (N, b)) := by
  decide


end ThetaLaws.Powers
