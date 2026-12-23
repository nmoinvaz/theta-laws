import ThetaLaws.PowersDef
namespace ThetaLaws.Powers
theorem a : (List.range 27).all (fun u => Nat.gcd (u + 1) 27 != 1 ||
      membersOk 27 8 0 (fun u => (1237 * (1 + u) : Nat)) (u + 1)) = true ∧
    [8, 15, 22, 29, 36, 43].all (membersOk 49 3 2 (fun u => (u * 18 : Int) - 18 * 18)) = true := by decide +kernel
end ThetaLaws.Powers
