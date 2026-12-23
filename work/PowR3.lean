import ThetaLaws.PowersDef
namespace ThetaLaws.Powers
theorem old_shapes :
    recipe 25 2 1 (fun u => (807 * (1 + u) : Nat)) 6 = (5, 5, 1, 1, 1) ∧
    (List.range 10).all (fun x => (5 * x) % 2 == 0 || ((5 * x * 1 + 807 * 7 : Int)) % 5 != 0) = true ∧
    recipe 9 8 0 (fun u => (103 * (1 + u) : Nat)) 4 = (3, 3, 1, 16, 1) ∧
    (List.range 24).all (fun x => (3 * x) % 8 != 0 || ((3 * x * 1 + 103 * 5 : Int)) % 3 != 0) = true ∧
    recipe 49 3 2 (fun u => (u * 18 : Int) - 18 * 18) 8 = (7, 7, 1, 5, 1) ∧
    (List.range 21).all (fun x => (7 * x) % 3 != 2 || ((7 * x * 1 + (8 * 18 - 18 * 18) : Int)) % 7 != 0) = true := by
  decide


end ThetaLaws.Powers
