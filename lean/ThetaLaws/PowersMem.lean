import ThetaLaws.PowersDef

/-!
# Law (180): the line set is the lattice

`membersOk` at every line of the five tables, by kernel evaluation. `Powers.lean` states it as `members`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Powers

theorem members_blk :
    (List.range 25).all (fun u => Nat.gcd (u + 1) 25 != 1 ||
      membersOk 25 2 1 (fun u => (807 * (1 + u) : Nat)) (u + 1)) = true ∧
    (List.range 25).all (fun u => Nat.gcd (u + 1) 25 != 1 ||
      membersOk 25 2 1 (fun u => (182 * (1 + u) : Nat)) (u + 1)) = true ∧
    (List.range 9).all (fun u => Nat.gcd (u + 1) 9 != 1 ||
      membersOk 9 8 0 (fun u => (103 * (1 + u) : Nat)) (u + 1)) = true ∧
    (List.range 27).all (fun u => Nat.gcd (u + 1) 27 != 1 ||
      membersOk 27 8 0 (fun u => (1237 * (1 + u) : Nat)) (u + 1)) = true ∧
    [8, 15, 22, 29, 36, 43].all (membersOk 49 3 2 (fun u => (u * 18 : Int) - 18 * 18)) = true := by
  decide +kernel

end ThetaLaws.Powers

#print axioms ThetaLaws.Powers.members_blk
