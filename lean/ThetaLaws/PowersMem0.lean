import ThetaLaws.PowersDef

/-!
# Law (180): the line set is the lattice, `N = 25`

`membersOk` at every line of `N = 25` over `ℚ(i)` at `b = 807` and 182, by kernel evaluation. `Powers.lean` joins them into `members`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Powers

theorem members_25a :
    (List.range 25).all (fun u => Nat.gcd (u + 1) 25 != 1 ||
      membersOk 25 2 1 (fun u => (807 * (1 + u) : Nat)) (u + 1)) = true := by
  decide +kernel

theorem members_25b :
    (List.range 25).all (fun u => Nat.gcd (u + 1) 25 != 1 ||
      membersOk 25 2 1 (fun u => (182 * (1 + u) : Nat)) (u + 1)) = true := by
  decide +kernel

end ThetaLaws.Powers

#print axioms ThetaLaws.Powers.members_25a
#print axioms ThetaLaws.Powers.members_25b
