import ThetaLaws.PowersDef

/-!
# Law (180): the line set is the lattice, `N = 9`, 27 and 49

`membersOk` at every line of `N = 9` and 27 over `ℚ(√-2)` and at the six lines of `N = 49`, by kernel evaluation. `Powers.lean` joins them into `members`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Powers

theorem members_9 :
    (List.range 9).all (fun u => Nat.gcd (u + 1) 9 != 1 ||
      membersOk 9 8 0 (fun u => (103 * (1 + u) : Nat)) (u + 1)) = true := by
  decide +kernel

theorem members_27 :
    (List.range 27).all (fun u => Nat.gcd (u + 1) 27 != 1 ||
      membersOk 27 8 0 (fun u => (1237 * (1 + u) : Nat)) (u + 1)) = true := by
  decide +kernel

theorem members_49 :
    [8, 15, 22, 29, 36, 43].all (membersOk 49 3 2 (fun u => (u * 18 : Int) - 18 * 18)) = true := by
  decide +kernel

end ThetaLaws.Powers

#print axioms ThetaLaws.Powers.members_9
#print axioms ThetaLaws.Powers.members_27
#print axioms ThetaLaws.Powers.members_49
