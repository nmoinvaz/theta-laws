import ThetaLaws.TwistDef
namespace ThetaLaws
def colSumTw (line : Option Int) (p : Int) (a : Nat) : Int :=
  (List.range 24).foldl (fun acc (j : Nat) => acc + cTw line p j a) 0
def constTwOK (line : Option Int) (p : Int) : Bool :=
  (List.range 24).all (fun a => cTw line p a 0 == if a % 6 = 1 then 1 else 0) &&
    (List.range 23).foldl (fun acc (i : Nat) => acc + (24 - 2 * ((i : Int) + 1)) * colSumTw line p (i + 1)) 0 == 0
theorem expansion_twist_constant :
    [7, 13, 19, 73].all fun p => constTwOK none p && [2, 5, 8, 11, 14, 17, 20, 23].all fun x =>
      constTwOK (some x) p := by
  decide +kernel
theorem expansion_twist_control : coefTw (some 2) 7 4 ≠ (-1 : Int) • expectedTw (some 2) 7 4 := by
  decide +kernel
end ThetaLaws
