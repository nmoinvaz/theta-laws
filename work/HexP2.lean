import ThetaLaws.Hex182Def
namespace ThetaLaws.Hex182
open ThetaLaws (ZW)
theorem expansion : (List.range 200).all (fun N =>
    let N := N + 1
    [1, 2].all fun c => [0, 1].all fun x =>
      (2 : Int) • lip c 1 x N ==
        (⟨if N % 4 = 0 then bTwice false (N / 4) else 0, 0⟩ : ZW) +
          (if N % 2 = 1 then ((if (c + x) % 2 = 0 then 1 else -1 : Int) * bTwice true N) • (⟨1, 2⟩ : ZW)
          else ⟨0, 0⟩)) = true := by decide +kernel
end ThetaLaws.Hex182
