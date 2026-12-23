import ThetaLaws.Hex182Def

/-!
# Law (182): the hypotheses at every line

`lineOk` at every line of `n = 7`, 13, 19 and 91, by kernel evaluation. `Hex182.lean` states it as `models`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Hex182

open ThetaLaws (ZW)

theorem models_blk : [(7, 37, 4), (13, 45, 9), (19, 137, 11), (91, 10523, 74)].all (fun (n, b, w) =>
    (List.range n).all fun u => Nat.gcd (u + 1) n != 1 || lineOk n b w (u + 1)) = true := by decide +kernel

end ThetaLaws.Hex182

#print axioms ThetaLaws.Hex182.models_blk
