import ThetaLaws.Fermat183Def

/-!
# Law (183): the hypotheses at every line

`lineOk` at every line of `n = 7`, 13, 91 and 133, by kernel evaluation. `Fermat183.lean` states it as `models`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Fermat183

open ThetaLaws (ZW)
open ThetaLaws.Hex182 (wpow bTwice)

theorem models_blk : ([(7, [7], 159, 2), (13, [13], 969, 3), (91, [7, 13], 6039, 16), (133, [7, 19], 56901, 121)] :
    List (Nat × List Nat × Nat × Nat)).all (fun (n, ps, b, W) =>
      b % 6 == 3 && (b * b + 3) % (4 * n * n) == 0 && (W * W + W + 1) % n == 0 &&
        ((b : Int) - 2 * W - 1) % n == 0 &&
        (List.range n).all fun u => Nat.gcd (u + 1) n != 1 || lineOk n ps b W (u + 1)) = true := by
  decide +kernel

end ThetaLaws.Fermat183

#print axioms ThetaLaws.Fermat183.models_blk
