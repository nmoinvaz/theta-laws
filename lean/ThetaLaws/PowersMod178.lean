import ThetaLaws.PowersDef

/-!
# Law (180): the recipe at the lines of (178)

`allLines` at every line of the six `(N, b)` of `t178`, by kernel evaluation. `Powers.lean` joins it into `models`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Powers

theorem models178_blk : t178.all (fun (N, b) => allLines N 2 1 (fun u => (b * (1 + u) : Nat))
      (fun n' _ a w => (a * b : Int) - 2 * w - n')) = true := by
  decide +kernel

end ThetaLaws.Powers

#print axioms ThetaLaws.Powers.models178_blk
