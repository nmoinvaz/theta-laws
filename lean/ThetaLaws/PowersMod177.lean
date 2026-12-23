import ThetaLaws.PowersDef

/-!
# Law (180): the recipe at the lines of (177) and (158)

`allLines` at every line of the six `(d, N, b)` of `t177` and the four `(N, b)` of `t158`, by kernel evaluation. `Powers.lean` joins them into `models`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Powers

theorem models177_blk : t177.all (fun (d, N, b) => allLines N (2 * d) d (fun u => (b * (1 + u) : Nat))
      (fun n' _ a w => ((a / d) * b : Int) - 2 * w - n')) = true := by
  decide +kernel

theorem models158_blk : t158.all (fun (N, b) => allLines N 8 0 (fun u => (b * (1 + u) : Nat))
      (fun n' _ a w => (a * b : Int) - 2 * (2 * w + n'))) = true := by
  decide +kernel

end ThetaLaws.Powers

#print axioms ThetaLaws.Powers.models177_blk
#print axioms ThetaLaws.Powers.models158_blk
