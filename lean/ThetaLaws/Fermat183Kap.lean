import ThetaLaws.Fermat183Def

/-!
# Law (183): the table of `κ` at every class mod 9

`kappa_table`, by kernel evaluation. `Fermat183.lean` states it as `kappa_table`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Fermat183

open ThetaLaws (ZW)
open ThetaLaws.Hex182 (wpow bTwice)

theorem kappa_blk : [1, 4, 7].all (fun m => [1, 4, 7].all fun n1 =>
    (List.range 9).all fun k => (List.range 9).all fun j =>
      let k : Int := k
      let j : Int := j
      ZW.conj (kappa (m * j + k * n1 * 5) (k * n1)) == kform k j) = true := by decide +kernel

end ThetaLaws.Fermat183

#print axioms ThetaLaws.Fermat183.kappa_blk
