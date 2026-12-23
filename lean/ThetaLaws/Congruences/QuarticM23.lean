import ThetaLaws.Congruences.QuarticDef

/-!
# (127): the finite check of Proposition Q at `1 + i`, `m = 2, 3`

The check of `QuarticDef.lean` at the 1,024 triples with `m = 2` and `m = 3`: `m = 2` is `quartic_m2`, `m = 3` is
`quartic_m3`. Quartic.lean joins them with `QuarticM01.lean` and states `law127_finite`. The check is split over files
so that each stays under 3 GB; see `docs/lean.md`, the (127) rows of the Congruences section.
-/

namespace ThetaLaws.Congruences.Quartic

open PropTEval Local2

theorem quartic_m2 : (checkM 0 2 rowSym colSym symQ tateBit).all id = true := by decide +kernel
theorem quartic_m3 : (checkM 0 3 rowSym colSym symQ tateBit).all id = true := by decide +kernel

end ThetaLaws.Congruences.Quartic

#print axioms ThetaLaws.Congruences.Quartic.quartic_m2
#print axioms ThetaLaws.Congruences.Quartic.quartic_m3
