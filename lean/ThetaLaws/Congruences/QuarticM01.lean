import ThetaLaws.Congruences.QuarticDef

/-!
# (127): the finite check of Proposition Q at `1 + i`, `m = 0, 1`

The check of `QuarticDef.lean` at the 1,024 triples with `m = 0` and `m = 1`: `m = 0` is `quartic_m0`, `m = 1` is
`quartic_m1`. Quartic.lean joins them with `QuarticM23.lean` and states `law127_finite`. The check is split over files
so that each stays under 3 GB; see `docs/lean.md`, the (127) rows of the Congruences section.
-/

namespace ThetaLaws.Congruences.Quartic

open PropTEval Local2

theorem quartic_m0 : (checkM 0 0 rowSym colSym symQ tateBit).all id = true := by decide +kernel
theorem quartic_m1 : (checkM 0 1 rowSym colSym symQ tateBit).all id = true := by decide +kernel

end ThetaLaws.Congruences.Quartic

#print axioms ThetaLaws.Congruences.Quartic.quartic_m0
#print axioms ThetaLaws.Congruences.Quartic.quartic_m1
