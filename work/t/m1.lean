import ThetaLaws.Congruences.QuarticDef
namespace ThetaLaws.Congruences.Quartic
open PropTEval Local2
theorem quartic_m1 : (checkM 0 1 rowSym colSym symQ tateBit).all id = true := by decide +kernel
end ThetaLaws.Congruences.Quartic
