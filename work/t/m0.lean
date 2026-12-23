import ThetaLaws.Congruences.QuarticDef
namespace ThetaLaws.Congruences.Quartic
open PropTEval Local2
theorem quartic_m0 : (checkM 0 0 rowSym colSym symQ tateBit).all id = true := by decide +kernel
end ThetaLaws.Congruences.Quartic
