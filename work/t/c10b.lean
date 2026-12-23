import ThetaLaws.Congruences.QuarticDef
namespace ThetaLaws.Congruences.Quartic
open PropTEval Local2
theorem control_1_0 : (checkM 1 0 rowSym colSym symQ tateBit).countP id = 384 := by decide +kernel
theorem control_2_0 : (checkM 2 0 rowSym colSym symQ tateBit).countP id = 96 := by decide +kernel
end ThetaLaws.Congruences.Quartic
