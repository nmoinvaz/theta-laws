import ThetaLaws.Congruences.QuarticDef
namespace ThetaLaws.Congruences.Quartic
open PropTEval Local2
#eval [1,2].map fun ctl => [0,1,2,3].map fun m => (checkM ctl m rowSym colSym symQ tateBit).countP id
#eval (checkM 0 0 rowSym colSym symQ tateBit).length
#eval prims.length
end ThetaLaws.Congruences.Quartic
