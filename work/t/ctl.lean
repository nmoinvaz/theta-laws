import ThetaLaws.Congruences.QuarticDef
namespace ThetaLaws.Congruences.Quartic
open PropTEval Local2
theorem quartic_control :
    [1, 2].map (fun ctl => ([0, 1, 2, 3].flatMap fun m => checkM ctl m rowSym colSym symQ tateBit).countP id)
      = [1280, 640] := by decide +kernel
end ThetaLaws.Congruences.Quartic
