import ThetaLaws.Fermat183Def
namespace ThetaLaws.Fermat183
open ThetaLaws (ZW)
open ThetaLaws.Hex182 (wpow bTwice)
theorem expansion3 : (List.range 200).all (fun N =>
    6 * dsum (fun k m => chi (k + m)) (N + 1) == bTwice false (N + 1)) = true := by decide +kernel
end ThetaLaws.Fermat183
