import ThetaLaws.Fermat183Def
namespace ThetaLaws.Fermat183
open ThetaLaws (ZW)
open ThetaLaws.Hex182 (wpow bTwice)
theorem kappa_table : [1, 4, 7].all (fun m => [1, 4, 7].all fun n1 =>
    (List.range 9).all fun k => (List.range 9).all fun j =>
      let k : Int := k
      let j : Int := j
      ZW.conj (kappa (m * j + k * n1 * 5) (k * n1)) == kform k j) = true := by decide +kernel
theorem expansion9 : (List.range 200).all (fun N => dsum ftab (N + 1) == r3 (N + 1)) = true := by
  decide +kernel
end ThetaLaws.Fermat183
