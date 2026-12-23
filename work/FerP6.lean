import ThetaLaws.Fermat183Def
namespace ThetaLaws.Fermat183
theorem a : [1, 4, 7].all (fun m => [1, 4, 7].all fun n1 => kapOk m n1) = true := by decide +kernel
theorem expansion3_50 : ∀ j, j < 50 → exp3Ok (150 + j) = true := by decide +kernel
end ThetaLaws.Fermat183
