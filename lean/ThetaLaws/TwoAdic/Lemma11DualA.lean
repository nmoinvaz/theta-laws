import ThetaLaws.TwoAdic.Redei7Dual

/-!
# Lemma 11, the dual: cases 0–159 of the 320, in four kernel checks of 40
-/

namespace ThetaLaws.TwoAdic

set_option maxRecDepth 100000

theorem lemma11_dual_0 : ((duals7.drop 0).take 40).all (·.check) = true := by decide +kernel
theorem lemma11_dual_1 : ((duals7.drop 40).take 40).all (·.check) = true := by decide +kernel
theorem lemma11_dual_2 : ((duals7.drop 80).take 40).all (·.check) = true := by decide +kernel
theorem lemma11_dual_3 : ((duals7.drop 120).take 40).all (·.check) = true := by decide +kernel

end ThetaLaws.TwoAdic
