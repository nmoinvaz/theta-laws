import ThetaLaws.TwoAdic.Redei7Dual

/-!
# Lemma 11, the dual: cases 160–319 of the 320, in four kernel checks of 40
-/

namespace ThetaLaws.TwoAdic

set_option maxRecDepth 100000

theorem lemma11_dual_4 : ((duals7.drop 160).take 40).all (·.check) = true := by decide +kernel
theorem lemma11_dual_5 : ((duals7.drop 200).take 40).all (·.check) = true := by decide +kernel
theorem lemma11_dual_6 : ((duals7.drop 240).take 40).all (·.check) = true := by decide +kernel
theorem lemma11_dual_7 : (duals7.drop 280).all (·.check) = true := by decide +kernel

end ThetaLaws.TwoAdic
