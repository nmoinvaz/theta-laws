import ThetaLaws.TwoAdic.Redei7

/-!
# Lemma 11: the 160 formal cases

Each case of `redei7.part3` at the `iso` it takes: the Selmer form has the page's `s`, both reduce, the results are
equivalent, and the Selmer side has `1 − δ` more zero columns. In four kernel checks of 40 cases.
-/

namespace ThetaLaws.TwoAdic

set_option maxRecDepth 100000

theorem lemma11_cases_0 : ((cases7.drop 0).take 40).all (fun c => c.check c.iso) = true := by decide +kernel
theorem lemma11_cases_1 : ((cases7.drop 40).take 40).all (fun c => c.check c.iso) = true := by decide +kernel
theorem lemma11_cases_2 : ((cases7.drop 80).take 40).all (fun c => c.check c.iso) = true := by decide +kernel
theorem lemma11_cases_3 : (cases7.drop 120).all (fun c => c.check c.iso) = true := by decide +kernel

/-- **All 160 cases of Lemma 11 pass** -/
theorem lemma11_cases : ∀ c ∈ cases7, c.check c.iso = true :=
  all_of_chunks cases7 _ lemma11_cases_0 lemma11_cases_1 lemma11_cases_2 lemma11_cases_3

end ThetaLaws.TwoAdic
