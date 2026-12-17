import ThetaLaws.TwoAdic.Redei3

/-!
# Lemma 12: the 56 formal cases

Each case of `redei3.part3`: the Selmer form has the page's `s`, after `x ↦ x²` in half the cases, both reduce, the
results are equivalent, and the Selmer side has one zero column more. In two kernel checks of 28 cases.
-/

namespace ThetaLaws.TwoAdic

set_option maxRecDepth 100000

theorem lemma12_cases_0 : (cases3.take 28).all (fun c => c.check) = true := by decide +kernel
theorem lemma12_cases_1 : (cases3.drop 28).all (fun c => c.check) = true := by decide +kernel

theorem cases3_length : cases3.length = 56 := by decide

/-- half the cases need the Frobenius -/
theorem cases3_frob : (cases3.filter (·.frob)).length = 28 := by decide +kernel

/-- **All 56 cases of Lemma 12 pass** -/
theorem lemma12_cases : ∀ c ∈ cases3, c.check = true := by
  have h : cases3.all (fun c => c.check) = true := by
    rw [← List.take_append_drop 28 cases3, List.all_append, lemma12_cases_0, lemma12_cases_1]; rfl
  exact fun c hc => List.all_eq_true.mp h c hc

end ThetaLaws.TwoAdic
