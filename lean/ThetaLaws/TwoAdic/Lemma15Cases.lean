import ThetaLaws.TwoAdic.Lemma15

/-!
# Lemma 15, the cases

The kernel checks of `inert2.py` at the five inert fields: `Ψ` even, each sign law's `solve` line as printed with its
`ν` at every case and generator, and each plain rule at every case. d = 11, 19, 67 have (69)–(70), (75), (88), (89),
(91); d = 43, 163 have (71), (76), (90), (92).
-/

namespace ThetaLaws.TwoAdic

/-- `Ψ` is even at every case, d = 11 -/
theorem psi_even11 : psiEven psiTab11 = true := by decide +kernel

/-- (69) with the first line of (89), d = 11: `(1024, 128, 128, 0)` -/
theorem law69_11 : signCheck tables11 psiTab11 law69 (1024, 128, 128, 0) = true := by decide +kernel

/-- (89), second line, d = 11: `(1024, 128, 128, 0)` -/
theorem law89b_11 : signCheck tables11 psiTab11 law89b (1024, 128, 128, 0) = true := by decide +kernel

/-- (89), third line, d = 11: `(2048, 256, 256, 0)` -/
theorem law89c_11 : signCheck tables11 psiTab11 law89c (2048, 256, 256, 0) = true := by decide +kernel

/-- (75), first line, with (65), d = 11: `(4096, 32, 32, 0)` -/
theorem law75a_11 : signCheck tables11 psiTab11 law75a (4096, 32, 32, 0) = true := by decide +kernel

/-- (75), second line, d = 11: `(4096, 32, 32, 0)` -/
theorem law75b_11 : signCheck tables11 psiTab11 law75b (4096, 32, 32, 0) = true := by decide +kernel

/-- (91), d = 11: `(64, 32, 32, 0)` -/
theorem law91_11 : signCheck tables11 psiTab11 law91 (64, 32, 32, 0) = true := by decide +kernel

/-- (70), d = 11: `(256, 0)` -/
theorem dom70_11 : ruleCheck tables11 psiTab11 dom70 ruleNoRoot (256, 0) = true := by decide +kernel

/-- (88), d = 11: `(4096, 0)` -/
theorem dom88_11 : ruleCheck tables11 psiTab11 dom88 ruleNoRoot (4096, 0) = true := by decide +kernel

/-- `Ψ` is even at every case, d = 19 -/
theorem psi_even19 : psiEven psiTab19 = true := by decide +kernel

/-- (69) with the first line of (89), d = 19: `(1024, 128, 128, 0)` -/
theorem law69_19 : signCheck tables19 psiTab19 law69 (1024, 128, 128, 0) = true := by decide +kernel

/-- (89), second line, d = 19: `(1024, 128, 128, 0)` -/
theorem law89b_19 : signCheck tables19 psiTab19 law89b (1024, 128, 128, 0) = true := by decide +kernel

/-- (89), third line, d = 19: `(2048, 256, 256, 0)` -/
theorem law89c_19 : signCheck tables19 psiTab19 law89c (2048, 256, 256, 0) = true := by decide +kernel

/-- (75), first line, with (65), d = 19: `(4096, 32, 32, 0)` -/
theorem law75a_19 : signCheck tables19 psiTab19 law75a (4096, 32, 32, 0) = true := by decide +kernel

/-- (75), second line, d = 19: `(4096, 32, 32, 0)` -/
theorem law75b_19 : signCheck tables19 psiTab19 law75b (4096, 32, 32, 0) = true := by decide +kernel

/-- (91), d = 19: `(64, 32, 32, 0)` -/
theorem law91_19 : signCheck tables19 psiTab19 law91 (64, 32, 32, 0) = true := by decide +kernel

/-- (70), d = 19: `(256, 0)` -/
theorem dom70_19 : ruleCheck tables19 psiTab19 dom70 ruleNoRoot (256, 0) = true := by decide +kernel

/-- (88), d = 19: `(4096, 0)` -/
theorem dom88_19 : ruleCheck tables19 psiTab19 dom88 ruleNoRoot (4096, 0) = true := by decide +kernel

/-- `Ψ` is even at every case, d = 67 -/
theorem psi_even67 : psiEven psiTab67 = true := by decide +kernel

/-- (69) with the first line of (89), d = 67: `(1024, 128, 128, 0)` -/
theorem law69_67 : signCheck tables67 psiTab67 law69 (1024, 128, 128, 0) = true := by decide +kernel

/-- (89), second line, d = 67: `(1024, 128, 128, 0)` -/
theorem law89b_67 : signCheck tables67 psiTab67 law89b (1024, 128, 128, 0) = true := by decide +kernel

/-- (89), third line, d = 67: `(2048, 256, 256, 0)` -/
theorem law89c_67 : signCheck tables67 psiTab67 law89c (2048, 256, 256, 0) = true := by decide +kernel

/-- (75), first line, with (65), d = 67: `(4096, 32, 32, 0)` -/
theorem law75a_67 : signCheck tables67 psiTab67 law75a (4096, 32, 32, 0) = true := by decide +kernel

/-- (75), second line, d = 67: `(4096, 32, 32, 0)` -/
theorem law75b_67 : signCheck tables67 psiTab67 law75b (4096, 32, 32, 0) = true := by decide +kernel

/-- (91), d = 67: `(64, 32, 32, 0)` -/
theorem law91_67 : signCheck tables67 psiTab67 law91 (64, 32, 32, 0) = true := by decide +kernel

/-- (70), d = 67: `(256, 0)` -/
theorem dom70_67 : ruleCheck tables67 psiTab67 dom70 ruleNoRoot (256, 0) = true := by decide +kernel

/-- (88), d = 67: `(4096, 0)` -/
theorem dom88_67 : ruleCheck tables67 psiTab67 dom88 ruleNoRoot (4096, 0) = true := by decide +kernel

/-- `Ψ` is even at every case, d = 43 -/
theorem psi_even43 : psiEven psiTab43 = true := by decide +kernel

/-- (71), first line, d = 43: `(64, 32, 32, 0)` -/
theorem law71a_43 : signCheck tables43 psiTab43 law71a (64, 32, 32, 0) = true := by decide +kernel

/-- (76), first line, with (66), d = 43: `(1024, 8, 8, 0)` -/
theorem law76a_43 : signCheck tables43 psiTab43 law76a (1024, 8, 8, 0) = true := by decide +kernel

/-- (76), second line, d = 43: `(1024, 8, 8, 0)` -/
theorem law76b_43 : signCheck tables43 psiTab43 law76b (1024, 8, 8, 0) = true := by decide +kernel

/-- (92), d = 43: `(16, 8, 8, 0)` -/
theorem law92_43 : signCheck tables43 psiTab43 law92 (16, 8, 8, 0) = true := by decide +kernel

/-- (71), second line, d = 43: `(16, 0)` -/
theorem dom71b_43 : ruleCheck tables43 psiTab43 dom71b ruleTwo (16, 0) = true := by decide +kernel

/-- (90), d = 43: `(256, 0)` -/
theorem dom90_43 : ruleCheck tables43 psiTab43 dom90 ruleTwo (256, 0) = true := by decide +kernel

/-- `Ψ` is even at every case, d = 163 -/
theorem psi_even163 : psiEven psiTab163 = true := by decide +kernel

/-- (71), first line, d = 163: `(64, 32, 32, 0)` -/
theorem law71a_163 : signCheck tables163 psiTab163 law71a (64, 32, 32, 0) = true := by decide +kernel

/-- (76), first line, with (66), d = 163: `(1024, 8, 8, 0)` -/
theorem law76a_163 : signCheck tables163 psiTab163 law76a (1024, 8, 8, 0) = true := by decide +kernel

/-- (76), second line, d = 163: `(1024, 8, 8, 0)` -/
theorem law76b_163 : signCheck tables163 psiTab163 law76b (1024, 8, 8, 0) = true := by decide +kernel

/-- (92), d = 163: `(16, 8, 8, 0)` -/
theorem law92_163 : signCheck tables163 psiTab163 law92 (16, 8, 8, 0) = true := by decide +kernel

/-- (71), second line, d = 163: `(16, 0)` -/
theorem dom71b_163 : ruleCheck tables163 psiTab163 dom71b ruleTwo (16, 0) = true := by decide +kernel

/-- (90), d = 163: `(256, 0)` -/
theorem dom90_163 : ruleCheck tables163 psiTab163 dom90 ruleTwo (256, 0) = true := by decide +kernel

end ThetaLaws.TwoAdic
