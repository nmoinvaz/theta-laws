import ThetaLaws.TwoAdic.InertData

/-!
# `Ψ` at d = 43, checked at every case

The tables at d = 43 pass Lean's checks, and Lean's `psi` equals the `Ψ` of `inert1.py` (`Psi.dim`, exported as
`psiTab43`) at all 16,384 cases, in eight chunks of 2,048 for the kernel.
-/

namespace ThetaLaws.TwoAdic

/-- the entered tables at d = 43 pass the checks of `InertTables.ok` -/
theorem tables43_ok : tables43.ok = true := by decide +kernel

theorem psiTab43_0 : psiMatches tables43 psiTab43 (unitChunk 0) = true := by decide +kernel

theorem psiTab43_1 : psiMatches tables43 psiTab43 (unitChunk 1) = true := by decide +kernel

theorem psiTab43_2 : psiMatches tables43 psiTab43 (unitChunk 2) = true := by decide +kernel

theorem psiTab43_3 : psiMatches tables43 psiTab43 (unitChunk 3) = true := by decide +kernel

theorem psiTab43_4 : psiMatches tables43 psiTab43 (unitChunk 4) = true := by decide +kernel

theorem psiTab43_5 : psiMatches tables43 psiTab43 (unitChunk 5) = true := by decide +kernel

theorem psiTab43_6 : psiMatches tables43 psiTab43 (unitChunk 6) = true := by decide +kernel

theorem psiTab43_7 : psiMatches tables43 psiTab43 (unitChunk 7) = true := by decide +kernel

/-- Lean's `Ψ` equals the `Ψ` of `inert1.py` at all 16,384 cases at d = 43 -/
theorem psi_tab43 : psiMatches tables43 psiTab43 unitClasses = true :=
  allCases_of_chunks psiTab43_0 psiTab43_1 psiTab43_2 psiTab43_3 psiTab43_4 psiTab43_5 psiTab43_6 psiTab43_7

end ThetaLaws.TwoAdic
