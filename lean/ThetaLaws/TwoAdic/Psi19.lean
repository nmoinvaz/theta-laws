import ThetaLaws.TwoAdic.InertData

/-!
# `Ψ` at d = 19, checked at every case

The tables at d = 19 pass Lean's checks, and Lean's `psi` equals the `Ψ` of `inert1.py` (`Psi.dim`, exported as
`psiTab19`) at all 16,384 cases, in eight chunks of 2,048 for the kernel.
-/

namespace ThetaLaws.TwoAdic

/-- the entered tables at d = 19 pass the checks of `InertTables.ok` -/
theorem tables19_ok : tables19.ok = true := by decide +kernel

theorem psiTab19_0 : psiMatches tables19 psiTab19 (unitChunk 0) = true := by decide +kernel

theorem psiTab19_1 : psiMatches tables19 psiTab19 (unitChunk 1) = true := by decide +kernel

theorem psiTab19_2 : psiMatches tables19 psiTab19 (unitChunk 2) = true := by decide +kernel

theorem psiTab19_3 : psiMatches tables19 psiTab19 (unitChunk 3) = true := by decide +kernel

theorem psiTab19_4 : psiMatches tables19 psiTab19 (unitChunk 4) = true := by decide +kernel

theorem psiTab19_5 : psiMatches tables19 psiTab19 (unitChunk 5) = true := by decide +kernel

theorem psiTab19_6 : psiMatches tables19 psiTab19 (unitChunk 6) = true := by decide +kernel

theorem psiTab19_7 : psiMatches tables19 psiTab19 (unitChunk 7) = true := by decide +kernel

/-- Lean's `Ψ` equals the `Ψ` of `inert1.py` at all 16,384 cases at d = 19 -/
theorem psi_tab19 : psiMatches tables19 psiTab19 unitClasses = true :=
  allCases_of_chunks psiTab19_0 psiTab19_1 psiTab19_2 psiTab19_3 psiTab19_4 psiTab19_5 psiTab19_6 psiTab19_7

end ThetaLaws.TwoAdic
