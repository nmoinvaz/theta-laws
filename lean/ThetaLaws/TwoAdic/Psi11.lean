import ThetaLaws.TwoAdic.InertData

/-!
# `Ψ` at d = 11, checked at every case

The tables at d = 11 pass Lean's checks, and Lean's `psi` equals the `Ψ` of `inert1.py` (`Psi.dim`, exported as
`psiTab11`) at all 16,384 cases, in eight chunks of 2,048 for the kernel.
-/

namespace ThetaLaws.TwoAdic

/-- the entered tables at d = 11 pass the checks of `InertTables.ok` -/
theorem tables11_ok : tables11.ok = true := by decide +kernel

theorem psiTab11_0 : psiMatches tables11 psiTab11 (unitChunk 0) = true := by decide +kernel

theorem psiTab11_1 : psiMatches tables11 psiTab11 (unitChunk 1) = true := by decide +kernel

theorem psiTab11_2 : psiMatches tables11 psiTab11 (unitChunk 2) = true := by decide +kernel

theorem psiTab11_3 : psiMatches tables11 psiTab11 (unitChunk 3) = true := by decide +kernel

theorem psiTab11_4 : psiMatches tables11 psiTab11 (unitChunk 4) = true := by decide +kernel

theorem psiTab11_5 : psiMatches tables11 psiTab11 (unitChunk 5) = true := by decide +kernel

theorem psiTab11_6 : psiMatches tables11 psiTab11 (unitChunk 6) = true := by decide +kernel

theorem psiTab11_7 : psiMatches tables11 psiTab11 (unitChunk 7) = true := by decide +kernel

/-- Lean's `Ψ` equals the `Ψ` of `inert1.py` at all 16,384 cases at d = 11 -/
theorem psi_tab11 : psiMatches tables11 psiTab11 unitClasses = true :=
  allCases_of_chunks psiTab11_0 psiTab11_1 psiTab11_2 psiTab11_3 psiTab11_4 psiTab11_5 psiTab11_6 psiTab11_7

end ThetaLaws.TwoAdic
