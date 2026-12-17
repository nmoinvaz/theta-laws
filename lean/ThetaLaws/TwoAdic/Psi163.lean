import ThetaLaws.TwoAdic.InertData

/-!
# `Ψ` at d = 163, checked at every case

The tables at d = 163 pass Lean's checks, and Lean's `psi` equals the `Ψ` of `inert1.py` (`Psi.dim`, exported as
`psiTab163`) at all 16,384 cases, in eight chunks of 2,048 for the kernel.
-/

namespace ThetaLaws.TwoAdic

/-- the entered tables at d = 163 pass the checks of `InertTables.ok` -/
theorem tables163_ok : tables163.ok = true := by decide +kernel

theorem psiTab163_0 : psiMatches tables163 psiTab163 (unitChunk 0) = true := by decide +kernel

theorem psiTab163_1 : psiMatches tables163 psiTab163 (unitChunk 1) = true := by decide +kernel

theorem psiTab163_2 : psiMatches tables163 psiTab163 (unitChunk 2) = true := by decide +kernel

theorem psiTab163_3 : psiMatches tables163 psiTab163 (unitChunk 3) = true := by decide +kernel

theorem psiTab163_4 : psiMatches tables163 psiTab163 (unitChunk 4) = true := by decide +kernel

theorem psiTab163_5 : psiMatches tables163 psiTab163 (unitChunk 5) = true := by decide +kernel

theorem psiTab163_6 : psiMatches tables163 psiTab163 (unitChunk 6) = true := by decide +kernel

theorem psiTab163_7 : psiMatches tables163 psiTab163 (unitChunk 7) = true := by decide +kernel

/-- Lean's `Ψ` equals the `Ψ` of `inert1.py` at all 16,384 cases at d = 163 -/
theorem psi_tab163 : psiMatches tables163 psiTab163 unitClasses = true :=
  allCases_of_chunks psiTab163_0 psiTab163_1 psiTab163_2 psiTab163_3 psiTab163_4 psiTab163_5 psiTab163_6 psiTab163_7

end ThetaLaws.TwoAdic
