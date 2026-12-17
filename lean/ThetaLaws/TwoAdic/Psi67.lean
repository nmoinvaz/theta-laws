import ThetaLaws.TwoAdic.InertData

/-!
# `Ψ` at d = 67, checked at every case

The tables at d = 67 pass Lean's checks, and Lean's `psi` equals the `Ψ` of `inert1.py` (`Psi.dim`, exported as
`psiTab67`) at all 16,384 cases, in eight chunks of 2,048 for the kernel.
-/

namespace ThetaLaws.TwoAdic

/-- the entered tables at d = 67 pass the checks of `InertTables.ok` -/
theorem tables67_ok : tables67.ok = true := by decide +kernel

theorem psiTab67_0 : psiMatches tables67 psiTab67 (unitChunk 0) = true := by decide +kernel

theorem psiTab67_1 : psiMatches tables67 psiTab67 (unitChunk 1) = true := by decide +kernel

theorem psiTab67_2 : psiMatches tables67 psiTab67 (unitChunk 2) = true := by decide +kernel

theorem psiTab67_3 : psiMatches tables67 psiTab67 (unitChunk 3) = true := by decide +kernel

theorem psiTab67_4 : psiMatches tables67 psiTab67 (unitChunk 4) = true := by decide +kernel

theorem psiTab67_5 : psiMatches tables67 psiTab67 (unitChunk 5) = true := by decide +kernel

theorem psiTab67_6 : psiMatches tables67 psiTab67 (unitChunk 6) = true := by decide +kernel

theorem psiTab67_7 : psiMatches tables67 psiTab67 (unitChunk 7) = true := by decide +kernel

/-- Lean's `Ψ` equals the `Ψ` of `inert1.py` at all 16,384 cases at d = 67 -/
theorem psi_tab67 : psiMatches tables67 psiTab67 unitClasses = true :=
  allCases_of_chunks psiTab67_0 psiTab67_1 psiTab67_2 psiTab67_3 psiTab67_4 psiTab67_5 psiTab67_6 psiTab67_7

end ThetaLaws.TwoAdic
