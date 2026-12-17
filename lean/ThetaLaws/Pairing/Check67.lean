import ThetaLaws.Pairing.Local67

/-!
# The exhaustive check of (67)

The identity of `Local67.lean` at every class `(b₀, b₁) mod 64` at each place over 2: `64² = 4,096` classes per
place, of which the 2,048 at `z₇` and 1,536 at `z̄₇` with `λ ≡ 1 (mod 4)` are tested and the rest skipped. A control:
without `(γσ, β)_w` the identity fails at both places.
-/

namespace ThetaLaws.Pairing.P67

theorem nClasses_eq : nClasses false = 2048 ∧ nClasses true = 1536 := by decide +kernel

/-- **the check at `z₇`** -/
theorem checkZ : allClasses false = true := by decide +kernel

/-- **the check at `z̄₇`** -/
theorem checkZb : allClasses true = true := by decide +kernel

/-- the control at `z₇`: `β = 1 + 2σ` -/
theorem control_z : okClassCtrl false 1 2 = false := by decide +kernel

/-- the control at `z̄₇`: `β = 1 + ω` -/
theorem control_zb : okClassCtrl true 1 1 = false := by decide +kernel

end ThetaLaws.Pairing.P67
