import ThetaLaws.Ternary.Inert255Def

/-!
# Law (255), Step 5: `group_ok` and `hcos_stab` for `48 ≤ g < 96`

The identity, inverse and closure checks of `Γ₀` and the stabilizer check of `hcos`, by kernel evaluation, at the `g`
of the block. `Inert255.lean` joins the blocks into `group_ok` and `hcos_stab`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Ternary.Inert255

theorem group_blk_1 :
    ∀ j, j < 48 → mul 0 (48 + j) = 48 + j ∧ mul (48 + j) 0 = 48 + j ∧
      mul (48 + j) (ginv (48 + j)) = 0 ∧ ginv (48 + j) < 96 := by
  decide +kernel

theorem mul_blk_1 : ∀ j, j < 48 → ∀ h, h < 96 → mul (48 + j) h < 96 := by
  decide +kernel

theorem hcos_blk_1 : ∀ j, j < 48 → ∀ i, i < 3 → pm (gs (hcos (48 + j) i)) 0 = 0 := by
  decide +kernel

end ThetaLaws.Ternary.Inert255

#print axioms ThetaLaws.Ternary.Inert255.group_blk_1
#print axioms ThetaLaws.Ternary.Inert255.mul_blk_1
#print axioms ThetaLaws.Ternary.Inert255.hcos_blk_1
