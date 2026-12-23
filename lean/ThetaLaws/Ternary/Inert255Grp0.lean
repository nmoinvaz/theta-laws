import ThetaLaws.Ternary.Inert255Def

/-!
# Law (255), Step 5: `group_ok` and `hcos_stab` for `0 ≤ g < 48`

The identity, inverse and closure checks of `Γ₀` and the stabilizer check of `hcos`, by kernel evaluation, at the `g`
of the block. `Inert255.lean` joins the blocks into `group_ok` and `hcos_stab`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Ternary.Inert255

theorem group_blk_0 :
    ∀ j, j < 48 → mul 0 (0 + j) = 0 + j ∧ mul (0 + j) 0 = 0 + j ∧
      mul (0 + j) (ginv (0 + j)) = 0 ∧ ginv (0 + j) < 96 := by
  decide +kernel

theorem mul_blk_0 : ∀ j, j < 48 → ∀ h, h < 96 → mul (0 + j) h < 96 := by
  decide +kernel

theorem hcos_blk_0 : ∀ j, j < 48 → ∀ i, i < 3 → pm (gs (hcos (0 + j) i)) 0 = 0 := by
  decide +kernel

end ThetaLaws.Ternary.Inert255

#print axioms ThetaLaws.Ternary.Inert255.group_blk_0
#print axioms ThetaLaws.Ternary.Inert255.mul_blk_0
#print axioms ThetaLaws.Ternary.Inert255.hcos_blk_0
