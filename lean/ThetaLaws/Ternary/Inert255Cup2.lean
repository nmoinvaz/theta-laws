import ThetaLaws.Ternary.Inert255Def

/-!
# Law (255), Step 5: `cup_eq_cor` for `32 ≤ g < 48`

`cup g h = cor g h` at the 1536 pairs with `g` in the block and `h < 96`, by kernel evaluation. `Inert255.lean`
joins the blocks into `cup_eq_cor`; see `docs/lean-2.md`.
-/

namespace ThetaLaws.Ternary.Inert255

theorem cup_cor_2 : ∀ j, j < 16 → ∀ h, h < 96 → cup (32 + j) h = cor (32 + j) h := by
  decide +kernel

end ThetaLaws.Ternary.Inert255

#print axioms ThetaLaws.Ternary.Inert255.cup_cor_2
