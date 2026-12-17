import ThetaLaws.Pairing.Local82

/-!
# The exhaustive check of (82)

Both identities of `Local82.lean` at every class `(b₀ mod ν⁸, b₁ mod ν⁸)` with `b₀` a unit: `8 · 16 · 256 = 32,768`
classes per row, of which the 8,192 with `N(β) ≡ 9 (mod 16)` are tested and the rest skipped. The classes are split by
`b₀.a mod 16` into eight kernel `decide` checks per row. A control: row (I) with `(X, ν)_ν` for `(X, -ν)_ν` fails.
-/

namespace ThetaLaws.Pairing

open Zn

theorem checkI_1 : chunk okI 1 = true := by decide +kernel

theorem checkI_3 : chunk okI 3 = true := by decide +kernel

theorem checkI_5 : chunk okI 5 = true := by decide +kernel

theorem checkI_7 : chunk okI 7 = true := by decide +kernel

theorem checkI_9 : chunk okI 9 = true := by decide +kernel

theorem checkI_11 : chunk okI 11 = true := by decide +kernel

theorem checkI_13 : chunk okI 13 = true := by decide +kernel

theorem checkI_15 : chunk okI 15 = true := by decide +kernel

theorem checkII_1 : chunk okII 1 = true := by decide +kernel

theorem checkII_3 : chunk okII 3 = true := by decide +kernel

theorem checkII_5 : chunk okII 5 = true := by decide +kernel

theorem checkII_7 : chunk okII 7 = true := by decide +kernel

theorem checkII_9 : chunk okII 9 = true := by decide +kernel

theorem checkII_11 : chunk okII 11 = true := by decide +kernel

theorem checkII_13 : chunk okII 13 = true := by decide +kernel

theorem checkII_15 : chunk okII 15 = true := by decide +kernel


/-- the control: row (I) with `(X, ν)_ν` in place of `(X, -ν)_ν` -/
def okIctrl (b0 b1 : Zn) : Bool :=
  let lm := lam 1 b0 b1
  !classB lm || (isUnit lm && inMask5 sqMask (ofInt (xOf lm) * lm) &&
    firstSome (symIm nuMask b0 b1) (candsI (xOf lm)) == some (critL 1 b0 b1))

theorem control_fails : chunk okIctrl 1 = false := by decide +kernel

end ThetaLaws.Pairing
