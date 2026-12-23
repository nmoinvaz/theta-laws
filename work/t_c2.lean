import ThetaLaws.Ternary.Inert261B
import ThetaLaws.Ternary.Inert261Gen

/-!
# Law (261): the bitmask counts are the counts of the general file

`inert-261.md`, claim 5 of the Statement. `Inert261B.lean` counts `#ker B`, `#ker Φᵀ` and `#rad_N(C)` over `Nat` bitmasks
and checks `#ker B = #ker Φᵀ · #rad_N(C)` by enumeration at `a ≤ 2`, `k ≤ 4`. `Inert261Gen.lean` proves the identity
at every size, with counts over `Vec n = Fin n → Bool`. Here `phiOf a k p` and `cOf k c` are the matrices that the codes
`p` and `c` of `Inert261B` denote, and `join_*` proves, at every code and every size that `Inert261B` covers, that
`kerB`, `kerT` and `radN` of `Inert261B` equal those of `Inert261Gen`. So `Inert261Gen.bordered` gives
`Inert261B.countOk` at those sizes (`countOk_of_join`), and the enumeration of `Inert261B` is a check of the general
theorem's reading of the page, not an independent identity.

`dimension_form` states the identity in dimensions: `#ker Φᵀ` and `#rad_N(C)` are powers of 2, as sizes of subspaces
(`pow2_of_closed`), so `#ker B = 2^(e₁ + e₂)` for `#ker Φᵀ = 2^{e₁}` and `#rad_N(C) = 2^{e₂}`. That `e₁ = a - v` with
`v = rank Φ` is the rank-nullity count for `Φᵀ`; it is not proved here.

The `mutant_*` theorems show that the bit order of `Φ`, the transposed index of `C` and a diagonal of `C` that is not
zero each break the equality of the counts.
-/

namespace ThetaLaws.Ternary.Inert261Join

open ThetaLaws.Ternary
open ThetaLaws.Ternary.Inert261B (tri)

/-- the matrix `Φ` of the code `p`: row `i` is the bits `k i, …, k i + k - 1` of `p` -/
def phiOf (a k p : Nat) : Inert261Gen.Mat a k := fun i j => (p >>> (k * i.val + j.val)) % 2 == 1

/-- the alternating matrix of the code `c`: entry `(i, j)` is the bit `tri k i j` for `i < j`, symmetric, zero diagonal -/
def cOf (k c : Nat) : Inert261Gen.Mat k k := fun i j =>
  i.val != j.val && (c >>> (if i.val < j.val then tri k i.val j.val else tri k j.val i.val)) % 2 == 1

def joinAt (a k p c : Nat) : Bool :=
  Inert261B.kerB a k p c == Inert261Gen.kerB (phiOf a k p) (cOf k c) &&
  Inert261B.kerT a k p == Inert261Gen.kerT (phiOf a k p) &&
  Inert261B.radN a k p c == Inert261Gen.radN (phiOf a k p) (cOf k c)

/-- `joinAt` at the codes `p` in `[lo, hi)` and every code `c` -/
def joinOk (a k lo hi : Nat) : Bool :=
  (List.range' lo (hi - lo)).all fun p => (List.range (2 ^ (k * (k - 1) / 2))).all fun c => joinAt a k p c

set_option maxRecDepth 100000

theorem join_1_4_0 : joinOk 1 4 0 2 = true := by decide +kernel
theorem join_1_4_1 : joinOk 1 4 2 4 = true := by decide +kernel
theorem join_1_4_2 : joinOk 1 4 4 6 = true := by decide +kernel
theorem join_1_4_3 : joinOk 1 4 6 8 = true := by decide +kernel
theorem join_1_4_4 : joinOk 1 4 8 10 = true := by decide +kernel
theorem join_1_4_5 : joinOk 1 4 10 12 = true := by decide +kernel
theorem join_1_4_6 : joinOk 1 4 12 14 = true := by decide +kernel
theorem join_1_4_7 : joinOk 1 4 14 16 = true := by decide +kernel

end ThetaLaws.Ternary.Inert261Join
