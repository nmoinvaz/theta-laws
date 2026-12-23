import ThetaLaws.Congruences.Quartic

/-!
# Models of the hypotheses: the tables and the form of `symbol4`

The definitions behind `symbol4` of `Models.lean`: the exponents `chi` of the units mod 32 (`chiTab`), `homAt` and
`homRange` that test them on every pair, and the bilinear form `form` with PARI's matrix `mm`. The checks are in
`ModelsHom0.lean` to `ModelsHom15.lean` (blocks of `homRangeN`) and `ModelsPari.lean` (`pari_values`), and
`Models.lean` joins them. See `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruences.Models

open ThetaLaws.Congruences

/-! ## Tables -/

/-- the exponents `(e₀, e₁, e₂)` of a unit `i^{e₀} (3i)^{e₁} (1 + 2i)^{e₂}` mod 32, each mod 4, in 6 bits per code -/
def chiTab : Nat :=
  0x3e02401900903402e01300303e02401900903402e013003480e805c0d40600c00740fc0480e805c0d40600c00740fc001c02103100c01602b03b00601c02103100c01602b03b006b40a80a00bc09c0800880940b40a80a00bc09c080088094003302301e00403902901400e03302301e00403902901400edc0540e00400f407c0c80680dc0540e00400f407c0c8068001b02603c00101102c03600b01b02603c00101102c03600b2003c01c00000801403402802003c01c000008014034028003402e01300303e02401900903402e01300303e024019009600c00740fc0480e805c0d40600c00740fc0480e805c0d4001602b03b00601c02103100c01602b03b00601c02103100c9c0800880940b40a80a00bc09c0800880940b40a80a00bc003902901400e03302301e00403902901400e03302301e004f407c0c80680dc0540e00400f407c0c80680dc0540e0040001102c03600b01b02603c00101102c03600b01b02603c0010801403402802003c01c00000801403402802003c01c000003e02401900903402e01300303e02401900903402e013003480e805c0d40600c00740fc0480e805c0d40600c00740fc001c02103100c01602b03b00601c02103100c01602b03b006b40a80a00bc09c0800880940b40a80a00bc09c080088094003302301e00403902901400e03302301e00403902901400edc0540e00400f407c0c80680dc0540e00400f407c0c8068001b02603c00101102c03600b01b02603c00101102c03600b2003c01c00000801403402802003c01c000008014034028003402e01300303e02401900903402e01300303e024019009600c00740fc0480e805c0d40600c00740fc0480e805c0d4001602b03b00601c02103100c01602b03b00601c02103100c9c0800880940b40a80a00bc09c0800880940b40a80a00bc003902901400e03302301e00403902901400e03302301e004f407c0c80680dc0540e00400f407c0c80680dc0540e0040001102c03600b01b02603c00101102c03600b01b02603c0010801403402802003c01c00000801403402802003c01c0000

/-- the `k`-th exponent mod 4 -/
def chi (k y : Nat) : Fin 4 := Fin.ofNat 4 (chiTab >>> (6 * y + 2 * k))

def unitB (y : Nat) : Bool := y < 1024 && (y % 32 + y / 32) % 2 == 1

/-- the exponents add on `y z` for every unit `z` -/
def homAt (y : Nat) : Bool :=
  (List.range 1024).all fun z => !unitB z ||
    (chi 0 (Quartic.mul32 y z) == chi 0 y + chi 0 z && chi 1 (Quartic.mul32 y z) == chi 1 y + chi 1 z &&
      chi 2 (Quartic.mul32 y z) == chi 2 y + chi 2 z)

def homRange (s : Nat) : Bool := (List.range' s 256).all fun y => !unitB y || homAt y

def homRangeN (s n : Nat) : Bool := (List.range' s n).all fun y => !unitB y || homAt y

theorem homRangeN_four (s : Nat) (h0 : homRangeN s 64 = true) (h1 : homRangeN (s + 64) 64 = true)
    (h2 : homRangeN (s + 128) 64 = true) (h3 : homRangeN (s + 192) 64 = true) : homRange s = true := by
  simp only [homRange, homRangeN, List.all_eq_true, List.mem_range'_1] at *
  intro y hy
  by_cases c0 : y < s + 64
  · exact h0 y ⟨hy.1, c0⟩
  by_cases c1 : y < s + 128
  · exact h1 y ⟨by omega, by omega⟩
  by_cases c2 : y < s + 192
  · exact h2 y ⟨by omega, by omega⟩
  · exact h3 y ⟨by omega, by omega⟩

/-- `S4` on `i, 3i, 1 + 2i` and `1 + i`: rows 0, 1, 2 and 5 -/
def mm (i j : Nat) : Fin 4 := Fin.ofNat 4 (Quartic.s4 (if i = 3 then 5 else i) j)

/-- the coordinates of `(1 + i)^α y`: the three exponents of `y` and `α`, mod 4 -/
def vec (a : Nat × Nat) (i : Nat) : Fin 4 := if i = 3 then Fin.ofNat 4 a.1 else chi i a.2

def row (b : Nat × Nat) (i : Nat) : Fin 4 :=
  vec b 0 * mm i 0 + vec b 1 * mm i 1 + vec b 2 * mm i 2 + vec b 3 * mm i 3

/-- the bilinear form with matrix `mm` -/
def form (a b : Nat × Nat) : Fin 4 :=
  vec a 0 * row b 0 + vec a 1 * row b 1 + vec a 2 * row b 2 + vec a 3 * row b 3

end ThetaLaws.Congruences.Models
