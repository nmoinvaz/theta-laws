import ThetaLaws.Congruences.Quartic
import ThetaLaws.Congruences.RootSplit
import ThetaLaws.Congruences.RootEis
import ThetaLaws.Congruences.RootRam
import ThetaLaws.Congruences.TheoremC

/-!
# The hypotheses can hold

A theorem whose hypotheses contradict each other says nothing, and a clean build cannot tell. Here the structures of
this library get models:

* `symbol4`: a `Symbol4`. A pairing bimultiplicative on units mod 32 is fixed by its values on `i, 3i, 1 + 2i` and
  `1 + i`; mod 4 the orders `4, 8, 16` of the units put no condition on them. So rows `i, 3i, 1 + 2i, 1 + i` of `S4`
  define it, and the rows `-1 = i²` and `i` must follow: they do. `chi` gives the exponents of the three units mod 4,
  checked to be characters on every pair of units.
* `sym7`, `tame3`: `Sym7` and `NeukirchTame` at the formulas they cite.
* `theoremC_model`: Theorem C's hypotheses in `ℚ`, with the zero ideal.

`Symbol2` has its models in `RootInert`, `RootRam` and `RootEis` (`symbol2_nonempty`).
-/

namespace ThetaLaws.Congruences.Models

open ThetaLaws.Congruences

/-! ## `Symbol4` -/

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

theorem hom0 : homRange 0 = true := by decide +kernel
theorem hom1 : homRange 256 = true := by decide +kernel
theorem hom2 : homRange 512 = true := by decide +kernel
theorem hom3 : homRange 768 = true := by decide +kernel

theorem unitB_of {y : Nat} (h : Quartic.isU y) : unitB y = true := by
  simp only [unitB, Quartic.isU] at *
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact h

theorem homAt_of {y : Nat} (h : Quartic.isU y) : homAt y = true := by
  have hu := unitB_of h
  have hr : ∀ s, homRange s = true → s ≤ y → y < s + 256 → homAt y = true := by
    intro s hs h1 h2
    have := List.all_eq_true.1 hs y (List.mem_range'_1.2 ⟨h1, h2⟩)
    simpa [hu] using this
  have hy := h.1
  by_cases h1 : y < 256
  · exact hr 0 hom0 (Nat.zero_le _) h1
  by_cases h2 : y < 512
  · exact hr 256 hom1 (by omega) h2
  by_cases h3 : y < 768
  · exact hr 512 hom2 (by omega) h3
  · exact hr 768 hom3 (by omega) (by omega)

theorem chi_hom {y z : Nat} (hy : Quartic.isU y) (hz : Quartic.isU z) :
    chi 0 (Quartic.mul32 y z) = chi 0 y + chi 0 z ∧ chi 1 (Quartic.mul32 y z) = chi 1 y + chi 1 z ∧
      chi 2 (Quartic.mul32 y z) = chi 2 y + chi 2 z := by
  have := List.all_eq_true.1 (homAt_of hy) z (List.mem_range.2 hz.1)
  simp only [unitB_of hz, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- `S4` on `i, 3i, 1 + 2i` and `1 + i`: rows 0, 1, 2 and 5 -/
def mm (i j : Nat) : Fin 4 := Fin.ofNat 4 (Quartic.s4 (if i = 3 then 5 else i) j)

/-- the coordinates of `(1 + i)^α y`: the three exponents of `y` and `α`, mod 4 -/
def vec (a : Nat × Nat) (i : Nat) : Fin 4 := if i = 3 then Fin.ofNat 4 a.1 else chi i a.2

def row (b : Nat × Nat) (i : Nat) : Fin 4 :=
  vec b 0 * mm i 0 + vec b 1 * mm i 1 + vec b 2 * mm i 2 + vec b 3 * mm i 3

/-- the bilinear form with matrix `mm` -/
def form (a b : Nat × Nat) : Fin 4 :=
  vec a 0 * row b 0 + vec a 1 * row b 1 + vec a 2 * row b 2 + vec a 3 * row b 3

theorem ofNat_add (x y : Nat) : Fin.ofNat 4 (x + y) = Fin.ofNat 4 x + Fin.ofNat 4 y := by
  apply Fin.ext
  simp only [Fin.ofNat, Fin.val_add]
  omega

theorem vec_mul {a b : Nat × Nat} (ha : Quartic.isU a.2) (hb : Quartic.isU b.2) :
    vec (a.1 + b.1, Quartic.mul32 a.2 b.2) 0 = vec a 0 + vec b 0 ∧
      vec (a.1 + b.1, Quartic.mul32 a.2 b.2) 1 = vec a 1 + vec b 1 ∧
      vec (a.1 + b.1, Quartic.mul32 a.2 b.2) 2 = vec a 2 + vec b 2 ∧
      vec (a.1 + b.1, Quartic.mul32 a.2 b.2) 3 = vec a 3 + vec b 3 := by
  obtain ⟨h0, h1, h2⟩ := chi_hom ha hb
  simp only [vec]
  exact ⟨h0, h1, h2, ofNat_add _ _⟩

theorem form_left {a b : Nat × Nat} (c : Nat × Nat) (ha : Quartic.isU a.2) (hb : Quartic.isU b.2) :
    form (a.1 + b.1, Quartic.mul32 a.2 b.2) c = form a c + form b c := by
  obtain ⟨h0, h1, h2, h3⟩ := vec_mul ha hb
  simp only [form]
  rw [h0, h1, h2, h3]
  grind

theorem form_right {a b : Nat × Nat} (c : Nat × Nat) (ha : Quartic.isU a.2) (hb : Quartic.isU b.2) :
    form c (a.1 + b.1, Quartic.mul32 a.2 b.2) = form c a + form c b := by
  obtain ⟨h0, h1, h2, h3⟩ := vec_mul ha hb
  simp only [form, row]
  rw [h0, h1, h2, h3]
  grind

/-- `form` takes PARI's values on the rows and columns of `S4`, rows `-1` and `i` included -/
theorem pari_values :
    ∀ i, i < 6 → ∀ j, j < 4 → (form (Quartic.rowCls i) (Quartic.colCls j)).val = Quartic.s4 i j := by
  decide +kernel

/-- **a quartic symbol at `1 + i`** with PARI's values -/
def symbol4 : Quartic.Symbol4 where
  hb a b := (form a b).val
  lt a b := (form a b).isLt
  mul_left a b c ha hb _ := by rw [form_left c ha hb]; exact Fin.val_add _ _
  mul_right a b c ha hb _ := by rw [form_right c ha hb]; exact Fin.val_add _ _
  pari_hilb4 i j hi hj := pari_values i hi j hj

/-- the hypotheses of `law127_finite` can hold together -/
theorem law127_hyps : Nonempty Quartic.Symbol4 ∧ Nonempty RootRam.F1.Symbol2 :=
  ⟨⟨symbol4⟩, RootRam.symbol2_nonempty.1⟩

/-! ## `Sym7` and `NeukirchTame` -/

/-- Serre's formula at the places over 2, the tame formula at `√-7` -/
def hb7 (i : Nat) (a b : Nat × Nat) : Nat := if i = 2 then PropTEval.tameBit 7 a b else PropTEval.serreBit a b

theorem sym7 : RootSplit.Sym7 hb7 where
  serre_III_1_2 i hi _ _ _ _ := by simp [hb7, show i ≠ 2 by omega]
  neukirch_tame _ _ _ _ := by simp [hb7]

theorem law131_d7_model : RootSplit.checkWith hb7 = true := RootSplit.law131_d7 hb7 sym7

theorem tame3 : RootEis.NeukirchTame (PropTEval.tameBit 3) := fun _ _ _ _ => rfl

/-- the hypotheses of `law133_sqrt3` can hold together -/
theorem law133_hyps : Nonempty RootEis.F3.Symbol2 ∧ RootEis.NeukirchTame (PropTEval.tameBit 3) :=
  ⟨RootEis.symbol2_nonempty, tame3⟩

/-! ## Theorem C -/

open Lean.Grind

theorem ideal_zero : TheoremC.Ideal (fun x : Rat => x = 0) where
  zero := rfl
  add _ _ hx hy := by rw [hx, hy]; grind
  mul _ _ hx := by rw [hx]; grind

/-- `k = 0`, `Ω_p = c = 1`, `E = 1`, `R = 2`, `λ = ε⁻¹ = L = 1`: (4.13) holds in `ℚ`, and so does Theorem C -/
theorem theoremC_model :
    (fun x : Rat => x = 0)
      ((-1) ^ 0 * (TheoremC.fac 0 : Rat) * 1 ^ 0 * 2 * (1 / 2) - 1 * 1 * 1 * 1) :=
  TheoremC.theoremC (fun x : Rat => x = 0) ideal_zero 0 1 1 1 (1 / 2) 2 1 1 1 1 1 1 (-1)
    (by grind) (by grind) (by grind) (by simp only [TheoremC.fac]; grind) (by grind) (by grind)

end ThetaLaws.Congruences.Models
