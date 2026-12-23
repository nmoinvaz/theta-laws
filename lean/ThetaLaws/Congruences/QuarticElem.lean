import ThetaLaws.Congruences.GaussHensel

/-!
# (127): the classes mod 32 of the quartic symbol, from Hensel

`proofs/root-numbers-higher.md`, Proposition Q, and `Quartic.lean`. A field of `Quartic.Symbol4`, bimultiplicativity
on the classes `(1 + i)^α y`, `y` a unit mod 32, rests on [Neukirch II (5.5)]: `1 + 32𝒪 ⊂ K_𝔮^{*4}`. Here that fact is
proved (`GaussHensel.hensel_four`) and the class fields are derived from a symbol on elements.

`ElemSymbol4` is a pairing `hb` on `Nat × GI`, pairs `(α, y)` for `(1 + i)^α y` with `y ∈ ℤ[i]` of odd norm, with
values in `ℤ/4`: bimultiplicative on the exact product of Gaussian integers, and locally constant in `y`: it depends on
`y` only mod `2^N` for some `N`. `slot_inv` shows that then it depends on `y` only mod 32: for `x ≡ x' (mod 32)` the
quotient is `≡ 1 (mod 32)`, a fourth power mod `2^N` by `hensel_four`, and `4 · hb = 0` in `ℤ/4`. `hbC` is the pairing
on the classes `(α, y mod 32)` of `Quartic.lean`, with `y` coded as `a + 32 b`; `hbC_mul_left` and `hbC_mul_right`
are the fields `mul_left` and `mul_right` of `Quartic.Symbol4` (`mul32` and `isU` are copies of those of `Quartic.lean`),
and `hbC_lt` the field `lt`. `model` is a nonzero `ElemSymbol4`, so the hypotheses can hold.

Quartic.lean builds at about 5 GB, so this file does not import it; `Quartic.Symbol4` is built from `hbC` and its
three theorems in the one-line join of the page, which is not built here.

The `mutant_*` theorems: the class of a product is the product of the classes only mod 32 (`ofCode (mul32 y z) ≠
ofCode y * ofCode z`), and with `1` for `31` in `mul32` the congruence fails.
-/

namespace ThetaLaws.Congruences.QuarticElem

open ThetaLaws.Congruences.GaussHensel
open ThetaLaws.Congruences.GaussHensel.GI

/-- units mod 32 as codes `a + 32 b`, `a, b < 32`: the product (copy of `Quartic.mul32`) -/
def mul32 (y z : Nat) : Nat :=
  let a := y % 32
  let b := y / 32
  let e := z % 32
  let f := z / 32
  (a * e + 31 * b * f) % 32 + 32 * ((a * f + b * e) % 32)

/-- `y` codes a unit mod 32 (copy of `Quartic.isU`) -/
def isU (y : Nat) : Prop := y < 1024 ∧ (y % 32 + y / 32) % 2 = 1

/-- the Gaussian integer `a + b i` of the code `a + 32 b` -/
def ofCode (y : Nat) : GI := ⟨((y % 32 : Nat) : Int), ((y / 32 : Nat) : Int)⟩

theorem oddG_ofCode {y : Nat} (h : isU y) : OddG (ofCode y) := by
  obtain ⟨_, h2⟩ := h
  unfold OddG ofCode
  dsimp only
  omega

theorem ofCode_mul32 (y z : Nat) : cg 5 (ofCode (mul32 y z)) (ofCode y * ofCode z) := by
  unfold cg ofCode mul32
  dsimp only
  simp only [mul_re, mul_im, Nat.mul_assoc]
  refine ⟨?_, ?_⟩ <;> simp only [show (2 : Int) ^ 5 = 32 from rfl] <;> omega

theorem oddG_pow' {x : GI} (hx : OddG x) (n : Nat) : OddG (x ^ n) := oddG_pow hx n

/-- a function of the classes `(α, y)` that is additive on products into `ℤ/4` and locally constant in `y` depends on
`y` only mod 32 -/
theorem slot_inv (F : Nat × GI → Nat) (hlt : ∀ a, F a < 4)
    (hmul : ∀ a b, OddG a.2 → OddG b.2 → F (a.1 + b.1, a.2 * b.2) = (F a + F b) % 4)
    (N₀ : Nat) (hcont : ∀ α x x', OddG x → OddG x' → cg N₀ x x' → F (α, x) = F (α, x'))
    (α : Nat) (x x' : GI) (hx : OddG x) (hx' : OddG x') (h : cg 5 x x') : F (α, x) = F (α, x') := by
  obtain ⟨w, hw⟩ := exists_inverse hx (N₀ + 5)
  have hu : cg 5 (x' * w) 1 := cg_trans (cg_mul_right (cg_symm h) w) (cg_mono (by omega) hw)
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hu
  have hre : (32 : Int) ∣ (x' * w).re - 1 := ⟨a, by simpa using ha⟩
  have him : (32 : Int) ∣ (x' * w).im := ⟨b, by simpa using hb⟩
  obtain ⟨z, hz, h8a, h8b⟩ := hensel_four (x' * w) hre him (N₀ + 5)
  have hzo : OddG z := by unfold OddG; omega
  have c1 : cg (N₀ + 5) (z ^ 4 * x) (x' * w * x) := cg_mul_right hz x
  have c2 : cg (N₀ + 5) (x' * w * x) x' := by
    have e : x' * w * x = x' * (x * w) := by grind
    rw [e]
    have := cg_mul_left hw x'
    have e1 : x' * 1 = x' := by grind
    rwa [e1] at this
  have c3 : cg N₀ (z ^ 4 * x) x' := cg_mono (by omega) (cg_trans c1 c2)
  have e0 : z ^ 4 * x = z * (z * (z * (z * x))) := by grind
  have o1 : OddG (z * x) := oddG_mul hzo hx
  have o2 : OddG (z * (z * x)) := oddG_mul hzo o1
  have o3 : OddG (z * (z * (z * x))) := oddG_mul hzo o2
  have s1 := hmul (0, z) (α, x) hzo hx
  have s2 := hmul (0, z) (α, z * x) hzo o1
  have s3 := hmul (0, z) (α, z * (z * x)) hzo o2
  have s4 := hmul (0, z) (α, z * (z * (z * x))) hzo o3
  simp only [Nat.zero_add] at s1 s2 s3 s4
  have l1 := hlt (α, x)
  have l2 := hlt (0, z)
  have hc := hcont α (z ^ 4 * x) x' (oddG_mul (oddG_pow hzo 4) hx) hx' c3
  rw [e0] at hc
  omega

structure ElemSymbol4 where
  hb : Nat × GI → Nat × GI → Nat
  lt : ∀ a b, hb a b < 4
  mul_left : ∀ a b c, OddG a.2 → OddG b.2 → OddG c.2 →
    hb (a.1 + b.1, a.2 * b.2) c = (hb a c + hb b c) % 4
  mul_right : ∀ a b c, OddG a.2 → OddG b.2 → OddG c.2 →
    hb c (a.1 + b.1, a.2 * b.2) = (hb c a + hb c b) % 4
  cont_left : ∃ N, ∀ α x x' c, OddG x → OddG x' → OddG c.2 → cg N x x' → hb (α, x) c = hb (α, x') c
  cont_right : ∃ N, ∀ c α x x', OddG c.2 → OddG x → OddG x' → cg N x x' → hb c (α, x) = hb c (α, x')

namespace ElemSymbol4

variable (E : ElemSymbol4)

theorem inv_left (c : Nat × GI) (hc : OddG c.2) (α : Nat) (x x' : GI) (hx : OddG x) (hx' : OddG x')
    (h : cg 5 x x') : E.hb (α, x) c = E.hb (α, x') c := by
  obtain ⟨N, hN⟩ := E.cont_left
  exact slot_inv (fun a => E.hb a c) (fun a => E.lt a c) (fun a b ha hb => E.mul_left a b c ha hb hc) N
    (fun α x x' hx hx' h => hN α x x' c hx hx' hc h) α x x' hx hx' h

theorem inv_right (c : Nat × GI) (hc : OddG c.2) (α : Nat) (x x' : GI) (hx : OddG x) (hx' : OddG x')
    (h : cg 5 x x') : E.hb c (α, x) = E.hb c (α, x') := by
  obtain ⟨N, hN⟩ := E.cont_right
  exact slot_inv (fun a => E.hb c a) (fun a => E.lt c a) (fun a b ha hb => E.mul_right a b c ha hb hc) N
    (fun α x x' hx hx' h => hN c α x x' hc hx hx' h) α x x' hx hx' h

/-- the pairing on the classes `(α, y)`, `y` coded mod 32 -/
def hbC (a b : Nat × Nat) : Nat := E.hb (a.1, ofCode a.2) (b.1, ofCode b.2)

theorem hbC_lt (a b : Nat × Nat) : E.hbC a b < 4 := E.lt _ _

theorem hbC_mul_left (a b c : Nat × Nat) (ha : isU a.2) (hb : isU b.2) (hc : isU c.2) :
    E.hbC (a.1 + b.1, mul32 a.2 b.2) c = (E.hbC a c + E.hbC b c) % 4 := by
  have hprod := oddG_mul (oddG_ofCode ha) (oddG_ofCode hb)
  have hm : OddG (ofCode (mul32 a.2 b.2)) :=
    oddG_of_cg (cg_mono (by omega) (cg_symm (ofCode_mul32 a.2 b.2))) hprod
  unfold hbC
  dsimp only
  rw [E.inv_left (c.1, ofCode c.2) (oddG_ofCode hc) (a.1 + b.1) _ (ofCode a.2 * ofCode b.2) hm hprod
    (ofCode_mul32 a.2 b.2)]
  exact E.mul_left (a.1, ofCode a.2) (b.1, ofCode b.2) _ (oddG_ofCode ha) (oddG_ofCode hb) (oddG_ofCode hc)

theorem hbC_mul_right (a b c : Nat × Nat) (ha : isU a.2) (hb : isU b.2) (hc : isU c.2) :
    E.hbC c (a.1 + b.1, mul32 a.2 b.2) = (E.hbC c a + E.hbC c b) % 4 := by
  have hprod := oddG_mul (oddG_ofCode ha) (oddG_ofCode hb)
  have hm : OddG (ofCode (mul32 a.2 b.2)) :=
    oddG_of_cg (cg_mono (by omega) (cg_symm (ofCode_mul32 a.2 b.2))) hprod
  unfold hbC
  dsimp only
  rw [E.inv_right (c.1, ofCode c.2) (oddG_ofCode hc) (a.1 + b.1) _ (ofCode a.2 * ofCode b.2) hm hprod
    (ofCode_mul32 a.2 b.2)]
  exact E.mul_right (a.1, ofCode a.2) (b.1, ofCode b.2) _ (oddG_ofCode ha) (oddG_ofCode hb) (oddG_ofCode hc)

end ElemSymbol4

/-- a nonzero symbol with the properties of `ElemSymbol4`: `2 αβ` in `ℤ/4`, locally constant in `y` -/
def model : ElemSymbol4 where
  hb a b := if a.1 % 2 = 1 then (if b.1 % 2 = 1 then 2 else 0) else 0
  lt a b := by
    repeat' split
    all_goals omega
  mul_left a b c _ _ _ := by
    dsimp only
    repeat' split
    all_goals omega
  mul_right a b c _ _ _ := by
    dsimp only
    repeat' split
    all_goals omega
  cont_left := ⟨0, fun _ _ _ _ _ _ _ _ => rfl⟩
  cont_right := ⟨0, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem model_nonzero : model.hb (1, 1) (1, 1) = 2 := rfl

/-! ## Mutants -/

/-- the class of a product is not the product of the classes: `5 · 7 = 35` and `35 ≡ 3 (mod 32)` -/
theorem mutant_exact : (ofCode (mul32 5 7)).re ≠ (ofCode 5 * ofCode 7).re := by decide

/-- `mul32` with `1` for `31` is not the product mod 32 -/
def mul32bad (y z : Nat) : Nat :=
  let a := y % 32
  let b := y / 32
  let e := z % 32
  let f := z / 32
  (a * e + 1 * b * f) % 32 + 32 * ((a * f + b * e) % 32)

theorem mutant_sign : ¬ cg 5 (ofCode (mul32bad 34 34)) (ofCode 34 * ofCode 34) := by decide

theorem ofCode_34 : isU 34 := by unfold isU; decide

end ThetaLaws.Congruences.QuarticElem

#print axioms ThetaLaws.Congruences.QuarticElem.slot_inv
#print axioms ThetaLaws.Congruences.QuarticElem.ElemSymbol4.hbC_mul_left
#print axioms ThetaLaws.Congruences.QuarticElem.ElemSymbol4.hbC_mul_right
#print axioms ThetaLaws.Congruences.QuarticElem.ofCode_mul32
#print axioms ThetaLaws.Congruences.QuarticElem.model
#print axioms ThetaLaws.Congruences.QuarticElem.mutant_exact
#print axioms ThetaLaws.Congruences.QuarticElem.mutant_sign
