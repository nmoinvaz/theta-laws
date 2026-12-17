import ThetaLaws.Pairing.Bridge67

/-!
# Law (67): `D_Λ'` has points over `ℚ₂`

`two-adic.md`, Section 8, *Selmer group*: `Λ' = (λ, 1, λ)` is in `Sel₂` at the places over 2, as `cassels7.py` finds
a point of `D_Λ'` at every class of `λ ≡ 1 (mod 4)`. With `x = λX`, `D_Λ'` is `X = z₁²`, `λ(X − e₂) = z₂²`,
`X − e₃ = z₃²`, or projectively `z₁² − z₃² = e₃t²`, `z₂² = λ(z₁² − e₂t²)`. Two points `(t, z₃)` per place serve:
`z₁` is a root of `z₃² + e₃t²`, and `z₂` a root of `λ(z₃² + st²)`, which only `λ mod 8` decides. (The points of
`D_Λ` come with the local identity, `AtZ.identity` and `AtZb.identity`.)
-/

namespace ThetaLaws.Pairing

open Z2 P67

namespace P67

def e3R (zb : Bool) : Int := -11 + zr zb

/-- `(t, z₃)`, with `z₃² + e₃t² ≡ 4^j₁ t₁² (mod 64)` -/
structure CandD where
  T : Int
  Z3 : Int
  j1 : Nat
  t1 : Int
deriving DecidableEq

def candsD : Bool → List CandD
  | false => [⟨1, 3, 1, 5⟩, ⟨4, 1, 0, 25⟩]
  | true => [⟨2, 1, 0, 1⟩, ⟨4, 1, 0, 1⟩]

def X1E (zb : Bool) (c : CandD) : Int := c.Z3 * c.Z3 + e3R zb * c.T * c.T

theorem candsD_ok : ∀ zb, (candsD zb).all (fun c => sqOK 6 (X1E zb c) c.j1 c.t1 && c.T % 64 != 0) = true := by
  decide

/-- `λ(z₃² + st²)`, the square of `z₂` -/
def q2E (zb : Bool) (l : Int) (c : CandD) : Int := l * (c.Z3 * c.Z3 + sR zb * c.T * c.T)

def okLamD (zb : Bool) (l : Int) : Bool :=
  l % 4 != 1 || (candsD zb).any fun c => sqOK 6 (q2E zb l c) (sqc 6 (q2E zb l c)).1 (sqc 6 (q2E zb l c)).2

/-- **every class `λ mod 64` with `λ ≡ 1 (mod 4)` has a point**, at both places -/
theorem checkD : ∀ zb, (List.range 64).all (fun (i : Nat) => okLamD zb (i : Int)) = true := by decide

end P67

namespace Z2Place

variable {A : Z2} (P : Z2Place A)

/-- `D_Λ'`: `z₁² − z₃² = e₃t²` and `z₂² = λ(z₁² − e₂t²)`, `e₂ = −10 − z`, `e₃ = −11 + z` -/
def onD' (lam Z1 Z2 Z3 T : A.O) : Prop :=
  Z1 * Z1 - Z3 * Z3 = (-11 + P.z) * (T * T) ∧ Z2 * Z2 = lam * (Z1 * Z1 - (-10 - P.z) * (T * T))

/-- **`D_Λ'` has a point over `ℚ₂`** with `t ≠ 0`, for every `λ ≡ 1 (mod 4)` -/
theorem pointD' (zb : Bool) (hz : A.cong 6 P.z (zr zb : A.O)) (lam : A.O) (h4 : P.red 2 lam = 1) :
    ∃ Z1 Z2 Z3 T, P.onD' lam Z1 Z2 Z3 T ∧ T ≠ 0 := by
  have hl := P.lift 6 lam
  have hr := P.red_range 6 lam
  have hl4 : P.red 6 lam % 4 = 1 := by
    have := P.red_low (j := 2) (by omega) hl
    rw [h4] at this; omega
  have hall := List.all_eq_true.mp (checkD zb) (P.red 6 lam).toNat (List.mem_range.mpr (by omega))
  rw [Int.toNat_of_nonneg hr.1] at hall
  simp only [okLamD, hl4, bne_self_eq_false, Bool.false_or] at hall
  obtain ⟨c, hc, hsq⟩ := List.any_eq_true.mp hall
  have hc1 := List.all_eq_true.mp (candsD_ok zb) c hc
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc1
  obtain ⟨hj1, ht1, hX⟩ := sqOK_spec hc1.1
  obtain ⟨hj2, ht2, hq⟩ := sqOK_spec hsq
  have hXc : A.cong 6 ((c.Z3 : A.O) * c.Z3 + (-11 + P.z) * c.T * c.T) (X1E zb c : A.O) := by
    unfold X1E e3R; push_cast2; cong_tac2
  obtain ⟨Z1, hZ1, -⟩ := P.hensel 6 c.j1 _ c.t1 hj1 ht1 (by rw [P.red_of_cong hXc]; exact hX)
  have hqc : A.cong 6 (lam * ((c.Z3 : A.O) * c.Z3 + (2 * P.z - 1) * c.T * c.T))
      (q2E zb (P.red 6 lam) c : A.O) := by
    unfold q2E sR; push_cast2; cong_tac2
  obtain ⟨Z2, hZ2, -⟩ := P.hensel 6 _ _ _ hj2 ht2 (by rw [P.red_of_cong hqc]; exact hq)
  refine ⟨Z1, Z2, (c.Z3 : A.O), (c.T : A.O), ⟨by rw [hZ1]; grind, by rw [hZ2, hZ1]; grind⟩, ?_⟩
  intro h0
  have e := P.red_int 6 c.T
  rw [h0] at e
  have e0 := P.red_int 6 0
  rw [Lean.Grind.Ring.intCast_zero, Int.zero_emod] at e0
  rw [e0] at e
  exact hc1.2 (by rw [show (2 : Int) ^ 6 = 64 by decide] at e; omega)

end Z2Place

/-- **`D_Λ'` has a point over `ℚ₂` at `z₇`** for every `λ ≡ 1 (mod 4)` -/
theorem AtZ.pointD' {A : Z2} (P : AtZ A) (lam : A.O) (h4 : P.red 2 lam = 1) :
    ∃ Z1 Z2 Z3 T, P.onD' lam Z1 Z2 Z3 T ∧ T ≠ 0 :=
  P.toZ2Place.pointD' false (P.cong_z P.z_red) lam h4

/-- **`D_Λ'` has a point over `ℚ₂` at `z̄₇`** for every `λ ≡ 1 (mod 4)` -/
theorem AtZb.pointD' {A : Z2} (P : AtZb A) (lam : A.O) (h4 : P.red 2 lam = 1) :
    ∃ Z1 Z2 Z3 T, P.onD' lam Z1 Z2 Z3 T ∧ T ≠ 0 :=
  P.toZ2Place.pointD' true (P.cong_z P.z_red) lam h4

end ThetaLaws.Pairing
