import ThetaLaws.Ternary.Twists29

/-!
# (28): the integrality in `twists-28.md`, Step 2

`M_p/√c₂ = ±(J - 2K)/4` and `M'_p = ±(J' - 3K')/8 = ±(I(2p) - J(2p))/8` are integers. The first is Step 3's
`J - 2K ≡ 0 (mod 4)`. For the second, sign changes, and in `I` the swap of `x` and `y`, make orbits of 8 points.
-/

namespace ThetaLaws.Ternary

/-- a function symmetric in `x, y` and zero on the diagonal has an even sum over `[1, B]²` -/
theorem sumP2_symm_even {g : Int → Int → Int} (hs : ∀ x y, g x y = g y x) (hd : ∀ x, g x x = 0) (B : Nat) :
    sumP (fun x => sumP (fun y => g x y) B) B % 2 = 0 := by
  induction B with
  | zero => simp [sumP]
  | succ B ih =>
    have e : sumP (fun x => sumP (fun y => g x y) (B + 1)) (B + 1) =
        sumP (fun x => sumP (fun y => g x y) B) B + 2 * sumP (fun y => g ((B : Int) + 1) y) B := by
      simp only [sumP]
      rw [sumP_add, hd]
      have : sumP (fun x => g x ((B : Int) + 1)) B = sumP (fun y => g ((B : Int) + 1) y) B :=
        sumP_congr fun x _ _ => hs _ _
      omega
    omega

theorem sq_ne_two_mod4 {x n : Int} (h : n % 4 = 2) (c : Int) (hc : c % 4 = 0) : x * x + c ≠ n := by
  have := sq_mod4 x; split at this <;> omega

/-- `J(2p) ≡ 0 (mod 8)`: in `2p = x² + 4y² + 9z²`, `x` and `z` are odd and `y ≠ 0`, as `2p ≡ 2 (mod 3)` -/
theorem J_two_mod8 {p : Nat} (hp2 : p % 2 = 1) (hp3 : p % 3 = 1) : J (2 * p) % 8 = 0 := by
  rw [J, cnt3_orbits _ _ _ (fun x y z => by simp only [Int.neg_mul_neg]) (fun x y z => by simp only [Int.neg_mul_neg])
    (fun x y z => by simp only [Int.neg_mul_neg])]
  simp only [Int.mul_zero, Int.add_zero, Int.zero_add]
  have n4 : ((2 * p : Nat) : Int) % 4 = 2 := by omega
  have n3 : ((2 * p : Nat) : Int) % 3 = 2 := by omega
  have e0 : ind ((0 : Int) = ((2 * p : Nat) : Int)) = 0 := by simp [ind]; omega
  have e1 : cntP1 (fun x => x * x) (2 * p : Nat) (2 * p) = 0 :=
    cntP1_zero fun x _ h => sq_ne_two_mod4 n4 0 (by decide) (by rw [Int.add_zero]; exact h)
  have e2 : cntP1 (fun y => 4 * (y * y)) (2 * p : Nat) (2 * p) = 0 := cntP1_zero fun y _ h => by omega
  have e3 : cntP1 (fun z => 9 * (z * z)) (2 * p : Nat) (2 * p) = 0 :=
    cntP1_zero fun z _ h => sq_ne_two_mod4 (x := z) n4 (8 * (z * z)) (by omega) (by omega)
  have e4 : cntP2 (fun x y => x * x + 4 * (y * y)) (2 * p : Nat) (2 * p) = 0 :=
    cntP2_zero fun x y _ _ h => sq_ne_two_mod4 n4 _ (by omega) h
  have e5 : cntP2 (fun x z => x * x + 9 * (z * z)) (2 * p : Nat) (2 * p) = 0 :=
    cntP2_zero fun x z _ _ h => by have := sq_mod3 x; split at this <;> omega
  have e6 : cntP2 (fun y z => 4 * (y * y) + 9 * (z * z)) (2 * p : Nat) (2 * p) = 0 :=
    cntP2_zero fun y z _ _ h => sq_ne_two_mod4 (x := z) n4 (4 * (y * y) + 8 * (z * z)) (by omega) (by omega)
  rw [e0, e1, e2, e3, e4, e5, e6]
  omega

/-- `I(2p) ≡ 0 (mod 8)`: in `2p = x² + y² + 36z²`, `x` and `y` are odd, and `x ≠ y` as `p` is not a square, so the
solutions with `z = 0` pair off under the swap -/
theorem I_two_mod8 {p : Nat} (hp2 : p % 2 = 1) (hsq : ∀ x : Int, x * x ≠ p) : I (2 * p) % 8 = 0 := by
  have hI : I (2 * p) = cnt3 (fun x y z => x * x + y * y + 36 * (z * z)) (2 * p : Nat) (2 * p) := rfl
  rw [hI, cnt3_orbits _ _ _ (fun x y z => by simp only [Int.neg_mul_neg])
    (fun x y z => by simp only [Int.neg_mul_neg]) (fun x y z => by simp only [Int.neg_mul_neg])]
  simp only [Int.mul_zero, Int.add_zero, Int.zero_add]
  have n4 : ((2 * p : Nat) : Int) % 4 = 2 := by omega
  have e0 : ind ((0 : Int) = ((2 * p : Nat) : Int)) = 0 := by simp [ind]; omega
  have e1 : cntP1 (fun x => x * x) (2 * p : Nat) (2 * p) = 0 :=
    cntP1_zero fun x _ h => sq_ne_two_mod4 n4 0 (by decide) (by rw [Int.add_zero]; exact h)
  have e3 : cntP1 (fun z => 36 * (z * z)) (2 * p : Nat) (2 * p) = 0 := cntP1_zero fun z _ h => by omega
  have e5 : cntP2 (fun x z => x * x + 36 * (z * z)) (2 * p : Nat) (2 * p) = 0 :=
    cntP2_zero fun x z _ _ h => sq_ne_two_mod4 n4 _ (by omega) h
  have e4 : cntP2 (fun x y => x * x + y * y) (2 * p : Nat) (2 * p) % 2 = 0 :=
    sumP2_symm_even (g := fun x y => ind (x * x + y * y = ((2 * p : Nat) : Int)))
      (fun x y => by simp only [Int.add_comm]) (fun x => by
        simp only [ind]; split
        · rename_i h; exact absurd (by omega) (hsq x)
        · rfl) _
  rw [e0, e1, e3, e5]
  omega

/-- **Step 2, integrality**: at a prime `p ≡ 1 (mod 12)`, `J - 2K ≡ 0 (mod 4)`, and `I(2p)`, `J(2p) ≡ 0 (mod 8)`.
Not weaker: every prime `p ≡ 1 (mod 12)`. -/
theorem step2_integral {p : Nat} (hp : IsPrime p) (h12 : p % 12 = 1) {a b : Int} (hab : a * a + b * b = p)
    (ha : 0 < a) (hb : 0 < b) (ha2 : a % 2 = 1) (hb2 : b % 2 = 0) :
    (J p - 2 * K p) % 4 = 0 ∧ I (2 * p) % 8 = 0 ∧ J (2 * p) % 8 = 0 :=
  ⟨((TwoSquares.ofPrime hp hab ha hb ha2 hb2).parity (by omega) hp.not_sq).1,
    I_two_mod8 (by omega) hp.not_sq, J_two_mod8 (by omega) (by omega)⟩

end ThetaLaws.Ternary
