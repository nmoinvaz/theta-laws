import ThetaLaws.Ternary.Hopkins216

/-!
# Law (214), the lattice step: `u, v` exist exactly when `Λ_Q ≅ 𝒪_K²`

(WIP header)
-/

namespace ThetaLaws.Ternary.Lattice214

open Lean.Grind

/-- `𝒪_K = ℤ[ω]`, `ω² = ω - c₀`, `d = 4c₀ - 1`: `x + yω` -/
structure Oc (c0 : Int) where
  x : Int
  y : Int
deriving DecidableEq

namespace Oc

variable {c0 : Int}

theorem ext {z w : Oc c0} (h1 : z.x = w.x) (h2 : z.y = w.y) : z = w := by cases z; cases w; simp_all

instance : Add (Oc c0) := ⟨fun z w => ⟨z.x + w.x, z.y + w.y⟩⟩
instance : Mul (Oc c0) := ⟨fun z w => ⟨z.x * w.x - c0 * z.y * w.y, z.x * w.y + z.y * w.x + z.y * w.y⟩⟩
instance : Neg (Oc c0) := ⟨fun z => ⟨-z.x, -z.y⟩⟩
instance : Sub (Oc c0) := ⟨fun z w => ⟨z.x - w.x, z.y - w.y⟩⟩
instance : NatCast (Oc c0) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (Oc c0) := ⟨fun n => ⟨n, 0⟩⟩
instance (n : Nat) : OfNat (Oc c0) n := ⟨⟨n, 0⟩⟩
instance : SMul Nat (Oc c0) := ⟨fun n z => ⟨n, 0⟩ * z⟩
instance : SMul Int (Oc c0) := ⟨fun n z => ⟨n, 0⟩ * z⟩

def opow (z : Oc c0) : Nat → Oc c0
  | 0 => ⟨1, 0⟩
  | n + 1 => opow z n * z
instance : HPow (Oc c0) Nat (Oc c0) := ⟨opow⟩

@[simp] theorem add_x (z w : Oc c0) : (z + w).x = z.x + w.x := rfl
@[simp] theorem add_y (z w : Oc c0) : (z + w).y = z.y + w.y := rfl
@[simp] theorem mul_x (z w : Oc c0) : (z * w).x = z.x * w.x - c0 * z.y * w.y := rfl
@[simp] theorem mul_y (z w : Oc c0) : (z * w).y = z.x * w.y + z.y * w.x + z.y * w.y := rfl
@[simp] theorem neg_x (z : Oc c0) : (-z).x = -z.x := rfl
@[simp] theorem neg_y (z : Oc c0) : (-z).y = -z.y := rfl
@[simp] theorem sub_x (z w : Oc c0) : (z - w).x = z.x - w.x := rfl
@[simp] theorem sub_y (z w : Oc c0) : (z - w).y = z.y - w.y := rfl
@[simp] theorem zero_x : (0 : Oc c0).x = 0 := rfl
@[simp] theorem zero_y : (0 : Oc c0).y = 0 := rfl
@[simp] theorem one_x : (1 : Oc c0).x = 1 := rfl
@[simp] theorem one_y : (1 : Oc c0).y = 0 := rfl
@[simp] theorem intCast_x (n : Int) : (n : Oc c0).x = n := rfl
@[simp] theorem intCast_y (n : Int) : (n : Oc c0).y = 0 := rfl

instance : CommRing (Oc c0) where
  add_zero a := ext (by simp) (by simp)
  add_comm a b := ext (by simp; grind) (by simp; grind)
  add_assoc a b c := ext (by simp; grind) (by simp; grind)
  mul_assoc a b c := ext (by simp; grind) (by simp; grind)
  mul_one a := ext (by simp) (by simp)
  one_mul a := ext (by simp) (by simp)
  left_distrib a b c := ext (by simp; grind) (by simp; grind)
  right_distrib a b c := ext (by simp; grind) (by simp; grind)
  zero_mul a := ext (by simp) (by simp)
  mul_zero a := ext (by simp) (by simp)
  pow_zero a := rfl
  pow_succ a n := rfl
  mul_comm a b := ext (by simp; grind) (by simp; grind)
  neg_add_cancel a := ext (by simp; omega) (by simp; omega)
  sub_eq_add_neg a b := ext (by simp; grind) (by simp; grind)
  neg_zsmul i a := ext (by simp [HSMul.hSMul, SMul.smul]; grind) (by simp [HSMul.hSMul, SMul.smul]; grind)

/-- `ω̄ = 1 - ω`: `x + yω ↦ (x + y) - yω` -/
def cj (z : Oc c0) : Oc c0 := ⟨z.x + z.y, -z.y⟩

theorem cj_add (z w : Oc c0) : cj (z + w) = cj z + cj w := ext (by simp [cj]; grind) (by simp [cj]; grind)
theorem cj_mul (z w : Oc c0) : cj (z * w) = cj z * cj w := ext (by simp [cj]; grind) (by simp [cj]; grind)
theorem cj_neg (z : Oc c0) : cj (-z) = -cj z := ext (by simp [cj]; omega) (by simp [cj])
theorem cj_cj (z : Oc c0) : cj (cj z) = z := ext (by simp [cj]; omega) (by simp [cj])
theorem cj_int (k : Int) : cj (k : Oc c0) = k := ext (by simp [cj]) (by simp [cj])

end Oc

end ThetaLaws.Ternary.Lattice214
