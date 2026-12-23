structure GI where
  re : Int
  im : Int

namespace GI

theorem ext {x y : GI} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

instance : Add GI := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Mul GI := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : Neg GI := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub GI := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : NatCast GI := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast GI := ⟨fun n => ⟨n, 0⟩⟩
instance (n : Nat) : OfNat GI n := ⟨⟨n, 0⟩⟩
instance : SMul Nat GI := ⟨fun n x => ⟨n, 0⟩ * x⟩
instance : SMul Int GI := ⟨fun n x => ⟨n, 0⟩ * x⟩

def gpow (x : GI) : Nat → GI
  | 0 => ⟨1, 0⟩
  | n + 1 => gpow x n * x

instance : HPow GI Nat GI := ⟨gpow⟩

@[simp] theorem add_re (x y : GI) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : GI) : (x + y).im = x.im + y.im := rfl
@[simp] theorem mul_re (x y : GI) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem mul_im (x y : GI) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem neg_re (x : GI) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : GI) : (-x).im = -x.im := rfl
@[simp] theorem sub_re (x y : GI) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : GI) : (x - y).im = x.im - y.im := rfl
@[simp] theorem natCast_re (n : Nat) : (n : GI).re = n := rfl
@[simp] theorem natCast_im (n : Nat) : (n : GI).im = 0 := rfl
@[simp] theorem ofNat_re (n : Nat) : (OfNat.ofNat n : GI).re = n := rfl
@[simp] theorem ofNat_im (n : Nat) : (OfNat.ofNat n : GI).im = 0 := rfl
@[simp] theorem zero_re : (0 : GI).re = 0 := rfl
@[simp] theorem zero_im : (0 : GI).im = 0 := rfl
@[simp] theorem one_re : (1 : GI).re = 1 := rfl
@[simp] theorem one_im : (1 : GI).im = 0 := rfl
@[simp] theorem intCast_re (n : Int) : (n : GI).re = n := rfl
@[simp] theorem intCast_im (n : Int) : (n : GI).im = 0 := rfl

instance : Lean.Grind.CommRing GI where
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
end GI
