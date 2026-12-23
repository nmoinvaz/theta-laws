import ThetaLaws.Congruences.QuarticLines

/-!
# A model of the hypotheses of Theorem P′ and Corollary F′ at `n = 5`, `b = 7`

`proofs/quartic-lines.md`; `QuarticLines.lean` states the theorems. `Cq` is `𝔽₆₄₁ × 𝔽₆₄₁`, the ring `𝔽₆₄₁ ⊗ ℚ(i)` since
`641 ≡ 1 (mod 64)`: `i = (ι, -ι)` with `ι = 487`, complex conjugation `conj` swaps the coordinates, and `e^{2πik/64}` is
`(ζ^k, ζ^{-k})` with `ζ = 77` of order 64 and `ζ^16 = ι`. The data are those of `π_n = 1 + 2i`, `b = 7`: `f = -4`,
`g = -3`, `e = 1`, `m = 2`, `F = 4`, `ε = -1`, `16F = 64`, `ē = 1`, `n̄ = 13`.

Proved: every numeric hypothesis of `K_sq` holds, among them the value of the Gauss sum `H(0)² = 2i(-4/εe)·64`, the
square root `c`, and that `256 f²` is not a zero divisor; so does every hypothesis of `thmP` and `corF`, with `S` nonzero.
Mutants fail: `H(0)² = -2i·64` fails, `K² n²` with `i^b` for `i^{-b}` fails, and `G(φ)²` with `π̄` for `π` has no root.
-/

namespace ThetaLaws.Congruences.QuarticLinesModel

open Lean.Grind
open Fin.NatCast Fin.IntCast

structure Cq where
  u : Fin 641
  v : Fin 641
deriving DecidableEq

namespace Cq
theorem ext {x y : Cq} (h1 : x.u = y.u) (h2 : x.v = y.v) : x = y := by cases x; cases y; simp_all
instance : Add Cq := ⟨fun x y => ⟨x.u + y.u, x.v + y.v⟩⟩
instance : Mul Cq := ⟨fun x y => ⟨x.u * y.u, x.v * y.v⟩⟩
instance : Neg Cq := ⟨fun x => ⟨-x.u, -x.v⟩⟩
instance : Sub Cq := ⟨fun x y => ⟨x.u - y.u, x.v - y.v⟩⟩
instance : NatCast Cq := ⟨fun n => ⟨(n : Fin 641), (n : Fin 641)⟩⟩
instance : IntCast Cq := ⟨fun n => ⟨(n : Fin 641), (n : Fin 641)⟩⟩
instance (n : Nat) : OfNat Cq n := ⟨⟨OfNat.ofNat n, OfNat.ofNat n⟩⟩
instance : SMul Nat Cq := ⟨fun n x => ⟨(n : Fin 641), (n : Fin 641)⟩ * x⟩
instance : SMul Int Cq := ⟨fun n x => ⟨(n : Fin 641), (n : Fin 641)⟩ * x⟩
def cpow (x : Cq) : Nat → Cq
  | 0 => ⟨1, 1⟩
  | n + 1 => cpow x n * x
instance : HPow Cq Nat Cq := ⟨cpow⟩

@[simp] theorem add_u (x y : Cq) : (x + y).u = x.u + y.u := rfl
@[simp] theorem add_v (x y : Cq) : (x + y).v = x.v + y.v := rfl
@[simp] theorem mul_u (x y : Cq) : (x * y).u = x.u * y.u := rfl
@[simp] theorem mul_v (x y : Cq) : (x * y).v = x.v * y.v := rfl
@[simp] theorem neg_u (x : Cq) : (-x).u = -x.u := rfl
@[simp] theorem neg_v (x : Cq) : (-x).v = -x.v := rfl
@[simp] theorem sub_u (x y : Cq) : (x - y).u = x.u - y.u := rfl
@[simp] theorem sub_v (x y : Cq) : (x - y).v = x.v - y.v := rfl
@[simp] theorem zero_u : (0 : Cq).u = 0 := rfl
@[simp] theorem zero_v : (0 : Cq).v = 0 := rfl
@[simp] theorem one_u : (1 : Cq).u = 1 := rfl
@[simp] theorem one_v : (1 : Cq).v = 1 := rfl

instance : CommRing Cq where
  add_zero a := ext (by simp <;> grind) (by simp <;> grind)
  add_comm a b := ext (by simp <;> grind) (by simp <;> grind)
  add_assoc a b c := ext (by simp <;> grind) (by simp <;> grind)
  mul_assoc a b c := ext (by simp <;> grind) (by simp <;> grind)
  mul_one a := ext (by simp <;> grind) (by simp <;> grind)
  one_mul a := ext (by simp <;> grind) (by simp <;> grind)
  left_distrib a b c := ext (by simp <;> grind) (by simp <;> grind)
  right_distrib a b c := ext (by simp <;> grind) (by simp <;> grind)
  zero_mul a := ext (by simp <;> grind) (by simp <;> grind)
  mul_zero a := ext (by simp <;> grind) (by simp <;> grind)
  ofNat_succ a := ext (Lean.Grind.Fin.ofNat_succ a) (Lean.Grind.Fin.ofNat_succ a)
  intCast_neg i := ext (Lean.Grind.Fin.intCast_neg i) (Lean.Grind.Fin.intCast_neg i)
  pow_zero a := rfl
  pow_succ a n := rfl
  mul_comm a b := ext (by simp <;> grind) (by simp <;> grind)
  neg_add_cancel a := ext (by simp <;> grind) (by simp <;> grind)
  sub_eq_add_neg a b := ext (by simp <;> grind) (by simp <;> grind)
  neg_zsmul i a := ext (by simp [HSMul.hSMul, SMul.smul]; grind) (by simp [HSMul.hSMul, SMul.smul]; grind)
end Cq

open ThetaLaws.Congruences.QuarticLines ThetaLaws.Congruences.QuarticLinesM

namespace Model

open Cq

/-- complex conjugation: swap the two coordinates -/
def conj (z : Cq) : Cq := ⟨z.v, z.u⟩

theorem conj_conj (z : Cq) : conj (conj z) = z := rfl
theorem conj_mul (a b : Cq) : conj (a * b) = conj a * conj b := rfl
theorem conj_one : conj (1 : Cq) = 1 := rfl

/-- `ζ = (77, 77⁻¹)`, `e^{2πi/64}` -/
def Zc : Cq := ⟨77, 333⟩

/-- `i = (ι, -ι)` -/
def Ic : Cq := ⟨487, 154⟩

theorem cpow_add (x : Cq) (a b : Nat) : cpow x (a + b) = cpow x a * cpow x b := by
  induction b with
  | zero => show cpow x a = cpow x a * cpow x 0; unfold cpow; apply Cq.ext <;> simp <;> grind
  | succ b ih => show cpow x (a + b) * x = cpow x a * (cpow x b * x); rw [ih]; grind

theorem Zc_64 : cpow Zc 64 = 1 := by decide +kernel

theorem cpow_64mul (d : Nat) : cpow Zc (64 * d) = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.mul_succ, cpow_add, ih, Zc_64]; apply Cq.ext <;> simp <;> grind

theorem cpow_mod (n : Nat) : cpow Zc n = cpow Zc (n % 64) := by
  have : n = 64 * (n / 64) + n % 64 := by omega
  conv_lhs => rw [this]
  rw [cpow_add, cpow_64mul]; apply Cq.ext <;> simp <;> grind

def ex (k : Int) : Cq := cpow Zc (k % 64).toNat

theorem ex_add (a b : Int) : ex (a + b) = ex a * ex b := by
  unfold ex
  have h : ((a + b) % 64).toNat = ((a % 64).toNat + (b % 64).toNat) % 64 := by omega
  rw [h, ← cpow_mod, cpow_add]

theorem Ic_sq : Ic * Ic = -1 := by decide +kernel

def phase : Phase4 Cq 16 where
  I := Ic
  ex := ex
  add := ex_add
  zero := by decide +kernel
  period := by decide +kernel
  quarter := by decide +kernel
  sq := Ic_sq

end Model

end ThetaLaws.Congruences.QuarticLinesModel
