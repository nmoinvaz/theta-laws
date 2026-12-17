/-!
# Shared definitions for the integrality modules

`Order O I` models `𝔇 ⊂ ℂ_p` and `p𝔇` inside a commutative ring `F` standing for `ℂ_p`: `O` is a subring and
`I ⊆ O` an ideal of it with `1 + I` made of units, as `p𝔇` lies in the maximal ideal of the local ring `𝔇`.
Transcendental quantities, such as the real `π` and `|η(z_d)|`, are elements of `F`, as on the page, where they
cancel in algebraic identities.
-/

namespace ThetaLaws.Integrality

open Lean.Grind

variable {F : Type} [CommRing F]
attribute [local instance] Semiring.natCast Ring.intCast

theorem pow_mul_nat (x : F) (m : Nat) : ∀ n : Nat, x ^ (m * n) = (x ^ m) ^ n
  | 0 => by rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | n + 1 => by rw [Nat.mul_succ, Semiring.pow_add, pow_mul_nat x m n, Semiring.pow_succ]

/-- `x^{m j} = (x^j)^m` -/
theorem pow_mul_comm (x : F) (m j : Nat) : x ^ (m * j) = (x ^ j) ^ m := by
  rw [Nat.mul_comm, pow_mul_nat]

/-- `(x^m)^j = (x^j)^m` -/
theorem pow_swap (x : F) (m j : Nat) : (x ^ m) ^ j = (x ^ j) ^ m := by
  rw [← pow_mul_nat, ← pow_mul_comm]

theorem pow_inv (x y : F) (h : x * y = 1) (n : Nat) : x ^ n * y ^ n = 1 := by
  rw [← CommSemiring.mul_pow, h, Semiring.one_pow]

theorem pow_eq_one (x : F) (h : x = 1) (n : Nat) : x ^ n = 1 := by
  rw [h, Semiring.one_pow]

/-- `𝔇` and `p𝔇` in `F` -/
structure Order (O I : F → Prop) : Prop where
  zero : O 0
  one : O 1
  add : ∀ {x y : F}, O x → O y → O (x + y)
  neg : ∀ {x : F}, O x → O (-x)
  mul : ∀ {x y : F}, O x → O y → O (x * y)
  le : ∀ {x : F}, I x → O x
  iadd : ∀ {x y : F}, I x → I y → I (x + y)
  imul : ∀ {a x : F}, O a → I x → I (a * x)
  /-- `1 + z` is a unit for `z ∈ p𝔇` -/
  unit : ∀ {z : F}, I z → ∃ y, O y ∧ (1 + z) * y = 1

namespace Order

variable {O I : F → Prop} (h : Order O I)
include h

theorem sub {x y : F} (hx : O x) (hy : O y) : O (x - y) := by
  rw [Ring.sub_eq_add_neg]; exact h.add hx (h.neg hy)

theorem pow {x : F} (hx : O x) (n : Nat) : O (x ^ n) := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact h.one
  | succ n ih => rw [Semiring.pow_succ]; exact h.mul ih hx

theorem natCast (n : Nat) : O (n : F) := by
  induction n with
  | zero => rw [Semiring.natCast_zero]; exact h.zero
  | succ n ih => rw [Semiring.natCast_succ]; exact h.add ih h.one

theorem ofNat (n : Nat) : O (OfNat.ofNat (α := F) n) := by
  rw [← Semiring.natCast_eq_ofNat]; exact h.natCast n

theorem intCast : ∀ a : Int, O (a : F)
  | Int.ofNat n => by rw [Int.ofNat_eq_natCast, Ring.intCast_natCast]; exact h.natCast n
  | Int.negSucc n => by rw [Int.negSucc_eq, Ring.intCast_negSucc]; exact h.neg (h.add (h.natCast n) h.one)

theorem ineg {x : F} (hx : I x) : I (-x) := by
  have := h.imul (h.neg h.one) hx
  rwa [show -1 * x = -x by grind] at this

theorem isub {x y : F} (hx : I x) (hy : I y) : I (x - y) := by
  rw [Ring.sub_eq_add_neg]; exact h.iadd hx (h.ineg hy)

theorem imul_right {a x : F} (ha : O a) (hx : I x) : I (x * a) := by
  rw [CommSemiring.mul_comm]; exact h.imul ha hx

/-- `x ≡ y` gives `x^n ≡ y^n` -/
theorem ipow {x y : F} (hx : O x) (hy : O y) (hxy : I (x - y)) (n : Nat) : I (x ^ n - y ^ n) := by
  induction n with
  | zero =>
    have := h.imul h.zero hxy
    rwa [Semiring.pow_zero, Semiring.pow_zero, show (1 : F) - 1 = 0 * (x - y) by grind]
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + y ^ n * (x - y) := by
      rw [Semiring.pow_succ, Semiring.pow_succ]; grind
    rw [e]
    exact h.iadd (h.imul hx ih) (h.imul (h.pow hy n) hxy)

/-- an element congruent to a unit of `O` is a unit of `O` -/
theorem unit_of_congr {x u u' : F} (hu' : O u') (huu : u * u' = 1) (hxu : I (x - u)) :
    ∃ y, O y ∧ x * y = 1 := by
  obtain ⟨y, hy, e⟩ := h.unit (h.imul hu' hxu)
  exact ⟨u' * y, h.mul hu' hy, by rw [← e]; grind⟩

end Order

end ThetaLaws.Integrality
