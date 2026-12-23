import ThetaLaws.Congruent.Law910

/-!
# `ℤ[ω]` as a commutative ring

`GW` (`Law8.lean`, `Law910.lean`) is a `Lean.Grind.CommRing`, so `RSum.rsum` and the group algebra
`GroupAlg.GA p GW` apply to it. It has no zero divisors (`GW.eq_zero_of_mul`), by the multiplicativity of the
norm, and `conj` is a ring homomorphism with `x * conj x = N(x)`. The six units are `±1, ±ω, ±ω²`, and
`GW.cube_roots` lists the three cube roots of 1. See `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruent

open Lean.Grind

namespace GW

instance : Neg GW := ⟨fun z => ⟨-z.a, -z.b⟩⟩
instance : NatCast GW := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast GW := ⟨fun n => ⟨n, 0⟩⟩
instance (n : Nat) : OfNat GW n := ⟨⟨n, 0⟩⟩
instance : SMul Nat GW := ⟨fun n z => ⟨n, 0⟩ * z⟩
instance : SMul Int GW := ⟨fun n z => ⟨n, 0⟩ * z⟩

/-- `x^k` -/
def npow (x : GW) : Nat → GW
  | 0 => ofInt 1
  | k + 1 => npow x k * x

instance : NatPow GW := ⟨npow⟩

theorem pow_succ' (x : GW) (k : Nat) : x ^ (k + 1) = x ^ k * x := rfl

@[simp] theorem neg_a (z : GW) : (-z).a = -z.a := rfl
@[simp] theorem neg_b (z : GW) : (-z).b = -z.b := rfl
@[simp] theorem natCast_a (n : Nat) : ((n : Nat) : GW).a = (n : Int) := rfl
@[simp] theorem natCast_b (n : Nat) : ((n : Nat) : GW).b = 0 := rfl
@[simp] theorem zero_a : (0 : GW).a = 0 := rfl
@[simp] theorem zero_b : (0 : GW).b = 0 := rfl
@[simp] theorem one_a : (1 : GW).a = 1 := rfl
@[simp] theorem one_b : (1 : GW).b = 0 := rfl

macro "gw" : tactic =>
  `(tactic| (simp only [add_a, add_b, mul_a, mul_b, neg_a, neg_b, sub_a, sub_b, zero_a, zero_b, one_a, one_b]; grind))

instance : CommRing GW where
  add_zero a := ext' (by gw) (by gw)
  add_comm a b := ext' (by gw) (by gw)
  add_assoc a b c := ext' (by gw) (by gw)
  mul_assoc a b c := ext' (by gw) (by gw)
  mul_one a := ext' (by gw) (by gw)
  one_mul a := ext' (by gw) (by gw)
  left_distrib a b c := ext' (by gw) (by gw)
  right_distrib a b c := ext' (by gw) (by gw)
  zero_mul a := ext' (by gw) (by gw)
  mul_zero a := ext' (by gw) (by gw)
  pow_zero a := rfl
  pow_succ a n := rfl
  mul_comm a b := ext' (by gw) (by gw)
  neg_add_cancel a := ext' (by gw) (by gw)
  sub_eq_add_neg a b := ext' (by gw) (by gw)
  neg_zsmul i a := ext' (by simp [HSMul.hSMul, SMul.smul]; grind) (by simp [HSMul.hSMul, SMul.smul]; grind)
  ofNat_succ a := ext' (by show ((a + 1 : Nat) : Int) = ((a : Nat) : Int) + 1; omega) (by show (0 : Int) = 0 + 0; omega)
  intCast_neg i := ext' (by show -i = -i; rfl) (by show (0 : Int) = -0; omega)

theorem eq_zero_of_norm {x : GW} (h : x.norm = 0) : x = 0 := by
  have h4 := norm_four x
  have h1 := sq_natAbs (2 * x.a - x.b); have h2 := sq_natAbs x.b
  rw [h, ← h1, ← h2] at h4
  have e1 : (2 * x.a - x.b).natAbs * (2 * x.a - x.b).natAbs = 0 := by omega
  have e2 : x.b.natAbs * x.b.natAbs = 0 := by omega
  have f1 : (2 * x.a - x.b).natAbs = 0 := by
    rcases Nat.eq_zero_or_pos (2 * x.a - x.b).natAbs with h0 | h0
    · exact h0
    · have := Nat.mul_pos h0 h0; omega
  have f2 : x.b.natAbs = 0 := by
    rcases Nat.eq_zero_or_pos x.b.natAbs with h0 | h0
    · exact h0
    · have := Nat.mul_pos h0 h0; omega
  exact ext' (by show x.a = 0; omega) (by show x.b = 0; omega)

theorem eq_zero_of_mul {x y : GW} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have hn : x.norm * y.norm = 0 := by
    rw [← norm_mul, h]; simp [norm]
  rcases Int.mul_eq_zero.1 hn with h1 | h1
  · exact Or.inl (eq_zero_of_norm h1)
  · exact Or.inr (eq_zero_of_norm h1)

theorem conj_mul' (x y : GW) : conj (x * y) = conj x * conj y := conj_mul x y

theorem conj_add' (x y : GW) : conj (x + y) = conj x + conj y := by
  apply ext' <;> simp only [conj, add_a, add_b] <;> grind

theorem conj_conj' (x : GW) : conj (conj x) = x := GW.conj_conj x

theorem mul_conj (x : GW) : x * conj x = ⟨x.norm, 0⟩ := by
  apply ext' <;> simp only [conj, mul_a, mul_b, norm] <;> grind

theorem conj_ofInt (n : Int) : conj (ofInt n) = ofInt n := by
  apply ext' <;> simp [conj, ofInt]

theorem norm_pow (x : GW) (k : Nat) : (x ^ k).norm = x.norm ^ k := by
  induction k with
  | zero => rw [show x ^ 0 = ofInt 1 from rfl, Int.pow_zero]; rfl
  | succ k ih => rw [pow_succ', norm_mul, ih, Int.pow_succ]

instance (u : GW) : Decidable u.IsCube := by unfold GW.IsCube; infer_instance

/-- `ω` -/
def om : GW := ⟨0, 1⟩

/-- a norm one element that is a cube root of 1 is `1`, `ω` or `ω²` -/
theorem cube_roots {x : GW} (h : x * x * x = 1) : x.IsCube := by
  have hn : x.norm = 1 := by
    have h1 := congrArg norm h
    rw [norm_mul, norm_mul] at h1
    have h2 : x.norm * x.norm * x.norm = 1 := h1
    have := x.norm_nonneg
    rcases Int.lt_or_eq_of_le this with hp | hp
    · have : 1 ≤ x.norm := hp
      by_cases hx : x.norm = 1
      · exact hx
      · have h3 : 2 ≤ x.norm := by omega
        have h4 : 2 * 2 ≤ x.norm * x.norm := Int.mul_le_mul h3 h3 (by omega) (by omega)
        have h5 : 2 * 2 * 2 ≤ x.norm * x.norm * x.norm := Int.mul_le_mul h4 h3 (by omega) (by omega)
        omega
    · rw [← hp] at h2; omega
  rcases norm_one hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd h (by decide)
  · exact Or.inr (Or.inl rfl)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact Or.inr (Or.inr rfl)

end GW

end ThetaLaws.Congruent

#print axioms ThetaLaws.Congruent.GW.npow
#print axioms ThetaLaws.Congruent.GW.pow_succ'
#print axioms ThetaLaws.Congruent.GW.neg_a
#print axioms ThetaLaws.Congruent.GW.neg_b
#print axioms ThetaLaws.Congruent.GW.natCast_a
#print axioms ThetaLaws.Congruent.GW.natCast_b
#print axioms ThetaLaws.Congruent.GW.zero_a
#print axioms ThetaLaws.Congruent.GW.zero_b
#print axioms ThetaLaws.Congruent.GW.one_a
#print axioms ThetaLaws.Congruent.GW.one_b
#print axioms ThetaLaws.Congruent.GW.eq_zero_of_norm
#print axioms ThetaLaws.Congruent.GW.eq_zero_of_mul
#print axioms ThetaLaws.Congruent.GW.conj_mul'
#print axioms ThetaLaws.Congruent.GW.conj_add'
#print axioms ThetaLaws.Congruent.GW.conj_conj'
#print axioms ThetaLaws.Congruent.GW.mul_conj
#print axioms ThetaLaws.Congruent.GW.conj_ofInt
#print axioms ThetaLaws.Congruent.GW.norm_pow
#print axioms ThetaLaws.Congruent.GW.om
#print axioms ThetaLaws.Congruent.GW.cube_roots
#print axioms ThetaLaws.Congruent.GW.instCommRing
