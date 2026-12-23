import ThetaLaws.Congruent.Law34

/-!
# `ℤ[i]` as a commutative ring

`GI` (`Law2.lean`) is a `Lean.Grind.CommRing`, so `RSum.rsum` and the group algebra `GroupAlg.GA p GI` apply to it.
It has no zero divisors (`GI.eq_zero_of_mul`), by the multiplicativity of the norm, and `conj` is a ring
homomorphism with `x * conj x = N(x)`.
-/

namespace ThetaLaws.Congruent

open Lean.Grind

namespace GI

instance : Neg GI := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : NatCast GI := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast GI := ⟨fun n => ⟨n, 0⟩⟩
instance (n : Nat) : OfNat GI n := ⟨⟨n, 0⟩⟩
instance : SMul Nat GI := ⟨fun n z => ⟨n, 0⟩ * z⟩
instance : SMul Int GI := ⟨fun n z => ⟨n, 0⟩ * z⟩

@[simp] theorem neg_re (z : GI) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : GI) : (-z).im = -z.im := rfl
@[simp] theorem natCast_re (n : Nat) : ((n : Nat) : GI).re = (n : Int) := rfl
@[simp] theorem natCast_im (n : Nat) : ((n : Nat) : GI).im = 0 := rfl
@[simp] theorem zero_re : (0 : GI).re = 0 := rfl
@[simp] theorem zero_im : (0 : GI).im = 0 := rfl
@[simp] theorem one_re : (1 : GI).re = 1 := rfl
@[simp] theorem one_im : (1 : GI).im = 0 := rfl

macro "gi" : tactic => `(tactic| (simp only [add_re, add_im, mul_re, mul_im, neg_re, neg_im, sub_re, sub_im, zero_re, zero_im, one_re, one_im]; grind))

instance : CommRing GI where
  add_zero a := ext' (by gi) (by gi)
  add_comm a b := ext' (by gi) (by gi)
  add_assoc a b c := ext' (by gi) (by gi)
  mul_assoc a b c := ext' (by gi) (by gi)
  mul_one a := ext' (by gi) (by gi)
  one_mul a := ext' (by gi) (by gi)
  left_distrib a b c := ext' (by gi) (by gi)
  right_distrib a b c := ext' (by gi) (by gi)
  zero_mul a := ext' (by gi) (by gi)
  mul_zero a := ext' (by gi) (by gi)
  pow_zero a := rfl
  pow_succ a n := rfl
  mul_comm a b := ext' (by gi) (by gi)
  neg_add_cancel a := ext' (by gi) (by gi)
  sub_eq_add_neg a b := ext' (by gi) (by gi)
  neg_zsmul i a := ext' (by simp [HSMul.hSMul, SMul.smul]; grind) (by simp [HSMul.hSMul, SMul.smul]; grind)
  ofNat_succ a := ext' (by show ((a + 1 : Nat) : Int) = ((a : Nat) : Int) + 1; omega) (by show (0 : Int) = 0 + 0; omega)
  intCast_neg i := ext' (by show -i = -i; rfl) (by show (0 : Int) = -0; omega)

theorem sqn' (x : Int) : 0 ≤ x * x := by rw [← sq_natAbs]; exact Int.natCast_nonneg _

theorem eq_zero_of_norm {x : GI} (h : x.norm = 0) : x = 0 := by
  have h1 := sqn' x.re; have h2 := sqn' x.im
  simp only [norm] at h
  have a : x.re * x.re = 0 := by omega
  have b : x.im * x.im = 0 := by omega
  have a' : x.re = 0 := by rcases Int.mul_eq_zero.1 a with h | h <;> exact h
  have b' : x.im = 0 := by rcases Int.mul_eq_zero.1 b with h | h <;> exact h
  exact ext' a' b'

theorem eq_zero_of_mul {x y : GI} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have hn : x.norm * y.norm = 0 := by
    rw [← norm_mul, h]; simp [norm]
  rcases Int.mul_eq_zero.1 hn with h1 | h1
  · exact Or.inl (eq_zero_of_norm h1)
  · exact Or.inr (eq_zero_of_norm h1)

theorem conj_mul' (x y : GI) : conj (x * y) = conj x * conj y := by
  apply ext' <;> simp only [conj, mul_re, mul_im] <;> grind

theorem conj_add' (x y : GI) : conj (x + y) = conj x + conj y := by
  apply ext' <;> simp only [conj, add_re, add_im] <;> grind

theorem conj_conj (x : GI) : conj (conj x) = x := by
  apply ext' <;> simp [conj]

theorem mul_conj (x : GI) : x * conj x = ⟨x.norm, 0⟩ := by
  apply ext' <;> simp only [conj, mul_re, mul_im, norm] <;> grind

theorem conj_ofInt (n : Int) : conj (ofInt n) = ofInt n := by
  apply ext' <;> simp [conj, ofInt]

end GI

end ThetaLaws.Congruent

#print axioms ThetaLaws.Congruent.GI.neg_re
#print axioms ThetaLaws.Congruent.GI.neg_im
#print axioms ThetaLaws.Congruent.GI.natCast_re
#print axioms ThetaLaws.Congruent.GI.natCast_im
#print axioms ThetaLaws.Congruent.GI.zero_re
#print axioms ThetaLaws.Congruent.GI.zero_im
#print axioms ThetaLaws.Congruent.GI.one_re
#print axioms ThetaLaws.Congruent.GI.one_im
#print axioms ThetaLaws.Congruent.GI.sqn'
#print axioms ThetaLaws.Congruent.GI.eq_zero_of_norm
#print axioms ThetaLaws.Congruent.GI.eq_zero_of_mul
#print axioms ThetaLaws.Congruent.GI.conj_mul'
#print axioms ThetaLaws.Congruent.GI.conj_add'
#print axioms ThetaLaws.Congruent.GI.conj_conj
#print axioms ThetaLaws.Congruent.GI.mul_conj
#print axioms ThetaLaws.Congruent.GI.conj_ofInt
