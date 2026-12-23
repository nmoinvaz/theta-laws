import ThetaLaws.Congruent.RSum

/-!
# The group algebra `R[ℤ/p]`

For a commutative ring `R` (`Lean.Grind.CommRing`) and `p > 0`, `GA p R` is the ring of `R`-valued functions on `ℤ/p`
with convolution, as periodic functions `Nat → R`. The product is
`(a * b)(z) = Σ_{x<p} Σ_{y<p} [(x + y) % p = z % p] a(x) b(y)`, and the proofs of the ring laws need only the
collapse of a sum with one nonzero term and the swap of double sums (`ThetaLaws.Congruent.RSum`), not a
bijection of `ℤ/p`. `GA.mono c k` is `c X^k`; `mono c k * mono d l = mono (c d) (k + l)`.
-/

namespace ThetaLaws.Congruent.GroupAlg

open Lean.Grind ThetaLaws.Congruent.RSum

section

variable {R : Type} [CommRing R]

local instance instNatCastGA : NatCast R := Semiring.natCast
local instance instIntCastGA : IntCast R := Ring.intCast

/-- `R[ℤ/p]` -/
structure GA (p : Nat) (R : Type) [CommRing R] where
  f : Nat → R
  per : ∀ x, f (x % p) = f x

variable {p : Nat}

namespace GA

theorem ext {a b : GA p R} (h : ∀ x, a.f x = b.f x) : a = b := by
  cases a; cases b; simp only [GA.mk.injEq]; exact funext h

/-- the coefficient at `x` -/
def co (a : GA p R) (x : Nat) : R := a.f x

theorem co_mod (a : GA p R) (x : Nat) : a.f (x % p) = a.f x := a.per x

/-- the scalar `c` as `c X^0` -/
def C (c : R) : GA p R := ⟨fun x => if x % p = 0 then c else 0, fun x => by simp [Nat.mod_mod]⟩

/-- `c X^k` -/
def mono (c : R) (k : Nat) : GA p R :=
  ⟨fun x => if x % p = k % p then c else 0, fun x => by simp [Nat.mod_mod]⟩

def add (a b : GA p R) : GA p R := ⟨fun x => a.f x + b.f x, fun x => by rw [a.per, b.per]⟩

def neg (a : GA p R) : GA p R := ⟨fun x => -a.f x, fun x => by rw [a.per]⟩

def sub (a b : GA p R) : GA p R := ⟨fun x => a.f x - b.f x, fun x => by rw [a.per, b.per]⟩

/-- convolution -/
def mul (a b : GA p R) : GA p R :=
  ⟨fun z => rsum (fun x => rsum (fun y => if (x + y) % p = z % p then a.f x * b.f y else 0) p) p,
    fun z => by simp only [Nat.mod_mod]⟩

instance : Add (GA p R) := ⟨add⟩
instance : Neg (GA p R) := ⟨neg⟩
instance : Sub (GA p R) := ⟨sub⟩
instance : Mul (GA p R) := ⟨mul⟩
instance : NatCast (GA p R) := ⟨fun n => C (n : R)⟩
instance : IntCast (GA p R) := ⟨fun n => C (n : R)⟩
instance (n : Nat) : OfNat (GA p R) n := ⟨C (n : R)⟩
instance : SMul Nat (GA p R) := ⟨fun n a => C (n : R) * a⟩
instance : SMul Int (GA p R) := ⟨fun n a => C (n : R) * a⟩

def pow (a : GA p R) : Nat → GA p R
  | 0 => C 1
  | n + 1 => pow a n * a

instance : HPow (GA p R) Nat (GA p R) := ⟨pow⟩

@[simp] theorem add_co (a b : GA p R) (x : Nat) : (a + b).f x = a.f x + b.f x := rfl
@[simp] theorem neg_co (a : GA p R) (x : Nat) : (-a).f x = -a.f x := rfl
@[simp] theorem sub_co (a b : GA p R) (x : Nat) : (a - b).f x = a.f x - b.f x := rfl
theorem zero_co (x : Nat) : (0 : GA p R).f x = 0 := by
  show (if x % p = 0 then ((0 : Nat) : R) else 0) = 0
  rw [Semiring.natCast_zero]; simp
theorem mul_co (a b : GA p R) (z : Nat) :
    (a * b).f z = rsum (fun x => rsum (fun y => if (x + y) % p = z % p then a.f x * b.f y else 0) p) p := rfl
theorem C_co (c : R) (x : Nat) : (C c : GA p R).f x = if x % p = 0 then c else 0 := rfl
theorem mono_co (c : R) (k x : Nat) : (mono c k : GA p R).f x = if x % p = k % p then c else 0 := rfl

theorem mul_comm' (a b : GA p R) : a * b = b * a := by
  apply ext; intro z
  rw [mul_co, mul_co, rsum_swap]
  apply rsum_congr; intro y _
  apply rsum_congr; intro x _
  rw [Nat.add_comm]
  by_cases h : (y + x) % p = z % p <;> simp [h]; grind

theorem rsum_ite_collapse (F : Nat → R) (Q : Nat → Prop) [DecidablePred Q] {k n : Nat} (hk : k < n) :
    rsum (fun u => if u = k ∧ Q u then F u else 0) n = if Q k then F k else 0 := by
  have : rsum (fun u => if u = k ∧ Q u then F u else 0) n = rsum (fun u => if u = k then (if Q k then F k else 0) else 0) n :=
    rsum_congr (fun u _ => by by_cases h : u = k <;> simp [h])
  rw [this]; exact rsum_single _ hk

theorem one_co (x : Nat) : (1 : GA p R).f x = if x % p = 0 then 1 else 0 := by
  show (if x % p = 0 then ((1 : Nat) : R) else 0) = _
  rw [Semiring.natCast_one]

theorem ite_rsum (c : Prop) [Decidable c] (f : Nat → R) (n : Nat) :
    (if c then rsum f n else 0) = rsum (fun x => if c then f x else 0) n := by
  by_cases h : c
  · simp [h]
  · simp [h]; exact (rsum_const_zero n).symm

theorem rsum_ite_mul_right (c : Prop) [Decidable c] (f : Nat → R) (d : R) (n : Nat) :
    (if c then rsum f n * d else 0) = rsum (fun x => if c then f x * d else 0) n := by
  rw [← rsum_mul_right, ite_rsum]

theorem left_distrib' (a b c : GA p R) : a * (b + c) = a * b + a * c := by
  apply ext; intro z
  rw [mul_co, add_co, mul_co, mul_co, ← rsum_add]
  apply rsum_congr; intro x _
  rw [← rsum_add]
  apply rsum_congr; intro y _
  rw [add_co]
  by_cases h : (x + y) % p = z % p <;> simp [h] <;> grind

theorem zero_mul' (a : GA p R) : (0 : GA p R) * a = 0 := by
  apply ext; intro z
  rw [mul_co, zero_co]
  have : ∀ x, rsum (fun y => if (x + y) % p = z % p then (0 : GA p R).f x * a.f y else 0) p = 0 := by
    intro x
    rw [rsum_congr (g := fun _ => (0 : R)) (fun y _ => by rw [zero_co]; simp; grind)]
    exact rsum_const_zero p
  rw [rsum_congr (g := fun _ => (0 : R)) (fun x _ => this x)]
  exact rsum_const_zero p

theorem right_distrib' (a b c : GA p R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', left_distrib', mul_comm' c a, mul_comm' c b]

theorem mul_zero' (a : GA p R) : a * (0 : GA p R) = 0 := by rw [mul_comm', zero_mul']

theorem add_zero' (a : GA p R) : a + 0 = a := by apply ext; intro x; rw [add_co, zero_co]; grind
theorem add_comm' (a b : GA p R) : a + b = b + a := by apply ext; intro x; rw [add_co, add_co]; grind
theorem add_assoc' (a b c : GA p R) : a + b + c = a + (b + c) := by
  apply ext; intro x; simp only [add_co]; grind
theorem neg_add_cancel' (a : GA p R) : -a + a = 0 := by apply ext; intro x; rw [add_co, neg_co, zero_co]; grind
theorem sub_eq_add_neg' (a b : GA p R) : a - b = a + -b := by apply ext; intro x; simp only [add_co, sub_co, neg_co]; grind

theorem mul_one' (hp : 0 < p) (a : GA p R) : a * 1 = a := by
  apply ext; intro z
  rw [mul_co]
  have inner : ∀ x, rsum (fun y => if (x + y) % p = z % p then a.f x * (1 : GA p R).f y else 0) p =
      if x % p = z % p then a.f x else 0 := by
    intro x
    have h1 : rsum (fun y => if (x + y) % p = z % p then a.f x * (1 : GA p R).f y else 0) p =
        rsum (fun y => if y = 0 ∧ (x + y) % p = z % p then a.f x else 0) p := by
      apply rsum_congr; intro y hy
      rw [one_co, Nat.mod_eq_of_lt hy]
      by_cases h0 : y = 0 <;> by_cases h2 : (x + y) % p = z % p <;> simp [h0, h2] <;> grind
    rw [h1, rsum_ite_collapse (fun _ => a.f x) (fun y => (x + y) % p = z % p) hp]
    simp
  rw [rsum_congr (g := fun x => if x = z % p then a.f x else 0) (fun x hx => by
    rw [inner, Nat.mod_eq_of_lt hx])]
  rw [rsum_ite_eq a.f (Nat.mod_lt z hp), a.per]

theorem one_mul' (hp : 0 < p) (a : GA p R) : 1 * a = a := by rw [mul_comm', mul_one' hp]

theorem ite_and_rsum (P Q : Prop) [Decidable P] [Decidable Q] (f : Nat → R) (n : Nat) :
    (if P then rsum (fun x => if Q then f x else 0) n else 0) = rsum (fun x => if P ∧ Q then f x else 0) n := by
  by_cases hP : P
  · simp [hP]
  · simp [hP]; exact (rsum_const_zero n).symm

theorem ite_sum_sum_mul_right (c : Prop) [Decidable c] (G : Nat → Nat → R) (d : R) :
    (if c then rsum (fun x => rsum (fun y => G x y) p) p * d else 0) =
      rsum (fun x => rsum (fun y => if c then G x y * d else 0) p) p := by
  by_cases h : c
  · simp only [h, if_true]
    rw [← rsum_mul_right]
    apply rsum_congr; intro x _
    rw [← rsum_mul_right]
  · simp only [h, if_false]
    rw [rsum_congr (g := fun _ => (0 : R)) (fun x _ => rsum_const_zero p)]
    exact (rsum_const_zero p).symm

theorem ite_sum_sum_mul_left (c : Prop) [Decidable c] (G : Nat → Nat → R) (d : R) :
    (if c then d * rsum (fun x => rsum (fun y => G x y) p) p else 0) =
      rsum (fun x => rsum (fun y => if c then d * G x y else 0) p) p := by
  by_cases h : c
  · simp only [h, if_true]
    rw [← rsum_mul_left]
    apply rsum_congr; intro x _
    rw [← rsum_mul_left]
  · simp only [h, if_false]
    rw [rsum_congr (g := fun _ => (0 : R)) (fun x _ => rsum_const_zero p)]
    exact (rsum_const_zero p).symm

theorem perm4 (E : Nat → Nat → Nat → Nat → R) :
    rsum (fun u => rsum (fun w => rsum (fun x => rsum (fun y => E u w x y) p) p) p) p =
      rsum (fun x => rsum (fun y => rsum (fun w => rsum (fun u => E u w x y) p) p) p) p := by
  rw [rsum_swap]
  rw [rsum_congr (g := fun w => rsum (fun x => rsum (fun u => rsum (fun y => E u w x y) p) p) p)
    (fun w _ => rsum_swap (fun u x => rsum (fun y => E u w x y) p) p p)]
  rw [rsum_congr (g := fun w => rsum (fun x => rsum (fun y => rsum (fun u => E u w x y) p) p) p)
    (fun w _ => rsum_congr (fun x _ => rsum_swap (fun u y => E u w x y) p p))]
  rw [rsum_swap]
  apply rsum_congr; intro x _
  exact rsum_swap (fun w y => rsum (fun u => E u w x y) p) p p

theorem perm4' (E : Nat → Nat → Nat → Nat → R) :
    rsum (fun x => rsum (fun v => rsum (fun y => rsum (fun w => E x v y w) p) p) p) p =
      rsum (fun x => rsum (fun y => rsum (fun w => rsum (fun v => E x v y w) p) p) p) p := by
  apply rsum_congr; intro x _
  rw [rsum_swap]
  apply rsum_congr; intro y _
  exact rsum_swap (fun v w => E x v y w) p p

theorem assoc_left (hp : 0 < p) (a b c : GA p R) (z : Nat) :
    ((a * b) * c).f z = rsum (fun x => rsum (fun y => rsum (fun w =>
      if ((x + y) % p + w) % p = z % p then a.f x * b.f y * c.f w else 0) p) p) p := by
  rw [mul_co]
  have step : ∀ u, u < p → ∀ w, (if (u + w) % p = z % p then (a * b).f u * c.f w else 0) =
      rsum (fun x => rsum (fun y => if (u + w) % p = z % p ∧ (x + y) % p = u then a.f x * b.f y * c.f w else 0) p) p := by
    intro u hu w
    rw [mul_co a b u, Nat.mod_eq_of_lt hu, ite_sum_sum_mul_right]
    apply rsum_congr; intro x _
    apply rsum_congr; intro y _
    by_cases h1 : (u + w) % p = z % p <;> by_cases h2 : (x + y) % p = u <;> simp [h1, h2] <;> grind
  rw [rsum_congr (g := fun u => rsum (fun w => rsum (fun x => rsum (fun y =>
      if (u + w) % p = z % p ∧ (x + y) % p = u then a.f x * b.f y * c.f w else 0) p) p) p)
    (fun u hu => rsum_congr (fun w _ => step u hu w))]
  rw [perm4 (fun u w x y => if (u + w) % p = z % p ∧ (x + y) % p = u then a.f x * b.f y * c.f w else 0)]
  apply rsum_congr; intro x _
  apply rsum_congr; intro y _
  apply rsum_congr; intro w _
  have hk : (x + y) % p < p := Nat.mod_lt _ hp
  rw [rsum_congr (g := fun u => if u = (x + y) % p ∧ (u + w) % p = z % p then a.f x * b.f y * c.f w else 0)
    (fun u _ => by
      by_cases h1 : (u + w) % p = z % p <;> by_cases h2 : (x + y) % p = u <;>
        simp [h1, h2, eq_comm] <;> grind)]
  rw [rsum_ite_collapse (fun _ => a.f x * b.f y * c.f w) (fun u => (u + w) % p = z % p) hk]

theorem assoc_right (hp : 0 < p) (a b c : GA p R) (z : Nat) :
    (a * (b * c)).f z = rsum (fun x => rsum (fun y => rsum (fun w =>
      if (x + (y + w) % p) % p = z % p then a.f x * b.f y * c.f w else 0) p) p) p := by
  rw [mul_co]
  have step : ∀ x, ∀ v, v < p → (if (x + v) % p = z % p then a.f x * (b * c).f v else 0) =
      rsum (fun y => rsum (fun w => if (x + v) % p = z % p ∧ (y + w) % p = v then a.f x * b.f y * c.f w else 0) p) p := by
    intro x v hv
    rw [mul_co b c v, Nat.mod_eq_of_lt hv, ite_sum_sum_mul_left]
    apply rsum_congr; intro y _
    apply rsum_congr; intro w _
    by_cases h1 : (x + v) % p = z % p <;> by_cases h2 : (y + w) % p = v <;> simp [h1, h2] <;> grind
  rw [rsum_congr (g := fun x => rsum (fun v => rsum (fun y => rsum (fun w =>
      if (x + v) % p = z % p ∧ (y + w) % p = v then a.f x * b.f y * c.f w else 0) p) p) p)
    (fun x _ => rsum_congr (fun v hv => step x v hv))]
  rw [perm4' (fun x v y w => if (x + v) % p = z % p ∧ (y + w) % p = v then a.f x * b.f y * c.f w else 0)]
  apply rsum_congr; intro x _
  apply rsum_congr; intro y _
  apply rsum_congr; intro w _
  have hk : (y + w) % p < p := Nat.mod_lt _ hp
  rw [rsum_congr (g := fun v => if v = (y + w) % p ∧ (x + v) % p = z % p then a.f x * b.f y * c.f w else 0)
    (fun v _ => by
      by_cases h1 : (x + v) % p = z % p <;> by_cases h2 : (y + w) % p = v <;>
        simp [h1, h2, eq_comm] <;> grind)]
  rw [rsum_ite_collapse (fun _ => a.f x * b.f y * c.f w) (fun v => (x + v) % p = z % p) hk]

theorem mul_assoc' (hp : 0 < p) (a b c : GA p R) : a * b * c = a * (b * c) := by
  apply ext; intro z
  rw [assoc_left hp, assoc_right hp]
  apply rsum_congr; intro x _
  apply rsum_congr; intro y _
  apply rsum_congr; intro w _
  have : ((x + y) % p + w) % p = (x + (y + w) % p) % p := by
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  rw [this]

theorem C_neg_mul (c : R) (a : GA p R) : C (-c) * a = -(C c * a) := by
  apply ext; intro z
  rw [mul_co, neg_co, mul_co, ← rsum_neg]
  apply rsum_congr; intro x _
  rw [← rsum_neg]
  apply rsum_congr; intro y _
  rw [C_co, C_co]
  by_cases h1 : (x + y) % p = z % p <;> by_cases h2 : x % p = 0 <;> simp [h1, h2] <;> grind

theorem C_natCast_add_one (a : Nat) : (C (((a + 1 : Nat)) : R) : GA p R) = C (a : R) + 1 := by
  apply ext; intro x
  rw [C_co, add_co, C_co, one_co, Semiring.natCast_add, Semiring.natCast_one]
  by_cases h : x % p = 0 <;> simp [h] <;> grind

instance instCommRingGA [NeZero p] : CommRing (GA p R) where
  add_zero := add_zero'
  add_comm := add_comm'
  add_assoc := add_assoc'
  mul_assoc := mul_assoc' (Nat.pos_of_ne_zero (NeZero.ne p))
  mul_one := mul_one' (Nat.pos_of_ne_zero (NeZero.ne p))
  one_mul := one_mul' (Nat.pos_of_ne_zero (NeZero.ne p))
  left_distrib := left_distrib'
  right_distrib := right_distrib'
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  pow_zero a := by
    apply ext; intro x
    show (C (1 : R) : GA p R).f x = (1 : GA p R).f x
    rw [one_co, C_co]
  pow_succ a n := rfl
  mul_comm := mul_comm'
  neg_add_cancel := neg_add_cancel'
  sub_eq_add_neg := sub_eq_add_neg'
  ofNat_succ a := C_natCast_add_one a
  ofNat_eq_natCast n := rfl
  nsmul_eq_natCast_mul n a := rfl
  neg_zsmul i a := by
    show C (((-i : Int)) : R) * a = -(C ((i : Int) : R) * a)
    rw [Ring.intCast_neg, C_neg_mul]
  zsmul_natCast_eq_nsmul n a := by
    show C (((n : Int)) : R) * a = C (n : R) * a
    rw [Ring.intCast_natCast]
  intCast_ofNat n := by
    show (C (((OfNat.ofNat n : Int)) : R) : GA p R) = C (n : R)
    rw [show ((OfNat.ofNat n : Int)) = ((n : Nat) : Int) from rfl, Ring.intCast_natCast]
  intCast_neg i := by
    show (C (((-i : Int)) : R) : GA p R) = -(C (i : R))
    rw [Ring.intCast_neg]
    apply ext; intro x
    rw [C_co, neg_co, C_co]
    by_cases h : x % p = 0 <;> simp [h] <;> grind

end GA

end

end ThetaLaws.Congruent.GroupAlg

#print axioms ThetaLaws.Congruent.GroupAlg.GA.ext
#print axioms ThetaLaws.Congruent.GroupAlg.GA.co
#print axioms ThetaLaws.Congruent.GroupAlg.GA.co_mod
#print axioms ThetaLaws.Congruent.GroupAlg.GA.C
#print axioms ThetaLaws.Congruent.GroupAlg.GA.mono
#print axioms ThetaLaws.Congruent.GroupAlg.GA.add
#print axioms ThetaLaws.Congruent.GroupAlg.GA.neg
#print axioms ThetaLaws.Congruent.GroupAlg.GA.sub
#print axioms ThetaLaws.Congruent.GroupAlg.GA.mul
#print axioms ThetaLaws.Congruent.GroupAlg.GA.pow
#print axioms ThetaLaws.Congruent.GroupAlg.GA.add_co
#print axioms ThetaLaws.Congruent.GroupAlg.GA.neg_co
#print axioms ThetaLaws.Congruent.GroupAlg.GA.sub_co
#print axioms ThetaLaws.Congruent.GroupAlg.GA.zero_co
#print axioms ThetaLaws.Congruent.GroupAlg.GA.mul_co
#print axioms ThetaLaws.Congruent.GroupAlg.GA.C_co
#print axioms ThetaLaws.Congruent.GroupAlg.GA.mono_co
#print axioms ThetaLaws.Congruent.GroupAlg.GA.mul_comm'
#print axioms ThetaLaws.Congruent.GroupAlg.GA.rsum_ite_collapse
#print axioms ThetaLaws.Congruent.GroupAlg.GA.one_co
#print axioms ThetaLaws.Congruent.GroupAlg.GA.ite_rsum
#print axioms ThetaLaws.Congruent.GroupAlg.GA.rsum_ite_mul_right
#print axioms ThetaLaws.Congruent.GroupAlg.GA.left_distrib'
#print axioms ThetaLaws.Congruent.GroupAlg.GA.zero_mul'
#print axioms ThetaLaws.Congruent.GroupAlg.GA.right_distrib'
#print axioms ThetaLaws.Congruent.GroupAlg.GA.mul_zero'
#print axioms ThetaLaws.Congruent.GroupAlg.GA.add_zero'
#print axioms ThetaLaws.Congruent.GroupAlg.GA.add_comm'
#print axioms ThetaLaws.Congruent.GroupAlg.GA.add_assoc'
#print axioms ThetaLaws.Congruent.GroupAlg.GA.neg_add_cancel'
#print axioms ThetaLaws.Congruent.GroupAlg.GA.sub_eq_add_neg'
#print axioms ThetaLaws.Congruent.GroupAlg.GA.mul_one'
#print axioms ThetaLaws.Congruent.GroupAlg.GA.one_mul'
#print axioms ThetaLaws.Congruent.GroupAlg.GA.ite_and_rsum
#print axioms ThetaLaws.Congruent.GroupAlg.GA.ite_sum_sum_mul_right
#print axioms ThetaLaws.Congruent.GroupAlg.GA.ite_sum_sum_mul_left
#print axioms ThetaLaws.Congruent.GroupAlg.GA.perm4
#print axioms ThetaLaws.Congruent.GroupAlg.GA.perm4'
#print axioms ThetaLaws.Congruent.GroupAlg.GA.assoc_left
#print axioms ThetaLaws.Congruent.GroupAlg.GA.assoc_right
#print axioms ThetaLaws.Congruent.GroupAlg.GA.mul_assoc'
#print axioms ThetaLaws.Congruent.GroupAlg.GA.C_neg_mul
#print axioms ThetaLaws.Congruent.GroupAlg.GA.C_natCast_add_one
#print axioms ThetaLaws.Congruent.GroupAlg.GA.instCommRingGA
