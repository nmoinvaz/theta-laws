import ThetaLaws.Congruences.GaussHensel

/-!
# Law (232), Step 3 of `psi-reciprocity.md`: squares and square classes of units at 2

`proofs/psi-reciprocity.md`, Step 3: a unit `≡ 1 (mod 8)` is a square, so the class of `α` in
`V = (𝒪_K ⊗ ℤ₂)^× / squares` depends on `α mod 8`; `V` has 16 classes at `d = 7` and 8 where 2 is inert.

* `sqrt_gen`: in any commutative ring `R` (`Lean.Grind.CommRing`), if `u = 1 + 8t`, then for every `M` there are `x, s`
  with `x² = u + 2^{M+3} s`; the step `x ↦ x (1 - 4 p s)`, `p = 2^M`, gains one bit. `isSq_of_mod8`: if `u ≡ z₀² (mod 8)`
  and `z₀` is invertible mod every `2^N`, then `IsSq u`: for every `N` there is `z` with `z² ≡ u (mod 2^N)`.
* In `ℤ`: `int_isSq_iff`, an odd `u` is a square in `ℤ₂` exactly when `u ≡ 1 (mod 8)`; `int_class_iff`, `x y` is a square
  exactly when `x ≡ y (mod 8)`; the four classes `1, 3, 5, 7`, and the 16 classes of pairs at `d = 7`.
* In `ℤ[ω]`, `ω = (1 + √5)/2`, `ω² = ω + 1`, `W` below, the ring of integers of `ℚ₂(√5)` up to completion:
  `UnitW` is a unit of `ℤ₂[ω]` (not both coordinates even); `isSq_W_of_mod8`, a unit `≡ z₀² (mod 8)` is a square;
  `W_square_iff`, for units `x, y`, `x y` is a square exactly when the residues mod 8 multiply into the set of squares;
  there are 48 residues of units mod 8, 6 of them squares (`μ₃ × {1, 5}`), and `reps`, 8 residues that are pairwise
  inequivalent and cover every unit: `V` has exactly 8 classes.

The `mutant_*` theorems: `5` is not a square in `ℤ₂` (but `five_sq_W`: `5 = (2ω - 1)²` is one in `ℤ₂[ω]`), `1 + 4ω` is
not a square in `ℤ₂[ω]`, the four classes of `ℤ₂` do not cover the units of `ℤ₂[ω]`, one `ℤ₂` coordinate does not
give the classes at `d = 7`, and the step identity fails without its last term.
-/

namespace ThetaLaws.PsiClasses

open ThetaLaws.Congruences

/-! ## The Hensel step for square roots, in any commutative ring -/

theorem sqrt_step {R : Type} [Lean.Grind.CommRing R] (x u t s p : R) (hu : u = 1 + 8 * t)
    (h : x * x = u + 8 * p * s) :
    (x * (1 - 4 * p * s)) * (x * (1 - 4 * p * s)) =
      u + 16 * p * (-(4 * t * s) + p * u * s ^ 2 - 4 * p * s ^ 2 + 8 * p ^ 2 * s ^ 3) := by
  grind

theorem sqrt_gen {R : Type} [Lean.Grind.CommRing R] (u t : R) (hu : u = 1 + 8 * t) :
    ∀ M : Nat, ∃ x s : R, x * x = u + (2 : R) ^ (M + 3) * s
  | 0 => ⟨1, -t, by grind⟩
  | M + 1 => by
    obtain ⟨x, s, h⟩ := sqrt_gen u t hu M
    have h3 : (2 : R) ^ (M + 3) = 8 * 2 ^ M := by
      rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ]
      grind
    have h4 : (2 : R) ^ (M + 1 + 3) = 16 * 2 ^ M := by
      rw [show M + 1 + 3 = (M + 3) + 1 by omega, Lean.Grind.Semiring.pow_succ, h3]
      grind
    refine ⟨x * (1 - 4 * (2 : R) ^ M * s), -(4 * t * s) + (2 : R) ^ M * u * s ^ 2 - 4 * (2 : R) ^ M * s ^ 2 +
      8 * ((2 : R) ^ M) ^ 2 * s ^ 3, ?_⟩
    rw [h4]
    rw [h3] at h
    have := sqrt_step x u t s (2 ^ M) hu (by grind)
    grind

/-- `u` is a square mod every `2^N` -/
def IsSq {R : Type} [Lean.Grind.CommRing R] (u : R) : Prop := ∀ N : Nat, ∃ z e : R, z * z = u + (2 : R) ^ N * e

theorem isSq_of_mod8 {R : Type} [Lean.Grind.CommRing R] (u z0 c : R) (hu : u = z0 * z0 + 8 * c)
    (hinv : ∀ N : Nat, ∃ w e : R, w * z0 = 1 + (2 : R) ^ N * e) : IsSq u := by
  intro N
  obtain ⟨w, e0, hw⟩ := hinv (N + 3)
  have h3 : (2 : R) ^ (N + 3) = 8 * 2 ^ N := by
    rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ]
    grind
  rw [h3] at hw
  obtain ⟨x, s, hx⟩ := sqrt_gen (u * w ^ 2)
    (2 * (2 : R) ^ N * e0 + 8 * ((2 : R) ^ N) ^ 2 * e0 ^ 2 + c * w ^ 2) (by grind) N
  rw [h3] at hx
  exact ⟨x * z0, 8 * (u * (2 * e0 + 8 * (2 : R) ^ N * e0 ^ 2) + s * z0 ^ 2), by grind⟩

/-! ## `ℤ₂`: 4 classes, and 16 at `d = 7` -/

theorem int_isSq_of_mod8 (u : Int) (h : u % 8 = 1) : IsSq u :=
  isSq_of_mod8 u 1 ((u - 1) / 8) (by omega) (fun N => ⟨1, 0, by grind⟩)

theorem sq_mod8 (z : Int) : (z * z) % 8 = 0 ∨ (z * z) % 8 = 1 ∨ (z * z) % 8 = 4 := by
  have e := Int.mul_emod z z 8
  have h : z % 8 = 0 ∨ z % 8 = 1 ∨ z % 8 = 2 ∨ z % 8 = 3 ∨ z % 8 = 4 ∨ z % 8 = 5 ∨ z % 8 = 6 ∨ z % 8 = 7 := by
    omega
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] at e <;> omega

theorem int_mod8_of_isSq (u : Int) (hu : u % 2 = 1) (h : IsSq u) : u % 8 = 1 := by
  obtain ⟨z, e, hz⟩ := h 3
  have h8 : (2 : Int) ^ 3 = 8 := by decide
  rw [h8] at hz
  have := sq_mod8 z
  omega

theorem int_isSq_iff (u : Int) (hu : u % 2 = 1) : IsSq u ↔ u % 8 = 1 :=
  ⟨int_mod8_of_isSq u hu, int_isSq_of_mod8 u⟩

theorem mul_mod8_one (x y : Int) (hx : x % 2 = 1) (hy : y % 2 = 1) : (x * y) % 8 = 1 ↔ x % 8 = y % 8 := by
  have e := Int.mul_emod x y 8
  have h1 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  have h2 : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> rw [h1, h2] at e <;> omega

/-- for odd `x, y` the product is a square in `ℤ₂` exactly when `x ≡ y (mod 8)` -/
theorem int_class_iff (x y : Int) (hx : x % 2 = 1) (hy : y % 2 = 1) : IsSq (x * y) ↔ x % 8 = y % 8 := by
  have hxy : (x * y) % 2 = 1 := by
    have e := Int.mul_emod x y 2
    rw [hx, hy] at e
    omega
  rw [int_isSq_iff _ hxy, mul_mod8_one x y hx hy]

/-- the residues of units mod 8, one for each class -/
def zReps : List Int := [1, 3, 5, 7]

theorem mem_zReps (x : Int) : x ∈ zReps ↔ x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7 := by simp [zReps]

theorem zReps_inequiv : ∀ x ∈ zReps, ∀ y ∈ zReps, x ≠ y → ¬ IsSq (x * y) := by
  intro x hx y hy hne h
  rw [mem_zReps] at hx hy
  have := (int_class_iff x y (by omega) (by omega)).mp h
  omega

theorem zReps_cover (x : Int) (hx : x % 2 = 1) : ∃ r ∈ zReps, IsSq (x * r) := by
  have h : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases h with h | h | h | h
  · exact ⟨1, by simp [zReps], (int_class_iff x 1 hx (by omega)).mpr (by omega)⟩
  · exact ⟨3, by simp [zReps], (int_class_iff x 3 hx (by omega)).mpr (by omega)⟩
  · exact ⟨5, by simp [zReps], (int_class_iff x 5 hx (by omega)).mpr (by omega)⟩
  · exact ⟨7, by simp [zReps], (int_class_iff x 7 hx (by omega)).mpr (by omega)⟩

/-- `d = 7`: `𝒪_K ⊗ ℤ₂ = ℤ₂ × ℤ₂`, and a pair of odd integers is a square exactly when both coordinates are -/
theorem V7_class_iff (x1 x2 y1 y2 : Int) (h1 : x1 % 2 = 1) (h2 : x2 % 2 = 1) (h3 : y1 % 2 = 1)
    (h4 : y2 % 2 = 1) :
    (IsSq (x1 * y1) ∧ IsSq (x2 * y2)) ↔ (x1 % 8 = y1 % 8 ∧ x2 % 8 = y2 % 8) := by
  rw [int_class_iff x1 y1 h1 h3, int_class_iff x2 y2 h2 h4]

/-- the 16 classes at `d = 7` -/
def v7Reps : List (Int × Int) := zReps.flatMap fun a => zReps.map fun b => (a, b)

theorem v7Reps_length : v7Reps.length = 16 := by decide

theorem v7Reps_inequiv : ∀ p ∈ v7Reps, ∀ q ∈ v7Reps, p ≠ q → ¬ (IsSq (p.1 * q.1) ∧ IsSq (p.2 * q.2)) := by
  intro p hp q hq hne ⟨h1, h2⟩
  simp only [v7Reps, List.mem_flatMap, List.mem_map] at hp hq
  obtain ⟨a, ha, b, hb, rfl⟩ := hp
  obtain ⟨c, hc, d, hd, rfl⟩ := hq
  by_cases hac : a = c
  · by_cases hbd : b = d
    · exact hne (by rw [hac, hbd])
    · exact zReps_inequiv b hb d hd hbd h2
  · exact zReps_inequiv a ha c hc hac h1

theorem v7Reps_cover (x1 x2 : Int) (h1 : x1 % 2 = 1) (h2 : x2 % 2 = 1) :
    ∃ p ∈ v7Reps, IsSq (x1 * p.1) ∧ IsSq (x2 * p.2) := by
  obtain ⟨a, ha, hsa⟩ := zReps_cover x1 h1
  obtain ⟨b, hb, hsb⟩ := zReps_cover x2 h2
  refine ⟨(a, b), ?_, hsa, hsb⟩
  simp only [v7Reps, List.mem_flatMap, List.mem_map]
  exact ⟨a, ha, b, hb, rfl⟩

/-! ## `ℤ₂[ω]`, `ω = (1 + √5)/2`: 8 classes where 2 is inert -/

/-- `a + b ω` with `ω² = ω + 1` -/
structure W where
  a : Int
  b : Int
deriving DecidableEq

namespace W

theorem ext {x y : W} (h1 : x.a = y.a) (h2 : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

instance : Add W := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Mul W := ⟨fun x y => ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩
instance : Neg W := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub W := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : NatCast W := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast W := ⟨fun n => ⟨n, 0⟩⟩
instance (n : Nat) : OfNat W n := ⟨⟨n, 0⟩⟩
instance : SMul Nat W := ⟨fun n x => ⟨n, 0⟩ * x⟩
instance : SMul Int W := ⟨fun n x => ⟨n, 0⟩ * x⟩

def wpow (x : W) : Nat → W
  | 0 => ⟨1, 0⟩
  | n + 1 => wpow x n * x

instance : HPow W Nat W := ⟨wpow⟩

@[simp] theorem add_a (x y : W) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : W) : (x + y).b = x.b + y.b := rfl
@[simp] theorem mul_a (x y : W) : (x * y).a = x.a * y.a + x.b * y.b := rfl
@[simp] theorem mul_b (x y : W) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl
@[simp] theorem neg_a (x : W) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : W) : (-x).b = -x.b := rfl
@[simp] theorem sub_a (x y : W) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : W) : (x - y).b = x.b - y.b := rfl
@[simp] theorem natCast_a (n : Nat) : (n : W).a = n := rfl
@[simp] theorem natCast_b (n : Nat) : (n : W).b = 0 := rfl
@[simp] theorem ofNat_a (n : Nat) : (no_index (OfNat.ofNat n) : W).a = n := rfl
@[simp] theorem ofNat_b (n : Nat) : (no_index (OfNat.ofNat n) : W).b = 0 := rfl
@[simp] theorem zero_a : (0 : W).a = 0 := rfl
@[simp] theorem zero_b : (0 : W).b = 0 := rfl
@[simp] theorem one_a : (1 : W).a = 1 := rfl
@[simp] theorem one_b : (1 : W).b = 0 := rfl
@[simp] theorem intCast_a (n : Int) : (n : W).a = n := rfl
@[simp] theorem intCast_b (n : Int) : (n : W).b = 0 := rfl

instance : Lean.Grind.CommRing W where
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

end W

open W

theorem two_pow_W (k : Nat) : ((2 : W) ^ k).a = 2 ^ k ∧ ((2 : W) ^ k).b = 0 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [Lean.Grind.Semiring.pow_succ]
    simp only [mul_a, mul_b, ih.1, ih.2, ofNat_a, ofNat_b]
    constructor
    · rw [Int.pow_succ]; simp
    · simp

/-- a unit of `ℤ₂[ω]`: not both coordinates even, that is, nonzero in `𝔽₄` -/
def UnitW (x : W) : Prop := ¬ (x.a % 2 = 0 ∧ x.b % 2 = 0)

instance (x : W) : Decidable (UnitW x) := by unfold UnitW; infer_instance

def normW (x : W) : Int := x.a * x.a + x.a * x.b - x.b * x.b

theorem normW_mul (x y : W) : normW (x * y) = normW x * normW y := by
  unfold normW; simp only [mul_a, mul_b]; grind

theorem unitW_iff (x : W) : UnitW x ↔ normW x % 2 = 1 := by
  unfold UnitW normW
  have ha : x.a % 2 = 0 ∨ x.a % 2 = 1 := by omega
  have hb : x.b % 2 = 0 ∨ x.b % 2 = 1 := by omega
  have e : (x.a * x.a + x.a * x.b - x.b * x.b) % 2 =
      ((x.a % 2) * (x.a % 2) + (x.a % 2) * (x.b % 2) - (x.b % 2) * (x.b % 2)) % 2 := by
    simp [Int.add_emod, Int.mul_emod, Int.sub_emod]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [e, ha, hb] <;> simp

theorem unitW_mul {x y : W} (hx : UnitW x) (hy : UnitW y) : UnitW (x * y) := by
  rw [unitW_iff] at *
  rw [normW_mul]
  have e := Int.mul_emod (normW x) (normW y) 2
  rw [hx, hy] at e
  omega

theorem inverse_W {z : W} (hz : UnitW z) (N : Nat) : ∃ w e : W, w * z = 1 + (2 : W) ^ N * e := by
  rw [unitW_iff] at hz
  obtain ⟨m, k, hk⟩ := GaussHensel.odd_inv _ hz N
  refine ⟨⟨(z.a + z.b) * m, -(z.b * m)⟩, ⟨2 * k, 0⟩, ?_⟩
  obtain ⟨h1, h2⟩ := two_pow_W N
  have e : (2 : Int) ^ (N + 1) = 2 ^ N * 2 := Int.pow_succ 2 N
  rw [e] at hk
  unfold normW at hk
  refine W.ext ?_ ?_
  · simp only [mul_a, add_a, one_a, h1, h2]; grind
  · simp only [mul_b, add_b, one_b, h2]; grind

theorem sq_of_cong {u z0 c : W} (hu : u = z0 * z0 + 8 * c) (hz : UnitW z0) : IsSq u :=
  isSq_of_mod8 u z0 c hu (fun N => inverse_W hz N)

/-! ### Residues mod 8 -/

/-- the residue mod 8 -/
def red (x : W) : W := ⟨x.a % 8, x.b % 8⟩

/-- the 64 residues -/
def allRes : List W := (List.range 8).flatMap fun (a : Nat) => (List.range 8).map fun (b : Nat) => (⟨(a : Int), (b : Int)⟩ : W)

/-- the residues of units -/
def unitRes : List W := allRes.filter fun z => decide (UnitW z)

/-- the residues of squares -/
def sqRes : List W := allRes.map fun z => red (z * z)

/-- eight residues of units, one for each class -/
def reps : List W := [⟨0, 1⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨1, 3⟩, ⟨1, 4⟩, ⟨1, 6⟩, ⟨2, 1⟩, ⟨3, 0⟩]

theorem unitRes_length : unitRes.length = 48 := by decide +kernel

/-- six of the 48 residues of units are squares: `μ₃ × {1, 5}` -/
theorem unit_squares_count : (unitRes.filter fun u => decide (u ∈ sqRes)).length = 6 := by decide +kernel

theorem reps_length : reps.length = 8 := by decide

theorem reps_units : ∀ r ∈ reps, UnitW r := by decide +kernel

theorem reps_inequiv_res : ∀ r ∈ reps, ∀ s ∈ reps, r ≠ s → red (r * s) ∉ sqRes := by decide +kernel

theorem reps_cover_res : ∀ u ∈ unitRes, ∃ r ∈ reps, red (u * r) ∈ sqRes := by decide +kernel

theorem mul8_a (c : W) : (8 * c).a = 8 * c.a := by
  show (8 : Int) * c.a + 0 * c.b = 8 * c.a
  omega

theorem mul8_b (c : W) : (8 * c).b = 8 * c.b := by
  show (8 : Int) * c.b + 0 * c.a + 0 * c.b = 8 * c.b
  omega

theorem red_cong (x : W) : x = red x + 8 * ⟨x.a / 8, x.b / 8⟩ := by
  refine W.ext ?_ ?_
  · simp only [add_a, mul8_a, red]; omega
  · simp only [add_b, mul8_b, red]; omega

theorem red_add8 (x c : W) : red (x + 8 * c) = red x := by
  unfold red
  refine W.ext ?_ ?_
  · simp only [add_a, mul8_a]; omega
  · simp only [add_b, mul8_b]; omega

theorem red_mem_allRes (x : W) : red x ∈ allRes := by
  unfold allRes
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨(x.a % 8).toNat, by omega, (x.b % 8).toNat, by omega, ?_⟩
  unfold red
  refine W.ext ?_ ?_ <;> simp <;> omega

theorem unitW_red {x : W} (hx : UnitW x) : UnitW (red x) := by
  unfold UnitW red at *
  simp only at *
  omega

theorem mem_unitRes {u : W} (hu : UnitW u) (hm : u ∈ allRes) : u ∈ unitRes := by
  unfold unitRes
  simp [List.mem_filter, hm, hu]

theorem red_mul_left (x r : W) : red (x * r) = red (red x * r) := by
  have h := red_cong x
  calc red (x * r) = red ((red x + 8 * (⟨x.a / 8, x.b / 8⟩ : W)) * r) := by rw [← h]
    _ = red (red x * r + 8 * (⟨x.a / 8, x.b / 8⟩ * r)) := by
        congr 1; grind
    _ = red (red x * r) := red_add8 _ _

theorem red_sq (z : W) : red (z * z) = red (red z * red z) := by
  rw [red_mul_left z z, show red z * z = z * red z by grind, red_mul_left z (red z)]

theorem unit_of_sq {z0 u c : W} (hu : u = z0 * z0 + 8 * c) (h : UnitW u) : UnitW z0 := by
  intro ⟨ha, hb⟩
  obtain ⟨k, hk⟩ : ∃ k, z0.a = 2 * k := ⟨z0.a / 2, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l, z0.b = 2 * l := ⟨z0.b / 2, by omega⟩
  apply h
  have e1 : u.a = 2 * (2 * k * k + 2 * l * l + 4 * c.a) := by
    rw [hu, add_a, mul8_a, mul_a]; grind
  have e2 : u.b = 2 * (4 * k * l + 2 * l * l + 4 * c.b) := by
    rw [hu, add_b, mul8_b, mul_b]; grind
  omega

/-- **squares**: for units `x, y`, `x y` is a square in `ℤ₂[ω]` exactly when its residue mod 8 is a square residue -/
theorem W_square_iff (x y : W) (hx : UnitW x) (hy : UnitW y) : IsSq (x * y) ↔ red (x * y) ∈ sqRes := by
  constructor
  · intro h
    obtain ⟨z, e, hz⟩ := h 3
    have h8 : (2 : W) ^ 3 = 8 := by decide
    rw [h8] at hz
    have hzz : red (z * z) = red (x * y) := by
      have : z * z = x * y + 8 * e := hz
      rw [this, red_add8]
    unfold sqRes
    rw [← hzz, List.mem_map]
    exact ⟨red z, red_mem_allRes z, (red_sq z).symm⟩
  · intro h
    unfold sqRes at h
    rw [List.mem_map] at h
    obtain ⟨z0, -, hz0⟩ := h
    have e1 := red_cong (x * y)
    have e2 := red_cong (z0 * z0)
    have hxy : x * y = z0 * z0 + 8 * (⟨(x * y).a / 8, (x * y).b / 8⟩ - ⟨(z0 * z0).a / 8, (z0 * z0).b / 8⟩) := by
      grind
    exact sq_of_cong hxy (unit_of_sq hxy (unitW_mul hx hy))

theorem reps_inequiv : ∀ r ∈ reps, ∀ s ∈ reps, r ≠ s → ¬ IsSq (r * s) := by
  intro r hr s hs hne h
  exact reps_inequiv_res r hr s hs hne
    ((W_square_iff r s (reps_units r hr) (reps_units s hs)).mp h)

/-- **8 classes where 2 is inert**: every unit is in the class of one of `reps` -/
theorem reps_cover (x : W) (hx : UnitW x) : ∃ r ∈ reps, IsSq (x * r) := by
  obtain ⟨r, hr, hsq⟩ := reps_cover_res (red x) (mem_unitRes (unitW_red hx) (red_mem_allRes x))
  refine ⟨r, hr, (W_square_iff x r hx (reps_units r hr)).mpr ?_⟩
  rw [red_mul_left x r]
  exact hsq

/-- `5 = (2ω - 1)²` is a square in `ℤ₂[ω]`, not in `ℤ₂` -/
theorem five_sq_W : IsSq (⟨5, 0⟩ : W) := by
  intro N
  exact ⟨⟨-1, 2⟩, 0, W.ext (by simp) (by simp)⟩

/-! ## Mutants -/

theorem mutant_int_five : ¬ IsSq (5 : Int) := fun h => by
  have := (int_isSq_iff 5 (by decide)).mp h
  exact absurd this (by decide)

/-- `1 + 4ω ≡ 1 (mod 4)` is not a square, so `1 + 8𝒪` cannot be replaced by `1 + 4𝒪` -/
theorem mutant_W_1_4w : ¬ IsSq (⟨1, 4⟩ : W) := fun h => by
  have e : (⟨1, 4⟩ : W) * 1 = ⟨1, 4⟩ := by decide
  have := (W_square_iff ⟨1, 4⟩ 1 (by decide) (by decide)).mp (by rw [e]; exact h)
  exact absurd this (by decide +kernel)

/-- the four classes of `ℤ₂` do not cover the units of `ℤ₂[ω]` -/
theorem mutant_four_classes : ¬ ∀ u ∈ unitRes, ∃ r ∈ ([⟨1, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨7, 0⟩] : List W),
    red (u * r) ∈ sqRes := by decide +kernel

/-- `d = 7`: one coordinate does not give the classes: a single `r` in `ℤ₂` cannot serve `x₁ = 1` and `x₂ = 3` -/
theorem mutant_v7_diagonal : ¬ ∀ x1 x2 : Int, x1 % 2 = 1 → x2 % 2 = 1 →
    ∃ r ∈ zReps, IsSq (x1 * r) ∧ IsSq (x2 * r) := by
  intro h
  obtain ⟨r, hr, h1, h2⟩ := h 1 3 (by decide) (by decide)
  rw [mem_zReps] at hr
  have := (int_class_iff 1 r (by decide) (by omega)).mp h1
  have := (int_class_iff 3 r (by decide) (by omega)).mp h2
  omega

/-- the step identity without the `8 p² s³` term fails at `x = 5`, `u = 9`, `t = 1`, `p = 1`, `s = 2` -/
theorem mutant_step : ¬ ((5 * (1 - 4 * 1 * 2) : Int) * (5 * (1 - 4 * 1 * 2)) =
    9 + 16 * 1 * (-(4 * 1 * 2) + 1 * 9 * 2 ^ 2 - 4 * 1 * 2 ^ 2)) := by decide

end ThetaLaws.PsiClasses

#print axioms ThetaLaws.PsiClasses.sqrt_gen
#print axioms ThetaLaws.PsiClasses.isSq_of_mod8
#print axioms ThetaLaws.PsiClasses.int_isSq_iff
#print axioms ThetaLaws.PsiClasses.int_class_iff
#print axioms ThetaLaws.PsiClasses.zReps_inequiv
#print axioms ThetaLaws.PsiClasses.zReps_cover
#print axioms ThetaLaws.PsiClasses.v7Reps_inequiv
#print axioms ThetaLaws.PsiClasses.v7Reps_cover
#print axioms ThetaLaws.PsiClasses.v7Reps_length
#print axioms ThetaLaws.PsiClasses.inverse_W
#print axioms ThetaLaws.PsiClasses.unitRes_length
#print axioms ThetaLaws.PsiClasses.unit_squares_count
#print axioms ThetaLaws.PsiClasses.W_square_iff
#print axioms ThetaLaws.PsiClasses.reps_length
#print axioms ThetaLaws.PsiClasses.reps_inequiv
#print axioms ThetaLaws.PsiClasses.reps_cover
#print axioms ThetaLaws.PsiClasses.five_sq_W
#print axioms ThetaLaws.PsiClasses.mutant_int_five
#print axioms ThetaLaws.PsiClasses.mutant_W_1_4w
#print axioms ThetaLaws.PsiClasses.mutant_four_classes
#print axioms ThetaLaws.PsiClasses.mutant_v7_diagonal
#print axioms ThetaLaws.PsiClasses.mutant_step
