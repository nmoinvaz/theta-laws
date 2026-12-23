/-!
# The real ratios of `proofs/theta-ratios.md`

Core Lean, no Mathlib. `ℂ` is `Cx R`, pairs over an ordered field `R` standing for `ℝ` (`Cx`, with `conj`, `nsq`, `inv`),
a Heegner point `(-B + √-d)/(2A)` is `hp sd A B` with `sd = √d`, `-z̄` is `negconj`, `-1/(nz)` is `fr n`, and
`(α β; κ δ) z` is `act`. A form is `Form`, its class `cls` in a commutative group `CGrp`.

The cited inputs are the fields of two structures, each in the page's wording:

* `Theta`: Step 1, `θ_Q(-z̄) = conj θ_Q(z)` (integer coefficients); Step 2, `θ_Q(-1/(nz)) = -i√n z θ_{Q^#}(z)` (Poisson
  summation), with `θ_{Q^#} = θ_Q` (`sharp_ev`, the sum is over `ℤ²`); Step 4, `θ_Q ∈ M₁(Γ₀(n), χ)` with one `χ`, all at `z`
  in the upper half plane.
* `Classes`: the class map on primitive forms of discriminant `-d` (invariant under equivalence, inverting `b`,
  multiplicative on united forms) and the bijection of Gross–Kohnen–Zagier (p. 499) for Step 3 (`gkz`).

Proved, from those:

* `fr_hp`: `-1/(n·(-τ̄)) = (-b + √-d)/(2nc)` for `τ = (-b + √-d)/(2an)` with `b² + d = 4anc`, the points of Step 3;
  `negconj_hp`, `sharp_ev`, `sharp_equiv`, `equiv_swap`: `[c, b, a] ~ [a, -b, c]`, the action on the classes.
* `CGrp.inv_of_prod`: `XY[𝔑] = 1` gives `Y = (X[𝔑])⁻¹` in an abelian group.
* `rel_F`, `norm_F`: the chain of Steps 1, 2, 4 gives `θ(z_Y) = F conj θ(z_X)` with `F = -i√n z₀/(χ(δ)(κ z_Y + δ))`,
  and `|F|² Im z_Y = Im z₀` from `Im γz = Im z/|κz + δ|²`.
* `pair248`: (248), the pairing at every class number, with `|F|² = a_Y/a_X`: the class of `-1/(n z₀)` is
  `[c, b, n a_X] ~ [n a_X, -b, c]`, the inverse of the composite `[a_X, b, nc][n, b, a_X c]`, so it is `γ τ_Y`.
* `real_of_pair`, `ratio_real`: `u = F conj u` and `v = F conj v` give `u/v` real.
* `real_ratio`: (219), (226), (233), (237), (240): at class number 1 (`hcl`), `θ_Q(τ) = F conj θ_Q(τ)` with `|F| = 1`
  for every `Q`, and every ratio is real. `prim_coprime`, `prim_dvd` give the primitivity of `[n, b₀, c₀]` (the page's
  `p ∣ n, b₀, c₀ ⇒ p ∣ d`), with an instance of each law's shape at the end.
* Models: `zeroTheta` has every hypothesis of `Theta` (with `θ = 0`); `trivGroup` the group laws. One numeric instance
  (`d = 4`, `n = 25`, `b₀ = 14`, `c₀ = 2`, `γ = (-3 -1; 25 8)`) has `γτ = w`, `F = (-3 - 4i)/5`, `|F| = 1`, and values
  `θ ≠ 0` that meet the three relations of Steps 1, 2 and 4 at the three points (`model_rel`) with a real ratio
  (`model_real`).
* Mutants: the sign of Step 2 (`mutant_fricke_sign`), the character (`mutant_character`), a factor that depends on the
  class (`mutant_F_per_class`), `Q^# = [c, b, a]` (`mutant_sharp`) and `Y = X[𝔑]` for `(X[𝔑])⁻¹` (`mutant_inverse`).

Not proved: Poisson summation, the transformation law of `θ_Q`, the bijection of Gross–Kohnen–Zagier, Dirichlet
composition, and that `θ` can be nonzero at every `z` (only the zero function is built); `gkz` has no model, so
`Classes` is not shown inhabited.
-/

set_option linter.unusedSectionVars false

namespace ThetaLaws.Ternary.ThetaRatios

open Lean.Grind Std

attribute [local instance] Semiring.natCast Ring.intCast

@[ext] structure Cx (R : Type) where
  re : R
  im : R

namespace Cx

variable {R : Type} [Field R] [IsCharP R 0]

def mul (z w : Cx R) : Cx R := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def add (z w : Cx R) : Cx R := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : Cx R) : Cx R := ⟨-z.re, -z.im⟩
def conj (z : Cx R) : Cx R := ⟨z.re, -z.im⟩
def nsq (z : Cx R) : R := z.re * z.re + z.im * z.im
def inv (z : Cx R) : Cx R := ⟨z.re * (nsq z)⁻¹, -(z.im * (nsq z)⁻¹)⟩
def ofInt (k : Int) : Cx R := ⟨(k : R), 0⟩

instance : Mul (Cx R) := ⟨mul⟩
instance : Add (Cx R) := ⟨add⟩
instance : Neg (Cx R) := ⟨neg⟩

theorem mul_def (z w : Cx R) : z * w = ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩ := rfl
theorem add_def (z w : Cx R) : z + w = ⟨z.re + w.re, z.im + w.im⟩ := rfl
theorem neg_def (z : Cx R) : -z = ⟨-z.re, -z.im⟩ := rfl

theorem mul_comm (z w : Cx R) : z * w = w * z := by ext <;> simp [mul_def] <;> grind
theorem mul_assoc (z w v : Cx R) : z * w * v = z * (w * v) := by ext <;> simp [mul_def] <;> grind
theorem conj_mul (z w : Cx R) : conj (z * w) = conj z * conj w := by ext <;> simp [mul_def, conj] <;> grind
theorem conj_conj (z : Cx R) : conj (conj z) = z := by ext <;> simp [conj] <;> grind
theorem nsq_mul (z w : Cx R) : nsq (z * w) = nsq z * nsq w := by simp [mul_def, nsq]; grind

theorem inv_mul {z : Cx R} (h : nsq z ≠ 0) : inv z * z = ofInt 1 := by
  have h1 : nsq z * (nsq z)⁻¹ = 1 := Field.mul_inv_cancel h
  ext <;> simp [mul_def, inv, ofInt, nsq] at * <;> grind

theorem inv_mul' {z : Cx R} (h : nsq z ≠ 0) : z * inv z = ofInt 1 := by rw [mul_comm]; exact inv_mul h

theorem one_mul (z : Cx R) : ofInt 1 * z = z := by ext <;> simp [mul_def, ofInt] <;> grind

theorem cast_ne {k : Int} (h : k ≠ 0) : (k : R) ≠ 0 := by
  intro h0
  have := (IsCharP.intCast_eq_zero_iff (α := R) 0 k).1 h0
  simp at this; omega

section Ord

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem sum_sq_ne {x y : R} (h : y ≠ 0) : x * x + y * y ≠ 0 := by
  have h1 : 0 ≤ x * x := by have := OrderedRing.sq_nonneg (R := R) (a := x); grind
  have h3 : 0 < y * y := by
    refine Classical.byContradiction fun hc => ?_
    have h2 : 0 ≤ y * y := by have := OrderedRing.sq_nonneg (R := R) (a := y); grind
    have : y * y = 0 := by grind
    grind
  grind

theorem sum_sq_ne' {x y : R} (h : x ≠ 0) : x * x + y * y ≠ 0 := by
  have := sum_sq_ne (x := y) h; grind

theorem inv_pos' {x : R} (h : 0 < x) : 0 < x⁻¹ := by
  have h1 : x * x⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  refine Classical.byContradiction fun hc => ?_
  have : x⁻¹ ≤ 0 := by grind
  have := OrderedRing.mul_lt_mul_of_pos_left (R := R) (a := x⁻¹) (b := 0) (c := x)
  have h0 : 0 < (1 : R) := OrderedRing.zero_lt_one
  grind

end Ord

end Cx

open Cx

section Points

variable {R : Type} [Field R] [IsCharP R 0]

/-- the Heegner point `(-B + √-d)/(2A)`, with `sd = √d` -/
def hp (sd : R) (A B : Int) : Cx R := ⟨(-(B : R)) * (2 * (A : R))⁻¹, sd * (2 * (A : R))⁻¹⟩

/-- `z ↦ -z̄` -/
def negconj (z : Cx R) : Cx R := ⟨-z.re, z.im⟩

/-- the Fricke involution `z ↦ -1/(nz)` -/
def fr (n : Int) (z : Cx R) : Cx R := -(Cx.inv (Cx.ofInt n * z))

/-- the action of `(α β; κ δ)` -/
def act (α β κ δ : Int) (z : Cx R) : Cx R :=
  (Cx.ofInt α * z + Cx.ofInt β) * Cx.inv (Cx.ofInt κ * z + Cx.ofInt δ)

theorem negconj_hp (sd : R) (A B : Int) : negconj (hp sd A B) = hp sd A (-B) := by
  ext <;> simp [negconj, hp] <;> grind

theorem two_ne : (2 : R) ≠ 0 := by
  have := cast_ne (R := R) (k := 2) (by omega)
  grind

theorem fr_hp {sd : R} {d a N c b : Int} (hsd : sd * sd = (d : R)) (hb : b * b + d = 4 * (a * N) * c)
    (ha : a ≠ 0) (hN : N ≠ 0) (hc : c ≠ 0) : fr N (hp sd (a * N) (-b)) = hp sd (N * c) b := by
  have ha' : (a : R) ≠ 0 := cast_ne ha
  have hN' : (N : R) ≠ 0 := cast_ne hN
  have hc' : (c : R) ≠ 0 := cast_ne hc
  have h2 := two_ne (R := R)
  have hb' : (b : R) * b + d = 4 * (a * N) * c := by have := congrArg (Int.cast (R := R)) hb; grind
  have e1 : ((a * N : Int) : R) = (a : R) * N := by grind
  have e2 : (2 * ((a : R) * N)) ≠ 0 := by grind
  have hns : nsq (Cx.ofInt N * hp sd (a * N) (-b)) = (N : R) * c * (a : R)⁻¹ := by
    simp [nsq, Cx.ofInt, hp, Cx.mul_def, e1]
    have e3 : ((-b : Int) : R) = -(b : R) := by grind
    rw [e3]
    grind
  have e4 : ((-b : Int) : R) = -(b : R) := by grind
  have e5 : ((N * c : Int) : R) = (N : R) * c := by grind
  have hz : Cx.ofInt N * hp sd (a * N) (-b) = ⟨(b : R) * (2 * (a : R))⁻¹, sd * (2 * (a : R))⁻¹⟩ := by
    ext <;> simp [Cx.ofInt, hp, Cx.mul_def, e1, e4] <;> grind
  have hns2 : nsq (⟨(b : R) * (2 * (a : R))⁻¹, sd * (2 * (a : R))⁻¹⟩ : Cx R) = (N : R) * c * (a : R)⁻¹ := by
    rw [← hz]; exact hns
  unfold fr
  rw [hz]
  ext
  · simp only [Cx.inv, Cx.neg_def, hns2]
    simp only [hp, e5]
    grind
  · simp only [Cx.inv, Cx.neg_def, hns2]
    simp only [hp, e5]
    grind

theorem nsq_ofInt_mul (k : Int) (z : Cx R) : nsq (Cx.ofInt k * z) = (k : R) * k * nsq z := by
  simp [nsq, Cx.ofInt, Cx.mul_def]; grind

theorem nsq_inv {z : Cx R} (h : nsq z ≠ 0) : nsq (Cx.inv z) = (nsq z)⁻¹ := by
  have h1 : nsq z * (nsq z)⁻¹ = 1 := Field.mul_inv_cancel h
  simp [nsq, Cx.inv]
  simp [nsq] at h1 h
  grind

/-- `Im(γ z) · |κz + δ|² = Im z` at determinant 1 -/
theorem im_act {α β κ δ : Int} (hdet : α * δ - β * κ = 1) {z : Cx R} (h : nsq (Cx.ofInt κ * z + Cx.ofInt δ) ≠ 0) :
    (act α β κ δ z).im * nsq (Cx.ofInt κ * z + Cx.ofInt δ) = z.im := by
  have hd' : (α : R) * δ - β * κ = 1 := by have := congrArg (Int.cast (R := R)) hdet; grind
  have h1 : nsq (Cx.ofInt κ * z + Cx.ofInt δ) * (nsq (Cx.ofInt κ * z + Cx.ofInt δ))⁻¹ = 1 := Field.mul_inv_cancel h
  simp [act, Cx.inv, Cx.mul_def, Cx.add_def, Cx.ofInt] at h1 h ⊢
  simp [nsq] at h1 h ⊢
  grind

/-- `Im(-1/(Nz)) · N |z|² = Im z` -/
theorem im_fr {N : Int} (hN : N ≠ 0) {z : Cx R} (h : nsq z ≠ 0) :
    (fr N z).im * ((N : R) * nsq z) = z.im := by
  have hN' : (N : R) ≠ 0 := cast_ne hN
  have h1 : nsq (Cx.ofInt N * z) = (N : R) * N * nsq z := nsq_ofInt_mul N z
  have h2 : nsq (Cx.ofInt N * z) ≠ 0 := by rw [h1]; grind
  have h3 := Field.mul_inv_cancel h2
  simp [fr, Cx.inv, Cx.neg_def, Cx.mul_def, Cx.ofInt, nsq] at h1 h2 h3 h ⊢
  grind

end Points

/-! ## Forms and the class group -/

structure Form where
  a : Int
  b : Int
  c : Int

def Form.disc (f : Form) : Int := f.b * f.b - 4 * f.a * f.c
def Form.ev (f : Form) (x y : Int) : Int := f.a * x * x + f.b * x * y + f.c * y * y
def Form.sharp (f : Form) : Form := ⟨f.c, -f.b, f.a⟩

/-- `Q^# = [c, -b, a]`, the form of `n A_Q⁻¹`, takes the values of `Q` on the lattice: `Q^#(x, y) = Q(y, -x)` -/
theorem sharp_ev (f : Form) (x y : Int) : f.sharp.ev x y = f.ev y (-x) := by
  simp [Form.sharp, Form.ev]; grind

def Prim (f : Form) : Prop := ∀ g : Nat, (g : Int) ∣ f.a → (g : Int) ∣ f.b → (g : Int) ∣ f.c → g = 1

/-- proper equivalence under `SL₂(ℤ)` -/
def Equiv (f f' : Form) : Prop :=
  ∃ α β γ δ : Int, α * δ - β * γ = 1 ∧ ∀ x y, f'.ev x y = f.ev (α * x + β * y) (γ * x + δ * y)

theorem equiv_swap (a b c : Int) : Equiv ⟨c, b, a⟩ ⟨a, -b, c⟩ :=
  ⟨0, 1, -1, 0, by omega, fun x y => by simp [Form.ev]; grind⟩

theorem sharp_equiv (f : Form) : Equiv f f.sharp :=
  ⟨0, 1, -1, 0, by omega, fun x y => by simp [Form.sharp, Form.ev]; grind⟩

theorem prim_symm {a b c : Int} (h : Prim ⟨a, b, c⟩) : Prim ⟨c, b, a⟩ :=
  fun g h1 h2 h3 => h g h3 h2 h1

theorem prim_neg {a b c : Int} (h : Prim ⟨a, b, c⟩) : Prim ⟨a, -b, c⟩ :=
  fun g h1 h2 h3 => h g h1 (Int.dvd_neg.1 h2) h3

theorem prim_mul_comm {x y b c : Int} (h : Prim ⟨x * y, b, c⟩) : Prim ⟨y * x, b, c⟩ := by
  rw [Int.mul_comm y x]; exact h

/-- a form with leading coefficient 1 is primitive -/
theorem prim_one {b c : Int} : Prim ⟨1, b, c⟩ := fun g h1 _ _ => by
  have : (g : Int) ∣ 1 := h1
  have := Int.eq_one_of_dvd_one (by omega) this
  omega

/-- the common divisors of `n`, `b₀`, `c₀` divide `d = 4nc₀ - b₀²`; with `gcd(n, d) = 1` the form `[n, b₀, c₀]` is
primitive (the cases (226) and (240)) -/
theorem prim_coprime {n b c d : Int} (hb : b * b + d = 4 * n * c) (hnd : ∀ g : Nat, (g : Int) ∣ n → (g : Int) ∣ d → g = 1) :
    Prim ⟨n, b, c⟩ := fun g h1 h2 h3 => by
  apply hnd g h1
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  obtain ⟨k3, hk3⟩ := h3
  exact ⟨4 * k1 * (g * k3) - g * (k2 * k2), by simp at hk1 hk2 hk3; grind⟩

structure CGrp (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  one_mul : ∀ x, mul one x = x
  inv_mul : ∀ x, mul (inv x) x = one

/-- `XY[𝔑] = 1` gives `Y = (X[𝔑])⁻¹` -/
theorem CGrp.inv_of_prod {G : Type} (g : CGrp G) {X Y N : G} (h : g.mul (g.mul X Y) N = g.one) :
    g.inv (g.mul X N) = Y := by
  have h1 : g.mul (g.mul X N) Y = g.one := by
    rw [g.mul_assoc, g.mul_comm N Y, ← g.mul_assoc]; exact h
  have hm1 : ∀ x, g.mul x g.one = x := fun x => by rw [g.mul_comm, g.one_mul]
  calc g.inv (g.mul X N) = g.mul (g.inv (g.mul X N)) g.one := (hm1 _).symm
    _ = g.mul (g.inv (g.mul X N)) (g.mul (g.mul X N) Y) := by rw [h1]
    _ = g.mul (g.mul (g.inv (g.mul X N)) (g.mul X N)) Y := by rw [← g.mul_assoc]
    _ = Y := by rw [g.inv_mul, g.one_mul]

section Theory

variable {R : Type} [Field R] [IsCharP R 0] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The theta side, in the page's words, over `ℂ = R[i]`. `θ Q` is `θ_Q(z) = Σ e^{2πi z Q(x, y)}` for the classes `Q`
of discriminant `-n` (`IsQ`), at `z` in the upper half plane (`0 < Im z`).
* `conj_fn`, Step 1: `θ_Q(-z̄) = conj θ_Q(z)`, as the coefficients are integers;
* `fricke`, Step 2: `θ_Q(-1/(nz)) = -i√n z θ_{Q^#}(z)`, Poisson summation;
* `sharp_eq`: `Q^#` is `Q` on `ℤ²` composed with `(x, y) ↦ (y, -x)` (`sharp_ev`), so the sums agree;
* `modular`, Step 4: `θ_Q ∈ M₁(Γ₀(n), χ)` with one `χ` for all `Q`, `χ(δ) = ±1`. -/
structure Theta (R : Type) [Field R] [IsCharP R 0] [LT R] (n : Int) where
  IsQ : Form → Prop
  θ : Form → Cx R → Cx R
  sn : R
  hsn : sn * sn = (n : R)
  χ : Int → Int
  hχ : ∀ α β κ δ : Int, α * δ - β * κ = 1 → n ∣ κ → χ δ = 1 ∨ χ δ = -1
  conj_fn : ∀ Q z, IsQ Q → 0 < z.im → θ Q (negconj z) = Cx.conj (θ Q z)
  fricke : ∀ Q z, IsQ Q → 0 < z.im → θ Q (fr n z) = (⟨0, -sn⟩ * z) * θ Q.sharp z
  sharp_eq : ∀ Q z, IsQ Q → θ Q.sharp z = θ Q z
  modular : ∀ Q α β κ δ z, IsQ Q → 0 < z.im → α * δ - β * κ = 1 → n ∣ κ →
    θ Q (act α β κ δ z) = (Cx.ofInt (χ δ) * (Cx.ofInt κ * z + Cx.ofInt δ)) * θ Q z

/-- The class side, for the forms of discriminant `-d`, `sd = √d`. `cls` is the class in `Cl(-d)`; it is compatible with
equivalence, inverts `b`, and is multiplicative on united forms (Dirichlet composition). `gkz`: the bijection of
Gross–Kohnen–Zagier (p. 499) between the `Γ₀(n)`-classes of Heegner points of discriminant `-d` with `B` fixed mod `2n`
and `Cl(-d)`, by `[A/n, B, nC]`. -/
structure Classes (R : Type) [Field R] [IsCharP R 0] (n d : Int) (sd : R) where
  G : Type
  grp : CGrp G
  cls : Form → G
  cls_equiv : ∀ f f', Prim f → f.disc = -d → Equiv f f' → cls f = cls f'
  cls_inv : ∀ f : Form, Prim f → f.disc = -d → cls ⟨f.a, -f.b, f.c⟩ = grp.inv (cls f)
  cls_comp : ∀ a1 a2 b c : Int, Int.gcd a1 a2 = 1 → Prim ⟨a1, b, a2 * c⟩ → Prim ⟨a2, b, a1 * c⟩ →
    b * b + d = 4 * (a1 * a2) * c → cls ⟨a1 * a2, b, c⟩ = grp.mul (cls ⟨a1, b, a2 * c⟩) (cls ⟨a2, b, a1 * c⟩)
  gkz : ∀ A B C A' B' C' : Int, 0 < A → 0 < A' → n ∣ A → n ∣ A' → B * B + d = 4 * A * C →
    B' * B' + d = 4 * A' * C' → (2 * n) ∣ (B - B') → cls ⟨A / n, B, n * C⟩ = cls ⟨A' / n, B', n * C'⟩ →
    ∃ α β κ δ : Int, α * δ - β * κ = 1 ∧ n ∣ κ ∧ act α β κ δ (hp sd A B) = hp sd A' B'

theorem sq_nn (b : Int) : 0 ≤ b * b := by
  rcases Int.le_total 0 b with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h); grind

theorem hp_im_pos {sd : R} (hsd : 0 < sd) {A : Int} (hA : 0 < A) (B : Int) : 0 < (hp sd A B).im := by
  have h1 : 0 < (A : R) := OrderedRing.pos_intCast_of_pos A hA
  have h2 : 0 < 2 * (A : R) := by
    have h0 : (0 : R) < 2 := by
      have := (OrderedRing.zero_lt_one : (0 : R) < 1); grind
    exact OrderedRing.mul_pos h0 h1
  exact OrderedRing.mul_pos hsd (inv_pos' h2)

/-- `κz + δ ≠ 0` for `z` off the real line and `(α β; κ δ)` of determinant 1 -/
theorem lin_ne {α β κ δ : Int} (hdet : α * δ - β * κ = 1) {z : Cx R} (hz : z.im ≠ 0) :
    nsq (Cx.ofInt κ * z + Cx.ofInt δ) ≠ 0 := by
  by_cases hκ : κ = 0
  · subst hκ
    have hδ : δ ≠ 0 := by intro h; subst h; omega
    have h1 := cast_ne (R := R) hδ
    have h0 : ((0 : Int) : R) = 0 := by grind
    have hx : ((0 : Int) : R) * z.re - 0 * z.im + (δ : R) ≠ 0 := by rw [h0]; grind
    have := sum_sq_ne' (x := ((0 : Int) : R) * z.re - 0 * z.im + (δ : R))
      (y := ((0 : Int) : R) * z.im + 0 * z.re + 0) hx
    simpa [nsq, Cx.mul_def, Cx.add_def, Cx.ofInt] using this
  · have hκ' : (κ : R) ≠ 0 := cast_ne hκ
    have hy : (κ : R) * z.im + 0 * z.re + 0 ≠ 0 := by grind
    have := sum_sq_ne (x := (κ : R) * z.re - 0 * z.im + (δ : R)) (y := (κ : R) * z.im + 0 * z.re + 0) hy
    simpa [nsq, Cx.mul_def, Cx.add_def, Cx.ofInt] using this

/-- ratios of values with the same factor `F` are real: `θ_Q = F conj θ_Q` and `θ_{Q'} = F conj θ_{Q'}` give
`θ_Q conj θ_{Q'}` real, so `θ_Q/θ_{Q'}` is -/
theorem real_of_pair {F u v : Cx R} (hu : u = F * Cx.conj u) (hv : v = F * Cx.conj v) :
    (u * Cx.conj v).im = 0 := by
  have h1 : Cx.conj (u * Cx.conj v) = u * Cx.conj v := by
    rw [Cx.conj_mul, Cx.conj_conj]
    calc Cx.conj u * v = Cx.conj u * (F * Cx.conj v) := by rw [← hv]
      _ = (F * Cx.conj u) * Cx.conj v := by rw [← Cx.mul_assoc, Cx.mul_comm (Cx.conj u) F]
      _ = u * Cx.conj v := by rw [← hu]
  have h2 := congrArg Cx.im h1
  have h3 : (Cx.conj (u * Cx.conj v)).im = -(u * Cx.conj v).im := rfl
  rw [h3] at h2
  have := two_ne (R := R)
  grind

theorem ratio_real {F u v : Cx R} (hu : u = F * Cx.conj u) (hv : v = F * Cx.conj v) :
    (u * Cx.inv v).im = 0 := by
  have h1 := real_of_pair hu hv
  simp [Cx.mul_def, Cx.inv, Cx.conj] at h1 ⊢
  grind

/-- the factor `F = (-i√n z₀)/(χ(δ)(κ z_Y + δ))` of (248), from the data of the Heegner points alone -/
def Fdef (sn : R) (zY z0 : Cx R) (x κ δ : Int) : Cx R :=
  Cx.inv (Cx.ofInt x * (Cx.ofInt κ * zY + Cx.ofInt δ)) * (⟨0, -sn⟩ * z0)

/-- Steps 1, 2 and 4 at the three values: `θ(z₀) = conj θ(z_X)`, `θ(w) = -i√n z₀ θ(z₀)` and `θ(w) = χ(δ)(κ z_Y + δ) θ(z_Y)`
give `θ(z_Y) = F conj θ(z_X)` -/
theorem rel_F {θ : Cx R → Cx R} {sn : R} {zX zY z0 w : Cx R} {x κ δ : Int}
    (hnc : nsq (Cx.ofInt x * (Cx.ofInt κ * zY + Cx.ofInt δ)) ≠ 0)
    (h1 : θ z0 = Cx.conj (θ zX)) (h2 : θ w = (⟨0, -sn⟩ * z0) * θ z0)
    (h3 : θ w = (Cx.ofInt x * (Cx.ofInt κ * zY + Cx.ofInt δ)) * θ zY) :
    θ zY = Fdef sn zY z0 x κ δ * Cx.conj (θ zX) := by
  have key : (Cx.ofInt x * (Cx.ofInt κ * zY + Cx.ofInt δ)) * θ zY = (⟨0, -sn⟩ * z0) * Cx.conj (θ zX) := by
    rw [← h3, h2, h1]
  calc θ zY = Cx.ofInt 1 * θ zY := (Cx.one_mul _).symm
    _ = (Cx.inv (Cx.ofInt x * (Cx.ofInt κ * zY + Cx.ofInt δ)) * (Cx.ofInt x * (Cx.ofInt κ * zY + Cx.ofInt δ))) * θ zY := by
      rw [Cx.inv_mul hnc]
    _ = Cx.inv (Cx.ofInt x * (Cx.ofInt κ * zY + Cx.ofInt δ)) *
          ((Cx.ofInt x * (Cx.ofInt κ * zY + Cx.ofInt δ)) * θ zY) := Cx.mul_assoc _ _ _
    _ = Cx.inv (Cx.ofInt x * (Cx.ofInt κ * zY + Cx.ofInt δ)) * ((⟨0, -sn⟩ * z0) * Cx.conj (θ zX)) := by rw [key]
    _ = Fdef sn zY z0 x κ δ * Cx.conj (θ zX) := (Cx.mul_assoc _ _ _).symm

/-- `|F|² Im z_Y = Im z₀`, from `w = γ z_Y = -1/(n z₀)` and `Im γz = Im z/|κz + δ|²`, `Im(-1/(nz)) = Im z/(n|z|²)` -/
theorem norm_F {sn : R} {n : Int} (hn : n ≠ 0) (hsn : sn * sn = (n : R)) {zY z0 : Cx R} {α β κ δ x : Int}
    (hdet : α * δ - β * κ = 1) (hx : x * x = 1) (hact : act α β κ δ zY = fr n z0)
    (hz0 : nsq z0 ≠ 0) (hL : nsq (Cx.ofInt κ * zY + Cx.ofInt δ) ≠ 0) :
    nsq (Fdef sn zY z0 x κ δ) * zY.im = z0.im := by
  have h1 := im_act hdet hL
  rw [hact] at h1
  have h2 := im_fr (R := R) (N := n) hn hz0
  have hx' : (x : R) * x = 1 := by have := congrArg (Int.cast (R := R)) hx; grind
  have hnc : nsq (Cx.ofInt x * (Cx.ofInt κ * zY + Cx.ofInt δ)) = nsq (Cx.ofInt κ * zY + Cx.ofInt δ) := by
    rw [nsq_ofInt_mul, hx']; grind
  have hnc0 : nsq (Cx.ofInt x * (Cx.ofInt κ * zY + Cx.ofInt δ)) ≠ 0 := by rw [hnc]; exact hL
  have hnA : nsq (⟨0, -sn⟩ * z0) = (n : R) * nsq z0 := by
    rw [nsq_mul]
    have : nsq (⟨0, -sn⟩ : Cx R) = (n : R) := by simp [nsq]; grind
    rw [this]
  have hnF : nsq (Fdef sn zY z0 x κ δ) = (nsq (Cx.ofInt κ * zY + Cx.ofInt δ))⁻¹ * ((n : R) * nsq z0) := by
    unfold Fdef
    rw [nsq_mul, nsq_inv hnc0, hnc, hnA]
  rw [hnF]
  have h3 : nsq (Cx.ofInt κ * zY + Cx.ofInt δ) * (nsq (Cx.ofInt κ * zY + Cx.ofInt δ))⁻¹ = 1 := Field.mul_inv_cancel hL
  grind

theorem cls_eq_of_form {n d : Int} {sd : R} (C : Classes R n d sd) {f f' : Form} (hf : Prim f) (hd : f.disc = -d)
    (he : Equiv f f') : C.cls f = C.cls f' := C.cls_equiv f f' hf hd he

/-- **(248), the pairing.** The points `τ_X = hp (a_X n) b` and `τ_Y = hp (a_Y n) b'` of (247), with `b ≡ b' (mod 2n)`.
If the class of `[a_X, b, nc]` is `X`, that of `[a_Y, b', nc']` is `Y`, that of `[n, b, a_X c]` is `[𝔑]` and
`X Y [𝔑] = 1`, then `θ_Q(τ_Y) = F conj θ_Q(τ_X)` for every `Q`, with one `F`, and `|F|² Im τ_Y = Im τ_X`, that is
`|F|² = a_Y/a_X`. The point `-1/(n·(-τ̄_X))` has the class of `[c, b, n a_X] ~ [n a_X, -b, c]`, the inverse of the
composite `[a_X, b, nc] [n, b, a_X c]`, so it is `γ τ_Y` by `gkz`. -/
theorem pair248 {n d : Int} {sd : R} (hsd : sd * sd = (d : R)) (hsd0 : 0 < sd) (hd : 0 < d) (hn : 0 < n)
    (T : Theta R n) (C : Classes R n d sd)
    {aX aY b b' c c' : Int} (haX : 0 < aX) (haY : 0 < aY) (hgcd : Int.gcd aX n = 1)
    (hc : b * b + d = 4 * (aX * n) * c) (hc' : b' * b' + d = 4 * (aY * n) * c')
    (hbb : (2 * n) ∣ (b - b'))
    {X Y Nn : C.G} (hX : C.cls ⟨aX, b, n * c⟩ = X) (hY : C.cls ⟨aY, b', n * c'⟩ = Y)
    (hN : C.cls ⟨n, b, aX * c⟩ = Nn) (hXY : C.grp.mul (C.grp.mul X Y) Nn = C.grp.one)
    (pX : Prim ⟨aX, b, n * c⟩) (pN : Prim ⟨n, b, aX * c⟩) (pc : Prim ⟨aX * n, b, c⟩) :
    ∃ F : Cx R, (∀ Q, T.IsQ Q → T.θ Q (hp sd (aY * n) b') = F * Cx.conj (T.θ Q (hp sd (aX * n) b))) ∧
      nsq F * (hp sd (aY * n) b').im = (hp sd (aX * n) b).im := by
  have hAX : 0 < aX * n := Int.mul_pos haX hn
  have hAY : 0 < aY * n := Int.mul_pos haY hn
  have hcpos : 0 < c := by
    refine Classical.byContradiction fun hcn => ?_
    have h1 : 0 ≤ (aX * n) * (-c) := Int.mul_nonneg (by omega) (by omega)
    have h2 := sq_nn b
    grind
  have hcpos' : 0 < c' := by
    refine Classical.byContradiction fun hcn => ?_
    have h1 : 0 ≤ (aY * n) * (-c') := Int.mul_nonneg (by omega) (by omega)
    have h2 := sq_nn b'
    grind
  -- the classes
  have hdisc : (⟨n * aX, b, c⟩ : Form).disc = -d := by simp [Form.disc]; grind
  have hp1 : Prim ⟨n * aX, b, c⟩ := by rw [Int.mul_comm n aX]; exact pc
  have e1 : C.cls ⟨c, b, n * aX⟩ = C.cls ⟨n * aX, -b, c⟩ := by
    apply C.cls_equiv _ _ (prim_symm hp1) (by simp [Form.disc]; grind)
    exact equiv_swap (n * aX) b c
  have e2 : C.cls ⟨n * aX, -b, c⟩ = C.grp.inv (C.cls ⟨n * aX, b, c⟩) := C.cls_inv ⟨n * aX, b, c⟩ hp1 hdisc
  have e3 : C.cls ⟨aX * n, b, c⟩ = C.grp.mul X Nn := by
    rw [C.cls_comp aX n b c hgcd pX pN hc, hX, hN]
  have e4 : C.cls ⟨n * aX, b, c⟩ = C.grp.mul X Nn := by rw [Int.mul_comm n aX]; exact e3
  have hcw : C.cls ⟨c, b, n * aX⟩ = Y := by rw [e1, e2, e4]; exact C.grp.inv_of_prod hXY
  -- the Heegner points
  have hb2 : (2 * n) ∣ (b' - b) := by obtain ⟨k, hk⟩ := hbb; exact ⟨-k, by grind⟩
  have hcw2 : b * b + d = 4 * (n * c) * aX := by grind
  have hdn1 : (n * c) / n = c := Int.mul_ediv_cancel_left c (by omega)
  have hdn2 : (aY * n) / n = aY := Int.mul_ediv_cancel aY (by omega)
  obtain ⟨α, β, κ, δ, hdet, hκ, hact⟩ := C.gkz (aY * n) b' c' (n * c) b aX (Int.mul_pos haY hn)
    (Int.mul_pos hn hcpos) (Int.dvd_mul_left aY n) (Int.dvd_mul_right n c) hc' hcw2 hb2
    (by rw [hdn1, hdn2, hY, hcw])
  -- the values
  have hτX : 0 < (hp sd (aX * n) b).im := hp_im_pos hsd0 hAX b
  have hτY : 0 < (hp sd (aY * n) b').im := hp_im_pos hsd0 hAY b'
  have hz0 : negconj (hp sd (aX * n) b) = hp sd (aX * n) (-b) := negconj_hp sd _ b
  have hz0im : 0 < (hp sd (aX * n) (-b)).im := hp_im_pos hsd0 hAX (-b)
  have hw : fr n (hp sd (aX * n) (-b)) = hp sd (n * c) b :=
    fr_hp (d := d) (a := aX) (N := n) hsd hc (by omega) (by omega) (by omega)
  have hc0 : nsq (Cx.ofInt κ * hp sd (aY * n) b' + Cx.ofInt δ) ≠ 0 :=
    lin_ne hdet (by have := hτY; grind)
  have hχ := T.hχ α β κ δ hdet hκ
  have hχ2 : T.χ δ * T.χ δ = 1 := by rcases hχ with h | h <;> rw [h] <;> decide
  have hχ2' : ((T.χ δ : Int) : R) * (T.χ δ : Int) = 1 := by
    have := congrArg (Int.cast (R := R)) hχ2; grind
  have hnc : nsq (Cx.ofInt (T.χ δ) * (Cx.ofInt κ * hp sd (aY * n) b' + Cx.ofInt δ)) =
      nsq (Cx.ofInt κ * hp sd (aY * n) b' + Cx.ofInt δ) := by
    rw [nsq_ofInt_mul, hχ2']; grind
  have hnc0 : nsq (Cx.ofInt (T.χ δ) * (Cx.ofInt κ * hp sd (aY * n) b' + Cx.ofInt δ)) ≠ 0 := by rw [hnc]; exact hc0
  refine ⟨Fdef T.sn (hp sd (aY * n) b') (hp sd (aX * n) (-b)) (T.χ δ) κ δ, ?_, ?_⟩
  · intro Q hQ
    have hm := T.modular Q α β κ δ (hp sd (aY * n) b') hQ hτY hdet hκ
    rw [hact] at hm
    have hf := T.fricke Q (hp sd (aX * n) (-b)) hQ hz0im
    rw [hw, T.sharp_eq Q _ hQ] at hf
    have hcj := T.conj_fn Q (hp sd (aX * n) b) hQ hτX
    rw [hz0] at hcj
    exact rel_F (θ := T.θ Q) (zX := hp sd (aX * n) b) (w := hp sd (n * c) b) hnc0 hcj hf hm
  · have hz0ne : nsq (hp sd (aX * n) (-b)) ≠ 0 := sum_sq_ne (by have := hz0im; grind)
    have := norm_F (R := R) (sn := T.sn) (by omega) T.hsn hdet hχ2 (hact.trans hw.symm) hz0ne hc0
    exact this

/-- the shape of (219), (233) and (237): `n = dN`, `b₀ = d b₁`, and `b₀² + d = 4nc₀`, so `4Nc₀ = d b₁² + 1`; every
common divisor of `n`, `b₀`, `c₀` divides 1 -/
theorem prim_dvd {n N b b₁ c d : Int} (hd : d ≠ 0) (hn : n = d * N) (hb : b = d * b₁)
    (hbc : b * b + d = 4 * n * c) : Prim ⟨n, b, c⟩ := fun g h1 h2 h3 => by
  have h4 : 4 * N * c = d * (b₁ * b₁) + 1 := by
    have : d * (4 * N * c) = d * (d * (b₁ * b₁) + 1) := by subst hn hb; grind
    exact Int.eq_of_mul_eq_mul_left hd this
  obtain ⟨k2, hk2⟩ := h2
  obtain ⟨k3, hk3⟩ := h3
  simp only at hk2 hk3
  have h5 : (g : Int) ∣ 1 := ⟨4 * N * k3 - k2 * b₁, by grind⟩
  have := Int.eq_one_of_dvd_one (by omega) h5
  omega

/-- **The real ratios** (219), (226), (233), (237), (240): at a Heegner point `τ = (-b₀ + √-d)/(2n)` of discriminant `-d`
and level `n`, with `h(-d) = 1` (`hcl`: every primitive form of discriminant `-d` has the trivial class), `θ_Q(τ) = F conj θ_Q(τ)`
for every `Q`, with `|F| = 1`, so `θ_Q(τ)/θ_{Q'}(τ)` equals its conjugate. This is `pair248` at `X = Y = [𝔑] = 1`,
`a_X = a_Y = 1`. -/
theorem real_ratio {n d : Int} {sd : R} (hsd : sd * sd = (d : R)) (hsd0 : 0 < sd) (hd : 0 < d) (hn : 0 < n)
    (T : Theta R n) (C : Classes R n d sd) (hcl : ∀ f : Form, Prim f → f.disc = -d → C.cls f = C.grp.one)
    {b0 c0 : Int} (hb : b0 * b0 + d = 4 * n * c0) (hprim : Prim ⟨n, b0, c0⟩) :
    (∃ F : Cx R, (∀ Q, T.IsQ Q → T.θ Q (hp sd n b0) = F * Cx.conj (T.θ Q (hp sd n b0))) ∧ nsq F = 1) ∧
    ∀ Q Q', T.IsQ Q → T.IsQ Q' → (T.θ Q (hp sd n b0) * Cx.inv (T.θ Q' (hp sd n b0))).im = 0 := by
  have hX : C.cls ⟨1, b0, n * c0⟩ = C.grp.one := hcl _ prim_one (by simp [Form.disc]; grind)
  have hN : C.cls ⟨n, b0, 1 * c0⟩ = C.grp.one := by
    rw [Int.one_mul]; exact hcl _ hprim (by simp [Form.disc]; grind)
  have hp1 : Prim ⟨1 * n, b0, c0⟩ := by rw [Int.one_mul]; exact hprim
  have hp2 : Prim ⟨n, b0, 1 * c0⟩ := by rw [Int.one_mul]; exact hprim
  have hone : C.grp.mul (C.grp.mul C.grp.one C.grp.one) C.grp.one = C.grp.one := by
    rw [C.grp.one_mul, C.grp.one_mul]
  obtain ⟨F, hF, hnF⟩ := pair248 hsd hsd0 hd hn T C (aX := 1) (aY := 1) (b := b0) (b' := b0) (c := c0) (c' := c0)
    (by omega) (by omega) (by simp [Int.gcd]) (by rw [Int.one_mul]; exact hb) (by rw [Int.one_mul]; exact hb)
    ⟨0, by omega⟩ hX hX hN hone prim_one hp2 hp1
  simp only [Int.one_mul] at hF hnF
  have hτ : 0 < (hp sd n b0).im := hp_im_pos hsd0 hn b0
  have hF1 : nsq F = 1 := by
    have ht : (hp sd n b0).im ≠ 0 := by grind
    have hinv := Field.mul_inv_cancel ht
    generalize (hp sd n b0).im = t at *
    generalize nsq F = m at *
    grind
  refine ⟨⟨F, hF, hF1⟩, fun Q Q' hQ hQ' => ratio_real (hF Q hQ) (hF Q' hQ')⟩

end Theory

/-! ## Models -/

section Models

/-- the common divisors of `n` and `d` are 1 when `gcd(n, d) = 1` -/
theorem coprime_dvd {n d : Int} (h : Int.gcd n d = 1) : ∀ g : Nat, (g : Int) ∣ n → (g : Int) ∣ d → g = 1 := by
  intro g h1 h2
  have := Int.dvd_gcd h1 h2
  rw [h] at this
  exact Nat.dvd_one.mp (by exact_mod_cast this)

/-- the zero theta function meets every hypothesis of `Theta` (the hypotheses at every `z` hold with nonzero `θ` only
for actual modular forms, which this library does not build) -/
def zeroTheta (n : Int) (sn : Rat) (hsn : sn * sn = (n : Rat)) : Theta Rat n where
  IsQ := fun _ => True
  θ := fun _ _ => ⟨0, 0⟩
  sn := sn
  hsn := hsn
  χ := fun _ => 1
  hχ := fun _ _ _ _ _ _ => Or.inl rfl
  conj_fn := fun _ _ _ _ => by ext <;> simp [Cx.conj] <;> grind
  fricke := fun _ _ _ _ => by ext <;> simp [Cx.mul_def] <;> grind
  sharp_eq := fun _ _ _ => rfl
  modular := fun _ _ _ _ _ _ _ _ _ _ => by ext <;> simp [Cx.mul_def] <;> grind

/-- the classes of the trivial group meet every hypothesis of `Classes` except `gkz`, which has no model at the
parameters used here: it is the theorem of Gross, Kohnen and Zagier -/
def trivGroup : CGrp Unit where
  mul := fun _ _ => ()
  one := ()
  inv := fun _ => ()
  mul_assoc := fun _ _ _ => rfl
  mul_comm := fun _ _ => rfl
  one_mul := fun _ => rfl
  inv_mul := fun _ => rfl

/-! ### One numeric instance: `d = 4`, `n = 25`, `b₀ = 14`, `c₀ = 2`

`τ = (-14 + 2i)/50`, `z₀ = -τ̄ = (14 + 2i)/50`, `w = -1/(25 z₀) = (-14 + 2i)/100`, `γ = (-3 -1; 25 8)`, so that
`γτ = w`, `c = 1 + i`, `F = (-3 - 4i)/5` with `|F| = 1`, and `θ_Q(τ) = t (1 + F)`. -/

def tauM : Cx Rat := hp 2 25 14
def z0M : Cx Rat := hp 2 25 (-14)
def wM : Cx Rat := hp 2 50 14
def FM : Cx Rat := Fdef 5 tauM z0M 1 25 8

theorem tauM_eq : tauM = ⟨-7 / 25, 1 / 25⟩ := by ext <;> simp [tauM, hp] <;> grind
theorem z0M_eq : z0M = ⟨7 / 25, 1 / 25⟩ := by ext <;> simp [z0M, hp] <;> grind
theorem wM_eq : wM = ⟨-7 / 50, 1 / 50⟩ := by ext <;> simp [wM, hp] <;> grind

/-- `γ τ = w` -/
theorem act_M : act (-3) (-1) 25 8 tauM = wM := by
  rw [tauM_eq, wM_eq]
  unfold act
  ext <;> simp [Cx.mul_def, Cx.add_def, Cx.ofInt, Cx.inv, nsq] <;> grind

/-- `-1/(25 z₀) = w`, by `fr_hp` -/
theorem fr_M : fr 25 z0M = wM := by
  have h := fr_hp (sd := (2 : Rat)) (d := 4) (a := 1) (N := 25) (c := 2) (b := 14) (by grind) (by omega) (by omega)
    (by omega) (by omega)
  simpa [z0M, wM] using h

theorem FM_eq : FM = ⟨-3 / 5, -4 / 5⟩ := by
  unfold FM Fdef
  rw [z0M_eq, tauM_eq]
  ext <;> simp [Cx.mul_def, Cx.add_def, Cx.ofInt, Cx.inv, nsq] <;> grind

theorem nsq_FM : nsq FM = 1 := by rw [FM_eq]; simp [nsq]; grind

/-- `|F|² Im τ = Im z₀`, `norm_F` at the instance -/
theorem norm_FM : nsq FM * tauM.im = z0M.im := by
  have := norm_F (R := Rat) (sn := 5) (n := 25) (by omega) (by grind) (zY := tauM) (z0 := z0M)
    (α := -3) (β := -1) (κ := 25) (δ := 8) (x := 1) (by omega) (by omega) (act_M.trans fr_M.symm)
    (by rw [z0M_eq]; simp [nsq]; grind) (by rw [tauM_eq]; simp [nsq, Cx.mul_def, Cx.add_def, Cx.ofInt]; grind)
  exact this

/-- the values `t (1 + F)`, `conj` of it, and `-i√n z₀ conj` of it, at `τ`, `z₀`, `w` -/
def uM (t : Rat) : Cx Rat := ⟨t * (2 / 5), -(t * (4 / 5))⟩

open Classical in
noncomputable def θM (t : Rat) (z : Cx Rat) : Cx Rat :=
  if z = tauM then uM t else if z = z0M then Cx.conj (uM t) else if z = wM then (⟨0, -5⟩ * z0M) * Cx.conj (uM t) else ⟨0, 0⟩

theorem pts_ne : tauM ≠ z0M ∧ tauM ≠ wM ∧ z0M ≠ wM := by
  rw [tauM_eq, z0M_eq, wM_eq]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have := congrArg Cx.re h <;> simp at this <;> grind

/-- the three relations of Steps 1, 2 and 4 hold at the instance with `θ ≠ 0`, and `rel_F` gives `θ(τ) = F conj θ(τ)` -/
theorem model_rel (t : Rat) :
    θM t z0M = Cx.conj (θM t tauM) ∧ θM t wM = (⟨0, -5⟩ * z0M) * θM t z0M ∧
    θM t wM = (Cx.ofInt 1 * (Cx.ofInt 25 * tauM + Cx.ofInt 8)) * θM t tauM ∧
    θM t tauM = FM * Cx.conj (θM t tauM) ∧ (t ≠ 0 → θM t tauM ≠ ⟨0, 0⟩) := by
  obtain ⟨h1, h2, h3⟩ := pts_ne
  have e1 : θM t tauM = uM t := by simp [θM]
  have e2 : θM t z0M = Cx.conj (uM t) := by simp [θM, Ne.symm h1]
  have e3 : θM t wM = (⟨0, -5⟩ * z0M) * Cx.conj (uM t) := by simp [θM, Ne.symm h2, Ne.symm h3]
  have hnc : nsq (Cx.ofInt 1 * (Cx.ofInt 25 * tauM + Cx.ofInt 8)) ≠ 0 := by
    rw [tauM_eq]; simp [nsq, Cx.mul_def, Cx.add_def, Cx.ofInt]; grind
  have h3' : θM t wM = (Cx.ofInt 1 * (Cx.ofInt 25 * tauM + Cx.ofInt 8)) * θM t tauM := by
    rw [e3, e1, tauM_eq, z0M_eq]
    ext <;> simp [Cx.mul_def, Cx.add_def, Cx.ofInt, Cx.conj, uM] <;> grind
  refine ⟨by rw [e2, e1], by rw [e3, e2], h3', ?_, fun ht => ?_⟩
  · exact rel_F (θ := θM t) (zX := tauM) (zY := tauM) (w := wM) (x := 1) (κ := 25) (δ := 8) hnc
      (by rw [e2, e1]) (by rw [e3, e2]) h3'
  · rw [e1]; intro h; have := congrArg Cx.re h; simp [uM] at this; grind

/-- the ratio of the values at two classes (`t = 1`, `t = 3`) is real at the instance -/
theorem model_real : (θM 1 tauM * Cx.inv (θM 3 tauM)).im = 0 :=
  ratio_real (model_rel 1).2.2.2.1 (model_rel 3).2.2.2.1

/-! ### Mutants -/

/-- the sign of Step 2 (`+i√n` for `-i√n`) gives `-F`, which `θ(τ)` does not satisfy -/
theorem mutant_fricke_sign : Fdef (-5) tauM z0M 1 25 8 = ⟨3 / 5, 4 / 5⟩ ∧ uM 1 ≠ (⟨3 / 5, 4 / 5⟩ : Cx Rat) * Cx.conj (uM 1) := by
  refine ⟨?_, ?_⟩
  · unfold Fdef
    rw [z0M_eq, tauM_eq]
    ext <;> simp [Cx.mul_def, Cx.add_def, Cx.ofInt, Cx.inv, nsq] <;> grind
  · intro h
    have h1 := congrArg Cx.re h
    simp [Cx.mul_def, Cx.conj, uM] at h1
    grind

/-- the character at `δ` (`χ(δ) = -1` for `1`) also gives `-F` -/
theorem mutant_character : uM 1 ≠ (⟨3 / 5, 4 / 5⟩ : Cx Rat) * Cx.conj (uM 1) := mutant_fricke_sign.2

/-- ratios are not real if the factor depends on the class: `F = 1` at `1` and `F = -1` at `i` -/
theorem mutant_F_per_class :
    (⟨1, 0⟩ : Cx Rat) = (⟨1, 0⟩ : Cx Rat) * Cx.conj ⟨1, 0⟩ ∧ (⟨0, 1⟩ : Cx Rat) = (⟨-1, 0⟩ : Cx Rat) * Cx.conj ⟨0, 1⟩ ∧
    ((⟨1, 0⟩ : Cx Rat) * Cx.inv ⟨0, 1⟩).im ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [Cx.mul_def, Cx.conj] <;> grind
  · ext <;> simp [Cx.mul_def, Cx.conj] <;> grind
  · simp [Cx.mul_def, Cx.inv, nsq]; grind

/-- `Q^# = [c, b, a]` for `[c, -b, a]` is not equivalent to `Q` on the lattice -/
theorem mutant_sharp : ∃ f : Form, ∃ x y : Int, (Form.mk f.c f.b f.a).ev x y ≠ f.ev y (-x) :=
  ⟨⟨1, 1, 2⟩, 1, 1, by simp [Form.ev]⟩

/-- `Y = (X[𝔑])⁻¹`, not `X[𝔑]`: in `ℤ/3`, `X + Y + N = 0` does not give `Y = X + N` -/
theorem mutant_inverse : ∃ X Y N : Fin 3, X + Y + N = 0 ∧ Y ≠ X + N := ⟨1, 1, 1, by decide⟩

/-! ### The five laws, as instances of the shapes

`(d, n, b₀, c₀)` with `b₀² + d = 4nc₀` and the primitivity of `[n, b₀, c₀]`: (226) `n = N` and (240) `d = 8` by
`prim_coprime`; (219), (233) `n = dN` with `d ∣ b₀` and (237) `n = 2^k 7^e N`, `b₀` odd, by `prim_dvd`. -/

/-- (226) at `d = 7`, `N = 11`: `n = 11`, `b₀ = 9`, `c₀ = 2` -/
example : Prim ⟨11, 9, 2⟩ := prim_coprime (d := 7) (by omega) (coprime_dvd (by decide))

/-- (219), (233) at `d = 7`, `N = 11`: `n = 77`, `b₀ = 35`, `c₀ = 4` -/
example : Prim ⟨77, 35, 4⟩ := prim_dvd (d := 7) (N := 11) (b₁ := 5) (by omega) (by omega) (by omega) (by omega)

/-- (237) at `d = 7`, `n = 2`, `b₀ = 1`, `c₀ = 1` -/
example : Prim ⟨2, 1, 1⟩ := prim_coprime (d := 7) (by omega) (coprime_dvd (by decide))

/-- (240) over `ℚ(√-2)`, `d = 8`, `N = 3`: `n = 3`, `b₀ = 2`, `c₀ = 1` -/
example : Prim ⟨3, 2, 1⟩ := prim_coprime (d := 8) (by omega) (coprime_dvd (by decide))

end Models

end ThetaLaws.Ternary.ThetaRatios

#print axioms ThetaLaws.Ternary.ThetaRatios.Cx.mul_def
#print axioms ThetaLaws.Ternary.ThetaRatios.Cx.add_def
#print axioms ThetaLaws.Ternary.ThetaRatios.Cx.neg_def
#print axioms ThetaLaws.Ternary.ThetaRatios.Cx.mul_comm
#print axioms ThetaLaws.Ternary.ThetaRatios.Cx.mul_assoc
#print axioms ThetaLaws.Ternary.ThetaRatios.Cx.conj_mul
#print axioms ThetaLaws.Ternary.ThetaRatios.Cx.conj_conj
#print axioms ThetaLaws.Ternary.ThetaRatios.Cx.nsq_mul
#print axioms ThetaLaws.Ternary.ThetaRatios.Cx.inv_mul
#print axioms ThetaLaws.Ternary.ThetaRatios.Cx.inv_mul'
#print axioms ThetaLaws.Ternary.ThetaRatios.Cx.one_mul
#print axioms ThetaLaws.Ternary.ThetaRatios.Cx.cast_ne
#print axioms ThetaLaws.Ternary.ThetaRatios.Cx.sum_sq_ne
#print axioms ThetaLaws.Ternary.ThetaRatios.Cx.sum_sq_ne'
#print axioms ThetaLaws.Ternary.ThetaRatios.Cx.inv_pos'
#print axioms ThetaLaws.Ternary.ThetaRatios.negconj_hp
#print axioms ThetaLaws.Ternary.ThetaRatios.two_ne
#print axioms ThetaLaws.Ternary.ThetaRatios.fr_hp
#print axioms ThetaLaws.Ternary.ThetaRatios.nsq_ofInt_mul
#print axioms ThetaLaws.Ternary.ThetaRatios.nsq_inv
#print axioms ThetaLaws.Ternary.ThetaRatios.im_act
#print axioms ThetaLaws.Ternary.ThetaRatios.im_fr
#print axioms ThetaLaws.Ternary.ThetaRatios.sharp_ev
#print axioms ThetaLaws.Ternary.ThetaRatios.equiv_swap
#print axioms ThetaLaws.Ternary.ThetaRatios.sharp_equiv
#print axioms ThetaLaws.Ternary.ThetaRatios.prim_symm
#print axioms ThetaLaws.Ternary.ThetaRatios.prim_neg
#print axioms ThetaLaws.Ternary.ThetaRatios.prim_mul_comm
#print axioms ThetaLaws.Ternary.ThetaRatios.prim_one
#print axioms ThetaLaws.Ternary.ThetaRatios.prim_coprime
#print axioms ThetaLaws.Ternary.ThetaRatios.CGrp.inv_of_prod
#print axioms ThetaLaws.Ternary.ThetaRatios.sq_nn
#print axioms ThetaLaws.Ternary.ThetaRatios.hp_im_pos
#print axioms ThetaLaws.Ternary.ThetaRatios.lin_ne
#print axioms ThetaLaws.Ternary.ThetaRatios.real_of_pair
#print axioms ThetaLaws.Ternary.ThetaRatios.ratio_real
#print axioms ThetaLaws.Ternary.ThetaRatios.rel_F
#print axioms ThetaLaws.Ternary.ThetaRatios.norm_F
#print axioms ThetaLaws.Ternary.ThetaRatios.cls_eq_of_form
#print axioms ThetaLaws.Ternary.ThetaRatios.pair248
#print axioms ThetaLaws.Ternary.ThetaRatios.prim_dvd
#print axioms ThetaLaws.Ternary.ThetaRatios.real_ratio
#print axioms ThetaLaws.Ternary.ThetaRatios.coprime_dvd
#print axioms ThetaLaws.Ternary.ThetaRatios.tauM_eq
#print axioms ThetaLaws.Ternary.ThetaRatios.z0M_eq
#print axioms ThetaLaws.Ternary.ThetaRatios.wM_eq
#print axioms ThetaLaws.Ternary.ThetaRatios.act_M
#print axioms ThetaLaws.Ternary.ThetaRatios.fr_M
#print axioms ThetaLaws.Ternary.ThetaRatios.FM_eq
#print axioms ThetaLaws.Ternary.ThetaRatios.nsq_FM
#print axioms ThetaLaws.Ternary.ThetaRatios.norm_FM
#print axioms ThetaLaws.Ternary.ThetaRatios.pts_ne
#print axioms ThetaLaws.Ternary.ThetaRatios.model_rel
#print axioms ThetaLaws.Ternary.ThetaRatios.model_real
#print axioms ThetaLaws.Ternary.ThetaRatios.mutant_fricke_sign
#print axioms ThetaLaws.Ternary.ThetaRatios.mutant_character
#print axioms ThetaLaws.Ternary.ThetaRatios.mutant_F_per_class
#print axioms ThetaLaws.Ternary.ThetaRatios.mutant_sharp
#print axioms ThetaLaws.Ternary.ThetaRatios.mutant_inverse
