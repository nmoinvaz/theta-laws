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
    simp only [hp, e4, e5]
    grind
  · simp only [Cx.inv, Cx.neg_def, hns2]
    simp only [hp, e4, e5]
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
  obtain ⟨L, hL⟩ : ∃ L : Cx R, L = Cx.ofInt κ * hp sd (aY * n) b' + Cx.ofInt δ := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Cx R, c₀ = Cx.ofInt (T.χ δ) * L := ⟨_, rfl⟩
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : Cx R, A₀ = ⟨0, -T.sn⟩ * hp sd (aX * n) (-b) := ⟨_, rfl⟩
  rw [← hL] at hc0
  have hχ := T.hχ α β κ δ hdet hκ
  have hχ2 : ((T.χ δ : Int) : R) * (T.χ δ : Int) = 1 := by
    rcases hχ with h | h <;> rw [h] <;> grind
  have hnc : nsq c₀ = nsq L := by rw [hc₀, nsq_ofInt_mul, hχ2]; grind
  have hnc0 : nsq c₀ ≠ 0 := by rw [hnc]; exact hc0
  refine ⟨Cx.inv c₀ * A₀, ?_, ?_⟩
  · intro Q hQ
    have hm := T.modular Q α β κ δ (hp sd (aY * n) b') hQ hτY hdet hκ
    rw [hact, ← hL, ← hc₀] at hm
    have hf := T.fricke Q (hp sd (aX * n) (-b)) hQ hz0im
    rw [hw, T.sharp_eq Q _ hQ, ← hA₀] at hf
    have hcj := T.conj_fn Q (hp sd (aX * n) b) hQ hτX
    rw [hz0] at hcj
    have key : c₀ * T.θ Q (hp sd (aY * n) b') = A₀ * Cx.conj (T.θ Q (hp sd (aX * n) b)) := by
      rw [← hm, hf, hcj]
    calc T.θ Q (hp sd (aY * n) b') = Cx.ofInt 1 * T.θ Q (hp sd (aY * n) b') := (Cx.one_mul _).symm
      _ = (Cx.inv c₀ * c₀) * T.θ Q (hp sd (aY * n) b') := by rw [Cx.inv_mul hnc0]
      _ = Cx.inv c₀ * (c₀ * T.θ Q (hp sd (aY * n) b')) := Cx.mul_assoc _ _ _
      _ = Cx.inv c₀ * (A₀ * Cx.conj (T.θ Q (hp sd (aX * n) b))) := by rw [key]
      _ = (Cx.inv c₀ * A₀) * Cx.conj (T.θ Q (hp sd (aX * n) b)) := (Cx.mul_assoc _ _ _).symm
  · have hc0' : nsq (Cx.ofInt κ * hp sd (aY * n) b' + Cx.ofInt δ) ≠ 0 := by rw [← hL]; exact hc0
    have h1 := im_act hdet hc0'
    rw [hact, ← hL] at h1
    have hz0ne : nsq (hp sd (aX * n) (-b)) ≠ 0 := sum_sq_ne (by have := hz0im; grind)
    have h2 := im_fr (R := R) (N := n) (by omega) hz0ne
    rw [hw] at h2
    have hnA : nsq A₀ = (n : R) * nsq (hp sd (aX * n) (-b)) := by
      rw [hA₀, nsq_mul]
      have : nsq (⟨0, -T.sn⟩ : Cx R) = (n : R) := by simp [nsq]; grind [T.hsn]
      rw [this]
    have hnF : nsq (Cx.inv c₀ * A₀) = (nsq L)⁻¹ * ((n : R) * nsq (hp sd (aX * n) (-b))) := by
      rw [nsq_mul, nsq_inv hnc0, hnc, hnA]
    rw [hnF]
    have h3 : nsq L * (nsq L)⁻¹ = 1 := Field.mul_inv_cancel hc0
    have h4 : (hp sd (aX * n) (-b)).im = (hp sd (aX * n) b).im := rfl
    rw [h4] at h2
    grind

end Theory

end ThetaLaws.Ternary.ThetaRatios
