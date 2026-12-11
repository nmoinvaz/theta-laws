/-!
# `ℤ[ω]` as integer pairs

`a + bω` is the pair `⟨a, b⟩`, with `ω² = -1 - ω`. The norm is `a² - ab + b²`, the trace `2a - b` and the
conjugate `(a - b) - bω`. This file holds the norm and parity facts of the Poisson step of law (19) and the
cube-root sums of its last step.
-/

namespace ThetaLaws

/-- `a + bω` in `ℤ[ω]`, with `ω² = -1 - ω` -/
structure ZW where
  a : Int
  b : Int
deriving DecidableEq, Repr

namespace ZW

instance : Add ZW := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Sub ZW := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Neg ZW := ⟨fun x => ⟨-x.a, -x.b⟩⟩
/-- `(a + bω)(c + dω) = (ac - bd) + (ad + bc - bd)ω` -/
instance : Mul ZW := ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩⟩
instance : OfNat ZW n := ⟨⟨n, 0⟩⟩
/-- an integer times an element -/
instance : HSMul Int ZW ZW := ⟨fun m x => ⟨m * x.a, m * x.b⟩⟩

/-- `ω` -/
def w : ZW := ⟨0, 1⟩

/-- the conjugate `(a - b) - bω` -/
def conj (x : ZW) : ZW := ⟨x.a - x.b, -x.b⟩

/-- the norm `a² - ab + b²` -/
def norm (x : ZW) : Int := x.a * x.a - x.a * x.b + x.b * x.b

/-- the trace `2a - b` -/
def tr (x : ZW) : Int := 2 * x.a - x.b

@[simp] theorem add_a (x y : ZW) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : ZW) : (x + y).b = x.b + y.b := rfl
@[simp] theorem sub_a (x y : ZW) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : ZW) : (x - y).b = x.b - y.b := rfl
@[simp] theorem mul_a (x y : ZW) : (x * y).a = x.a * y.a - x.b * y.b := rfl
@[simp] theorem mul_b (x y : ZW) : (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl
@[simp] theorem smul_a (m : Int) (x : ZW) : (m • x).a = m * x.a := rfl
@[simp] theorem smul_b (m : Int) (x : ZW) : (m • x).b = m * x.b := rfl
@[simp] theorem conj_a (x : ZW) : (conj x).a = x.a - x.b := rfl
@[simp] theorem conj_b (x : ZW) : (conj x).b = -x.b := rfl

theorem ext {x y : ZW} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

/-! ## Norm basics (statement 1) -/

/-- the norm is multiplicative -/
theorem norm_mul (x y : ZW) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_a, mul_b]; grind

/-- `x̄ x = N(x)`, so `q̄ q = p` -/
theorem conj_mul_self (x : ZW) : conj x * x = ⟨norm x, 0⟩ := by
  apply ext <;> simp only [norm, conj_a, conj_b, mul_a, mul_b] <;> grind

theorem norm_conj (x : ZW) : norm (conj x) = norm x := by
  simp only [norm, conj_a, conj_b]; grind

/-- the `ω`-coordinate of `x̄ y` is the determinant of `x, y` as integer vectors -/
theorem conj_mul_b (x y : ZW) : (conj x * y).b = x.a * y.b - x.b * y.a := by
  simp only [conj_a, conj_b, mul_b]; grind

/-- `N(γ + 2δ) = N(γ) + 2 Tr(γ̄ δ) + 4 N(δ)`, the Poisson bullet for odd `m` -/
theorem norm_add_two (g d : ZW) : norm (g + (2 : Int) • d) = norm g + 2 * tr (conj g * d) + 4 * norm d := by
  simp only [norm, tr, conj_a, conj_b, mul_a, mul_b, add_a, add_b, smul_a, smul_b]; grind

/-- `N(mq + 2tg) = m² N(q) + 2mt Tr(q̄ g) + 4t² N(g)` -/
theorem norm_comb (q g : ZW) (m t : Int) :
    norm (m • q + (2 * t) • g) = m * m * norm q + 2 * m * t * tr (conj q * g) + 4 * (t * t) * norm g := by
  simp only [norm, tr, conj_a, conj_b, mul_a, mul_b, add_a, add_b, smul_a, smul_b]; grind

/-- `α = q̄ γ`: with `q̄ g = β₀`, `q̄ (mq + 2tg) = m N(q) + 2t β₀`, that is `pm + t(b + √-3)` -/
theorem conj_mul_comb (q g : ZW) (m t : Int) :
    conj q * (m • q + (2 * t) • g) = m • (⟨norm q, 0⟩ : ZW) + (2 * t) • (conj q * g) := by
  apply ext <;> simp only [norm, conj_a, conj_b, mul_a, mul_b, add_a, add_b, smul_a, smul_b] <;> grind

/-- `N(α) = p N(γ)` -/
theorem norm_alpha (q γ : ZW) : norm (conj q * γ) = norm q * norm γ := by
  rw [norm_mul, norm_conj]

/-! ## Parity, odd `m` (statement 2) -/

/-- For odd `m` and odd `Tr(q̄ g)`, `N(mq + 2tg) - p` is even and `(N(mq + 2tg) - p)/2 ≡ t (mod 2)`. This is
`(-1)^t = (-1)^{(N(γ) - p)/2}` in the Poisson bullet on `T'_u`. The parity of `p` is not needed. -/
theorem parity_odd (q g : ZW) (m t p : Int) (hp : norm q = p) (hm : m % 2 = 1)
    (hT : tr (conj q * g) % 2 = 1) :
    (norm (m • q + (2 * t) • g) - p) % 2 = 0 ∧
      ((norm (m • q + (2 * t) • g) - p) / 2) % 2 = t % 2 := by
  have hm' : m = 2 * (m / 2) + 1 := by omega
  have hT' : tr (conj q * g) = 2 * (tr (conj q * g) / 2) + 1 := by omega
  generalize m / 2 = u at hm'
  generalize tr (conj q * g) / 2 = v at hT'
  have key : norm (m • q + (2 * t) • g) - p =
      2 * (t + 2 * (u * (u + 1) * p + (2 * u * v + u + v) * t + t * t * norm g)) := by
    rw [norm_comb, hT', hm', hp]; grind
  omega

/-! ## Parity, even `m` (statement 3) -/

/-- `x ∈ 2ℤ[ω]` -/
def In2 (x : ZW) : Prop := x.a % 2 = 0 ∧ x.b % 2 = 0

/-- the integer form of `parity_even`, by splitting each variable into twice something plus a bit -/
theorem parity_bits (qa qb ga gb m t : Int) (hdet : (qa * gb - qb * ga) % 2 = 1) :
    (((m * qa + t * ga) % 2 = 0 ∧ (m * qb + t * gb) % 2 = 0) ∨
      ((m * qa + t * ga - qa) % 2 = 0 ∧ (m * qb + t * gb - qb) % 2 = 0)) ↔ t % 2 = 0 := by
  obtain ⟨A, a0, rfl, h1⟩ : ∃ X x0, qa = 2 * X + x0 ∧ (x0 = 0 ∨ x0 = 1) :=
    ⟨qa / 2, qa % 2, by omega, by omega⟩
  obtain ⟨B, b0, rfl, h2⟩ : ∃ X x0, qb = 2 * X + x0 ∧ (x0 = 0 ∨ x0 = 1) :=
    ⟨qb / 2, qb % 2, by omega, by omega⟩
  obtain ⟨C, c0, rfl, h3⟩ : ∃ X x0, ga = 2 * X + x0 ∧ (x0 = 0 ∨ x0 = 1) :=
    ⟨ga / 2, ga % 2, by omega, by omega⟩
  obtain ⟨D, d0, rfl, h4⟩ : ∃ X x0, gb = 2 * X + x0 ∧ (x0 = 0 ∨ x0 = 1) :=
    ⟨gb / 2, gb % 2, by omega, by omega⟩
  obtain ⟨M, m0, rfl, h5⟩ : ∃ X x0, m = 2 * X + x0 ∧ (x0 = 0 ∨ x0 = 1) :=
    ⟨m / 2, m % 2, by omega, by omega⟩
  obtain ⟨T, t0, rfl, h6⟩ : ∃ X x0, t = 2 * X + x0 ∧ (x0 = 0 ∨ x0 = 1) :=
    ⟨t / 2, t % 2, by omega, by omega⟩
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    rcases h4 with rfl | rfl <;> rcases h5 with rfl | rfl <;> rcases h6 with rfl | rfl <;> grind

/-- For a basis `{q, g}` of `ℤ[ω]` (determinant odd suffices), `m'q + tg` lies in `2ℤ[ω] ∪ (q + 2ℤ[ω])` exactly
when `t` is even. With `γ = 2(m'q + tγ₀)`, this is the sign `(-1)^t` on `γ/2` in the Poisson bullet on `T'_u`. -/
theorem parity_even (q g : ZW) (m t : Int) (hdet : (q.a * g.b - q.b * g.a) % 2 = 1) :
    (In2 (m • q + t • g) ∨ In2 (m • q + t • g - q)) ↔ t % 2 = 0 := by
  simp only [In2, add_a, add_b, sub_a, sub_b, smul_a, smul_b]
  exact parity_bits q.a q.b g.a g.b m t hdet

/-- the class of `x` mod 2, as its coordinates mod 2 -/
def cls2 (x : ZW) : Int × Int := (x.a % 2, x.b % 2)

/-- the 3-cycle `1 → ω → ω² ≡ 1 + ω → 1` on the nonzero classes mod 2, fixing `0` -/
def rot : Int × Int → Int × Int
  | (1, 0) => (0, 1)
  | (0, 1) => (1, 1)
  | (1, 1) => (1, 0)
  | c => c

/-- multiplication by `ω` acts on classes mod 2 by `rot` -/
theorem cls2_w_mul (x : ZW) : cls2 (w * x) = rot (cls2 x) := by
  simp only [cls2, w, mul_a, mul_b]
  have ha : x.a % 2 = 0 ∨ x.a % 2 = 1 := by omega
  have hb : x.b % 2 = 0 ∨ x.b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> simp only [rot] <;>
    apply Prod.ext <;> simp only [] <;> omega

theorem norm_w_mul (x : ZW) : norm (w * x) = norm x := by
  rw [norm_mul]; simp [norm, w]

theorem w_cube (x : ZW) : w * (w * (w * x)) = x := by
  apply ext <;> simp only [w, mul_a, mul_b] <;> omega

/-- So `x ↦ ωx` is a bijection of `ℤ[ω]` (its cube is the identity) that keeps the norm and moves each odd class
to the next. The three odd classes mod 2 therefore have the same number of elements of each norm, and each sums
to the same `A(z)`. -/
theorem w_permutes_odd_classes (x : ZW) :
    norm (w * x) = norm x ∧ w * (w * (w * x)) = x ∧ cls2 (w * x) = rot (cls2 x) :=
  ⟨norm_w_mul x, w_cube x, cls2_w_mul x⟩

/-! ## Cube roots of unity (statement 8) -/

theorem w_cubed : w * w * w = 1 := by decide

/-- `1 + c + c²` is 3 at `c = 1` and 0 at the other cube roots of unity -/
theorem cube_sum (c : ZW) (hc : c = 1 ∨ c = w ∨ c = w * w) :
    1 + c + c * c = if c = 1 then 3 else 0 := by
  rcases hc with rfl | rfl | rfl <;> decide

/-- `1 + ω² c̄ + ω c̄²` with `c̄ = c²`: 3 at `c = ω²` and 0 otherwise. It makes `Σ_r φ(r) R(r)` equal to
`3 θ_φ(τ)` exactly when `φ(w) = ω²`, with `R(r) = θ_r + ω² θ_{wr} + ω θ_{w²r}`. -/
theorem three_term_sum (c : ZW) (hc : c = 1 ∨ c = w ∨ c = w * w) :
    1 + w * w * (c * c) + w * (c * c * (c * c)) = if c = w * w then 3 else 0 := by
  rcases hc with rfl | rfl | rfl <;> decide

/-- the conjugate of a cube root of unity is its square -/
theorem conj_cube_root (c : ZW) (hc : c = 1 ∨ c = w ∨ c = w * w) : conj c = c * c := by
  rcases hc with rfl | rfl | rfl <;> decide

/-- `ω̄/ω = ω`, so the line `ωλ` has `u w` for `u` -/
theorem conj_w : conj w = w * w := by decide

/-- `ω^k` for `k : Nat` -/
def wpow : Nat → ZW
  | 0 => 1
  | k + 1 => w * wpow k

/-- The orbit sum of the last step: with `φ(w) = c` a cube root of unity, the three lines `ε λ` contribute
`φ(u) E_m(𝔟) (1 + d + d²)` with `d = c ω^{1-m}`, which is nonzero exactly when `c = ω^{m-1}`. -/
theorem orbit_sum (c : ZW) (hc : c = 1 ∨ c = w ∨ c = w * w) (m : Nat) (hm : m < 3) :
    1 + c * wpow ((4 - m) % 3) + c * wpow ((4 - m) % 3) * (c * wpow ((4 - m) % 3)) =
      if c = wpow ((m + 2) % 3) then 3 else 0 := by
  have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hc with rfl | rfl | rfl <;> rcases this with rfl | rfl | rfl <;> decide

end ZW

end ThetaLaws
