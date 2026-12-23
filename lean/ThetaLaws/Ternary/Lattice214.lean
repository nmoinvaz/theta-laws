import ThetaLaws.Ternary.Hopkins216

/-!
# Law (214), the lattice step: `u, v` exist exactly when `Λ_Q ≅ 𝒪_K²`

`docs/inert-2.md`, "Hopkins's sum", the first bullet under (214), and `docs/sqrt-7.md`, (213). Core Lean, no Mathlib.
`Oc c₀` is `𝒪_K = ℤ[ω]`, `ω² = ω - c₀`, `d = 4c₀ - 1`, a commutative ring for `grind` with conjugation `cj`.

For `Q = [a, b, c]`, `p = 4ac - b²`, `M = [[2a, b], [b, 2c]]`, `π₁ = (-t + √-d)/2` and `τ = π₁/p`, `Λ_Q = ℤ² + τ M ℤ²` is scaled
by `p` as `p x + π₁ M y` (`mu`); the form is `h(x, y) = x^T adj(M) ȳ`. `IsoLat` says `Λ_Q ≅ 𝒪_K²` as hermitian lattices: an
isometry `P = (u v)` of `K²` (`P^T P̄ = adj(M)`, that is `Gram`: `|u|² = 2c`, `|v|² = 2a`, `u₁v̄₁ + u₂v̄₂ = -b`) with
`P Λ_Q = 𝒪_K²`.

* `iso_to_uv` (⇒): `u = P e₁`, `v = P e₂` have that Gram matrix.
* `lagrange`, `col1`, `col2`, `pap_herm`, `pap_mu`: with `δ = u₁v₂ - u₂v₁`, `δ δ̄ = p`, `2a u + b v = δ(v̄₂, -v̄₁)`,
  `b u + 2c v = δ(-ū₂, ū₁)`, `P` is an isometry, and `P(p x + π₁ M y) = p P x + π₁ δ (y₁ w₁ + y₂ w₂)`.
* `orientation`: if `π₁ π̄₁ = kp` and the elements of norm `p` are prime (class number 1), then `(u, v)` or the conjugate pair has
  `p ε = π₁ δ` with `ε ∈ 𝒪_K`, so `P Λ_Q ⊂ 𝒪_K²` (`sub_part`).
* `uv_to_iso` (⇐): `𝒪_K² ⊂ P Λ_Q` from the dual of `Λ_Q` lying in `Λ_Q` (`Huni`, half of the unimodularity of `h`): for `z`,
  `q = δ̄ adj(P) z` has `P q = p z` and `q^T adj(M) μ̄ = p² z^T l̄`, so `q ∈ p ℤ² + π₁ M ℤ²`.
* `lattice_step`: the two together. `exists_gram_iff` and `iso_iff_rep` join it with `Hopkins216.exists_iff_rep`: at
  `Q₀ = [1, 1, (p+1)/4]`, `Λ_{Q₀} ≅ 𝒪_K²` exactly when `p = X² + dY²`.
* `iso47`: at `d = 11`, `p = 47`, `t = 53`, `IsoLat` is checked directly, with `u = (2 + ω, -3 - ω)`, `v = (1, 1)`,
  `ε = -3 - ω`; `u, v, ε w₁, ε w₂` are a `ℤ`-basis of `𝒪_K²`.

Hypotheses: `hprime`, every `δ` of norm `p` is prime, and `Huni`, the unimodularity of `h` on `Λ_Q` as the page states it. Both are
proved in `Lattice214Hyp.lean` for every `c₀`, every prime `p` and every `π₁ = A + ω`, so `lattice_step` holds there without them (`lattice_step_free`,
`lattice47`). Mutants: the wrong sign of `b` in `Gram`, and the other root `t = 41` of `t² ≡ -11 (mod 188)`, for which
`p ∤ π₁ δ` and only the conjugate pair has `p ε = π₁ δ'`.
-/

namespace ThetaLaws.Ternary.Lattice214

open Lean.Grind

/-- `𝒪_K = ℤ[ω]`, `ω² = ω - c₀`, `d = 4c₀ - 1`: `x + yω` -/
structure Oc (c0 : Int) where
  x : Int
  y : Int
deriving DecidableEq

namespace Oc

variable {c0 : Int}

theorem ext {z w : Oc c0} (h1 : z.x = w.x) (h2 : z.y = w.y) : z = w := by cases z; cases w; simp_all

instance : Add (Oc c0) := ⟨fun z w => ⟨z.x + w.x, z.y + w.y⟩⟩
instance : Mul (Oc c0) := ⟨fun z w => ⟨z.x * w.x - c0 * z.y * w.y, z.x * w.y + z.y * w.x + z.y * w.y⟩⟩
instance : Neg (Oc c0) := ⟨fun z => ⟨-z.x, -z.y⟩⟩
instance : Sub (Oc c0) := ⟨fun z w => ⟨z.x - w.x, z.y - w.y⟩⟩
instance : NatCast (Oc c0) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (Oc c0) := ⟨fun n => ⟨n, 0⟩⟩
instance (n : Nat) : OfNat (Oc c0) n := ⟨⟨n, 0⟩⟩
instance : SMul Nat (Oc c0) := ⟨fun n z => ⟨n, 0⟩ * z⟩
instance : SMul Int (Oc c0) := ⟨fun n z => ⟨n, 0⟩ * z⟩

def opow (z : Oc c0) : Nat → Oc c0
  | 0 => ⟨1, 0⟩
  | n + 1 => opow z n * z
instance : HPow (Oc c0) Nat (Oc c0) := ⟨opow⟩

@[simp] theorem add_x (z w : Oc c0) : (z + w).x = z.x + w.x := rfl
@[simp] theorem add_y (z w : Oc c0) : (z + w).y = z.y + w.y := rfl
@[simp] theorem mul_x (z w : Oc c0) : (z * w).x = z.x * w.x - c0 * z.y * w.y := rfl
@[simp] theorem mul_y (z w : Oc c0) : (z * w).y = z.x * w.y + z.y * w.x + z.y * w.y := rfl
@[simp] theorem neg_x (z : Oc c0) : (-z).x = -z.x := rfl
@[simp] theorem neg_y (z : Oc c0) : (-z).y = -z.y := rfl
@[simp] theorem sub_x (z w : Oc c0) : (z - w).x = z.x - w.x := rfl
@[simp] theorem sub_y (z w : Oc c0) : (z - w).y = z.y - w.y := rfl
@[simp] theorem zero_x : (0 : Oc c0).x = 0 := rfl
@[simp] theorem zero_y : (0 : Oc c0).y = 0 := rfl
@[simp] theorem one_x : (1 : Oc c0).x = 1 := rfl
@[simp] theorem one_y : (1 : Oc c0).y = 0 := rfl
@[simp] theorem intCast_x (n : Int) : (n : Oc c0).x = n := rfl
@[simp] theorem intCast_y (n : Int) : (n : Oc c0).y = 0 := rfl

instance : CommRing (Oc c0) where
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

/-- `ω̄ = 1 - ω`: `x + yω ↦ (x + y) - yω` -/
def cj (z : Oc c0) : Oc c0 := ⟨z.x + z.y, -z.y⟩

theorem cj_add (z w : Oc c0) : cj (z + w) = cj z + cj w := ext (by simp [cj]; grind) (by simp [cj]; grind)
theorem cj_mul (z w : Oc c0) : cj (z * w) = cj z * cj w := ext (by simp [cj]; grind) (by simp [cj]; grind)
theorem cj_neg (z : Oc c0) : cj (-z) = -cj z := ext (by simp [cj]; omega) (by simp [cj])
theorem cj_cj (z : Oc c0) : cj (cj z) = z := ext (by simp [cj]; omega) (by simp [cj])
theorem cj_int (k : Int) : cj (k : Oc c0) = k := ext (by simp [cj]) (by simp [cj])

theorem cj_sub (z w : Oc c0) : cj (z - w) = cj z - cj w := by
  rw [Lean.Grind.Ring.sub_eq_add_neg, cj_add, cj_neg, ← Lean.Grind.Ring.sub_eq_add_neg]

end Oc

open Oc

/-! ## The algebra of a pair `u, v` -/

section Algebra

variable {c0 : Int}

abbrev V (c0 : Int) := Oc c0 × Oc c0

/-- the conditions of (214): `|u|² = 2c`, `|v|² = 2a`, `u₁v̄₁ + u₂v̄₂ = -b` -/
def Gram (c0 a b c : Int) (u v : V c0) : Prop :=
  u.1 * cj u.1 + u.2 * cj u.2 = ((2 * c : Int) : Oc c0) ∧ v.1 * cj v.1 + v.2 * cj v.2 = ((2 * a : Int) : Oc c0) ∧
    u.1 * cj v.1 + u.2 * cj v.2 = ((-b : Int) : Oc c0)

def det (u v : V c0) : Oc c0 := u.1 * v.2 - u.2 * v.1

instance (a b c : Int) (u v : V c0) : Decidable (Gram c0 a b c u v) := by unfold Gram; infer_instance

theorem gram_swap {a b c : Int} {u v : V c0} (h : Gram c0 a b c u v) :
    v.1 * cj u.1 + v.2 * cj u.2 = ((-b : Int) : Oc c0) := by
  have := congrArg cj h.2.2
  rw [cj_add, cj_mul, cj_mul, cj_cj, cj_cj, cj_int] at this
  grind

/-- Lagrange: `δ δ̄ = 4ac - b² = p` -/
theorem lagrange {a b c : Int} {u v : V c0} (h : Gram c0 a b c u v) :
    det u v * cj (det u v) = ((4 * a * c - b * b : Int) : Oc c0) := by
  have hs := gram_swap h
  have key : det u v * cj (det u v) = (u.1 * cj u.1 + u.2 * cj u.2) * (v.1 * cj v.1 + v.2 * cj v.2)
      - (u.1 * cj v.1 + u.2 * cj v.2) * (v.1 * cj u.1 + v.2 * cj u.2) := by
    unfold det; rw [cj_sub, cj_mul, cj_mul]; grind
  rw [key, h.1, h.2.1, h.2.2, hs]
  grind

/-- the columns of `P M`: `2a u + b v = δ (v̄₂, -v̄₁)` -/
theorem col1 {a b c : Int} {u v : V c0} (h : Gram c0 a b c u v) :
    (((2 * a : Int) : Oc c0) * u.1 + ((b : Int) : Oc c0) * v.1 = det u v * cj v.2) ∧
    (((2 * a : Int) : Oc c0) * u.2 + ((b : Int) : Oc c0) * v.2 = -(det u v * cj v.1)) := by
  have h2a := h.2.1.symm
  have hb : ((b : Int) : Oc c0) = -(u.1 * cj v.1 + u.2 * cj v.2) := by
    have := h.2.2
    have e : ((-b : Int) : Oc c0) = -((b : Int) : Oc c0) := by grind
    rw [e] at this; grind
  rw [h2a, hb]
  unfold det
  constructor <;> grind

/-- `b u + 2c v = δ (-ū₂, ū₁)` -/
theorem col2 {a b c : Int} {u v : V c0} (h : Gram c0 a b c u v) :
    (((b : Int) : Oc c0) * u.1 + ((2 * c : Int) : Oc c0) * v.1 = -(det u v * cj u.2)) ∧
    (((b : Int) : Oc c0) * u.2 + ((2 * c : Int) : Oc c0) * v.2 = det u v * cj u.1) := by
  have h2c := h.1.symm
  have hs := gram_swap h
  have hb : ((b : Int) : Oc c0) = -(v.1 * cj u.1 + v.2 * cj u.2) := by
    have e : ((-b : Int) : Oc c0) = -((b : Int) : Oc c0) := by grind
    rw [e] at hs; grind
  rw [h2c, hb]
  unfold det
  constructor <;> grind

/-- `P w = w₁ u + w₂ v` -/
def Pap (u v : V c0) (w : V c0) : V c0 := (w.1 * u.1 + w.2 * v.1, w.1 * u.2 + w.2 * v.2)

/-- `q^T adj(M) μ̄` with `adj(M) = [[2c, -b], [-b, 2a]]` -/
def hermM (a b c : Int) (q m : V c0) : Oc c0 :=
  q.1 * cj m.1 * ((2 * c : Int) : Oc c0) + q.1 * cj m.2 * ((-b : Int) : Oc c0)
    + q.2 * cj m.1 * ((-b : Int) : Oc c0) + q.2 * cj m.2 * ((2 * a : Int) : Oc c0)

/-- `P` is an isometry: `(Pq)·conj(Pμ) = q^T adj(M) μ̄` -/
theorem pap_herm {a b c : Int} {u v : V c0} (h : Gram c0 a b c u v) (q m : V c0) :
    (Pap u v q).1 * cj (Pap u v m).1 + (Pap u v q).2 * cj (Pap u v m).2 = hermM a b c q m := by
  have hs := gram_swap h
  have e : (Pap u v q).1 * cj (Pap u v m).1 + (Pap u v q).2 * cj (Pap u v m).2 =
      q.1 * cj m.1 * (u.1 * cj u.1 + u.2 * cj u.2) + q.1 * cj m.2 * (u.1 * cj v.1 + u.2 * cj v.2)
      + q.2 * cj m.1 * (v.1 * cj u.1 + v.2 * cj u.2) + q.2 * cj m.2 * (v.1 * cj v.1 + v.2 * cj v.2) := by
    unfold Pap
    simp only [cj_add, cj_mul]
    grind
  rw [e, h.1, h.2.1, h.2.2, hs]
  unfold hermM
  rfl

/-- the conjugate pair has the same Gram matrix -/
theorem gram_conj {a b c : Int} {u v : V c0} (h : Gram c0 a b c u v) :
    Gram c0 a b c (cj u.1, cj u.2) (cj v.1, cj v.2) := by
  have h1 := congrArg cj h.1
  have h2 := congrArg cj h.2.1
  have h3 := gram_swap h
  simp only [cj_add, cj_mul, cj_cj, cj_int] at h1 h2
  refine ⟨?_, ?_, ?_⟩
  · simp only [cj_cj]; exact h1
  · simp only [cj_cj]; exact h2
  · simp only [cj_cj]; grind

theorem det_conj (u v : V c0) : det (cj u.1, cj u.2) (cj v.1, cj v.2) = cj (det u v) := by
  unfold det; simp only [cj_sub, cj_mul]

/-- the orientation: for `δ = det(u, v)` with `δ δ̄ = p` and `π₁ π̄₁ = k p`, `δ` prime, either `(u, v)` or the conjugate
pair has `p ε = π₁ δ'` for some `ε ∈ 𝒪_K` -/
theorem orientation {a b c p k : Int} {u v : V c0} (h : Gram c0 a b c u v) (hp : p = 4 * a * c - b * b) (π1 : Oc c0)
    (hk : π1 * cj π1 = ((k * p : Int) : Oc c0))
    (hprime : ∀ δ : Oc c0, δ * cj δ = ((p : Int) : Oc c0) → ∀ x y : Oc c0, (∃ q, q * δ = x * y) →
      (∃ q, q * δ = x) ∨ (∃ q, q * δ = y)) :
    ∃ u' v' : V c0, Gram c0 a b c u' v' ∧ ∃ ε : Oc c0, ((p : Int) : Oc c0) * ε = π1 * det u' v' := by
  have hl := lagrange h
  rw [← hp] at hl
  have hd : ∃ q, q * det u v = π1 * cj π1 := ⟨((k : Int) : Oc c0) * cj (det u v), by
    rw [hk]; have e : ((k * p : Int) : Oc c0) = ((k : Int) : Oc c0) * ((p : Int) : Oc c0) := by grind
    rw [e, ← hl]; grind⟩
  rcases hprime _ hl _ _ hd with ⟨ρ, hρ⟩ | ⟨ρ, hρ⟩
  · refine ⟨(cj u.1, cj u.2), (cj v.1, cj v.2), gram_conj h, ρ, ?_⟩
    rw [det_conj, ← hl]; rw [← hρ]; grind
  · refine ⟨u, v, h, cj ρ, ?_⟩
    have e : π1 = cj ρ * cj (det u v) := by
      have := congrArg cj hρ
      rw [cj_mul, cj_cj] at this
      exact this.symm ▸ (by grind)
    rw [e, ← hl]; grind

end Algebra


/-! ## The lattice `Λ_Q = ℤ² + τ M_Q ℤ²`, scaled by `p` -/

section Lattice

variable {c0 : Int}

/-- `M y` for `M = [[2a, b], [b, 2c]]` -/
def My (a b c : Int) (y : Int × Int) : V c0 :=
  (((2 * a * y.1 + b * y.2 : Int) : Oc c0), ((b * y.1 + 2 * c * y.2 : Int) : Oc c0))

/-- `p (x + τ M y) = p x + π₁ M y` with `τ = π₁/p`, `π₁ = (-t + √-d)/2` -/
def mu (p a b c : Int) (π1 : Oc c0) (x y : Int × Int) : V c0 :=
  (((p * x.1 : Int) : Oc c0) + π1 * (My a b c y).1, ((p * x.2 : Int) : Oc c0) + π1 * (My a b c y).2)

def vsm (k : Int) (l : V c0) : V c0 := (((k : Int) : Oc c0) * l.1, ((k : Int) : Oc c0) * l.2)

/-- `Λ_Q ≅ 𝒪_K²` as hermitian lattices: an isometry `P = (u v)` of `K²`, `P^T P̄ = adj(M)` (`Gram`), with `P Λ_Q = 𝒪_K²`:
`P(p λ) ∈ p 𝒪_K²` for every `λ ∈ Λ_Q`, and every vector of `𝒪_K²` is some `P λ` -/
def IsoLat (c0 p a b c : Int) (π1 : Oc c0) : Prop :=
  ∃ u v : V c0, Gram c0 a b c u v ∧
    (∀ x y, ∃ l : V c0, Pap u v (mu p a b c π1 x y) = vsm p l) ∧
    (∀ z : V c0, ∃ x y, Pap u v (mu p a b c π1 x y) = vsm p z)

/-- (⇒): an isomorphism gives `u = P e₁`, `v = P e₂` with the Gram matrix of the form -/
theorem iso_to_uv {p a b c : Int} {π1 : Oc c0} (h : IsoLat c0 p a b c π1) : ∃ u v : V c0, Gram c0 a b c u v := by
  obtain ⟨u, v, hg, _⟩ := h
  exact ⟨u, v, hg⟩

/-- `P(p x + π₁ M y) = p P x + π₁ δ (y₁ w₁ + y₂ w₂)`, `w₁ = (v̄₂, -v̄₁)`, `w₂ = (-ū₂, ū₁)` -/
theorem pap_mu {a b c : Int} {u v : V c0} (h : Gram c0 a b c u v) (p : Int) (π1 : Oc c0) (x y : Int × Int) :
    Pap u v (mu p a b c π1 x y) =
      ((((p * x.1 : Int) : Oc c0) * u.1 + ((p * x.2 : Int) : Oc c0) * v.1)
          + π1 * det u v * (((y.1 : Int) : Oc c0) * cj v.2 - ((y.2 : Int) : Oc c0) * cj u.2),
        (((p * x.1 : Int) : Oc c0) * u.2 + ((p * x.2 : Int) : Oc c0) * v.2)
          + π1 * det u v * (((y.2 : Int) : Oc c0) * cj u.1 - ((y.1 : Int) : Oc c0) * cj v.1)) := by
  obtain ⟨c11, c12⟩ := col1 h
  obtain ⟨c21, c22⟩ := col2 h
  unfold Pap mu My
  simp only
  have e1 : ∀ k : Int, ((k : Int) : Oc c0) = (k : Oc c0) := fun _ => rfl
  refine Prod.ext ?_ ?_
  · simp only
    have : ((2 * a * y.1 + b * y.2 : Int) : Oc c0) * u.1 + ((b * y.1 + 2 * c * y.2 : Int) : Oc c0) * v.1 =
        (y.1 : Oc c0) * (((2 * a : Int) : Oc c0) * u.1 + ((b : Int) : Oc c0) * v.1)
        + (y.2 : Oc c0) * (((b : Int) : Oc c0) * u.1 + ((2 * c : Int) : Oc c0) * v.1) := by grind
    rw [c11, c21] at this
    grind
  · simp only
    have : ((2 * a * y.1 + b * y.2 : Int) : Oc c0) * u.2 + ((b * y.1 + 2 * c * y.2 : Int) : Oc c0) * v.2 =
        (y.1 : Oc c0) * (((2 * a : Int) : Oc c0) * u.2 + ((b : Int) : Oc c0) * v.2)
        + (y.2 : Oc c0) * (((b : Int) : Oc c0) * u.2 + ((2 * c : Int) : Oc c0) * v.2) := by grind
    rw [c12, c22] at this
    grind

/-- the vector `l` with `P(p λ) = p l`, once `p ε = π₁ δ` -/
def lvec (u v : V c0) (ε : Oc c0) (x y : Int × Int) : V c0 :=
  (((x.1 : Int) : Oc c0) * u.1 + ((x.2 : Int) : Oc c0) * v.1 + ε * (((y.1 : Int) : Oc c0) * cj v.2 - ((y.2 : Int) : Oc c0) * cj u.2),
   ((x.1 : Int) : Oc c0) * u.2 + ((x.2 : Int) : Oc c0) * v.2 + ε * (((y.2 : Int) : Oc c0) * cj u.1 - ((y.1 : Int) : Oc c0) * cj v.1))

theorem sub_part {p a b c : Int} {π1 : Oc c0} {u v : V c0} (h : Gram c0 a b c u v) {ε : Oc c0}
    (hε : ((p : Int) : Oc c0) * ε = π1 * det u v) (x y : Int × Int) :
    Pap u v (mu p a b c π1 x y) = vsm p (lvec u v ε x y) := by
  rw [pap_mu h]
  unfold vsm lvec
  refine Prod.ext ?_ ?_
  · simp only
    have e : ((p * x.1 : Int) : Oc c0) = ((p : Int) : Oc c0) * (x.1 : Oc c0) := by grind
    have e2 : ((p * x.2 : Int) : Oc c0) = ((p : Int) : Oc c0) * (x.2 : Oc c0) := by grind
    rw [e, e2]
    have := congrArg (fun w => w * (((y.1 : Int) : Oc c0) * cj v.2 - ((y.2 : Int) : Oc c0) * cj u.2)) hε
    grind
  · simp only
    have e : ((p * x.1 : Int) : Oc c0) = ((p : Int) : Oc c0) * (x.1 : Oc c0) := by grind
    have e2 : ((p * x.2 : Int) : Oc c0) = ((p : Int) : Oc c0) * (x.2 : Oc c0) := by grind
    rw [e, e2]
    have := congrArg (fun w => w * (((y.2 : Int) : Oc c0) * cj u.1 - ((y.1 : Int) : Oc c0) * cj v.1)) hε
    grind

/-- (⇐): with `δ` prime, `π₁ π̄₁ = k p` and the dual of `Λ_Q` inside `Λ_Q` (`Huni`, the unimodularity of the form on `Λ_Q`),
`u, v` give `Λ_Q ≅ 𝒪_K²` -/
theorem uv_to_iso {p a b c k : Int} (π1 : Oc c0) (hp : p = 4 * a * c - b * b) (hk : π1 * cj π1 = ((k * p : Int) : Oc c0))
    (hprime : ∀ δ : Oc c0, δ * cj δ = ((p : Int) : Oc c0) → ∀ x y : Oc c0, (∃ q, q * δ = x * y) →
      (∃ q, q * δ = x) ∨ (∃ q, q * δ = y))
    (Huni : ∀ q : V c0, (∀ x y : Int × Int, ∃ r : Oc c0, ((p * p : Int) : Oc c0) * r = hermM a b c q (mu p a b c π1 x y)) →
      ∃ x y, q = mu p a b c π1 x y)
    (huv : ∃ u v : V c0, Gram c0 a b c u v) : IsoLat c0 p a b c π1 := by
  obtain ⟨u0, v0, h0⟩ := huv
  obtain ⟨u, v, h, ε, hε⟩ := orientation h0 hp π1 hk hprime
  have hl := lagrange h
  rw [← hp] at hl
  refine ⟨u, v, h, fun x y => ⟨lvec u v ε x y, sub_part h hε x y⟩, ?_⟩
  intro z
  let δ := det u v
  let q : V c0 := (cj δ * (v.2 * z.1 - v.1 * z.2), cj δ * (u.1 * z.2 - u.2 * z.1))
  have hPq : Pap u v q = vsm p z := by
    unfold Pap vsm
    refine Prod.ext ?_ ?_
    · simp only
      have : δ = u.1 * v.2 - u.2 * v.1 := rfl
      have e : cj δ * (v.2 * z.1 - v.1 * z.2) * u.1 + cj δ * (u.1 * z.2 - u.2 * z.1) * v.1
          = (δ * cj δ) * z.1 := by rw [this]; grind
      rw [e, hl]
    · simp only
      have : δ = u.1 * v.2 - u.2 * v.1 := rfl
      have e : cj δ * (v.2 * z.1 - v.1 * z.2) * u.2 + cj δ * (u.1 * z.2 - u.2 * z.1) * v.2
          = (δ * cj δ) * z.2 := by rw [this]; grind
      rw [e, hl]
  have hpremise : ∀ x y : Int × Int, ∃ r : Oc c0, ((p * p : Int) : Oc c0) * r = hermM a b c q (mu p a b c π1 x y) := by
    intro x y
    refine ⟨z.1 * cj (lvec u v ε x y).1 + z.2 * cj (lvec u v ε x y).2, ?_⟩
    rw [← pap_herm h q (mu p a b c π1 x y), hPq, sub_part h hε x y]
    unfold vsm
    simp only [cj_mul, cj_int]
    have e : ((p * p : Int) : Oc c0) = ((p : Int) : Oc c0) * ((p : Int) : Oc c0) := by grind
    rw [e]
    grind
  obtain ⟨x, y, hxy⟩ := Huni q hpremise
  exact ⟨x, y, by rw [← hxy]; exact hPq⟩

/-- **The lattice step of (214).** `u, v ∈ 𝒪_K²` with `|u|² = 2c`, `|v|² = 2a`, `u₁v̄₁ + u₂v̄₂ = -b` exist exactly when
`Λ_Q ≅ 𝒪_K²`, for `p = 4ac - b²`, `π₁ π̄₁ = kp` and the hypotheses of `uv_to_iso` -/
theorem lattice_step {p a b c k : Int} (π1 : Oc c0) (hp : p = 4 * a * c - b * b) (hk : π1 * cj π1 = ((k * p : Int) : Oc c0))
    (hprime : ∀ δ : Oc c0, δ * cj δ = ((p : Int) : Oc c0) → ∀ x y : Oc c0, (∃ q, q * δ = x * y) →
      (∃ q, q * δ = x) ∨ (∃ q, q * δ = y))
    (Huni : ∀ q : V c0, (∀ x y : Int × Int, ∃ r : Oc c0, ((p * p : Int) : Oc c0) * r = hermM a b c q (mu p a b c π1 x y)) →
      ∃ x y, q = mu p a b c π1 x y) :
    (∃ u v : V c0, Gram c0 a b c u v) ↔ IsoLat c0 p a b c π1 :=
  ⟨uv_to_iso π1 hp hk hprime Huni, iso_to_uv⟩

end Lattice


/-! ## The join with `Hopkins216`: `Λ_{Q₀} ≅ 𝒪_K²` exactly when `p = X² + dY²` -/

section Join

open ThetaLaws.Ternary.Hopkins216

variable {c0 : Int}

def ofO (z : O) : Oc c0 := ⟨z.x, z.y⟩
def toO (z : Oc c0) : O := ⟨z.x, z.y⟩

theorem mul_cj_self (z : Oc c0) : z * cj z = ((z.x * z.x + z.x * z.y + c0 * (z.y * z.y) : Int) : Oc c0) :=
  Oc.ext (by simp [cj]; grind) (by simp [cj]; grind)

/-- `Gram` is `Cond214` of `Hopkins216` in other words -/
theorem gram_iff {a b c : Int} (u v : V c0) :
    Gram c0 a b c u v ↔ Cond214 c0 a b c (toO u.1, toO u.2) (toO v.1, toO v.2) := by
  unfold Gram Cond214 O.herm
  rw [mul_cj_self u.1, mul_cj_self u.2, mul_cj_self v.1, mul_cj_self v.2]
  simp only [O.N, O.add, O.mul, O.conj, toO]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg Oc.x h1; simp at this; omega
    · have := congrArg Oc.x h2; simp at this; omega
    · have hx := congrArg Oc.x h3
      have hy := congrArg Oc.y h3
      simp [cj] at hx hy
      simp only [O.mk.injEq]
      exact ⟨by grind, by grind⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · apply Oc.ext <;> simp <;> omega
    · apply Oc.ext <;> simp <;> omega
    · simp only [O.mk.injEq] at h3
      apply Oc.ext <;> simp [cj] <;> grind

theorem exists_gram_iff {a b c : Int} :
    (∃ u v : V c0, Gram c0 a b c u v) ↔ ∃ u v : O × O, Cond214 c0 a b c u v := by
  constructor
  · rintro ⟨u, v, h⟩; exact ⟨_, _, (gram_iff u v).1 h⟩
  · rintro ⟨u, v, h⟩
    refine ⟨(ofO u.1, ofO u.2), (ofO v.1, ofO v.2), (gram_iff _ _).2 ?_⟩
    simpa [toO, ofO] using h

/-- **`Λ_{Q₀} ≅ 𝒪_K²` exactly when `p = X² + dY²`**, at `Q₀ = [1, 1, (p+1)/4]` and `d = 4c₀ - 1 ≥ 11`, from the lattice step and
the equation for `u` -/
theorem iso_iff_rep {p k : Int} (hc : 3 ≤ c0) (hp4 : p % 4 = 3) (π1 : Oc c0)
    (hk : π1 * cj π1 = ((k * p : Int) : Oc c0))
    (hprime : ∀ δ : Oc c0, δ * cj δ = ((p : Int) : Oc c0) → ∀ x y : Oc c0, (∃ q, q * δ = x * y) →
      (∃ q, q * δ = x) ∨ (∃ q, q * δ = y))
    (Huni : ∀ q : V c0, (∀ x y : Int × Int, ∃ r : Oc c0,
      ((p * p : Int) : Oc c0) * r = hermM 1 1 ((p + 1) / 4) q (mu p 1 1 ((p + 1) / 4) π1 x y)) →
      ∃ x y, q = mu p 1 1 ((p + 1) / 4) π1 x y) :
    IsoLat c0 p 1 1 ((p + 1) / 4) π1 ↔ ∃ X Y : Int, X * X + (4 * c0 - 1) * (Y * Y) = p := by
  have hp : p = 4 * 1 * ((p + 1) / 4) - 1 * 1 := by omega
  rw [← lattice_step π1 hp hk hprime Huni, exists_gram_iff]
  exact exists_iff_rep hc hp4

end Join

/-! ## The instance `d = 11`, `p = 47`, `Q₀ = [1, 1, 12]`, `t = 53`

`u = (2 + ω, -3 - ω)`, `v = (1, 1)`, `δ = 5 + 2ω`, `π₁ = -27 + ω = (-53 + √-11)/2`, `47 ε = π₁ δ` with `ε = -3 - ω`; the four vectors
`u, v, ε w₁, ε w₂` are a `ℤ`-basis of `𝒪_K²`, so every vector is some `P λ`. Here `IsoLat` is checked directly. -/

section Instance

def u47 : V 3 := (⟨2, 1⟩, ⟨-3, -1⟩)
def v47 : V 3 := (⟨1, 0⟩, ⟨1, 0⟩)
def π47 : Oc 3 := ⟨-27, 1⟩
def ε47 : Oc 3 := ⟨-3, -1⟩

theorem gram47 : Gram 3 1 1 12 u47 v47 := by decide

theorem eps47 : ((47 : Int) : Oc 3) * ε47 = π47 * det u47 v47 := by decide

theorem hk47 : π47 * cj π47 = (((15 : Int) * 47 : Int) : Oc 3) := by decide

/-- `Λ_{Q₀} ≅ 𝒪_K²` at `d = 11`, `p = 47`, checked: `u, v` of `Gram`, `P Λ_Q ⊂ 𝒪_K²` and every `z` is `P λ` -/
theorem iso47 : IsoLat 3 47 1 1 12 π47 := by
  refine ⟨u47, v47, gram47, fun x y => ⟨lvec u47 v47 ε47 x y, sub_part gram47 eps47 x y⟩, ?_⟩
  intro z
  refine ⟨(-z.1.x + 3 * z.1.y + z.2.x - 3 * z.2.y, 15 * z.1.y + z.2.x + 12 * z.2.y),
    (-z.1.x + 2 * z.1.y + z.2.x - 3 * z.2.y, z.1.y + z.2.y), ?_⟩
  rw [sub_part gram47 eps47]
  have : lvec u47 v47 ε47 (-z.1.x + 3 * z.1.y + z.2.x - 3 * z.2.y, 15 * z.1.y + z.2.x + 12 * z.2.y)
      (-z.1.x + 2 * z.1.y + z.2.x - 3 * z.2.y, z.1.y + z.2.y) = z := by
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := z
    unfold lvec u47 v47 ε47 cj
    refine Prod.ext ?_ ?_ <;> apply Oc.ext <;> simp <;> omega
  rw [this]

/-- the Gram matrix with the wrong sign of `b` has no solution at this pair: `(u, -v)` has `⟨u, -v⟩ = +1` -/
theorem mutant_sign : ¬ Gram 3 1 1 12 u47 ((⟨-1, 0⟩ : Oc 3), (⟨-1, 0⟩ : Oc 3)) := by decide

/-- the other root `t = 41` of `t² ≡ -11 (mod 188)` has `π₁ = -21 + ω` and `47 ∤ π₁ δ`: the pair `(u, v)` has the wrong
orientation, and only the conjugate pair satisfies `p ε = π₁ δ'` -/
theorem mutant_orientation : ¬ (((-111 : Int) : Int) % 47 = 0) := by decide

theorem orientation_conj : ((47 : Int) : Oc 3) * (⟨-3, 1⟩ : Oc 3) = (⟨-21, 1⟩ : Oc 3) * cj (det u47 v47) := by decide

end Instance

end ThetaLaws.Ternary.Lattice214

#print axioms ThetaLaws.Ternary.Lattice214.lagrange
#print axioms ThetaLaws.Ternary.Lattice214.orientation
#print axioms ThetaLaws.Ternary.Lattice214.lattice_step
#print axioms ThetaLaws.Ternary.Lattice214.iso_iff_rep
#print axioms ThetaLaws.Ternary.Lattice214.iso47
