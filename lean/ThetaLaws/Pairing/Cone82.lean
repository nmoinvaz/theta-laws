import ThetaLaws.Pairing.Local82

/-!
# The cone points of (82) and their primitivity

`proofs/two-adic-2.md`, Section 10, *The cone points*. Over `K = ℚ(ν)`, `ν² = -2`, with `β = b₀ + b₁σ`, `σ² = ν`, in
row (I) and `β' = b₀ + b₁σ'`, `σ'² = -ν`, in row (II), `b₀, b₁ ∈ ℤ[ν]`:

* the four points of the table lie on their cones (`cone_I_A`, `cone_I_B`, `cone_II_A`, `cone_II_B`);
* the coordinates of the `β`-dependent point, and of its tangent plane, have no common factor `1 - ν` (row I) or
  `1 + ν` (row II) unless `3 ∣ N(λ)` (`prim_I_point`, `prim_I_plane`, `prim_II_point`, `prim_II_plane`).

As `N(λ) = p`, a prime `≡ 1 (mod 8)`, the second gives primitivity at the one odd prime that divides the last
coordinate `ν(1 ∓ ν)` or `νλ(1 + ν)` other than `𝔭`. The written argument reduces `z` mod the prime `1 ± σ` of `L`
over `1 ∓ ν`, where `z ≡ 2β`. Here the same is done in `ℤ[ν]`: `(1 - ν) ∣ a + bν` iff `3 ∣ a + b`, and the point's
first coordinate is `2(b₀ - b₁)` mod `1 - ν`, whose vanishing forces `(1 - ν) ∣ λ`.
-/

namespace ThetaLaws.Pairing

open Zn

@[simp] theorem Zn.one_a : (1 : Zn).a = 1 := rfl
@[simp] theorem Zn.one_b : (1 : Zn).b = 0 := rfl
@[simp] theorem Zn.nu_a : nu.a = 0 := rfl
@[simp] theorem Zn.nu_b : nu.b = 1 := rfl
@[simp] theorem Zn.ofInt_a (n : Int) : (ofInt n).a = n := rfl
@[simp] theorem Zn.ofInt_b (n : Int) : (ofInt n).b = 0 := rfl

/-- `d ∣ x` in `ℤ[ν]` -/
def Dvd (d x : Zn) : Prop := ∃ q, x = d * q

theorem dvd_1mnu (x : Zn) : Dvd (1 - nu) x ↔ 3 ∣ x.a + x.b := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.b, by simp; omega⟩
  · rintro ⟨d, hd⟩
    exact ⟨⟨x.a - 2 * d, d⟩, Zn.ext (by simp; omega) (by simp; omega)⟩

theorem dvd_1pnu (x : Zn) : Dvd (1 + nu) x ↔ 3 ∣ x.b - x.a := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.b, by simp; omega⟩
  · rintro ⟨d, hd⟩
    exact ⟨⟨x.b - d, d⟩, Zn.ext (by simp; omega) (by simp; omega)⟩

/-- `3 = N(1 ∓ ν)` divides `N(x)` where `1 ∓ ν` divides `x` -/
theorem three_dvd_norm {d x : Zn} (hd : norm d = 3) (h : Dvd d x) : 3 ∣ norm x := by
  obtain ⟨q, rfl⟩ := h
  rw [norm_mul, hd]; exact ⟨norm q, rfl⟩

theorem norm_1mnu : norm (1 - nu) = 3 := by decide
theorem norm_1pnu : norm (1 + nu) = 3 := by decide

/-! ## Row (I): `ξ = λ = N(β)`, `L = K(σ)`, `σ² = ν` -/

section RowI

variable (b0 b1 : Zn)

/-- `z₀ + z₁σ = β(1 - σ)` -/
def z0 : Zn := b0 - nu * b1
def z1 : Zn := b1 - b0

/-- the point `(νz₀ - z₁, -(1 - ν)z₁, ν(1 - ν))` of `V = λt²` -/
def ptI : Zn × Zn × Zn := (nu * z0 b0 b1 - z1 b0 b1, -((1 - nu) * z1 b0 b1), nu * (1 - nu))

/-- the point is on its cone -/
theorem cone_I_B : Vq (ptI b0 b1).1 (ptI b0 b1).2.1 = lam 1 b0 b1 * ((ptI b0 b1).2.2 * (ptI b0 b1).2.2) := by
  simp only [ptI, z0, z1, Vq, lam]
  apply Zn.ext <;> simp <;> grind

/-- `(1, x, ν)` is on `xλW = λs²` for `x = ±1` -/
theorem cone_I_A (x : Int) (hx : x = 1 ∨ x = -1) (l : Zn) :
    ofInt x * l * Wq 1 (ofInt x) = l * (nu * nu) := by
  simp only [Wq]
  rcases hx with rfl | rfl <;> apply Zn.ext <;> simp <;> grind

/-- the first coordinate is `2(b₀ - b₁)` mod `1 - ν`: `z ≡ 2β` mod `1 + σ` -/
theorem ptI_mod : nu * z0 b0 b1 - z1 b0 b1 = ofInt 2 * (b0 - b1) + (1 - nu) * (b1 - z0 b0 b1) := by
  simp only [z0, z1]
  apply Zn.ext <;> simp <;> grind

theorem dvd_lam_I (h : Dvd (1 - nu) (b0 - b1)) : Dvd (1 - nu) (lam 1 b0 b1) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q * (b0 + b1) + b1 * b1, ?_⟩
  have e : lam 1 b0 b1 = (b0 - b1) * (b0 + b1) + (1 - nu) * (b1 * b1) := by
    simp only [lam]; apply Zn.ext <;> simp <;> grind
  rw [e, hq]
  apply Zn.ext <;> simp <;> grind

/-- **the point is primitive at `1 - ν`** unless `3 ∣ N(λ)` -/
theorem prim_I_point (h : ¬ 3 ∣ norm (lam 1 b0 b1)) : ¬ Dvd (1 - nu) (nu * z0 b0 b1 - z1 b0 b1) := by
  intro hd
  apply h
  apply three_dvd_norm norm_1mnu
  apply dvd_lam_I
  rw [dvd_1mnu] at hd ⊢
  simp only [z0, z1] at hd
  simp at hd ⊢
  omega

/-- the coefficients of the tangent plane at the point, halved: `(ν(1 - ν)z₀, -ν(z₀ + 2z₁), -λν(1 - ν))` -/
theorem plane_I_coeffs :
    let p := ptI b0 b1
    ((1 - nu) * p.1 - p.2.1, -((1 - nu) * p.2.1 + p.1)) =
      (nu * ((1 - nu) * z0 b0 b1), -(nu * (z0 b0 b1 + ofInt 2 * z1 b0 b1))) := by
  simp only [ptI, z0, z1]
  congr 1 <;> apply Zn.ext <;> simp <;> grind

/-- **the plane is primitive at `1 - ν`** unless `3 ∣ N(λ)`: `1 - ν` divides the first two coefficients only where it
divides `z₀ + 2z₁ ≡ b₁ - b₀` -/
theorem prim_I_plane (h : ¬ 3 ∣ norm (lam 1 b0 b1)) : ¬ Dvd (1 - nu) (z0 b0 b1 + ofInt 2 * z1 b0 b1) := by
  intro hd
  apply h
  apply three_dvd_norm norm_1mnu
  apply dvd_lam_I
  rw [dvd_1mnu] at hd ⊢
  simp only [z0, z1] at hd
  simp at hd ⊢
  omega

end RowI

/-! ## Row (II): `ξ = 1`, `λ = N(β')`, `L' = K(σ')`, `σ'² = -ν` -/

section RowII

variable (x : Int) (b0 b1 : Zn)

/-- the point `(νw₀ - w₁, -(1 + ν)w₁, νλ(1 + ν))` of `DW = s²`, `D = xλ`, with `w = wOf x b₀ b₁` -/
def ptII : Zn × Zn × Zn :=
  let w := wOf x b0 b1
  (nu * w.1 - w.2, -((1 + nu) * w.2), nu * lam (-1) b0 b1 * (1 + nu))

/-- the point is on its cone -/
theorem cone_II_A (hx : x = 1 ∨ x = -1) :
    ofInt x * lam (-1) b0 b1 * Wq (ptII x b0 b1).1 (ptII x b0 b1).2.1 =
      (ptII x b0 b1).2.2 * (ptII x b0 b1).2.2 := by
  rcases hx with rfl | rfl <;>
  · simp only [ptII, wOf, lam, Wq]
    apply Zn.ext <;> simp <;> grind

/-- `(1, 1, ν)` is on `V = t²` -/
theorem cone_II_B : Vq 1 1 = nu * nu := by decide

theorem dvd_lam_II (h : Dvd (1 + nu) (b0 + b1)) : Dvd (1 + nu) (lam (-1) b0 b1) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q * (b0 - b1) + b1 * b1, ?_⟩
  have e : lam (-1) b0 b1 = (b0 + b1) * (b0 - b1) + (1 + nu) * (b1 * b1) := by
    simp only [lam]; apply Zn.ext <;> simp <;> grind
  rw [e, hq]
  apply Zn.ext <;> simp <;> grind

/-- **the point is primitive at `1 + ν`** unless `3 ∣ N(λ)` -/
theorem prim_II_point (hx : x = 1 ∨ x = -1) (h : ¬ 3 ∣ norm (lam (-1) b0 b1)) :
    ¬ Dvd (1 + nu) (nu * (wOf x b0 b1).1 - (wOf x b0 b1).2) := by
  intro hd
  apply h
  apply three_dvd_norm norm_1pnu
  apply dvd_lam_II
  rw [dvd_1pnu] at hd ⊢
  rcases hx with rfl | rfl <;>
  · simp only [wOf] at hd
    simp at hd ⊢
    omega

/-- the coefficients of the tangent plane at the point, over `D`: `(ν(1 + ν)w₀, ν(2w₁ - w₀), -νλ(1 + ν))` -/
theorem plane_II_coeffs :
    let p := ptII x b0 b1
    ((1 + nu) * p.1 - p.2.1, -((1 + nu) * p.2.1 + p.1)) =
      (nu * ((1 + nu) * (wOf x b0 b1).1), nu * (ofInt 2 * (wOf x b0 b1).2 - (wOf x b0 b1).1)) := by
  simp only [ptII]
  congr 1 <;> apply Zn.ext <;> simp <;> grind

/-- **the plane is primitive at `1 + ν`** unless `3 ∣ N(λ)` -/
theorem prim_II_plane (hx : x = 1 ∨ x = -1) (h : ¬ 3 ∣ norm (lam (-1) b0 b1)) :
    ¬ Dvd (1 + nu) (ofInt 2 * (wOf x b0 b1).2 - (wOf x b0 b1).1) := by
  intro hd
  apply h
  apply three_dvd_norm norm_1pnu
  apply dvd_lam_II
  rw [dvd_1pnu] at hd ⊢
  rcases hx with rfl | rfl <;>
  · simp only [wOf] at hd
    simp at hd ⊢
    omega

end RowII

end ThetaLaws.Pairing
