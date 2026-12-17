import ThetaLaws.Pairing.Cone82

/-!
# The cone points of (82) are primitive away from 2 and `𝔭`

`proofs/two-adic-2.md`, Section 10, *The cone points*: "A common odd prime of the coordinates other than `𝔭` would be
`1 − ν` in the first row, and `1 + ν` in the second. … So the points are primitive away from 2 and `𝔭`, and so are
the planes." Here a prime of `ℤ[ν]` is a prime element `π` (`IsPrimeZn`), odd when `N(π)` is. Such a `π` dividing the
last coordinate `ν(1 − ν)` or `νλ(1 + ν)` of the point divides `λ` or is an associate of `1 ∓ ν`, so `Cone82.lean`'s
`prim_I_point`, `prim_II_point` finish the argument. The planes are the tangent planes at the points, halved; their
last coefficients `−λν(1 − ν)` and `−νλ(1 + ν)` play the same part, with `prim_I_plane`, `prim_II_plane`.
-/

namespace ThetaLaws.Pairing

open Zn

/-- `π` is a prime element of `ℤ[ν]` -/
def IsPrimeZn (p : Zn) : Prop := norm p ≠ 1 ∧ ∀ x y, Dvd p (x * y) → Dvd p x ∨ Dvd p y

/-- the conjugate `a − bν` -/
def conj (x : Zn) : Zn := ⟨x.a, -x.b⟩

theorem mul_conj (x : Zn) : x * conj x = ofInt (norm x) := by
  apply Zn.ext <;> simp [conj, norm, ofInt] <;> grind

theorem norm_nonneg (x : Zn) : 0 ≤ norm x := by
  unfold norm
  have h1 : 0 ≤ x.a * x.a := by rw [← Int.natAbs_mul_self]; exact Int.natCast_nonneg _
  have h2 : 0 ≤ x.b * x.b := by rw [← Int.natAbs_mul_self]; exact Int.natCast_nonneg _
  omega

theorem dvd_trans' {p q x : Zn} (h1 : Dvd p q) (h2 : Dvd q x) : Dvd p x := by
  obtain ⟨r, rfl⟩ := h1; obtain ⟨s, rfl⟩ := h2
  exact ⟨r * s, by apply Zn.ext <;> simp <;> grind⟩

theorem dvd_neg' {p x : Zn} (h : Dvd p (-x)) : Dvd p x := by
  obtain ⟨r, hr⟩ := h
  have ha := congrArg Zn.a hr
  have hb := congrArg Zn.b hr
  simp at ha hb
  exact ⟨-r, Zn.ext (by simp; grind) (by simp; grind)⟩

/-- the norm of a divisor divides the norm -/
theorem norm_dvd {p x : Zn} (h : Dvd p x) : norm p ∣ norm x := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨norm q, norm_mul p q⟩

/-- an odd prime does not divide `ν` -/
theorem not_dvd_nu {p : Zn} (hp : norm p ≠ 1) (ho : norm p % 2 = 1) : ¬ Dvd p nu := by
  intro h
  have hd := norm_dvd h
  have h2 : norm nu = 2 := by decide
  rw [h2] at hd
  have hle := Int.le_of_dvd (by decide) hd
  have h0 := norm_nonneg p
  omega

/-- nor a unit `±1` -/
theorem not_dvd_pm1 {p : Zn} (hp : norm p ≠ 1) {x : Int} (hx : x = 1 ∨ x = -1) : ¬ Dvd p (ofInt x) := by
  intro h
  have hd := norm_dvd h
  have h1 : norm (ofInt x) = 1 := by rcases hx with rfl | rfl <;> decide
  rw [h1] at hd
  have hle := Int.le_of_dvd (by decide) hd
  have h0 := norm_nonneg p
  have : norm p ≠ 0 := by intro e; rw [e, Int.zero_dvd] at hd; exact absurd hd (by decide)
  omega

/-- a prime dividing an element of norm 3 is its associate, so the element divides what the prime divides -/
theorem dvd_of_dvd_norm3 {p d x : Zn} (hp : norm p ≠ 1) (hd : norm d = 3) (h : Dvd p d) (hx : Dvd p x) : Dvd d x := by
  obtain ⟨q, hq⟩ := h
  have hn : norm d = norm p * norm q := by rw [hq, norm_mul]
  rw [hd] at hn
  have h0 := norm_nonneg p
  have h0' := norm_nonneg q
  have hdv : norm p ∣ 3 := ⟨norm q, hn⟩
  have hle := Int.le_of_dvd (by decide) hdv
  have h3 : norm p = 3 := by
    have : norm p = 0 ∨ norm p = 2 ∨ norm p = 3 := by omega
    rcases this with e | e | e
    · rw [e] at hn; omega
    · rw [e] at hdv; exact absurd hdv (by decide)
    · exact e
  have hq1 : norm q = 1 := by rw [h3] at hn; omega
  -- `p = d · conj q`, as `q · conj q = 1`
  have e : p = d * conj q := by
    rw [hq]
    have hc := mul_conj q
    rw [hq1] at hc
    apply Zn.ext
    · have := congrArg Zn.a hc; have := congrArg Zn.b hc; simp [ofInt, conj] at *; grind
    · have := congrArg Zn.a hc; have := congrArg Zn.b hc; simp [ofInt, conj] at *; grind
  exact dvd_trans' ⟨conj q, e⟩ hx

/-! ## Row (I) -/

section RowI

variable (b0 b1 : Zn)

/-- **The point of row (I) is primitive at every odd prime** unless `3 ∣ N(λ)` -/
theorem primI_point_odd {p : Zn} (hp : IsPrimeZn p) (ho : norm p % 2 = 1) (h3 : ¬ 3 ∣ norm (lam 1 b0 b1)) :
    ¬ (Dvd p (ptI b0 b1).1 ∧ Dvd p (ptI b0 b1).2.1 ∧ Dvd p (ptI b0 b1).2.2) := by
  rintro ⟨h1, -, hl⟩
  simp only [ptI] at h1 hl
  rcases hp.2 _ _ hl with h | h
  · exact not_dvd_nu hp.1 ho h
  · exact prim_I_point b0 b1 h3 (dvd_of_dvd_norm3 hp.1 norm_1mnu h h1)

/-- the tangent plane at the point of row (I) on `V = λt²`, halved -/
def planeI : Zn × Zn × Zn :=
  let p := ptI b0 b1
  ((1 - nu) * p.1 - p.2.1, -((1 - nu) * p.2.1 + p.1), -(lam 1 b0 b1 * p.2.2))

/-- **its plane is primitive at every odd prime but `𝔭`** unless `3 ∣ N(λ)` -/
theorem primI_plane_odd {p : Zn} (hp : IsPrimeZn p) (ho : norm p % 2 = 1) (hl : ¬ Dvd p (lam 1 b0 b1))
    (h3 : ¬ 3 ∣ norm (lam 1 b0 b1)) :
    ¬ (Dvd p (planeI b0 b1).1 ∧ Dvd p (planeI b0 b1).2.1 ∧ Dvd p (planeI b0 b1).2.2) := by
  rintro ⟨-, h2, h3'⟩
  have e := (Prod.mk.inj (plane_I_coeffs b0 b1)).2
  simp only [planeI] at h2 h3'
  rw [e] at h2
  have h3'' := dvd_neg' h3'
  simp only [ptI] at h3''
  rcases hp.2 _ _ h3'' with h | h
  · exact hl h
  rcases hp.2 _ _ h with h | h
  · exact not_dvd_nu hp.1 ho h
  rcases hp.2 _ _ (dvd_neg' h2) with h' | h'
  · exact not_dvd_nu hp.1 ho h'
  · exact prim_I_plane b0 b1 h3 (dvd_of_dvd_norm3 hp.1 norm_1mnu h h')

end RowI

/-! ## Row (II) -/

section RowII

variable (x : Int) (b0 b1 : Zn)

/-- **The point of row (II) is primitive at every odd prime but `𝔭`** unless `3 ∣ N(λ)` -/
theorem primII_point_odd (hx : x = 1 ∨ x = -1) {p : Zn} (hp : IsPrimeZn p) (ho : norm p % 2 = 1)
    (hl : ¬ Dvd p (lam (-1) b0 b1)) (h3 : ¬ 3 ∣ norm (lam (-1) b0 b1)) :
    ¬ (Dvd p (ptII x b0 b1).1 ∧ Dvd p (ptII x b0 b1).2.1 ∧ Dvd p (ptII x b0 b1).2.2) := by
  rintro ⟨h1, -, hl'⟩
  simp only [ptII] at h1 hl'
  rcases hp.2 _ _ hl' with h | h
  · rcases hp.2 _ _ h with h | h
    · exact not_dvd_nu hp.1 ho h
    · exact hl h
  · exact prim_II_point x b0 b1 hx h3 (dvd_of_dvd_norm3 hp.1 norm_1pnu h h1)

/-- the tangent plane at the point of row (II) on `DW = s²`, `D = xλ`, halved -/
def planeII : Zn × Zn × Zn :=
  let p := ptII x b0 b1
  let D := ofInt x * lam (-1) b0 b1
  (D * ((1 + nu) * p.1 - p.2.1), D * -((1 + nu) * p.2.1 + p.1), -p.2.2)

/-- **its plane is primitive at every odd prime but `𝔭`** unless `3 ∣ N(λ)` -/
theorem primII_plane_odd (hx : x = 1 ∨ x = -1) {p : Zn} (hp : IsPrimeZn p) (ho : norm p % 2 = 1)
    (hl : ¬ Dvd p (lam (-1) b0 b1)) (h3 : ¬ 3 ∣ norm (lam (-1) b0 b1)) :
    ¬ (Dvd p (planeII x b0 b1).1 ∧ Dvd p (planeII x b0 b1).2.1 ∧ Dvd p (planeII x b0 b1).2.2) := by
  rintro ⟨-, h2, h3'⟩
  have e := (Prod.mk.inj (plane_II_coeffs x b0 b1)).2
  simp only [planeII] at h2 h3'
  rw [e] at h2
  have h3'' := dvd_neg' h3'
  simp only [ptII] at h3''
  have h1nu : Dvd p (1 + nu) := by
    rcases hp.2 _ _ h3'' with h | h
    · rcases hp.2 _ _ h with h | h
      · exact absurd h (not_dvd_nu hp.1 ho)
      · exact absurd h hl
    · exact h
  rcases hp.2 _ _ h2 with h | h
  · rcases hp.2 _ _ h with h | h
    · exact not_dvd_pm1 hp.1 hx h
    · exact hl h
  rcases hp.2 _ _ h with h' | h'
  · exact not_dvd_nu hp.1 ho h'
  · exact prim_II_plane x b0 b1 hx h3 (dvd_of_dvd_norm3 hp.1 norm_1pnu h1nu h')

end RowII

/-! ## Good reduction of `C₂` at the odd places: the finite part -/

/-- the discriminant `b² − 4ac` of `al² + blm + cm²` -/
def disc2 (a b c : Zn) : Zn := b * b - ofInt 4 * (a * c)

/-- the resultant of `a₁l² + b₁lm + c₁m²` and `a₂l² + b₂lm + c₂m²` -/
def res2 (a1 b1 c1 a2 b2 c2 : Zn) : Zn :=
  (a1 * c2 - a2 * c1) * (a1 * c2 - a2 * c1) - (a1 * b2 - a2 * b1) * (b1 * c2 - b2 * c1)

/-- *Only ν counts*: "the discriminants of `V, W` and their resultant are powers of 2". `V = (1 − ν)(l² − m²) − 2lm`
and `W = (1 + ν)(l² − m²) − 2lm` have discriminants `−8ν = ν⁷` and `8ν = −ν⁷`, and resultant `32 = −ν¹⁰`. That
`C₂` then has good reduction at the odd places is inside `FisherFormula`. -/
theorem disc_res_VW :
    disc2 (1 - nu) (ofInt (-2)) (-(1 - nu)) = pw 7 ∧ disc2 (1 + nu) (ofInt (-2)) (-(1 + nu)) = -pw 7 ∧
      res2 (1 - nu) (ofInt (-2)) (-(1 - nu)) (1 + nu) (ofInt (-2)) (-(1 + nu)) = -pw 10 := by
  decide

end ThetaLaws.Pairing
