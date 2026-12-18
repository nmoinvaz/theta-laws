import ThetaLaws.Congruent.Law8
import ThetaLaws.Congruent.Symbols

/-!
# Laws (9) and (10): the phases and the third lines

`proofs/congruent-hexagonal.md`, "## The phases in (9) and (10)" and "## The third lines of (9) and (10)". `q` is a
prime of `ℤ[ω]` of norm `p ≡ 1 (mod 12)` and `W = B + √-3 = λ q̄²`, with `λ = 2ν` at `τ` and `λ = 2ν + q²` at
`τ + ½` (law (8)).

* The phases: `M = (p²e, -mf - Be; 4p²f, p²e)`, `m p² = B² + 3`, `p²e² + 4Bef + 4mf² = 1`, has determinant `p²` and
  maps `w = W/(2p²)` to `-w̄`; `z = 4p²fw + p²e = q̄² u` with `u` a unit; `z ≡ 4f√-3 (mod q)`, every unit is a
  square mod `q`, so `(f/p) = (√-3/q)₂ ≡ (-3)^{(p-1)/4}` and `(2f/p) ≡ (-12)^{(p-1)/4} (mod p)`.
* The third lines: `(2/q)₃ = q/q*`, `e³ = (2/p)` and `e² = (2/q)₃` for `e = (2/𝔓)₁₂²`, so `e q/q* = (2/p)` and
  `e (-√-3/q)₂ q/q* ≡ (-12)^{(p-1)/4} (mod p)`; and `(2/q)₃² q/q* = 1`, `(-2/p)(2/p) = 1`.
-/

namespace ThetaLaws.Congruent

namespace GW

instance : Add GW := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Sub GW := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩

@[simp] theorem add_a (x y : GW) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : GW) : (x + y).b = x.b + y.b := rfl
@[simp] theorem sub_a (x y : GW) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : GW) : (x - y).b = x.b - y.b := rfl

/-- `N(a + bω) = a² - ab + b²` -/
def norm (x : GW) : Int := x.a * x.a - x.a * x.b + x.b * x.b

theorem norm_mul (x y : GW) : (x * y).norm = x.norm * y.norm := by simp only [norm, mul_a, mul_b]; grind

theorem norm_conj (x : GW) : (conj x).norm = x.norm := by simp only [norm, conj]; grind

theorem conj_mul (x y : GW) : conj (x * y) = conj x * conj y := by
  apply ext' <;> simp only [conj, mul_a, mul_b] <;> grind

theorem conj_mul_self (x : GW) : conj x * x = ofInt x.norm := by
  apply ext' <;> simp only [conj, ofInt, norm, mul_a, mul_b] <;> grind

/-- `4N = (2a - b)² + 3b²` -/
theorem norm_four (x : GW) : 4 * x.norm = (2 * x.a - x.b) * (2 * x.a - x.b) + 3 * (x.b * x.b) := by
  simp only [norm]; grind

theorem norm_nonneg (x : GW) : 0 ≤ x.norm := by
  have h1 := sq_natAbs (2 * x.a - x.b); have h2 := sq_natAbs x.b
  have := norm_four x
  rw [← h1, ← h2] at this; omega

/-- the six units `±1, ±ω, ±ω²` are the elements of norm 1 -/
theorem norm_one {x : GW} (h : x.norm = 1) :
    x = ⟨1, 0⟩ ∨ x = ⟨-1, 0⟩ ∨ x = ⟨0, 1⟩ ∨ x = ⟨0, -1⟩ ∨ x = ⟨1, 1⟩ ∨ x = ⟨-1, -1⟩ := by
  have h4 := norm_four x
  have h1 := sq_natAbs (2 * x.a - x.b); have h2 := sq_natAbs x.b
  rw [h, ← h1, ← h2] at h4
  have hs : (2 * x.a - x.b).natAbs * (2 * x.a - x.b).natAbs + 3 * (x.b.natAbs * x.b.natAbs) = 4 := by omega
  have hb : x.b.natAbs ≤ 1 := by
    by_cases h3 : 2 ≤ x.b.natAbs
    · have := Nat.mul_le_mul h3 h3; omega
    · omega
  have ha : (2 * x.a - x.b).natAbs ≤ 2 := by
    by_cases h3 : 3 ≤ (2 * x.a - x.b).natAbs
    · have := Nat.mul_le_mul h3 h3; omega
    · omega
  obtain ⟨a, b⟩ := x
  simp only at ha hb h ⊢
  have hb' : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  have ha' : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  rcases hb' with hb' | hb' | hb' <;> rcases ha' with ha' | ha' | ha' <;> subst ha' hb' <;>
    simp only [norm] at h <;> simp_all

/-- `x` and `y` are coprime: `x u + y v = 1` -/
def Coprime (x y : GW) : Prop := ∃ u v : GW, x * u + y * v = ofInt 1

/-- `√-3 = 1 + 2ω` -/
def sqrt3 : GW := ⟨1, 2⟩

end GW

open GW in
/-- **The quadratic symbol `(α/q)₂` of `ℤ[ω]`** at a prime `q` of norm `p ≡ 1 (mod 4)` (Ireland and Rosen, Ch. 9,
§3 and §8): multiplicative, periodic mod `q`, `(a/q)₂ = (a/p)` for rational `a` since `ℤ[ω]/q ≅ ℤ/p`, and Euler's
criterion `(α/q)₂ ≡ α^{(p-1)/2} (mod q)`, read where `α² = k` is rational: then `(α/q)₂ ≡ k^{(p-1)/4} (mod p)`. -/
structure WSym (S : Jacobi) (q : GW) where
  χ : GW → Int
  norm4 : q.norm % 4 = 1
  mul : ∀ α β, χ (α * β) = χ α * χ β
  period : ∀ α γ, χ (α + q * γ) = χ α
  rat : ∀ a : Int, χ (ofInt a) = S.J a q.norm.natAbs
  euler_sq : ∀ (α : GW) (k : Int), α * α = ofInt k → q.norm ∣ χ α - k ^ ((q.norm.natAbs - 1) / 4)

namespace WSym

open GW

variable {S : Jacobi} {q : GW}

theorem odd (W : WSym S q) : q.norm.natAbs % 2 = 1 := by have := W.norm4; omega

theorem one (W : WSym S q) : W.χ (ofInt 1) = 1 := by rw [W.rat]; exact S.one W.odd

theorem congr (W : WSym S q) {α β γ : GW} (h : α = β + q * γ) : W.χ α = W.χ β := by rw [h, W.period]

theorem neg_one (W : WSym S q) : W.χ ⟨-1, 0⟩ = 1 := by
  have := W.norm4; have := q.norm_nonneg
  rw [show (⟨-1, 0⟩ : GW) = ofInt (-1) from rfl, W.rat, S.neg_one _ W.odd]
  simp only [show q.norm.natAbs % 4 = 1 by omega, ↓reduceIte]

/-- `ω = (ω²)²`, so `(ω/q)₂ = 1` -/
theorem omega (W : WSym S q) : W.χ ⟨0, 1⟩ = 1 := by
  have h1 : W.χ ⟨-1, -1⟩ * W.χ ⟨0, 1⟩ = 1 := by
    rw [← W.mul, show (⟨-1, -1⟩ : GW) * ⟨0, 1⟩ = ofInt 1 by decide, W.one]
  have h2 : W.χ ⟨0, 1⟩ = W.χ ⟨-1, -1⟩ * W.χ ⟨-1, -1⟩ := by
    rw [← W.mul, show (⟨-1, -1⟩ : GW) * ⟨-1, -1⟩ = ⟨0, 1⟩ by decide]
  rcases int_unit h1 with h | h <;> rw [h] at h2 <;> omega

/-- every unit is a square mod `q`: `(u/q)₂ = 1` for `N(u) = 1` -/
theorem unit (W : WSym S q) {u : GW} (h : u.norm = 1) : W.χ u = 1 := by
  have hw := W.omega; have hm := W.neg_one
  rcases norm_one h with h | h | h | h | h | h <;> subst h
  · exact W.one
  · exact hm
  · exact hw
  · rw [show (⟨0, -1⟩ : GW) = ⟨-1, 0⟩ * ⟨0, 1⟩ by decide, W.mul, hw, hm]; rfl
  · rw [show (⟨1, 1⟩ : GW) = ⟨-1, 0⟩ * (⟨0, 1⟩ * ⟨0, 1⟩) by decide, W.mul, W.mul, hw, hm]; rfl
  · rw [show (⟨-1, -1⟩ : GW) = ⟨0, 1⟩ * ⟨0, 1⟩ by decide, W.mul, hw]; rfl

/-- a unit mod `q` has symbol `±1`, and its square has symbol 1 -/
theorem sq (W : WSym S q) {α : GW} (h : GW.Coprime α q) : W.χ (α * α) = 1 := by
  obtain ⟨u, v, huv⟩ := h
  have ha := congrArg GW.a huv; have hb := congrArg GW.b huv
  simp only [mul_a, mul_b, add_a, add_b, ofInt] at ha hb
  have h1 : W.χ α * W.χ u = 1 := by
    rw [← W.mul, ← W.one]
    exact W.congr (γ := ofInt (-1) * v) (by
      apply ext' <;> simp only [mul_a, mul_b, add_a, add_b, ofInt] <;> grind)
  rw [W.mul]
  rcases int_unit h1 with h | h <;> rw [h] <;> decide

end WSym

open GW

theorem GW.conj_conj (x : GW) : conj (conj x) = x := by apply ext' <;> simp only [conj] <;> omega

/-- `W̄ = λ̄ q²`, the conjugate of `W = B + √-3 = λ q̄²` -/
theorem w_conj {q lam : GW} {B : Int} (hW : (⟨B + 1, 2⟩ : GW) = lam * (conj q * conj q)) :
    (⟨B - 1, -2⟩ : GW) = conj lam * (q * q) := by
  have h := congrArg conj hW
  rw [conj_mul, conj_mul, conj_conj] at h
  rw [← h]; apply ext' <;> simp only [conj] <;> omega

/-- **`q̄` is prime to `q`**: `1 = p - 12k = q̄ q + 2k √-3 (W - W̄)`, as `W - W̄ = 2√-3` and `√-3 · 2√-3 = -6` -/
theorem conj_coprime_w {q lam : GW} {B k : Int} (hW : (⟨B + 1, 2⟩ : GW) = lam * (conj q * conj q))
    (hp : q.norm = 12 * k + 1) : GW.Coprime (conj q) q := by
  refine ⟨q + ofInt (2 * k) * sqrt3 * lam * conj q, ofInt (-(2 * k)) * sqrt3 * conj lam * q, ?_⟩
  have e1 : conj q * (q + ofInt (2 * k) * sqrt3 * lam * conj q) + q * (ofInt (-(2 * k)) * sqrt3 * conj lam * q) =
      conj q * q + ofInt (2 * k) * sqrt3 * (lam * (conj q * conj q)) -
        ofInt (2 * k) * sqrt3 * (conj lam * (q * q)) := by
    apply ext' <;> simp only [conj, ofInt, sqrt3, mul_a, mul_b, add_a, add_b, sub_a, sub_b] <;> grind
  rw [e1, ← hW, ← w_conj hW, conj_mul_self, hp]
  apply ext' <;> simp only [ofInt, sqrt3, mul_a, mul_b, add_a, add_b, sub_a, sub_b] <;> grind

/-- **The phases of (9) and (10): `M`.** With `m p² = B² + 3` and `p²e² + 4Bef + 4mf² = 1`: `det M = p²`;
`p²e W - 2p²(mf + Be) = -W̄ (2fW + p²e)`, which is `M w = -w̄`; and `z = p²e + 2fW = q̄² u` with
`u = e q² + 2fλ` a unit. -/
theorem phase_M {q lam : GW} {B e f m p : Int} (hW : (⟨B + 1, 2⟩ : GW) = lam * (conj q * conj q))
    (hp : q.norm = p) (hp0 : p ≠ 0) (hm : m * (p * p) = B * B + 3)
    (hform : p * p * e * e + 4 * B * e * f + 4 * m * (f * f) = 1) :
    (p * p * e) * (p * p * e) - (-(m * f + B * e)) * (4 * (p * p) * f) = p * p ∧
      ofInt (p * p * e) * ⟨B + 1, 2⟩ - ofInt (2 * (p * p) * (m * f + B * e)) =
        ofInt (-1) * (conj ⟨B + 1, 2⟩ * (ofInt (2 * f) * ⟨B + 1, 2⟩ + ofInt (p * p * e))) ∧
      (ofInt e * (q * q) + ofInt (2 * f) * lam).norm = 1 ∧
      ofInt (p * p * e) + ofInt (2 * f) * ⟨B + 1, 2⟩ = conj q * conj q * (ofInt e * (q * q) + ofInt (2 * f) * lam) := by
  have hdet := congrArg (fun t => p * p * t) hform
  have hm2 := congrArg (fun t => 2 * f * t) hm
  have hm4 := congrArg (fun t => 4 * (f * f) * t) hm
  have hz : ofInt (p * p * e) + ofInt (2 * f) * ⟨B + 1, 2⟩ =
      conj q * conj q * (ofInt e * (q * q) + ofInt (2 * f) * lam) := by
    have e1 : conj q * conj q * (ofInt e * (q * q) + ofInt (2 * f) * lam) =
        ofInt e * (conj q * q * (conj q * q)) + ofInt (2 * f) * (lam * (conj q * conj q)) := by
      apply ext' <;> simp only [conj, ofInt, mul_a, mul_b, add_a, add_b] <;> grind
    rw [e1, ← hW, conj_mul_self, hp]
    apply ext' <;> simp only [ofInt, mul_a, mul_b, add_a, add_b] <;> grind
  refine ⟨by grind, ?_, ?_, hz⟩
  · apply ext' <;> simp only [conj, ofInt, mul_a, mul_b, add_a, add_b, sub_a, sub_b] <;> grind
  · have hnz : (ofInt (p * p * e) + ofInt (2 * f) * (⟨B + 1, 2⟩ : GW)).norm = p * p := by
      simp only [norm, ofInt, mul_a, mul_b, add_a, add_b]; grind
    rw [hz, norm_mul, norm_mul, norm_conj, hp] at hnz
    have hpp : p * p ≠ 0 := by
      intro h0; rcases Int.mul_eq_zero.mp h0 with h | h <;> exact hp0 h
    exact Int.eq_of_mul_eq_mul_left hpp (by rw [Int.mul_one]; exact hnz)

/-- **The phases of (9) and (10): the symbols.** `z ≡ 4f√-3 (mod q)` and `z = q̄² u`, so
`(f/p) (√-3/q)₂ = 1`; Euler's criterion gives `(f/p) ≡ (-3)^{(p-1)/4}` and `(2f/p) ≡ (-12)^{(p-1)/4} (mod p)`. -/
theorem phase_f (S : Jacobi) {q lam : GW} (Wq : WSym S q) {B e f m k : Int}
    (hW : (⟨B + 1, 2⟩ : GW) = lam * (conj q * conj q)) (hp : q.norm = 12 * k + 1)
    (hm : m * (q.norm * q.norm) = B * B + 3)
    (hform : q.norm * q.norm * e * e + 4 * B * e * f + 4 * m * (f * f) = 1) :
    S.J f q.norm.natAbs = Wq.χ sqrt3 ∧ q.norm ∣ S.J f q.norm.natAbs - (-3) ^ ((q.norm.natAbs - 1) / 4) ∧
      q.norm ∣ S.J (2 * f) q.norm.natAbs - (-12) ^ ((q.norm.natAbs - 1) / 4) := by
  have hk0 : 0 ≤ k := by have := q.norm_nonneg; omega
  have ⟨_, _, hu, hz⟩ := phase_M hW rfl (by omega) hm hform
  have hcop := conj_coprime_w hW hp
  have hodd := Wq.odd
  -- `χ(z) = 1`
  have h1 : Wq.χ (ofInt (q.norm * q.norm * e) + ofInt (2 * f) * ⟨B + 1, 2⟩) = 1 := by
    rw [hz, Wq.mul, Wq.sq hcop, Wq.unit hu, Int.mul_one]
  -- `z = 4f√-3 + q (e q q̄² + 2f λ̄ q)`
  have h2 : Wq.χ (ofInt (q.norm * q.norm * e) + ofInt (2 * f) * ⟨B + 1, 2⟩) =
      Wq.χ (ofInt 4 * ofInt f * sqrt3) := by
    apply Wq.congr (γ := ofInt e * (q * conj q * conj q) + ofInt (2 * f) * (conj lam * q))
    have e1 : ofInt 4 * ofInt f * sqrt3 + q * (ofInt e * (q * conj q * conj q) + ofInt (2 * f) * (conj lam * q)) =
        ofInt 4 * ofInt f * sqrt3 + (ofInt e * (conj q * q * (conj q * q)) + ofInt (2 * f) * (conj lam * (q * q))) := by
      apply ext' <;> simp only [conj, ofInt, sqrt3, mul_a, mul_b, add_a, add_b] <;> grind
    rw [e1, ← w_conj hW, conj_mul_self]
    apply ext' <;> simp only [ofInt, sqrt3, mul_a, mul_b, add_a, add_b] <;> grind
  rw [h1, Wq.mul, Wq.mul, Wq.rat, Wq.rat] at h2
  have h4 : S.J 4 q.norm.natAbs = 1 := by
    rw [show (4 : Int) = 2 * 2 from rfl]
    exact S.sq hodd (show Nat.Coprime 2 q.norm.natAbs by rw [Nat.Coprime, Nat.gcd_rec, hodd]; rfl)
  rw [h4, Int.one_mul] at h2
  have hf : S.J f q.norm.natAbs = Wq.χ sqrt3 := by
    rcases int_unit h2.symm with h | h <;> rw [h] at h2 <;> omega
  have hE3 := Wq.euler_sq sqrt3 (-3) (by decide)
  have hE2 := Wq.euler_sq (ofInt 2) 4 (by decide)
  rw [Wq.rat] at hE2
  refine ⟨hf, by rw [hf]; exact hE3, ?_⟩
  rw [S.mul _ _ _ hodd, show (-12 : Int) = 4 * (-3) from rfl, Int.mul_pow, hf]
  obtain ⟨t1, ht1⟩ := hE3; obtain ⟨t2, ht2⟩ := hE2
  generalize S.J 2 q.norm.natAbs = j2 at ht2 ⊢
  generalize Wq.χ sqrt3 = c at ht1 ⊢
  generalize (-3 : Int) ^ ((q.norm.natAbs - 1) / 4) = x3 at ht1 ⊢
  generalize (4 : Int) ^ ((q.norm.natAbs - 1) / 4) = x4 at ht2 ⊢
  have e2 : j2 = x4 + q.norm * t2 := by omega
  have e3 : c = x3 + q.norm * t1 := by omega
  subst e2 e3
  exact ⟨x4 * t1 + x3 * t2 + q.norm * (t1 * t2), by grind⟩

/-- the cube roots of unity `1, ω, ω²` -/
def GW.IsCube (u : GW) : Prop := u = ⟨1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨-1, -1⟩

/-- an element of norm `1 ≤ N ≤ 4` is not divisible by `q` of norm above 4 -/
theorem not_dvd_small {q x γ : GW} (h : x = q * γ) (hp : 4 < q.norm) (hx : 0 < x.norm) (hx4 : x.norm ≤ 4) :
    False := by
  have hn := congrArg GW.norm h
  rw [norm_mul] at hn
  have hg := γ.norm_nonneg
  by_cases h0 : γ.norm = 0
  · rw [h0, Int.mul_zero] at hn; omega
  · have : q.norm * 1 ≤ q.norm * γ.norm := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- **`(2/q)₃ = q/q*`.** `c = (2/q)₃` is a cube root of unity `≡ q (mod 2)`, by cubic reciprocity; `q = u q*` with
`u` a cube root of unity and `q* ≡ 1 (mod 2)`. Distinct cube roots of unity differ mod 2, so `c = u`. -/
theorem cubic_two {q qs c u : GW} (hc : c.IsCube) (hu : u.IsCube) (hq : q = u * qs)
    (hqs : qs.a % 2 = 1 ∧ qs.b % 2 = 0) (hc2 : (c - q).a % 2 = 0 ∧ (c - q).b % 2 = 0) : c = u := by
  subst hq
  obtain ⟨sa, sb⟩ := qs
  simp only at hqs
  rcases hc with h | h | h <;> rcases hu with h' | h' | h' <;> subst h h' <;>
    simp only [sub_a, sub_b, mul_a, mul_b] at hc2 <;> first | rfl | omega

/-- **`e³ = (2/p)` and `e² = (2/q)₃`.** `e ≡ N`, `c ≡ N²` mod `q` and `(2/p) ≡ N³ (mod p)`, with `N = 2^{(p-1)/6}`:
`e³ - (2/p)` and `e² - c` are divisible by `q`, and differences of distinct roots of unity have norm 3 or 4 `< p`. -/
theorem sextic {q e c : GW} {N j2 : Int} (hp : 4 < q.norm) (he : e.norm = 1) (hc : c.IsCube)
    (heq : ∃ γ, e - ofInt N = q * γ) (hcq : ∃ γ, c - ofInt (N * N) = q * γ) (hj : j2 = 1 ∨ j2 = -1)
    (hjq : q.norm ∣ j2 - N * N * N) : e * e * e = ofInt j2 ∧ e * e = c := by
  obtain ⟨g1, hg1⟩ := heq; obtain ⟨g2, hg2⟩ := hcq; obtain ⟨t, ht⟩ := hjq
  have h3 : e * e * e - ofInt j2 = q * (g1 * (e * e + e * ofInt N + ofInt (N * N)) - conj q * ofInt t) := by
    have e1 : e * e * e - ofInt j2 = (e - ofInt N) * (e * e + e * ofInt N + ofInt (N * N)) -
        ofInt (j2 - N * N * N) := by
      apply ext' <;> simp only [ofInt, mul_a, mul_b, add_a, add_b, sub_a, sub_b] <;> grind
    rw [e1, hg1, ht, show ofInt (q.norm * t) = conj q * q * ofInt t by
      rw [conj_mul_self]; apply ext' <;> simp only [ofInt, mul_a, mul_b] <;> grind]
    apply ext' <;> simp only [conj, ofInt, mul_a, mul_b, add_a, add_b, sub_a, sub_b] <;> grind
  have h2 : e * e - c = q * (g1 * (e + ofInt N) - g2) := by
    have e1 : e * e - c = (e - ofInt N) * (e + ofInt N) - (c - ofInt (N * N)) := by
      apply ext' <;> simp only [ofInt, mul_a, mul_b, add_a, add_b, sub_a, sub_b] <;> grind
    rw [e1, hg1, hg2]
    apply ext' <;> simp only [mul_a, mul_b, add_a, add_b, sub_a, sub_b] <;> grind
  refine ⟨?_, ?_⟩
  · rcases norm_one he with h | h | h | h | h | h <;> rcases hj with h' | h' <;> subst h h' <;>
      first | decide | exact (not_dvd_small h3 hp (by decide) (by decide)).elim
  · rcases norm_one he with h | h | h | h | h | h <;> rcases hc with h' | h' | h' <;> subst h h' <;>
      first | decide | exact (not_dvd_small h2 hp (by decide) (by decide)).elim

/-- **The third lines of (9) and (10).** From cubic reciprocity (`c = (2/q)₃ ≡ q (mod 2)`), the Euler criteria
`c ≡ 2^{(p-1)/3}` and `e = (2/𝔓)₁₂² ≡ 2^{(p-1)/6} (mod q)`, and `q = u q*`: `(2/q)₃ = q/q*`, `e³ = (2/p)`,
`e² = (2/q)₃`, so `e q/q* = (2/p)`; `(2/q)₃² q/q* = 1`; `(-2/p)(2/p) = 1`; and
`e (-√-3/q)₂ q/q* = (2/p)(-√-3/q)₂ ≡ (-12)^{(p-1)/4} (mod p)`. -/
theorem third_lines (S : Jacobi) {q qs c u e : GW} (Wq : WSym S q) {k : Nat}
    (hp : q.norm = 12 * k + 1) (hk : 0 < k) (hc : c.IsCube) (hu : u.IsCube) (hq : q = u * qs)
    (hqs : qs.a % 2 = 1 ∧ qs.b % 2 = 0) (hc2 : (c - q).a % 2 = 0 ∧ (c - q).b % 2 = 0)
    (hcq : ∃ γ, c - ofInt (2 ^ (4 * k)) = q * γ) (he : e.norm = 1) (heq : ∃ γ, e - ofInt (2 ^ (2 * k)) = q * γ) :
    c = u ∧ e * e * e = ofInt (S.J 2 q.norm.natAbs) ∧ e * e = c ∧ e * u = ofInt (S.J 2 q.norm.natAbs) ∧
      c * c * u = ofInt 1 ∧ S.J (-2) q.norm.natAbs * S.J 2 q.norm.natAbs = 1 ∧
      q.norm ∣ S.J 2 q.norm.natAbs * Wq.χ (ofInt (-1) * sqrt3) - (-12) ^ ((q.norm.natAbs - 1) / 4) := by
  have hodd := Wq.odd
  have hn : q.norm.natAbs = 12 * k + 1 := by omega
  have hk4 : (q.norm.natAbs - 1) / 4 = 3 * k := by omega
  have hcu := cubic_two hc hu hq hqs hc2
  -- Euler's criterion for 2 and for `-√-3`
  have hE2 := Wq.euler_sq (ofInt 2) 4 (by decide)
  rw [Wq.rat] at hE2
  have hE3 := Wq.euler_sq (ofInt (-1) * sqrt3) (-3) (by decide)
  have hj : S.J 2 q.norm.natAbs = 1 ∨ S.J 2 q.norm.natAbs = -1 := by
    rw [S.two _ hodd]; split <;> simp
  have h4 : (4 : Int) ^ ((q.norm.natAbs - 1) / 4) = 2 ^ (2 * k) * 2 ^ (2 * k) * 2 ^ (2 * k) := by
    rw [hk4, show (4 : Int) = 2 ^ 2 from rfl, ← Int.pow_mul, ← Int.pow_add, ← Int.pow_add]; congr 1; omega
  rw [h4] at hE2
  have hc4 : ∃ γ, c - ofInt (2 ^ (2 * k) * 2 ^ (2 * k)) = q * γ := by
    rw [← Int.pow_add, show 2 * k + 2 * k = 4 * k by omega]; exact hcq
  have ⟨h3, h2⟩ := sextic (by omega) he hc heq hc4 hj hE2
  refine ⟨hcu, h3, h2, ?_, ?_, ?_, ?_⟩
  · rw [← h3, ← hcu, ← h2]; apply ext' <;> simp only [mul_a, mul_b] <;> grind
  · rw [hcu]; rcases hu with h | h | h <;> subst h <;> decide
  · rw [show (-2 : Int) = -1 * 2 from rfl, S.mul _ _ _ hodd, S.neg_one _ hodd]
    simp only [show q.norm.natAbs % 4 = 1 by omega, ↓reduceIte, Int.one_mul]
    rcases hj with h | h <;> rw [h] <;> decide
  · rw [show (-12 : Int) = 4 * (-3) from rfl, Int.mul_pow, h4]
    obtain ⟨t1, ht1⟩ := hE3; obtain ⟨t2, ht2⟩ := hE2
    generalize S.J 2 q.norm.natAbs = j2 at ht2 ⊢
    generalize Wq.χ (ofInt (-1) * sqrt3) = x at ht1 ⊢
    generalize (-3 : Int) ^ ((q.norm.natAbs - 1) / 4) = x3 at ht1 ⊢
    generalize (2 : Int) ^ (2 * k) * 2 ^ (2 * k) * 2 ^ (2 * k) = x4 at ht2 ⊢
    have e2 : j2 = x4 + q.norm * t2 := by omega
    have e3 : x = x3 + q.norm * t1 := by omega
    subst e2 e3
    exact ⟨x4 * t1 + x3 * t2 + q.norm * (t1 * t2), by grind⟩

end ThetaLaws.Congruent
