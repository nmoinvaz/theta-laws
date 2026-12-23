import ThetaLaws.Sqrt2.Law172

/-!
# Law (175) and the algebra of Step 3 of (172): `proofs/sqrt-2-congruences.md`, "## Law (175)"

Core Lean, no Mathlib, in the setting of `Law172.lean` and `Eta27.lean`: elements of a commutative ring with a derivation,
doubled weights `κ = 1 + 2δ`, `P = φ/24`, `𝒟^[r] = A.dd κ P f r`. Stop Step 3 of (172) before the division: `U ≡ V E_{p-1}`.
With `h = (p-1)/2`, `α = 2M + δ - 1`, `Ĥ G^h = E_{p-1}`, `ĝ · 24 G = g`, `c · 24 G^{h+1} = ε E_{p+1}`:

* `uv0`, `uv1`, `uv1_zero`: from Steps 1 and 2 of (172) (`shift0`, `shift1`, `base1` of Law172) and `24 P + g = E_{p+1}`
  (`E_{p+1} ≡ E_2`), `U = V` as `q`-series: `24 𝒟^[M+h] f - ε α E_{p+1} 𝒟^[M-1] f = ε (24 𝒟^[M] f - α g 𝒟^[M-1] f)`.
* `rec_step`: from `U = V E_{p-1}` as forms (`hstep3`: Katz's `q`-expansion principle applied to `U` and `V E_{p-1}`, which have
  the same weight) and Step 2 of (168) or (47) (`𝒟^[r] f = q_r G^r f₀`), after the division by `24 f₀ G^{M+h}`:
  `q_{M+h} = ε Ĥ q_M + α (c - ε Ĥ ĝ) q_{M-1}` at `M = m + 1`. `rec_zero`: at `δ = 1`, `M = 0`, `q_h = ε Ĥ`.
  `step3_of_rec` is the converse.
* `law175`: with `ε Ĥ = q^{(1)}_h` the recursion is (175): `q^{(δ)}_{r+h+1} = q^{(1)}_h q^{(δ)}_{r+1} + (2r + δ + 1)
  (q^{(0)}_{h+1} - q^{(1)}_h q^{(0)}_1) q^{(δ)}_r`, for `δ = 0, 1` with the same `ε, Ĥ, ĝ, c`.
* `Ev`, `at_cm`: at split `p` the CM point is ordinary, and Katz's unit-root splitting gives `E_{p+1} ≡ E_2^* E_{p-1}` there, so
  `c(1) = ε Ĥ(1) ĝ(1)` (`katz`). Then `C = c - ε Ĥ ĝ` vanishes at `y = 1`, and `q_{r+h+1}(1) = q^{(1)}_h(1) q_{r+1}(1)`, which is
  `m_{1,j+p-1} ≡ m_{1,p} m_{1,j}`. `Ev` is a ring homomorphism on the polynomials in `y`, as a hypothesis.
* `mod_rec1`, `mod_rec0`: modulo `Ĥ`, the two shapes of (174): `δ = 1`, `2 s_{n+h+1} = (2n + 2) b_{h+1} s_n + b_h (…)` with `b_h = ε Ĥ`,
  and `δ = 0`, `b_{k+h+1} = (2k + 1) 2 b_{h+1} b_k + ε Ĥ (…)`, with the explicit multiple of the modulus.
* `f5`, `qs`, `model_applies`, `model_law175`, `model_katz`: in `ℤ/5` (`p = 5`, `h = 2`, `ε = f₀ = G = 1`, `Ĥ = 3`, `ĝ = 1`), every hypothesis of
  `rec_step`, `rec_zero`, `law175` and `at_cm` holds, with `C = 2` (`c = 0`), and with `C = 0` (`c = 3`, Katz). Mutants: `mutant_alpha`
  (`2r + δ + 2`), `mutant_sign` (`-C`), `mutant_katz` (`C ≠ 0` at `y = 1`: the evaluated congruence fails).

## Not formalized

`E_{p+1} ≡ E_2` and `E_{p-1} ≡ 1` as `q`-series (Kummer, von Staudt–Clausen), the `q`-expansion principle that turns `U = V`
into `U ≡ V E_{p-1}` (`hstep3`), that `ε Ĥ` is a polynomial in `y` of the stated degree, the division by the Hasse polynomial,
Deuring's theorem at the CM points, Katz's unit-root splitting itself (`katz`), `E_2^*(√-2) = g(√-2)` by (168), and the last
paragraph of the page: `m_{1,p} = q^{(1)}_h(1) ≡ a_p` by (169) and the point count. The model is degenerate in the derivation
(`D = 0`), so Steps 1 and 2 of (172) are shown consistent only by `law172_consistent`.
-/

namespace ThetaLaws.Sqrt2.Law175

open ThetaLaws.Eta27 ThetaLaws.Sqrt2.Law172

variable {A : DiffRing}

/-! ## Step 3, first half: `U` and `V` have the same `q`-expansion -/

/-- `δ = 0`: `24 𝒟^[m+1+h] f - ε α E_{p+1} 𝒟^[m] f = ε (24 𝒟^[m+1] f - α g 𝒟^[m] f)`, `α = 2m + 1`, from `24 P + g = E_{p+1}` -/
theorem uv0 (h : Nat) (hh : 2 * (h : A.R) + 1 = 0) (P f ε E1 g : A.R) (hε : A.D ε = 0)
    (hF : A.par 1 0 f (h + 1) = ε * A.D f) (hP : 24 * P + g = E1) (m : Nat) :
    24 * A.dd 1 P f (m + 1 + h) - ε * ((2 * (m : Int) + 1 : Int) : A.R) * E1 * A.dd 1 P f m =
      ε * (24 * A.dd 1 P f (m + 1) - ((2 * (m : Int) + 1 : Int) : A.R) * g * A.dd 1 P f m) := by
  rw [shift0 h hh P f ε hε hF m, ← hP]
  grind

/-- `δ = 1`: the same with `α = 2m + 2` -/
theorem uv1 (h : Nat) (h1 : 1 ≤ h) (hh : 2 * (h : A.R) + 1 = 0) (P f ε E1 g : A.R) (hε : A.D ε = 0)
    (hF : A.par 3 0 f h = ε * f) (hP : 24 * P + g = E1) (m : Nat) :
    24 * A.dd 3 P f (m + 1 + h) - ε * ((2 * (m : Int) + 2 : Int) : A.R) * E1 * A.dd 3 P f m =
      ε * (24 * A.dd 3 P f (m + 1) - ((2 * (m : Int) + 2 : Int) : A.R) * g * A.dd 3 P f m) := by
  rw [shift1 h h1 hh P f ε hε hF m, ← hP]
  grind

/-- `δ = 1`, `M = 0`: `𝒟^[h] f = ε f` -/
theorem uv1_zero (h : Nat) (h1 : 1 ≤ h) (hh : 2 * (h : A.R) + 1 = 0) (P f ε : A.R) (hF : A.par 3 0 f h = ε * f) :
    24 * A.dd 3 P f h = ε * (24 * A.dd 3 P f 0) := by
  have := base1 h h1 hh P f ε hF
  rw [show (1 + 2 * 1 : Int) = 3 by decide] at this
  rw [this]; grind


/-! ## Step 3, after the division by `f G^{M+h}` -/

theorem pw {R : Type} [Lean.Grind.CommRing R] (a : R) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n :=
  Lean.Grind.Semiring.pow_add a m n

/-- The recursion of (175) at `M = m + 1`, from `U ≡ V E_{p-1}` (`hstep3`) and Step 2 of (168) or (47), `𝒟^[r] f = q_r G^r f₀`:
`q_{M+h} = ε Ĥ q_M + α (c - ε Ĥ ĝ) q_{M-1}`, with `Ĥ G^h = E_{p-1}`, `ĝ · 24 G = g`, `c · 24 G^{h+1} = ε E_{p+1}` -/
theorem rec_step (h : Nat) (dd q : Nat → A.R) (f0 G E0 E1 g ε Hh gh c : A.R) (δ : Int)
    (hq2 : ∀ r : Nat, dd r = q r * G ^ r * f0) (hHh : Hh * G ^ h = E0) (hgh : gh * (24 * G) = g)
    (hc : c * (24 * G ^ (h + 1)) = ε * E1)
    (cancel : ∀ (k : Nat) (x y : A.R), 24 * f0 * G ^ k * x = 24 * f0 * G ^ k * y → x = y) (m : Nat)
    (hstep3 : 24 * dd (m + 1 + h) - ε * ((2 * ((m : Int) + 1) + δ - 1 : Int) : A.R) * E1 * dd m =
      E0 * (ε * (24 * dd (m + 1) - ((2 * ((m : Int) + 1) + δ - 1 : Int) : A.R) * g * dd m))) :
    q (m + 1 + h) = ε * Hh * q (m + 1) +
      ((2 * ((m : Int) + 1) + δ - 1 : Int) : A.R) * (c - ε * Hh * gh) * q m := by
  generalize ((2 * ((m : Int) + 1) + δ - 1 : Int) : A.R) = α at *
  rw [hq2, hq2, hq2] at hstep3
  have e1 : G ^ (m + 1 + h) = G ^ m * G * G ^ h := by rw [pw, Lean.Grind.Semiring.pow_succ]
  have e2 : G ^ (m + 1) = G ^ m * G := Lean.Grind.Semiring.pow_succ G m
  have e3 : G ^ (h + 1) = G ^ h * G := Lean.Grind.Semiring.pow_succ G h
  rw [e3] at hc
  rw [e1, e2] at hstep3
  rw [← hHh, ← hgh] at hstep3
  have key : 24 * f0 * (G ^ m * G * G ^ h) * q (m + 1 + h) =
      24 * f0 * (G ^ m * G * G ^ h) * (ε * Hh * q (m + 1) + α * (c - ε * Hh * gh) * q m) := by
    generalize G ^ m = X at *
    generalize G ^ h = Y at *
    grind
  exact cancel (m + 1 + h) _ _ (by rw [e1]; exact key)


/-- `δ = 1`, `M = 0`: `q_h = ε Ĥ q_0`, from `24 𝒟^[h] f = E_{p-1} ε 24 f` -/
theorem rec_zero (h : Nat) (dd q : Nat → A.R) (f0 G E0 ε Hh : A.R)
    (hq2 : ∀ r : Nat, dd r = q r * G ^ r * f0) (hHh : Hh * G ^ h = E0)
    (cancel : ∀ (k : Nat) (x y : A.R), 24 * f0 * G ^ k * x = 24 * f0 * G ^ k * y → x = y)
    (hstep3 : 24 * dd h = E0 * (ε * (24 * dd 0))) : q h = ε * Hh * q 0 := by
  rw [hq2, hq2, ← hHh] at hstep3
  have e0 : G ^ 0 = (1 : A.R) := Lean.Grind.Semiring.pow_zero G
  rw [e0] at hstep3
  exact cancel h _ _ (by grind)

/-- **(175).** With `ε Ĥ = q^{(1)}_h` (`rec_zero`) and the recursion of `rec_step` for both `δ`:
`q^{(δ)}_{r+h+1} = q^{(1)}_h q^{(δ)}_{r+1} + (2r + δ + 1)(q^{(0)}_{h+1} - q^{(1)}_h q^{(0)}_1) q^{(δ)}_r` -/
theorem law175 (h : Nat) (q0 q1 : Nat → A.R) (εH Cc : A.R) (hq00 : q0 0 = 1) (hB : q1 h = εH)
    (R0 : ∀ r : Nat, q0 (r + 1 + h) = εH * q0 (r + 1) + ((2 * (r : Int) + 1 : Int) : A.R) * Cc * q0 r)
    (R1 : ∀ r : Nat, q1 (r + 1 + h) = εH * q1 (r + 1) + ((2 * (r : Int) + 2 : Int) : A.R) * Cc * q1 r) (r : Nat) :
    q0 (r + 1 + h) = q1 h * q0 (r + 1) +
        ((2 * (r : Int) + 1 : Int) : A.R) * (q0 (h + 1) - q1 h * q0 1) * q0 r ∧
      q1 (r + 1 + h) = q1 h * q1 (r + 1) +
        ((2 * (r : Int) + 2 : Int) : A.R) * (q0 (h + 1) - q1 h * q0 1) * q1 r := by
  have hC : Cc = q0 (h + 1) - q1 h * q0 1 := by
    have := R0 0
    rw [show 0 + 1 + h = h + 1 by omega, hq00] at this
    simp only [Int.natCast_zero, Int.mul_zero, Int.zero_add, Nat.zero_add, Lean.Grind.Ring.intCast_one] at this
    rw [hB]
    grind
  rw [← hC]
  constructor
  · rw [R0 r, hB]
  · rw [R1 r, hB]

/-- the evaluation at the CM point: a ring homomorphism to `F` on the polynomials in `y` -/
structure Ev (A : DiffRing) (F : Type) [Lean.Grind.CommRing F] where
  ev : A.R → F
  ev_add : ∀ x y, ev (x + y) = ev x + ev y
  ev_mul : ∀ x y, ev (x * y) = ev x * ev y
  ev_sub : ∀ x y, ev (x - y) = ev x - ev y

/-- **(175) at split `p`, with Katz.** At `y = 1` the unit-root splitting gives `c(1) = ε Ĥ(1) ĝ(1)`, so `C(1) = 0` for
`C = c - ε Ĥ ĝ` and the second term of (175) vanishes: `m_{1,j+p-1} ≡ m_{1,p} m_{1,j}`, `m_{1,j} = q_{⌊j/2⌋}(1)` -/
theorem at_cm {F : Type} [Lean.Grind.CommRing F] (V : Ev A F) (h : Nat) (q : Nat → A.R) (εH c ε Hh gh : A.R)
    (katz : V.ev c = V.ev ε * V.ev Hh * V.ev gh) (a : A.R)
    (R : ∀ r : Nat, q (r + 1 + h) = εH * q (r + 1) + a * (c - ε * Hh * gh) * q r) (r : Nat) :
    V.ev (q (r + 1 + h)) = V.ev εH * V.ev (q (r + 1)) := by
  have hC : V.ev (c - ε * Hh * gh) = 0 := by
    rw [V.ev_sub, V.ev_mul, V.ev_mul, katz]; grind
  rw [R r, V.ev_add, V.ev_mul, V.ev_mul, V.ev_mul, hC]
  grind


/-! ## The shapes of (172) and (174) -/

/-- `δ = 1` (`η³`, `F_b`, `F_c`): modulo `b_h = ε Ĥ`, `s_{n+h+1} ≡ (2n + 2) (b_{h+1}/2) s_n` -/
theorem mod_rec1 (h : Nat) (εH Cc : A.R) (b s : Nat → A.R) (hb0 : b 0 = 1) (hbh : b h = εH)
    (recb : ∀ n : Nat, b (n + 1 + h) = εH * b (n + 1) + ((2 * (n : Int) + 2 : Int) : A.R) * Cc * b n)
    (recs : ∀ n : Nat, s (n + 1 + h) = εH * s (n + 1) + ((2 * (n : Int) + 2 : Int) : A.R) * Cc * s n) (n : Nat) :
    2 * s (n + 1 + h) = ((2 * (n : Int) + 2 : Int) : A.R) * b (h + 1) * s n +
      b h * (2 * s (n + 1) - ((2 * (n : Int) + 2 : Int) : A.R) * b 1 * s n) := by
  have h0 := recb 0
  rw [show 0 + 1 + h = h + 1 by omega, hb0] at h0
  simp only [Int.natCast_zero, Int.mul_zero, Int.zero_add] at h0
  have e2 : ((2 : Int) : A.R) = 2 := by
    rw [show (2 : Int) = 1 + 1 by decide, Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_one]; grind
  rw [e2] at h0
  rw [recs n, hbh]
  generalize ((2 * (n : Int) + 2 : Int) : A.R) = a at *
  grind

/-- `δ = 0` (`B` over `ℚ(√-7)`, `2 b_0 = 1`): modulo `Ĥ`, `b_{k+h+1} ≡ (2k + 1) 2 b_{h+1} b_k` -/
theorem mod_rec0 (h : Nat) (εH Cc : A.R) (b : Nat → A.R) (hb0 : 2 * b 0 = 1)
    (recb : ∀ k : Nat, b (k + 1 + h) = εH * b (k + 1) + ((2 * (k : Int) + 1 : Int) : A.R) * Cc * b k) (k : Nat) :
    b (k + 1 + h) = ((2 * (k : Int) + 1 : Int) : A.R) * (2 * b (h + 1)) * b k +
      εH * (b (k + 1) - ((2 * (k : Int) + 1 : Int) : A.R) * (2 * b 1) * b k) := by
  have h0 := recb 0
  rw [show 0 + 1 + h = h + 1 by omega] at h0
  simp only [Int.natCast_zero, Int.mul_zero, Int.zero_add, Lean.Grind.Ring.intCast_one] at h0
  have hC : Cc = 2 * (b (h + 1) - εH * b 1) := by grind
  rw [recb k, hC]
  generalize ((2 * (k : Int) + 1 : Int) : A.R) = a at *
  grind


/-- the converse of `rec_step`: the recursion gives `U ≡ V E_{p-1}` -/
theorem step3_of_rec (h : Nat) (dd q : Nat → A.R) (f0 G E0 E1 g ε Hh gh c : A.R) (δ : Int)
    (hq2 : ∀ r : Nat, dd r = q r * G ^ r * f0) (hHh : Hh * G ^ h = E0) (hgh : gh * (24 * G) = g)
    (hc : c * (24 * G ^ (h + 1)) = ε * E1) (m : Nat)
    (hR : q (m + 1 + h) = ε * Hh * q (m + 1) +
      ((2 * ((m : Int) + 1) + δ - 1 : Int) : A.R) * (c - ε * Hh * gh) * q m) :
    24 * dd (m + 1 + h) - ε * ((2 * ((m : Int) + 1) + δ - 1 : Int) : A.R) * E1 * dd m =
      E0 * (ε * (24 * dd (m + 1) - ((2 * ((m : Int) + 1) + δ - 1 : Int) : A.R) * g * dd m)) := by
  generalize ((2 * ((m : Int) + 1) + δ - 1 : Int) : A.R) = α at *
  rw [hq2, hq2, hq2]
  have e1 : G ^ (m + 1 + h) = G ^ m * G * G ^ h := by rw [pw, Lean.Grind.Semiring.pow_succ]
  have e2 : G ^ (m + 1) = G ^ m * G := Lean.Grind.Semiring.pow_succ G m
  have e3 : G ^ (h + 1) = G ^ h * G := Lean.Grind.Semiring.pow_succ G h
  rw [e3] at hc
  rw [e1, e2, ← hHh, ← hgh]
  rw [hR]
  generalize G ^ m = X at *
  generalize G ^ h = Y at *
  grind

/-! ## A model in `ℤ/5`: `p = 5`, `h = 2`, `ε Ĥ = q^{(1)}_h = 3` -/

local instance instIntCast5 : IntCast (Fin 5) := Lean.Grind.Ring.intCast

local instance instNatCast5 : NatCast (Fin 5) := Lean.Grind.Semiring.natCast

abbrev f5 : DiffRing where
  R := Fin 5
  D := fun _ => 0
  D_add := fun _ _ => by grind
  D_mul := fun _ _ => by grind

/-- `(q_n, q_{n+1}, q_{n+2})` with `q_0 = 1`, `q_1 = i₁`, `q_2 = ε Ĥ` and `q_{n+3} = ε Ĥ q_{n+1} + (2n + 1 + δ) C q_n` -/
def tri (εH Cc : Fin 5) (δ : Nat) (i1 : Fin 5) : Nat → Fin 5 × Fin 5 × Fin 5
  | 0 => (1, i1, εH)
  | n + 1 => ((tri εH Cc δ i1 n).2.1, (tri εH Cc δ i1 n).2.2,
      εH * (tri εH Cc δ i1 n).2.1 + ((2 * n + 1 + δ : Nat) : Fin 5) * Cc * (tri εH Cc δ i1 n).1)

def qs (εH Cc : Fin 5) (δ : Nat) (i1 : Fin 5) (n : Nat) : Fin 5 := (tri εH Cc δ i1 n).1

theorem qs_zero (εH Cc : Fin 5) (δ : Nat) (i1 : Fin 5) : qs εH Cc δ i1 0 = 1 := rfl

theorem qs_two (εH Cc : Fin 5) (δ : Nat) (i1 : Fin 5) : qs εH Cc δ i1 2 = εH := rfl

theorem qs_rec (εH Cc : Fin 5) (δ : Nat) (i1 : Fin 5) (n : Nat) :
    qs εH Cc δ i1 (n + 3) = εH * qs εH Cc δ i1 (n + 1) + ((2 * n + 1 + δ : Nat) : Fin 5) * Cc * qs εH Cc δ i1 n := rfl

theorem cast_odd (r δ : Nat) : ((2 * (r : Int) + 1 + (δ : Int) : Int) : Fin 5) = ((2 * r + 1 + δ : Nat) : Fin 5) := by
  have : (2 * (r : Int) + 1 + (δ : Int)) = ((2 * r + 1 + δ : Nat) : Int) := by omega
  rw [this, Lean.Grind.Ring.intCast_natCast]

theorem R0 (εH Cc i1 : Fin 5) (r : Nat) :
    qs εH Cc 0 i1 (r + 1 + 2) = εH * qs εH Cc 0 i1 (r + 1) + ((2 * (r : Int) + 1 : Int) : Fin 5) * Cc * qs εH Cc 0 i1 r := by
  rw [show r + 1 + 2 = r + 3 by omega, qs_rec, ← cast_odd r 0]
  simp

theorem R1 (εH Cc i1 : Fin 5) (r : Nat) :
    qs εH Cc 1 i1 (r + 1 + 2) = εH * qs εH Cc 1 i1 (r + 1) + ((2 * (r : Int) + 2 : Int) : Fin 5) * Cc * qs εH Cc 1 i1 r := by
  rw [show r + 1 + 2 = r + 3 by omega, qs_rec]
  have : ((2 * (r : Int) + 2 : Int) : Fin 5) = ((2 * r + 1 + 1 : Nat) : Fin 5) := by
    have : (2 * (r : Int) + 2) = ((2 * r + 1 + 1 : Nat) : Int) := by omega
    rw [this, Lean.Grind.Ring.intCast_natCast]
  rw [this]

/-- `C = 2`: the recursion of (175) holds, and so do the hypotheses of `rec_step` (`f₀ = G = 1`, `ε = 1`, `Ĥ = 3`, `ĝ = 1`,
`c = 0`, `E_{p-1} = 3`, `g = 24`, `E_{p+1} = 0`, `P = 4`) -/
theorem model_rec_step (m : Nat) :
    qs 3 2 0 2 (m + 1 + 2) = 1 * 3 * qs 3 2 0 2 (m + 1) + ((2 * ((m : Int) + 1) + 0 - 1 : Int) : Fin 5) * (0 - 1 * 3 * 1) *
      qs 3 2 0 2 m := by
  have := R0 3 2 2 m
  rw [this]
  have e : ((2 * ((m : Int) + 1) + 0 - 1 : Int) : Fin 5) = ((2 * (m : Int) + 1 : Int) : Fin 5) := by
    rw [show (2 * ((m : Int) + 1) + 0 - 1 : Int) = 2 * (m : Int) + 1 by omega]
  rw [e]; grind


theorem one_pow5 (k : Nat) : (1 : Fin 5) ^ k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Lean.Grind.Semiring.pow_succ, ih]; decide

theorem cancel5 : ∀ (k : Nat) (x y : f5.R), 24 * (1 : f5.R) * (1 : f5.R) ^ k * x = 24 * (1 : f5.R) * (1 : f5.R) ^ k * y → x = y := by
  intro k x y h
  have e : (1 : f5.R) ^ k = 1 := one_pow5 k
  rw [e] at h
  revert x y; decide

/-- every hypothesis of `rec_step` holds for `δ = 0`, and `rec_step` returns the recursion -/
theorem model_applies (m : Nat) :
    qs 3 2 0 2 (m + 1 + 2) = 1 * 3 * qs 3 2 0 2 (m + 1) + ((2 * ((m : Int) + 1) + 0 - 1 : Int) : Fin 5) * (0 - 1 * 3 * 1) *
      qs 3 2 0 2 m := by
  refine rec_step (A := f5) 2 (qs 3 2 0 2) (qs 3 2 0 2) 1 1 3 0 24 1 3 1 0 0 (fun r => ?_) (by decide) (by decide)
    (by decide) cancel5 m (step3_of_rec (A := f5) 2 (qs 3 2 0 2) (qs 3 2 0 2) 1 1 3 0 24 1 3 1 0 0 (fun r => ?_)
      (by decide) (by decide) (by decide) m (model_rec_step m))
  all_goals (show qs 3 2 0 2 r = qs 3 2 0 2 r * (1 : Fin 5) ^ r * 1; rw [one_pow5]; grind)

/-- `δ = 1`, `M = 0`: `q^{(1)}_h = ε Ĥ q_0` -/
theorem model_zero : qs 3 2 1 2 2 = 1 * 3 * qs 3 2 1 2 0 := by decide

/-- (175) at `p = 5`, `C = 2` -/
theorem model_law175 (r : Nat) :
    qs 3 2 0 2 (r + 1 + 2) = qs 3 2 1 2 2 * qs 3 2 0 2 (r + 1) +
        ((2 * (r : Int) + 1 : Int) : Fin 5) * (qs 3 2 0 2 (2 + 1) - qs 3 2 1 2 2 * qs 3 2 0 2 1) * qs 3 2 0 2 r ∧
      qs 3 2 1 2 (r + 1 + 2) = qs 3 2 1 2 2 * qs 3 2 1 2 (r + 1) +
        ((2 * (r : Int) + 2 : Int) : Fin 5) * (qs 3 2 0 2 (2 + 1) - qs 3 2 1 2 2 * qs 3 2 0 2 1) * qs 3 2 1 2 r :=
  law175 (A := f5) 2 (qs 3 2 0 2) (qs 3 2 1 2) 3 2 rfl rfl (R0 3 2 2) (R1 3 2 2) r

/-- the evaluation `ev = id` -/
def evId : Ev f5 (Fin 5) where
  ev := fun x => x
  ev_add := fun _ _ => rfl
  ev_mul := fun _ _ => rfl
  ev_sub := fun _ _ => rfl

/-- with `C = 0` (Katz: `c = ε Ĥ ĝ = 3`) the second term vanishes: `q_{r+h+1}(1) = q^{(1)}_h q_{r+1}(1)` -/
theorem model_katz (r : Nat) : qs 3 0 0 2 (r + 1 + 2) = 3 * qs 3 0 0 2 (r + 1) := by
  have := at_cm (A := f5) evId 2 (qs 3 0 0 2) 3 3 1 3 1 (by decide) 
    (((2 * (0 : Nat) + 1 : Nat) : f5.R)) (fun r => ?_) r
  · exact this
  · have := R0 3 0 2 r
    rw [this]
    have e : (3 - 1 * 3 * 1 : Fin 5) = 0 := by decide
    show _ = 3 * _ + _ * (3 - 1 * 3 * 1) * _
    rw [e]; grind

/-! ### Mutants -/

/-- `α = 2r + δ + 2` for `2r + δ + 1`: fails at `r = 0` -/
theorem mutant_alpha : ¬ (qs 3 2 0 2 (0 + 1 + 2) = qs 3 2 1 2 2 * qs 3 2 0 2 (0 + 1) +
    ((2 * (0 : Nat) + 2 : Nat) : Fin 5) * (qs 3 2 0 2 (2 + 1) - qs 3 2 1 2 2 * qs 3 2 0 2 1) * qs 3 2 0 2 0) := by decide

/-- without Katz (`C = 2 ≠ 0`) the evaluated congruence `q_{h+1}(1) = ε Ĥ q_1(1)` fails -/
theorem mutant_katz : ¬ (qs 3 2 0 2 (0 + 1 + 2) = 3 * qs 3 2 0 2 (0 + 1)) := by decide

/-- the sign of `C` flipped -/
theorem mutant_sign : ¬ (qs 3 2 0 2 (0 + 1 + 2) = qs 3 2 1 2 2 * qs 3 2 0 2 (0 + 1) -
    ((2 * (0 : Nat) + 1 : Nat) : Fin 5) * (qs 3 2 0 2 (2 + 1) - qs 3 2 1 2 2 * qs 3 2 0 2 1) * qs 3 2 0 2 0) := by decide

end ThetaLaws.Sqrt2.Law175

#print axioms ThetaLaws.Sqrt2.Law175.rec_step
#print axioms ThetaLaws.Sqrt2.Law175.law175
#print axioms ThetaLaws.Sqrt2.Law175.at_cm
#print axioms ThetaLaws.Sqrt2.Law175.model_applies
#print axioms ThetaLaws.Sqrt2.Law175.model_katz
