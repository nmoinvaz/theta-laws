import ThetaLaws.Congruent.Jacobi

namespace ThetaLaws.Congruent.Law1112

open Lean.Grind

instance instIntCastR {R : Type} [CommRing R] : IntCast R := Ring.intCast

instance instNatCastR {R : Type} [CommRing R] : NatCast R := Semiring.natCast

section Pow

variable {R : Type} [CommRing R]

theorem pw (a : R) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp [Semiring.pow_zero]
  | succ n ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]

theorem pk (a : R) (k n : Nat) : a ^ (k * n) = (a ^ n) ^ k := by rw [Nat.mul_comm]; exact pw a n k

theorem pn (a : R) (m n : Nat) : (a ^ m) ^ n = (a ^ n) ^ m := by rw [← pw, ← pw, Nat.mul_comm]

theorem mpow (a b : R) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := CommSemiring.mul_pow a b n

theorem pow6 (a : R) : a ^ 6 = (a * a) ^ 3 := by rw [mpow, ← Semiring.pow_add]

theorem neg_one_pow_R (n : Nat) : (-1 : R) ^ n = if n % 2 = 0 then 1 else -1 := by
  induction n with
  | zero => simp [Semiring.pow_zero]
  | succ n ih =>
    rw [Semiring.pow_succ, ih]
    by_cases h : n % 2 = 0
    · have : (n + 1) % 2 ≠ 0 := by omega
      simp [h, this]; grind
    · have : (n + 1) % 2 = 0 := by omega
      simp [h, this]; grind

theorem one_pow_R (n : Nat) : (1 : R) ^ n = 1 := by
  induction n with
  | zero => simp [Semiring.pow_zero]
  | succ n ih => rw [Semiring.pow_succ, ih]; grind

end Pow


/-! ## The data at a prime `𝔓 ∣ q̄` -/

/-- the residue ring at `𝔓 ∣ q̄`, `p = 12 n + 1`: the images of `ι = i`, `β = ((p-1)/2)!`, `ω`, `√3` and of `R⁶`, with
`q* = s + tω` and `√-3 ↦ -b`, and the facts the proof uses -/
structure Base (R : Type) [CommRing R] where
  n : Nat
  s : Int
  t : Int
  b : Int
  iu : R
  be : R
  om : R
  sg : R
  Q : R
  j12 : Nat
  e3 : Nat
  s_odd : s % 2 = 1
  t_even : t % 2 = 0
  norm : s * s - s * t + t * t = 12 * (n : Int) + 1
  om_rel : om * om + om + 1 = 0
  hb : 2 * om + 1 = ((-b : Int) : R)
  hq : (s : R) + (t : R) * (om * om) = 0
  iu_sq : iu * iu = -1
  be_sq : be * be = -1
  sg_rel : iu * sg = 2 * om + 1
  hQ : (2 : R) ^ 10 * Q = -27 * iu
  hE12 : (-be * (om * om)) ^ j12 = (2 : R) ^ n
  hE3 : om ^ e3 = (2 : R) ^ (4 * n)
  fer2 : (2 : R) ^ (12 * n) = 1
  eu3 : (3 : R) ^ (6 * n) = 1
  ht6 : (t : R) ^ (6 * n) = 1
  n_pos : 0 < n

variable {R : Type} [CommRing R]

namespace Base

variable (B : Base R)

theorem om_cube : B.om * B.om * B.om = 1 := by have := B.om_rel; grind

theorem sg_sq : B.sg * B.sg = 3 := by
  have h1 := B.sg_rel
  have h2 := B.om_rel
  have h3 := B.iu_sq
  have : (B.iu * B.sg) * (B.iu * B.sg) = (2 * B.om + 1) * (2 * B.om + 1) := by rw [h1]
  grind

/-- `w = 2s - t = -t b` in `R` -/
theorem w_eq : (((2 * B.s - B.t : Int)) : R) = (B.t : R) * (((-B.b : Int)) : R) := by
  have h := B.hq
  have hb := B.hb
  have h2 := B.om_rel
  simp only [Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_ofNat]
  grind


theorem x12 : ((2 : R) ^ B.n) ^ 12 = 1 := by rw [← pk]; exact B.fer2

theorem y6 : ((3 : R) ^ B.n) ^ 6 = 1 := by rw [← pk]; exact B.eu3

theorem z_sq : (B.iu ^ B.n) * (B.iu ^ B.n) = (-1 : R) ^ B.n := by rw [← mpow, B.iu_sq]

theorem nu_sq : ((-1 : R) ^ B.n) * ((-1 : R) ^ B.n) = 1 := by
  rw [← mpow]
  have : (-1 : R) * (-1) = 1 := by grind
  rw [this, one_pow_R]

theorem u_eq : B.om ^ B.e3 = ((2 : R) ^ B.n) ^ 4 := by rw [B.hE3, ← pk]

theorem Qn_eq : ((2 : R) ^ B.n) ^ 10 * B.Q ^ B.n = (-1 : R) ^ B.n * ((3 : R) ^ B.n) ^ 3 * B.iu ^ B.n := by
  have h : ((2 : R) ^ 10 * B.Q) ^ B.n = (-27 * B.iu) ^ B.n := by rw [B.hQ]
  rw [mpow, mpow] at h
  have e2 : (-27 : R) = (-1) * ((3 : R) ^ 3) := by
    simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
  rw [pn, e2, mpow, pn (3 : R)] at h
  exact h

/-- `ρ x = (-1)^j` and `x⁶ = (-1)^j`: the image at `𝔓` of `(2/𝔓₀)₁₂` times `2^n` -/
theorem rho_mul (h : B.iu = B.be) : (-B.iu * B.om) ^ B.j12 * (2 : R) ^ B.n = ((2 : R) ^ B.n) ^ 6 := by
  have hc := B.om_cube
  rw [← B.hE12, ← mpow]
  have a2 : (-B.be * (B.om * B.om)) * (-B.be * (B.om * B.om)) = -B.om := by
    have := B.be_sq; have := B.om_rel; grind
  have a6 : (-B.be * (B.om * B.om)) ^ 6 = -1 := by
    rw [pow6, a2]
    have : (-B.om) ^ 3 = -(B.om * B.om * B.om) := by
      simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
    rw [this, hc]
  have e2 : ((-B.be * (B.om * B.om)) ^ B.j12) ^ 6 = ((-B.be * (B.om * B.om)) ^ 6) ^ B.j12 := by
    exact pn _ _ _
  rw [e2, a6]
  have : (-B.iu * B.om) * (-B.be * (B.om * B.om)) = -1 := by
    rw [h]; have := B.be_sq; grind
  rw [this]

theorem rho_mul' (h : B.iu = -B.be) : (-B.iu * B.om) ^ B.j12 * (2 : R) ^ B.n = 1 := by
  have hc := B.om_cube
  rw [← B.hE12, ← mpow]
  have : (-B.iu * B.om) * (-B.be * (B.om * B.om)) = 1 := by
    rw [h]; have := B.be_sq; grind
  rw [this, one_pow_R]


/-- `(w/p) = (-√-3/q)₂`: from `w = -t b` and `(t/p) = 1`, by Euler's criterion for both -/
theorem sign_eq (wp sq : Int) (hwp : (wp : R) = (((2 * B.s - B.t : Int)) : R) ^ (6 * B.n))
    (hsq : (sq : R) = (((-B.b : Int)) : R) ^ (6 * B.n)) : (wp : R) = (sq : R) := by
  rw [hwp, hsq, B.w_eq, mpow, B.ht6]
  grind

theorem three_pow : ((3 : R) * (-B.iu)) ^ (3 * B.n) = (((3 : R) ^ B.n) * ((-1 : R) ^ B.n * B.iu ^ B.n)) ^ 3 := by
  have : (-B.iu) = (-1) * B.iu := by grind
  rw [pk, mpow (3 : R) (-B.iu), this, mpow (-1 : R) B.iu]

/-- **(11), the arithmetic after the chain.** At `p = 12 n + 1`, from `chain11`, `2√3 M_p ≡ (3/ι)^m T`, `m = 3n`
(`(3/ι) = 3 (-ι)`), where `ι = β`, or `ι = -β` and `p ≡ 1 (mod 24)` -/
theorem law11_core (M T : R) (wp sq : Int) (hsq1 : (sq : R) * (sq : R) = 1) (hws : (wp : R) = (sq : R))
    (htp : ((2 : R) ^ B.n) ^ 6 = (-1 : R) ^ B.n)
    (hcase : B.iu = B.be ∨ (B.iu = -B.be ∧ B.n % 2 = 0))
    (chain11 : (-B.iu * B.om) ^ B.j12 * B.Q ^ B.n * (sq : R) * (2 * B.sg * M) =
      (2 : R) ^ (3 * B.n) * B.om ^ B.e3 * (wp : R) * T) :
    2 * B.sg * M = ((3 : R) * (-B.iu)) ^ (3 * B.n) * T := by
  have hρ : (-B.iu * B.om) ^ B.j12 * (2 : R) ^ B.n = ((2 : R) ^ B.n) ^ 6 := by
    rcases hcase with h | ⟨h, hn⟩
    · exact B.rho_mul h
    · have hν : (-1 : R) ^ B.n = 1 := by rw [neg_one_pow_R]; simp [hn]
      rw [B.rho_mul' h, htp, hν]
  have hx12 := B.x12
  have hy6 := B.y6
  have hzz := B.z_sq
  have hnn := B.nu_sq
  have hQ := B.Qn_eq
  rw [B.u_eq, pk] at chain11
  rw [B.three_pow]
  rw [hws] at chain11
  generalize (-B.iu * B.om) ^ B.j12 = ρ at *
  generalize B.Q ^ B.n = Qn at *
  generalize (2 : R) ^ B.n = x at *
  generalize (3 : R) ^ B.n = y at *
  generalize (-1 : R) ^ B.n = ν at *
  generalize B.iu ^ B.n = z at *
  generalize 2 * B.sg * M = G at *
  generalize (sq : R) = e at *
  have h2 : (ρ * x) * (x ^ 10 * Qn) * e * G = x ^ 11 * (x ^ 3 * x ^ 4 * e * T) := by
    calc (ρ * x) * (x ^ 10 * Qn) * e * G = (ρ * Qn * e * G) * x ^ 11 := by grind
      _ = (x ^ 3 * x ^ 4 * e * T) * x ^ 11 := by rw [chain11]
      _ = _ := by grind
  rw [hρ, hQ] at h2
  have h3 : ν * y ^ 3 * z * G = T := by
    calc ν * y ^ 3 * z * G = (x ^ 6 * (ν * y ^ 3 * z) * e * G) * (x ^ 6 * e) := by grind
      _ = (x ^ 11 * (x ^ 3 * x ^ 4 * e * T)) * (x ^ 6 * e) := by rw [h2]
      _ = T := by grind
  calc G = (ν * y ^ 3 * z * G) * (ν * y ^ 3 * z ^ 3) := by grind
    _ = _ := by rw [h3]; grind


theorem m2_eq (m2 : Int) (hm2 : (m2 : R) = (((-2 : Int)) : R) ^ (6 * B.n)) :
    (m2 : R) = ((2 : R) ^ B.n) ^ 6 := by
  have h1 : (((-2 : Int)) : R) = (-1) * 2 := by
    simp only [Ring.intCast_neg]; grind
  rw [hm2, h1, pk, mpow (-1 : R) 2, mpow ((-1 : R) ^ B.n) ((2 : R) ^ B.n)]
  have hn := B.nu_sq
  generalize (-1 : R) ^ B.n = ν at *
  generalize (2 : R) ^ B.n = x at *
  grind

theorem w2_eq (wp2 sq : Int) (hw2 : (wp2 : R) = (((2 * (2 * B.s - B.t)) : Int) : R) ^ (6 * B.n))
    (hsq : (sq : R) = (((-B.b : Int)) : R) ^ (6 * B.n)) : (wp2 : R) = ((2 : R) ^ B.n) ^ 6 * (sq : R) := by
  have h1 : (((2 * (2 * B.s - B.t)) : Int) : R) = 2 * (B.t * (((-B.b : Int)) : R)) := by
    have := B.w_eq
    simp only [Ring.intCast_mul] at this ⊢
    rw [this]; grind
  rw [hw2, h1, mpow, mpow, B.ht6, ← hsq, pk (2 : R) 6 B.n]
  grind

theorem n96 : ((96 : R) * B.iu) ^ (3 * B.n) = (((2 : R) ^ B.n) ^ 5 * (3 : R) ^ B.n * B.iu ^ B.n) ^ 3 := by
  have e96 : (96 : R) = (2 : R) ^ 5 * 3 := by
    simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
  have e : ((96 : R) * B.iu) ^ B.n = ((2 : R) ^ B.n) ^ 5 * (3 : R) ^ B.n * B.iu ^ B.n := by
    rw [mpow (96 : R) B.iu, e96, mpow ((2 : R) ^ 5) 3, pn (2 : R) 5 B.n]
  rw [pk, e]

/-- **(12), the arithmetic after the chain.** At `p = 12 n + 1`, from `chain12`,
`2 M'_p ≡ (2/p) (-96/ι)^m T`, `m = 3n`, `(-96/ι) = 96 ι` -/
theorem law12_core (M' T3 : R) (m2 w2 sq tp : Int) (hsq1 : (sq : R) * (sq : R) = 1)
    (hm2 : (m2 : R) = (((-2 : Int)) : R) ^ (6 * B.n))
    (hw2 : (w2 : R) = (((2 * (2 * B.s - B.t)) : Int) : R) ^ (6 * B.n))
    (hsq : (sq : R) = (((-B.b : Int)) : R) ^ (6 * B.n))
    (htp : (tp : R) = ((2 : R) ^ B.n) ^ 6) (htn : ((2 : R) ^ B.n) ^ 6 = (-1 : R) ^ B.n)
    (chain12 : B.om ^ (2 * B.e3) * B.Q ^ B.n * (sq : R) * (2 : R) ^ (3 * B.n) * (2 * M') =
      (m2 : R) * (w2 : R) * B.om ^ B.e3 * T3) :
    2 * M' = (tp : R) * ((96 : R) * B.iu) ^ (3 * B.n) * T3 := by
  have hm := B.m2_eq m2 hm2
  have hw := B.w2_eq w2 sq hw2 hsq
  have hx12 := B.x12
  have hy6 := B.y6
  have hzz := B.z_sq
  have hnn := B.nu_sq
  have hQ := B.Qn_eq
  have hu := B.u_eq
  have hu2 : B.om ^ (2 * B.e3) = (B.om ^ B.e3) ^ 2 := pk _ _ _
  rw [B.n96, htp]
  rw [hu2, hu, hm, hw, pk (2 : R) 3 B.n] at chain12
  generalize B.Q ^ B.n = Qn at *
  generalize (2 : R) ^ B.n = x at *
  generalize (3 : R) ^ B.n = y at *
  generalize (-1 : R) ^ B.n = ν at *
  generalize B.iu ^ B.n = z at *
  generalize 2 * M' = G at *
  generalize (sq : R) = e at *
  have h2 : (x ^ 8 * x ^ 3) * (x ^ 10 * Qn) * e * G = x ^ 10 * (x ^ 6 * (x ^ 6 * e) * x ^ 4 * T3) := by
    calc (x ^ 8 * x ^ 3) * (x ^ 10 * Qn) * e * G
        = ((x ^ 4) ^ 2 * Qn * e * x ^ 3 * G) * x ^ 10 := by grind
      _ = (x ^ 6 * (x ^ 6 * e) * x ^ 4 * T3) * x ^ 10 := by rw [chain12]
      _ = _ := by grind
  rw [hQ] at h2
  have h3 : ν * y ^ 3 * z * G = x ^ 3 * T3 := by
    calc ν * y ^ 3 * z * G
        = (x ^ 8 * x ^ 3 * (ν * y ^ 3 * z) * e * G) * (x * e) := by grind
      _ = (x ^ 10 * (x ^ 6 * (x ^ 6 * e) * x ^ 4 * T3)) * (x * e) := by rw [h2]
      _ = x ^ 3 * T3 := by grind
  calc G = (ν * y ^ 3 * z * G) * (ν * y ^ 3 * z ^ 3) := by grind
    _ = _ := by rw [h3]; grind


/-- `p = 12 n + 1` -/
def p : Nat := 12 * B.n + 1

theorem sq_pow (a : R) : a ^ 2 = a * a := by simp only [Semiring.pow_succ, Semiring.pow_zero]; grind

theorem sg_pow_even (a : Nat) : B.sg ^ (2 * a) = (3 : R) ^ a := by
  rw [pw, sq_pow, B.sg_sq]

theorem three_unit (B : Base R) : ∃ th : R, 3 * th = 1 := by
  refine ⟨(3 : R) ^ (6 * B.n - 1), ?_⟩
  have h := B.eu3
  have : 6 * B.n = (6 * B.n - 1) + 1 := by have := B.n_pos; omega
  rw [this, Semiring.pow_succ] at h
  rw [← h]; grind

theorem pow16 (B : Base R) : (16 : R) ^ (3 * B.n) = 1 := by
  have e : (16 : R) = (2 : R) ^ 4 := by simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
  rw [e, ← pw]
  have : 4 * (3 * B.n) = 12 * B.n := by omega
  rw [this]; exact B.fer2

theorem odd_alg (ι σ M T A C th : R) (hs : σ * σ = 3) (hi : ι * ι = -1) (hth : 3 * th = 1)
    (hG : 2 * σ * M = A * C * (3 * (-ι)) * T) : 2 * ι * M = A * (C * σ * T) := by
  calc 2 * ι * M = (3 * th) * (2 * ι * M) := by rw [hth]; grind
    _ = th * ι * σ * (2 * σ * M) := by grind
    _ = th * ι * σ * (A * C * (3 * (-ι)) * T) := by rw [hG]
    _ = A * (C * σ * T) := by grind

/-- **(11) in the page's form**, from `2√3 M_p ≡ (3/ι)^m T` (`law11_core`): at `p ≡ 1 (mod 24)`,
`2√3 M_p ≡ (-3)^{(p-1)/8} w((p-1)/12)`; at `p ≡ 13 (mod 24)`, `2i M_p ≡ (-3)^{(p-5)/8} w((p-1)/12)`,
with `w(k) = (16√3)^{3k} T_{θ₄}(√-3)` -/
theorem law11_page (M T : R) (hG : 2 * B.sg * M = ((3 : R) * (-B.iu)) ^ (3 * B.n) * T) :
    (B.n % 2 = 0 → 2 * B.sg * M = (-3 : R) ^ ((B.p - 1) / 8) * ((16 * B.sg) ^ (3 * B.n) * T)) ∧
    (B.n % 2 = 1 → 2 * B.iu * M = (-3 : R) ^ ((B.p - 5) / 8) * ((16 * B.sg) ^ (3 * B.n) * T)) := by
  have h16 : (16 * B.sg) ^ (3 * B.n) = B.sg ^ (3 * B.n) := by
    rw [mpow, B.pow16]; grind
  have h9 : ((3 : R) * (-B.iu)) * ((3 : R) * (-B.iu)) = -9 := by have := B.iu_sq; grind
  have e3 : (-9 : R) = (-3) * 3 := by grind
  constructor
  · intro hn
    obtain ⟨a, ha⟩ : ∃ a, B.n = 2 * a := ⟨B.n / 2, by omega⟩
    have e1 : (B.p - 1) / 8 = 3 * a := by unfold p; omega
    have e2 : 3 * B.n = 2 * (3 * a) := by omega
    rw [e1, h16, e2, B.sg_pow_even, hG, e2, pw, sq_pow, h9, e3, mpow]; grind
  · intro hn
    obtain ⟨a, ha⟩ : ∃ a, B.n = 2 * a + 1 := ⟨B.n / 2, by omega⟩
    have e1 : (B.p - 5) / 8 = 3 * a + 1 := by unfold p; omega
    have e2 : 3 * B.n = 2 * (3 * a + 1) + 1 := by omega
    obtain ⟨th, hth⟩ := B.three_unit
    have hs : B.sg ^ (2 * (3 * a + 1) + 1) = (3 : R) ^ (3 * a + 1) * B.sg := by
      rw [Semiring.pow_succ, B.sg_pow_even]
    rw [e1, h16, e2, hs]
    rw [e2, Semiring.pow_succ, pw, sq_pow, h9, e3, mpow] at hG
    exact odd_alg B.iu B.sg M T _ _ th B.sg_sq B.iu_sq hth hG

/-- **(12) in the page's form**, at the prime `𝔓 ∣ q̄`: `2 M'_p ≡ (2/p) (2ω + 1)^m s(m)`, `s(m) = (32√3)^m T_{θ₃}(√-3)`,
the conjugate of the congruence mod `q` -/
theorem law12_page (M' T3 : R) (tp : Int) (hG : 2 * M' = (tp : R) * ((96 : R) * B.iu) ^ (3 * B.n) * T3) :
    2 * M' = (tp : R) * ((2 * B.om + 1) ^ (3 * B.n) * ((32 * B.sg) ^ (3 * B.n) * T3)) := by
  have : (2 * B.om + 1) * (32 * B.sg) = 96 * B.iu := by
    rw [← B.sg_rel]; have := B.sg_sq; have := B.iu_sq; grind
  rw [hG, ← this, mpow]; grind


end Base

/-! ## `(2/p) = (-1)^n` -/

theorem second_supp (S : Jacobi) (n : Nat) : S.J 2 (12 * n + 1) = if n % 2 = 0 then 1 else -1 := by
  rw [S.two _ (by omega)]
  by_cases h : n % 2 = 0
  · have : (12 * n + 1) % 8 = 1 := by omega
    simp [h, this]
  · have : ¬ ((12 * n + 1) % 8 = 1 ∨ (12 * n + 1) % 8 = 7) := by omega
    simp [h, this]

/-- the symbol `(2/p)` as `2^{6n}` and `(-1)^n`: Euler's criterion for 2 and the second supplement -/
theorem two_pow_six (S : Jacobi) (n : Nat) (tp : Int) (htp : tp = S.J 2 (12 * n + 1))
    (euler : (tp : R) = ((2 : R) ^ n) ^ 6) : ((2 : R) ^ n) ^ 6 = (-1 : R) ^ n := by
  rw [← euler, htp, second_supp, neg_one_pow_R]
  by_cases h : n % 2 = 0 <;> simp [h, Ring.intCast_one, Ring.intCast_neg]

/-! ## The model: `p = 13`, in `ℤ/13` -/

def model13 : Base (Fin 13) where
  n := 1
  s := 3
  t := 4
  b := 6
  iu := 5
  be := 5
  om := 3
  sg := 4
  Q := 6
  j12 := 11
  e3 := 1
  s_odd := by decide
  t_even := by decide
  norm := by decide
  om_rel := by decide
  hb := by decide
  hq := by decide
  iu_sq := by decide
  be_sq := by decide
  sg_rel := by decide
  hQ := by decide
  hE12 := by decide
  hE3 := by decide
  fer2 := by decide
  eu3 := by decide
  ht6 := by decide
  n_pos := by decide


open Base

/-- every hypothesis of `law11_core`, `law11_page`, `law12_core` and `law12_page` holds at `p = 13`, with `M = 12`, `T = 1`,
`M' = 7`, `T₃ = 1`, `(w/p) = (-√-3/q)₂ = (2/p) = -1` -/
theorem model13_law11 : 2 * model13.sg * (12 : Fin 13) = ((3 : Fin 13) * (-model13.iu)) ^ (3 * model13.n) * 1 :=
  model13.law11_core 12 1 (-1) (-1) (by decide) (by decide) (by decide) (Or.inl (by decide)) (by decide)

theorem model13_law12 : 2 * (7 : Fin 13) = ((-1 : Int) : Fin 13) * ((96 : Fin 13) * model13.iu) ^ (3 * model13.n) * 1 :=
  model13.law12_core 7 1 (-1) 1 (-1) (-1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

theorem model13_page11 : 2 * model13.iu * (12 : Fin 13) = (-3 : Fin 13) ^ ((model13.p - 5) / 8) *
    ((16 * model13.sg) ^ (3 * model13.n) * 1) :=
  (model13.law11_page 12 1 model13_law11).2 (by decide)

theorem model13_page12 : 2 * (7 : Fin 13) = ((-1 : Int) : Fin 13) * ((2 * model13.om + 1) ^ (3 * model13.n) *
    ((32 * model13.sg) ^ (3 * model13.n) * 1)) :=
  model13.law12_page 7 1 (-1) model13_law12

/-! ## Mutants at `p = 13`: the chain holds for some `M`, and the page's formula fails -/

/-- `ι = -β`: at `p ≡ 13 (mod 24)` the chain forces `M` to the other sign -/
theorem mutant_iota : ∃ M0 : Fin 13,
    (-(8 : Fin 13) * 3) ^ 11 * (7 : Fin 13) ^ 1 * (-1) * (2 * 9 * M0) = (2 : Fin 13) ^ 3 * 3 ^ 1 * (-1) * 1 ∧
    ¬ (2 * 9 * M0 = ((3 : Fin 13) * -8) ^ 3 * 1) := by decide

/-- no `ε` in the chain -/
theorem mutant_eps : ∃ M0 : Fin 13,
    (-(5 : Fin 13) * 3) ^ 11 * (6 : Fin 13) ^ 1 * (-1) * (2 * 4 * M0) = (2 : Fin 13) ^ 3 * (-1) * 1 ∧
    ¬ (2 * 4 * M0 = ((3 : Fin 13) * -5) ^ 3 * 1) := by decide

/-- no `(w/p)` in the chain -/
theorem mutant_wp : ∃ M0 : Fin 13,
    (-(5 : Fin 13) * 3) ^ 11 * (6 : Fin 13) ^ 1 * (-1) * (2 * 4 * M0) = (2 : Fin 13) ^ 3 * 3 ^ 1 * 1 ∧
    ¬ (2 * 4 * M0 = ((3 : Fin 13) * -5) ^ 3 * 1) := by decide

/-- (12) with no `ε` in the chain -/
theorem mutant_eps12 : ∃ M0 : Fin 13,
    (3 : Fin 13) ^ 2 * (6 : Fin 13) ^ 1 * (-1) * 2 ^ 3 * (2 * M0) = (-1) * 1 * 1 ∧
    ¬ (2 * M0 = (-1) * ((96 : Fin 13) * 5) ^ 3 * 1) := by decide

/-- (12) without the factor `(2/p) = -1` in the answer -/
theorem mutant_two : ¬ (2 * (7 : Fin 13) = ((96 : Fin 13) * 5) ^ 3 * 1) := by decide

end ThetaLaws.Congruent.Law1112
