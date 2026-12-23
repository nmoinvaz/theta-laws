namespace ThetaLaws.Cubic1315

open Lean.Grind

instance instIntCastC {R : Type} [CommRing R] : IntCast R := Ring.intCast

instance instNatCastC {R : Type} [CommRing R] : NatCast R := Semiring.natCast

section Pow

variable {R : Type} [CommRing R]

theorem pw (a : R) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp [Semiring.pow_zero]
  | succ n ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]

end Pow

/-! ## (15) at `𝔓 ∣ π₁`, `p = 9k + 1` -/

structure Hyp15 (R : Type) [CommRing R] where
  k : Nat
  sg : R
  lf : R
  pib : R
  A : R
  Bk : R
  Y : R
  t : R
  eps3 : Int
  k_pos : 0 < k
  sg_sq : sg * sg = -3
  sg_p : sg ^ (9 * k) = 1
  step1 : 81 * (-sg) * t ^ 3 = pib * Y
  step3 : Y * A ^ 2 = Bk ^ 3
  step4a : A = (eps3 : R) * pib
  eps3_sq : (eps3 : R) * (eps3 : R) = 1
  step4b : lf ^ 3 * pib = -1
  red : ∀ x : R, x * x = 0 → x = 0

namespace Hyp15

variable {R : Type} [CommRing R] (H : Hyp15 R)

/-- the right side of (15): `σ^{(p-10)/3} ℓ! B_{(p-1)/9}` -/
def xi : R := H.sg ^ (3 * (H.k - 1)) * H.lf * H.Bk

theorem cube_eq : 81 * H.sg * H.t ^ 3 = H.lf ^ 3 * H.Bk ^ 3 := by
  have s1 := H.step1
  have s3 := H.step3
  have s4a := H.step4a
  have e3 := H.eps3_sq
  have s4b := H.step4b
  have hA : H.A ^ 2 = H.pib ^ 2 := by
    rw [s4a]; simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
  have E1 : -81 * H.sg * H.t ^ 3 * H.pib ^ 2 = H.pib * H.Bk ^ 3 := by
    have : 81 * (-H.sg) * H.t ^ 3 * H.A ^ 2 = H.pib * (H.Y * H.A ^ 2) := by rw [s1]; grind
    rw [s3, hA] at this
    grind
  have E2 : 81 * H.sg * H.t ^ 3 * H.pib = -H.Bk ^ 3 := by
    have h := congrArg (fun z => z * H.lf ^ 3) E1
    generalize H.lf ^ 3 = L at *
    grind
  have h := congrArg (fun z => z * H.lf ^ 3) E2
  generalize H.lf ^ 3 = L at *
  grind

theorem xi_cube : H.xi ^ 3 = H.t ^ 3 := by
  have hc := H.cube_eq
  have hs := H.sg_sq
  have hs9 : H.sg ^ 9 = 81 * H.sg := by simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
  have hX : (H.sg ^ (3 * (H.k - 1))) ^ 3 * H.sg ^ 9 = 1 := by
    rw [← pw, ← Semiring.pow_add]
    have : 3 * (H.k - 1) * 3 + 9 = 9 * H.k := by have := H.k_pos; omega
    rw [this]; exact H.sg_p
  unfold xi
  generalize H.sg ^ (3 * (H.k - 1)) = X at *
  generalize H.sg ^ 9 = N at *
  have e : (X * H.lf * H.Bk) ^ 3 = X ^ 3 * (H.lf ^ 3 * H.Bk ^ 3) := by
    simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
  rw [e, ← hc]
  grind

/-- **(15), from the theta side and RVZ.** The cube `t³ = ξ³` is the theta side (Steps 1, 3 and 4 and the assembly of
Step 5), with its sign. Rodriguez Villegas and Zagier give `t² = ξ²`; in a reduced ring that leaves `t = ξ` -/
theorem law15 (hrvz : H.t * H.t = H.xi * H.xi) : H.t = H.xi := by
  have hc := H.xi_cube
  have h1 : (H.t - H.xi) * (H.xi * H.xi) = 0 := by
    have : H.t * H.t * H.t = H.xi * H.xi * H.xi := by
      have e1 : H.xi ^ 3 = H.xi * H.xi * H.xi := by simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
      have e2 : H.t ^ 3 = H.t * H.t * H.t := by simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
      rw [e1, e2] at hc; exact hc.symm
    generalize H.xi * H.xi = Z at *
    grind
  have h2 : ((H.t - H.xi) * H.xi) * ((H.t - H.xi) * H.xi) = 0 := by
    calc ((H.t - H.xi) * H.xi) * ((H.t - H.xi) * H.xi) = (H.t - H.xi) * ((H.t - H.xi) * (H.xi * H.xi)) := by grind
      _ = 0 := by rw [h1]; grind
  have h3 := H.red _ h2
  have h4 : (H.t - H.xi) * (H.t - H.xi) = 0 := by grind
  have := H.red _ h4
  grind

end Hyp15


/-! ## Models: `p = 19` (`t = 0`, `ξ = 0`) and `p = 73` (`t = ξ = 1`) -/

/-- `p = 19 = 3³ - 2³`: `π₁ = 2 - 3ω`... `ω ↦ 7`, `ℓ! = 6! = 17`, `B_2 = 0`, `S_p = 0` -/
def model19 : Hyp15 (Fin 19) where
  k := 2
  sg := 4
  lf := 17
  pib := 12
  A := 7
  Bk := 0
  Y := 0
  t := 0
  eps3 := -1
  k_pos := by decide
  sg_sq := by decide
  sg_p := by decide
  step1 := by decide
  step3 := by decide
  step4a := by decide
  eps3_sq := by decide
  step4b := by decide
  red := by decide

/-- `p = 73`: `ω ↦ 8`, `ℓ! = 24! = 33`, `B_8 = 48`, `t_p = 1` -/
def model73 : Hyp15 (Fin 73) where
  k := 8
  sg := 56
  lf := 33
  pib := 66
  A := 66
  Bk := 48
  Y := 64
  t := 1
  eps3 := 1
  k_pos := by decide
  sg_sq := by decide
  sg_p := by decide
  step1 := by decide
  step3 := by decide
  step4a := by decide
  eps3_sq := by decide
  step4b := by decide
  red := by decide

theorem model19_law15 : model19.t = model19.xi := model19.law15 (by decide)

theorem model73_law15 : model73.t = model73.xi := model73.law15 (by decide)

/-- `ξ` at `p = 73` is 1, and `t_p = 1`: the right side with `σ` for `-σ` is `-1` (the exponent `(p-10)/3 = 21` is odd) -/
theorem mutant_sigma : ¬ (model73.t = (-model73.sg) ^ (3 * (model73.k - 1)) * model73.lf * model73.Bk) := by decide

/-- the cube of the theta side holds for `ξ` and fails for `-ξ`: the sign of `t_p` is the theta side's -/
theorem mutant_sign : ¬ (model73.t = -model73.xi) := by decide

/-- Stickelberger with the wrong sign: `ℓ!³ π̄₁ = +1` fails at `p = 73` -/
theorem mutant_stick : ¬ (model73.lf ^ 3 * model73.pib = 1) := by decide

/-- `A = π̄₁` for `A = (3/p) π̄₁` fails at `p = 19`, where `(3/19) = -1` -/
theorem mutant_hasse : ¬ (model19.A = model19.pib) := by decide

/-- the cube equation with `√-3 ↦ +σ` fails at `p = 73` -/
theorem mutant_cube : ¬ (81 * model73.sg * model73.t ^ 3 = model73.pib * model73.Y) := by decide


/-! ## (14): the phase of `R_p p^{2/3}/g²`

`K` plays the role of `ℂ` with its complex conjugation `cj`; `ω`, `√-3 = s3` and the cubic Gauss sum `g` live in it. -/

structure Hyp14 (K : Type) [CommRing K] where
  cj : K → K
  cj_add : ∀ x y, cj (x + y) = cj x + cj y
  cj_mul : ∀ x y, cj (x * y) = cj x * cj y
  nzd : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0
  p3 : K
  pib : K
  g : K
  R : K
  P2 : K
  u : K
  v : K
  chib : K
  s3 : K
  S : K
  p3_ne : p3 ≠ 0
  pib_ne : pib ≠ 0
  three_ne : (3 : K) ≠ 0
  gg : g * cj g = p3
  g3 : g * g * g = -p3 * pib
  claim : pib * cj R = chib * cj g * R
  chib_cube : chib * chib * chib = 1
  chib_norm : chib * cj chib = 1
  P2_real : cj P2 = P2
  P2_cube : P2 * P2 * P2 = p3 * p3
  hu : g * g * u = R * P2
  s3_conj : cj s3 = -s3
  s3_sq : s3 * s3 = -3
  hv : s3 * chib * v = u
  hS : R * cj R = 27 * S * P2

namespace Hyp14

variable {K : Type} [CommRing K] (H : Hyp14 K)

theorem cancel (H : Hyp14 K) {x y z : K} (hx : x ≠ 0) (h : x * y = x * z) : y = z := by
  have h1 : x * (y - z) = 0 := by grind
  rcases H.nzd _ _ h1 with h0 | h0
  · exact absurd h0 hx
  · grind

theorem mul_ne (H : Hyp14 K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h
  rcases H.nzd _ _ h with h0 | h0 <;> contradiction

theorem cj_ne_zero : H.cj H.g ≠ 0 := by
  intro h
  have := H.gg
  rw [h] at this
  exact H.p3_ne (by grind)

theorem g_sq : H.g * H.g = -H.pib * H.cj H.g := by
  have h := H.g3
  have hg := H.gg
  have : H.p3 * (H.g * H.g) = H.p3 * (-H.pib * H.cj H.g) := by
    calc H.p3 * (H.g * H.g) = H.g * H.g * (H.g * H.cj H.g) := by rw [hg]; grind
      _ = (H.g * H.g * H.g) * H.cj H.g := by grind
      _ = _ := by rw [h]; grind
  exact H.cancel H.p3_ne this

/-- `ū = -χ̄(3) u` -/
theorem cj_u : H.cj H.u = -H.chib * H.u := by
  have e1 := congrArg H.cj H.hu
  rw [H.cj_mul, H.cj_mul, H.cj_mul, H.P2_real] at e1
  have e2 : H.cj H.g * (H.pib * H.cj H.g * H.cj H.u) = H.cj H.g * (H.chib * (H.g * H.g) * H.u) := by
    calc H.cj H.g * (H.pib * H.cj H.g * H.cj H.u) = H.pib * (H.cj H.g * H.cj H.g * H.cj H.u) := by grind
      _ = H.pib * (H.cj H.R * H.P2) := by rw [e1]
      _ = (H.pib * H.cj H.R) * H.P2 := by grind
      _ = (H.chib * H.cj H.g * H.R) * H.P2 := by rw [H.claim]
      _ = H.chib * H.cj H.g * (H.g * H.g * H.u) := by rw [H.hu]; grind
      _ = _ := by grind
  have e3 := H.cancel H.cj_ne_zero e2
  rw [H.g_sq] at e3
  have e4 : (H.pib * H.cj H.g) * H.cj H.u = (H.pib * H.cj H.g) * (-H.chib * H.u) := by grind
  exact H.cancel (H.mul_ne H.pib_ne H.cj_ne_zero) e4

theorem s3_ne : H.s3 ≠ 0 := by
  intro h
  have := H.s3_sq
  rw [h] at this
  exact H.three_ne (by grind)

/-- `v = u / (√-3 χ̄(3))` is real -/
theorem cj_v : H.cj H.v = H.v := by
  have e1 := congrArg H.cj H.hv
  rw [H.cj_mul, H.cj_mul, H.cj_u, H.s3_conj] at e1
  have e2 : H.s3 * (H.cj H.chib * H.cj H.v) = H.s3 * (H.chib * H.chib * H.v) := by
    have := H.hv
    grind
  have e3 := H.cancel H.s3_ne e2
  have := H.chib_cube
  have := H.chib_norm
  calc H.cj H.v = (H.chib * H.cj H.chib) * H.cj H.v := by grind
    _ = H.chib * (H.cj H.chib * H.cj H.v) := by grind
    _ = H.chib * (H.chib * H.chib * H.v) := by rw [e3]
    _ = H.v := by grind

/-- `|u|² = 27 S_p` -/
theorem u_norm : H.u * H.cj H.u = 27 * H.S := by
  have e1 := congrArg H.cj H.hu
  rw [H.cj_mul, H.cj_mul, H.cj_mul, H.P2_real] at e1
  have hg := H.gg
  have hP := H.P2_cube
  have hS := H.hS
  have e2 : (H.p3 * H.p3) * (H.u * H.cj H.u) = (H.p3 * H.p3) * (27 * H.S) := by
    calc (H.p3 * H.p3) * (H.u * H.cj H.u)
        = (H.g * H.cj H.g) * (H.g * H.cj H.g) * (H.u * H.cj H.u) := by rw [hg]
      _ = (H.g * H.g * H.u) * (H.cj H.g * H.cj H.g * H.cj H.u) := by grind
      _ = (H.R * H.P2) * (H.cj H.R * H.P2) := by rw [H.hu, e1]
      _ = (H.R * H.cj H.R) * (H.P2 * H.P2) := by grind
      _ = (27 * H.S) * (H.P2 * H.P2 * H.P2) := by rw [hS]; grind
      _ = _ := by rw [hP]; grind
  exact H.cancel (H.mul_ne H.p3_ne H.p3_ne) e2

/-- `(v)² = 9 S_p`, so `t_p = v/3` has `t_p² = S_p` -/
theorem v_sq : H.v * H.v = 9 * H.S := by
  have h := H.u_norm
  rw [H.cj_u] at h
  have hu := H.hv
  have hc := H.chib_cube
  have hs := H.s3_sq
  have h' : -H.chib * (H.u * H.u) = 27 * H.S := by grind
  rw [← hu] at h'
  have e : 3 * (H.v * H.v) = 3 * (9 * H.S) := by grind
  exact H.cancel H.three_ne e

/-- **(14).** `R_p p^{2/3}/g² = 3√-3 χ̄(3) t_p` with `t_p² = S_p`, and `t_p = ±c` when `S_p = c²` is a square of an
integer (by (13)) -/
theorem law14 (t c : K) (ht : 3 * t = H.v) (hc : H.S = c * c) :
    H.u = 3 * H.s3 * H.chib * t ∧ t * t = H.S ∧ (t = c ∨ t = -c) := by
  have hv := H.v_sq
  have h3 : (3 : K) * 3 ≠ 0 := H.mul_ne H.three_ne H.three_ne
  have e : (3 * 3 : K) * (t * t) = (3 * 3) * H.S := by
    rw [← ht] at hv
    grind
  have htt : t * t = H.S := H.cancel h3 e
  refine ⟨?_, htt, ?_⟩
  · rw [← H.hv, ← ht]; grind
  · have : (t - c) * (t + c) = 0 := by grind
    rcases H.nzd _ _ this with h | h
    · left; grind
    · right; grind

end Hyp14


theorem unit_bound (a b : Int) (h : a * a - a * b + b * b = 1) : -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 := by
  have h1 := Int.sq_nonneg (2 * b - a)
  have h2 := Int.sq_nonneg (2 * a - b)
  have e1 : (2 * b - a) ^ 2 = 4 * (b * b) - 4 * (a * b) + a * a := by grind
  have e2 : (2 * a - b) ^ 2 = 4 * (a * a) - 4 * (a * b) + b * b := by grind
  have p1 : 2 ≤ a → 2 * a ≤ a * a := fun h => Int.mul_le_mul_of_nonneg_right h (by omega)
  have p2 : a ≤ -2 → -2 * a ≤ a * a := fun h => by
    have := Int.mul_le_mul_of_nonneg_right (show 2 ≤ -a by omega) (show 0 ≤ -a by omega)
    grind
  have p3 : 2 ≤ b → 2 * b ≤ b * b := fun h => Int.mul_le_mul_of_nonneg_right h (by omega)
  have p4 : b ≤ -2 → -2 * b ≤ b * b := fun h => by
    have := Int.mul_le_mul_of_nonneg_right (show 2 ≤ -b by omega) (show 0 ≤ -b by omega)
    grind
  rw [e1] at h1
  rw [e2] at h2
  generalize a * a = A at *
  generalize b * b = B at *
  generalize a * b = C at *
  omega

/-- Step 1 of (14): `J = u π̄₁` with `N(J) = N(π̄₁)`, `J ≡ -1` and `π̄₁ ≡ 1 (mod 3)` give `J = -π̄₁` -/
theorem J_eq (J pib u : ZW) (hJ : J = u * pib) (hn : ZW.norm J = ZW.norm pib) (hp : ZW.norm pib ≠ 0)
    (hpib : pib.a % 3 = 1 ∧ pib.b % 3 = 0) (hJ3 : J.a % 3 = 2 ∧ J.b % 3 = 0) : J = -pib := by
  have hu : ZW.norm u = 1 := by
    have := ZW.norm_mul u pib
    rw [← hJ, hn] at this
    have h2 : ZW.norm pib * (ZW.norm u - 1) = 0 := by grind
    rcases Int.mul_eq_zero.mp h2 with h | h
    · exact absurd h hp
    · omega
  have hb := unit_bound u.a u.b (by unfold ZW.norm at hu; exact hu)
  have ha : J.a = u.a * pib.a - u.b * pib.b := by rw [hJ]; rfl
  have hb' : J.b = u.a * pib.b + u.b * pib.a - u.b * pib.b := by rw [hJ]; rfl
  obtain ⟨h1, h2, h3, h4⟩ := hb
  obtain ⟨ua, ub⟩ := u
  obtain ⟨Ja, Jb⟩ := J
  obtain ⟨pa, pb⟩ := pib
  simp only at ha hb' hpib hJ3 h1 h2 h3 h4
  suffices h : Ja = -pa ∧ Jb = -pb by rw [h.1, h.2]; rfl
  have hA : (ua = -1 ∨ ua = 0 ∨ ua = 1) := by omega
  have hB : (ub = -1 ∨ ub = 0 ∨ ub = 1) := by omega
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;> omega


/-! ## (13) -/

theorem nine_sq (S a : Int) (h : 9 * S = a * a) : ∃ c : Int, S = c * c := by
  have h3 : a % 3 = 0 := by
    have hm := Int.mul_emod a a 3
    rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with h0 | h0 | h0
    · exact h0
    · exfalso; rw [h0] at hm; generalize a * a = A at *; omega
    · exfalso; rw [h0] at hm; generalize a * a = A at *; omega
  obtain ⟨c, hc⟩ : ∃ c, a = 3 * c := ⟨a / 3, by omega⟩
  refine ⟨c, ?_⟩
  rw [hc] at h
  have : 9 * S = 9 * (c * c) := by grind
  omega

theorem on_curve (n p : Int) (hp : p = n ^ 3 - (n - 1) ^ 3) : n ^ 3 + (1 - n) ^ 3 = p := by grind

structure Hyp13 (F : Type) [CommRing F] where
  p : Int
  SZ : Int
  a : Int
  S : F
  L : F
  Om : F
  nine_inv : ∃ i : F, 9 * i = 1
  Om_inv : ∃ i : F, Om * i = 1
  Tors : Int → Int → Prop
  S_int : S = (SZ : F)
  rosu : 9 * SZ = a * a
  prop411 : L = 9 * S * Om
  tors_triv : ∀ x y : Int, x ^ 3 + y ^ 3 = p → ¬ Tors x y
  cw : (∃ x y : Int, x ^ 3 + y ^ 3 = p ∧ ¬ Tors x y) → L = 0

namespace Hyp13

variable {F : Type} [CommRing F] (H : Hyp13 F)

/-- **(13).** `S_p` is a square; and `S_p = 0` at `p = n³ - (n-1)³`, where `(n, 1-n)` is a non-torsion point -/
theorem law13 : (∃ c : Int, H.SZ = c * c) ∧ (∀ n : Int, H.p = n ^ 3 - (n - 1) ^ 3 → H.S = 0) := by
  refine ⟨nine_sq H.SZ H.a H.rosu, fun n hn => ?_⟩
  have hpt := on_curve n H.p hn
  have hnt : ¬ H.Tors n (1 - n) := H.tors_triv n (1 - n) hpt
  have hL := H.cw ⟨n, 1 - n, hpt, hnt⟩
  obtain ⟨i, hi⟩ := H.nine_inv
  obtain ⟨o, ho⟩ := H.Om_inv
  have := H.prop411
  rw [hL] at this
  calc H.S = H.S * (9 * i) := by rw [hi]; grind
    _ = (9 * H.S * H.Om) * (i * o) := by
      calc H.S * (9 * i) = H.S * (9 * i) * (H.Om * o) := by rw [ho]; grind
        _ = _ := by grind
    _ = 0 := by rw [← this]; grind

end Hyp13
