import ThetaLaws.Pairing.Check67
import ThetaLaws.Pairing.Law67

/-!
# Law (67): from residues to `ℤ₂`

`Check67.lean` checks the identity on classes mod 64. Here it is carried to every `β ∈ 𝒪_w*` with `λ ≡ 1 (mod 4)` at
each place over 2, through the fields of `Z2Place`: the class of `β` selects a candidate `(t, z₂)`, Hensel's lemma gives
`z₁` and `z₃` with the residues the check used, the residues of `2L₁` and `L₃` fix their valuations, and Serre's
formula turns each Hilbert symbol into the sign the check compared.
-/

namespace ThetaLaws.Pairing

open Z2 P67

/-! ## Facts about the check -/

theorem sqOK_spec {m j : Nat} {w t : Int} (h : sqOK m w j t = true) :
    2 * j + 3 ≤ m ∧ t % 2 = 1 ∧ w % 2 ^ m = 4 ^ j * (t * t) % 2 ^ m := by
  simp only [sqOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem splitOK_spec {m a : Nat} {x o : Int} (h : splitOK m x a o = true) :
    a < m ∧ o % 2 = 1 ∧ x % 2 ^ m = 2 ^ a * o := by
  simp only [splitOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem eps_mod4 (x : Int) : eps (x % 4) = eps x := by
  unfold eps; rw [show x % 4 % 4 = x % 4 by omega]

theorem eps_mod8 (x : Int) : eps (x % 8) = eps x := by
  unfold eps; rw [show x % 8 % 4 = x % 4 by omega]

theorem omg_mod8 (x : Int) : omg (x % 8) = omg x := by
  unfold omg; rw [show x % 8 % 8 = x % 8 by omega]

/-- **No class is missed** -/
theorem of_all {zb : Bool} (h : allClasses zb = true) {b0 b1 : Int} (h0 : 0 ≤ b0 ∧ b0 < 64)
    (h1 : 0 ≤ b1 ∧ b1 < 64) : okClass zb b0 b1 = true := by
  unfold allClasses at h
  rw [List.all_eq_true] at h
  have h2 := h b0.toNat (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h2
  have h3 := h2 b1.toNat (List.mem_range.mpr (by omega))
  rwa [Int.toNat_of_nonneg h0.1, Int.toNat_of_nonneg h1.1] at h3

theorem R2ok_spec {zb : Bool} {b0 b1 : Int} (h : R2ok zb b0 b1 = true) (h1 : wR zb b0 b1 ≠ 1) :
    splitOK 6 (c0R zb b0 b1) (split2 6 (c0R zb b0 b1 % 64)).1 (split2 6 (c0R zb b0 b1 % 64)).2 = true ∧
      (split2 6 (c0R zb b0 b1 % 64)).1 + 2 ≤ 6 := by
  simp only [R2ok, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h | h
  · exact absurd h h1
  · exact h

theorem cand_ok {zb : Bool} {c : Cand} (hc : c ∈ cands zb) :
    sqOK 6 (XE zb c) c.j1 c.t1 = true ∧ splitOK (5 - c.j1) (L3E zb c) c.v3 c.o3 = true := by
  have h := List.all_eq_true.mp (cands_ok zb) c hc
  simp only [candOK, Bool.and_eq_true] at h
  exact h

/-! ## Congruences over `ℤ₂` -/

/-- push `ℤ → ℤ₂` through sums, products and powers -/
syntax "push_cast2" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| push_cast2 $[$loc]?) =>
    `(tactic| simp only [Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_sub, Lean.Grind.Ring.intCast_mul,
      Lean.Grind.Ring.intCast_neg, Lean.Grind.Ring.intCast_pow, Z2.cast_ofNat] $[$loc]?)

/-- build `x ≡ y (mod 2^k)` from the congruences of the leaves -/
macro "cong_tac2" : tactic =>
  `(tactic| repeat'
    (first
      | assumption
      | exact cong_refl _ _
      | apply cong_add
      | apply cong_sub
      | apply cong_mul
      | apply cong_neg
      | apply cong_pow
      | exact cong_of_eq (by grind)))

namespace Z2Place

variable {A : Z2} (P : Z2Place A)

/-- `D_Λ`: `z₁² − z₂² = e₂t²` and `λz₂² − z₃² = λst²`, `e₂ = −10 − z`, `s = 2z − 1` -/
def onD (lam Z1 Z2 Z3 T : A.O) : Prop :=
  Z1 * Z1 - Z2 * Z2 = (-10 - P.z) * (T * T) ∧ lam * (Z2 * Z2) - Z3 * Z3 = lam * (2 * P.z - 1) * (T * T)

/-- `2L₁ = 2β₀z₂ − 2z₃ − s(2β₁)t`, on `c₀ = 2β₀`, `c₁ = 2β₁` -/
def L1x2 (c0 c1 Z2 Z3 T : A.O) : A.O := c0 * Z2 - 2 * Z3 - (2 * P.z - 1) * c1 * T

/-- `L₃ = 2z z₁ + z³z₂ − e₂t` -/
def L3 (Z1 Z2 T : A.O) : A.O := 2 * P.z * Z1 + P.z ^ 3 * Z2 - (-10 - P.z) * T

/-- `A_v = (L₁L₃(P), λ) = (2 · 2L₁ · L₃, λ)`, as 4 is a square -/
def Av (lam c0 c1 Z1 Z2 Z3 T : A.O) : Int := P.hil (2 * P.L1x2 c0 c1 Z2 Z3 T * P.L3 Z1 Z2 T) lam

/-- `(2z, λ)(β₀, −sλ) = (2z, λ)(2 · 2β₀, −sλ)`, the factors of `R_v` in `ℚ₂` -/
def R12 (lam c0 : A.O) : Int := P.hil (2 * P.z) lam * P.hil (2 * c0) (-(2 * P.z - 1) * lam)

/-- a congruence to `2^a o`, `o` odd, splits off `2^a` -/
theorem split_of {m a : Nat} {x : A.O} {E o : Int} (h : A.cong m x (E : A.O)) (hs : splitOK m E a o = true) :
    ∃ u, x = ((2 ^ a : Int) : A.O) * u ∧ A.cong (m - a) u (o : A.O) ∧ P.red 1 u = 1 := by
  obtain ⟨ha, ho, he⟩ := splitOK_spec hs
  have h' : A.cong m x ((2 ^ a * o : Int) : A.O) :=
    cong_trans h (cong_int (by rw [← he, Int.emod_emod]))
  obtain ⟨u, rfl, hu⟩ := Z2.split ha h'
  refine ⟨u, rfl, hu, ?_⟩
  rw [P.red_low (by omega) hu, show (2 : Int) ^ 1 = 2 by decide, ho]

/-- `(2^a u, λ) = (−1)^(a ω(λ))` for `λ ≡ 1 (mod 4)` -/
theorem hil_lam {a : Nat} {u lam : A.O} (hu : P.red 1 u = 1) (hl : P.red 2 lam = 1) :
    P.hil (((2 ^ a : Int) : A.O) * u) lam = sgn ((a : Int) * omg (P.red 3 lam)) := by
  have h1 : P.red 1 lam = 1 := by
    have := P.red_low (k := 2) (j := 1) (by omega) (P.lift 2 lam)
    rw [hl] at this; rw [this]; decide
  have e : lam = ((2 ^ 0 : Int) : A.O) * lam := by
    rw [show (2 : Int) ^ 0 = 1 by decide, Lean.Grind.Ring.intCast_one]; grind
  rw [e, P.hil_val a 0 u lam hu h1, ← e, hl]
  simp only [eps, show ¬((1 : Int) % 4 = 3) by decide, ↓reduceIte, Int.mul_zero, Int.zero_add, Int.ofNat_zero,
    Int.zero_mul, Int.add_zero]

/-- `red 1 (u u') = 1` for units -/
theorem unit_mul {u u' : A.O} (hu : P.red 1 u = 1) (hu' : P.red 1 u' = 1) : P.red 1 (u * u') = 1 := by
  have c := cong_mul (P.lift 1 u) (P.lift 1 u')
  rw [hu, hu'] at c
  have c2 : A.cong 1 (u * u') ((1 : Int) : A.O) :=
    cong_trans c (cong_of_eq (by rw [← Lean.Grind.Ring.intCast_mul, Int.one_mul]))
  rw [P.red_of_cong c2]; decide

end Z2Place

/-! ## The identity at one class -/

namespace Z2Place

variable {A : Z2} (P : Z2Place A)

/-- **The local identity at one class**: if `z, λ, 2β₀, 2β₁` have the residues of a class mod 64 with `λ ≡ 1 (mod 4)`,
there is a point of `D_Λ(ℚ₂)` with `L₁L₃ ≠ 0` and `A_v = (2z, λ)(β₀, −sλ) · critW`, and `β` is a unit -/
theorem core (zb : Bool) (hz : A.cong 6 P.z (zr zb : A.O)) {lam c0 c1 : A.O} {b0 b1 : Int}
    (hl : A.cong 6 lam (lamR zb b0 b1 : A.O)) (hc0 : A.cong 6 c0 (c0R zb b0 b1 : A.O))
    (hc1 : A.cong 6 c1 (c1R zb b0 b1 : A.O)) (hne : c0 ≠ 0) (h4 : lamR zb b0 b1 % 4 = 1)
    (hok : okClass zb b0 b1 = true) :
    unitW zb (b0 % 8) (b1 % 8) = true ∧ ∃ Z1 Z2 Z3 T, P.onD lam Z1 Z2 Z3 T ∧
      2 * P.L1x2 c0 c1 Z2 Z3 T * P.L3 Z1 Z2 T ≠ 0 ∧
      P.Av lam c0 c1 Z1 Z2 Z3 T = P.R12 lam c0 * critW zb (b0 % 8) (b1 % 8) := by
  simp only [okClass, h4, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hu, hw⟩, hR2⟩, hany⟩ := hok
  refine ⟨hu, ?_⟩
  obtain ⟨c, hc, hcand⟩ := List.any_eq_true.mp hany
  obtain ⟨j3, t3, a1, o1, hW⟩ : ∃ j3 t3 a1 o1, okCandW zb b0 b1 c j3 t3 a1 o1 = true := ⟨_, _, _, _, hcand⟩
  simp only [okCandW, Bool.and_eq_true, beq_iff_eq] at hW
  obtain ⟨⟨hsq3, hsp1⟩, hval⟩ := hW
  obtain ⟨hsq1, hsp3⟩ := cand_ok hc
  obtain ⟨hj1, ht1, hX⟩ := sqOK_spec hsq1
  obtain ⟨hj3, ht3, hq⟩ := sqOK_spec hsq3
  -- the residue of `λ`
  have hl2 : P.red 2 lam = 1 := by rw [P.red_low (by omega) hl]; omega
  have hl3 : P.red 3 lam = lamR zb b0 b1 % 8 := P.red_low (by omega) hl
  -- `z₁`
  have hXc : A.cong 6 ((c.Z2 : A.O) * c.Z2 + (-10 - P.z) * c.T * c.T) (XE zb c : A.O) := by
    unfold XE e2R; push_cast2; cong_tac2
  obtain ⟨Z1, hZ1, hZ1c⟩ := P.hensel 6 c.j1 _ c.t1 hj1 ht1 (by rw [P.red_of_cong hXc]; exact hX)
  -- `L₃`
  have hz5 : A.cong (6 - c.j1 - 1) P.z (zr zb : A.O) := cong_mono (by omega) hz
  have hL3c : A.cong (6 - c.j1 - 1) (P.L3 Z1 c.Z2 c.T) (L3E zb c : A.O) := by
    unfold L3 L3E e2R; push_cast2; push_cast2 at hZ1c; cong_tac2
  obtain ⟨u3, hu3e, -, hu3⟩ := P.split_of (show A.cong (5 - c.j1) _ _ by
    rw [show 5 - c.j1 = 6 - c.j1 - 1 by omega]; exact hL3c) hsp3
  -- `z₃`
  have hqc : A.cong 6 (lam * ((c.Z2 : A.O) * c.Z2 - (2 * P.z - 1) * c.T * c.T)) (qE zb b0 b1 c : A.O) := by
    unfold qE sR; push_cast2; cong_tac2
  obtain ⟨Z3, hZ3, hZ3c⟩ := P.hensel 6 j3 _ t3 hj3 ht3 (by rw [P.red_of_cong hqc]; exact hq)
  -- `2L₁`
  have h2Z3 : A.cong (6 - j3) (2 * Z3) (2 * (((2 ^ j3 * t3 : Int)) : A.O)) := by
    have := cong_two hZ3c
    rwa [show 6 - j3 - 1 + 1 = 6 - j3 by omega] at this
  have hz6 : A.cong (6 - j3) P.z (zr zb : A.O) := cong_mono (by omega) hz
  have hc06 : A.cong (6 - j3) c0 (c0R zb b0 b1 : A.O) := cong_mono (by omega) hc0
  have hc16 : A.cong (6 - j3) c1 (c1R zb b0 b1 : A.O) := cong_mono (by omega) hc1
  have hL1c : A.cong (6 - j3) (P.L1x2 c0 c1 c.Z2 Z3 c.T) (rhoE zb b0 b1 c j3 t3 : A.O) := by
    unfold L1x2 rhoE sR; push_cast2; push_cast2 at h2Z3; cong_tac2
  obtain ⟨u1, hu1e, -, hu1⟩ := P.split_of hL1c hsp1
  refine ⟨Z1, c.Z2, Z3, c.T, ⟨by rw [hZ1]; grind, by rw [hZ3]; grind⟩, ?_⟩
  -- the product
  have hprod : 2 * P.L1x2 c0 c1 c.Z2 Z3 c.T * P.L3 Z1 c.Z2 c.T =
      ((2 ^ (1 + a1 + c.v3) : Int) : A.O) * (u1 * u3) := by
    rw [hu1e, hu3e, cast_pow_add, cast_pow_add, show (2 : Int) ^ 1 = 2 by decide, Lean.Grind.Ring.intCast_ofNat]
    grind
  have hU := P.unit_mul hu1 hu3
  refine ⟨by rw [hprod]; exact P.ne_zero hU, ?_⟩
  unfold Av R12
  rw [hprod, P.hil_lam hU hl2, hl3, omg_mod8]
  -- `(2z, λ)`
  have h2z : A.cong 6 (2 * P.z) ((2 * zr zb : Int) : A.O) := by push_cast2; cong_tac2
  obtain ⟨uz, huze, -, huz⟩ := P.split_of h2z (vz_ok zb)
  have hR1v : P.hil (2 * P.z) lam = sgn ((vz zb : Int) * omg (lamR zb b0 b1)) := by
    rw [huze, P.hil_lam huz hl2, hl3, omg_mod8]
  -- `(β₀, −sλ)`
  have hwc : A.cong 6 (-(2 * P.z - 1) * lam) ((-sR zb * lamR zb b0 b1 : Int) : A.O) := by
    unfold sR; push_cast2; cong_tac2
  have hw3 : P.red 3 (-(2 * P.z - 1) * lam) = wR zb b0 b1 := P.red_low (by omega) hwc
  have hw2 : P.red 2 (-(2 * P.z - 1) * lam) = (-sR zb * lamR zb b0 b1) % 4 := P.red_low (by omega) hwc
  have hw1 : P.red 1 (-(2 * P.z - 1) * lam) = 1 := by
    rw [P.red_low (by omega) hwc]; unfold wR at hw; omega
  have eW : -(2 * P.z - 1) * lam = ((2 ^ 0 : Int) : A.O) * (-(2 * P.z - 1) * lam) := by
    rw [show (2 : Int) ^ 0 = 1 by decide, Lean.Grind.Ring.intCast_one]; grind
  have hR2v : P.hil (2 * c0) (-(2 * P.z - 1) * lam) = R2 zb b0 b1 := by
    unfold R2
    by_cases h1 : wR zb b0 b1 = 1
    · obtain ⟨a, u, hu1', rfl⟩ := P.val c0 hne
      have e2 : 2 * (((2 ^ a : Int) : A.O) * u) = ((2 ^ (a + 1) : Int) : A.O) * u := by rw [cast_pow_succ]; grind
      rw [e2, eW, P.hil_val _ _ _ _ hu1' hw1, hw3, hw2, h1]
      simp only [↓reduceIte]
      rw [show (-sR zb * lamR zb b0 b1) % 4 = 1 by unfold wR at h1; omega]
      simp [sgn, show eps 1 = 0 by decide, show omg 1 = 0 by decide]
    · obtain ⟨hs, hd⟩ := R2ok_spec hR2 h1
      obtain ⟨u, hce, hu, hu1'⟩ := P.split_of hc0 hs
      have hu2 := P.red_low (j := 2) (by omega) hu
      rw [show (2 : Int) ^ 2 = 4 by decide] at hu2
      have e2 : 2 * (((2 ^ (split2 6 (c0R zb b0 b1 % 64)).1 : Int) : A.O) * u) =
          ((2 ^ ((split2 6 (c0R zb b0 b1 % 64)).1 + 1) : Int) : A.O) * u := by rw [cast_pow_succ]; grind
      rw [hce, e2, eW, P.hil_val _ _ _ _ hu1' hw1, hw3, hw2, hu2]
      simp only [h1, ↓reduceIte, Int.ofNat_zero, Int.zero_mul, Int.add_zero]
      rw [eps_mod4, eps_mod4]
      unfold wR; rw [eps_mod8]
  rw [hR1v, hR2v]
  unfold Rv at hval
  exact hval

end Z2Place

/-! ## The two places -/

/-- the place over `z₇`: `z ≡ 38 (mod 64)`, `M_w = ℚ₂(σ)` ramified, `β = b₀ + b₁σ` -/
structure AtZ (A : Z2) extends Z2Place A where
  z_red : red 6 z = 38
  /-- **the criterion in `M_w`**: for a unit `β = b₀ + b₁σ`, `(γσ, β)_w = (γσ/4, β)_w` is 1 exactly when
  `β ≡ x² − (γσ/4)y² (mod 8)` (`P67.critW`; the mask is recomputed from `γσ mod 32` by `P67.wMask_ok`, and it is a
  subgroup of index 2 of the units mod 8 by `P67.wMask_group`). It stands for the definition of the Hilbert symbol, the
  local square theorem in `M_w` (`1 + 8𝒪_w ⊂ 𝒪_w*²`, O'Meara 63:1, as `8 = π⁶`), and the ramification of
  `M_w(√γσ)/M_w`, so that the unit norms have index 2. -/
  hilW_unit : ∀ b0 b1 : A.O, unitW false (red 3 b0) (red 3 b1) = true →
    hilW b0 b1 = critW false (red 3 b0) (red 3 b1)

/-- the place over `z̄₇`: `z ≡ 27 (mod 64)`, `M_w` unramified, `β = b₀ + b₁ω`, `ω = (1 + σ)/2`, `N(ω) = 1/z` -/
structure AtZb (A : Z2) extends Z2Place A where
  z_red : red 6 z = 27
  /-- `1/z`, `z` a unit here -/
  zinv : A.O
  hzinv : z * zinv = 1
  /-- **the criterion in `M_w`**: for a unit `β = b₀ + b₁ω`, `(γσ, β)_w` is 1 exactly when `β ≡ x² − γσy² (mod 8)`,
  with the same checks and citations as at `z₇` (`1 + 8𝒪_w ⊂ 𝒪_w*²` as `M_w` is unramified) -/
  hilW_unit : ∀ b0 b1 : A.O, unitW true (red 3 b0) (red 3 b1) = true →
    hilW b0 b1 = critW true (red 3 b0) (red 3 b1)

namespace Z2Place

variable {A : Z2} (P : Z2Place A)

theorem cong_z {r : Int} (h : P.red 6 P.z = r) : A.cong 6 P.z (r : A.O) := by
  have := P.lift 6 P.z; rwa [h] at this

omit P in
theorem lamR_cong {zb : Bool} {lam : A.O} {b0 b1 : Int} (h : A.cong 6 lam (lamI zb b0 b1 : A.O)) :
    A.cong 6 lam (lamR zb b0 b1 : A.O) := by
  have e := cong_emod (A := A) 6 (lamI zb b0 b1)
  rw [show (2 : Int) ^ 6 = 64 by decide] at e
  exact cong_trans h e

theorem class_range (x : A.O) : 0 ≤ P.red 6 x ∧ P.red 6 x < 64 := P.red_range 6 x

theorem red3 (x : A.O) : P.red 3 x = P.red 6 x % 8 := by
  rw [P.red_low (j := 3) (by omega) (P.lift 6 x)]; rfl

theorem lam4 {zb : Bool} {lam : A.O} {b0 b1 : Int} (h : A.cong 6 lam (lamR zb b0 b1 : A.O))
    (h4 : P.red 2 lam = 1) : lamR zb b0 b1 % 4 = 1 := by
  rw [P.red_low (j := 2) (by omega) h] at h4; exact h4

include P in
theorem two_mul_ne {x : A.O} (h : x ≠ 0) : 2 * x ≠ 0 := by
  obtain ⟨a, u, hu, rfl⟩ := P.val x h
  have e : 2 * (((2 ^ a : Int) : A.O) * u) = ((2 ^ (a + 1) : Int) : A.O) * u := by rw [cast_pow_succ]; grind
  rw [e]; exact P.ne_zero hu

end Z2Place

namespace AtZ

variable {A : Z2} (P : AtZ A)

/-- `λ = N(β) = b₀² − sb₁²` -/
def lam (b0 b1 : A.O) : A.O := b0 * b0 - (2 * P.z - 1) * b1 * b1

/-- **The local identity at `z₇`**: for `β = b₀ + b₁σ` with `λ ≡ 1 (mod 4)` and `β₀ = b₀ ≠ 0`, `D_Λ` has a point over
`ℚ₂` with `L₁L₃ ≠ 0`, and there `A_v = R_v` -/
theorem identity (b0 b1 : A.O) (h4 : P.red 2 (P.lam b0 b1) = 1) (hne : b0 ≠ 0) :
    ∃ Z1 Z2 Z3 T, P.onD (P.lam b0 b1) Z1 Z2 Z3 T ∧ 2 * P.L1x2 (2 * b0) (2 * b1) Z2 Z3 T * P.L3 Z1 Z2 T ≠ 0 ∧
      P.Av (P.lam b0 b1) (2 * b0) (2 * b1) Z1 Z2 Z3 T = P.R12 (P.lam b0 b1) (2 * b0) * P.hilW b0 b1 := by
  have hz : A.cong 6 P.z (zr false : A.O) := P.cong_z P.z_red
  have hb0 := P.lift 6 b0
  have hb1 := P.lift 6 b1
  have hl : A.cong 6 (P.lam b0 b1) (lamR false (P.red 6 b0) (P.red 6 b1) : A.O) := by
    apply Z2Place.lamR_cong; unfold lam lamI sR; push_cast2; cong_tac2
  have hc0 : A.cong 6 (2 * b0) (c0R false (P.red 6 b0) (P.red 6 b1) : A.O) := by unfold c0R; push_cast2; cong_tac2
  have hc1 : A.cong 6 (2 * b1) (c1R false (P.red 6 b0) (P.red 6 b1) : A.O) := by unfold c1R; push_cast2; cong_tac2
  obtain ⟨hu, Z1, Z2, Z3, T, hD, hnz, hA⟩ := P.core false hz hl hc0 hc1 (P.two_mul_ne hne) (P.lam4 hl h4)
    (of_all checkZ (P.class_range b0) (P.class_range b1))
  rw [← P.red3, ← P.red3] at hu hA
  exact ⟨Z1, Z2, Z3, T, hD, hnz, by rw [hA, P.hilW_unit b0 b1 hu]⟩

end AtZ

namespace AtZb

variable {A : Z2} (P : AtZb A)

/-- `λ = N(β) = b₀² + b₀b₁ + b₁²/z` -/
def lam (b0 b1 : A.O) : A.O := b0 * b0 + b0 * b1 + P.zinv * b1 * b1

theorem cong_zinv : A.cong 6 P.zinv (zir : A.O) := by
  have hz : A.cong 6 P.z (zr true : A.O) := P.cong_z P.z_red
  have h1 : A.cong 6 ((zir : Int) * P.z) ((zir * zr true : Int) : A.O) := by push_cast2; cong_tac2
  obtain ⟨e, he⟩ := cong_trans h1 (cong_int (k := 6) (b := 1) (by decide))
  refine ⟨-(e * P.zinv), ?_⟩
  have := P.hzinv
  rw [Lean.Grind.Ring.intCast_one] at he
  grind

/-- **The local identity at `z̄₇`**: for `β = b₀ + b₁ω` with `λ ≡ 1 (mod 4)` and `2β₀ = 2b₀ + b₁ ≠ 0`, `D_Λ` has a
point over `ℚ₂` with `L₁L₃ ≠ 0`, and there `A_v = R_v` -/
theorem identity (b0 b1 : A.O) (h4 : P.red 2 (P.lam b0 b1) = 1) (hne : 2 * b0 + b1 ≠ 0) :
    ∃ Z1 Z2 Z3 T, P.onD (P.lam b0 b1) Z1 Z2 Z3 T ∧ 2 * P.L1x2 (2 * b0 + b1) b1 Z2 Z3 T * P.L3 Z1 Z2 T ≠ 0 ∧
      P.Av (P.lam b0 b1) (2 * b0 + b1) b1 Z1 Z2 Z3 T = P.R12 (P.lam b0 b1) (2 * b0 + b1) * P.hilW b0 b1 := by
  have hz : A.cong 6 P.z (zr true : A.O) := P.cong_z P.z_red
  have hzi := P.cong_zinv
  have hb0 := P.lift 6 b0
  have hb1 := P.lift 6 b1
  have hl : A.cong 6 (P.lam b0 b1) (lamR true (P.red 6 b0) (P.red 6 b1) : A.O) := by
    apply Z2Place.lamR_cong; unfold lam lamI; push_cast2; cong_tac2
  have hc0 : A.cong 6 (2 * b0 + b1) (c0R true (P.red 6 b0) (P.red 6 b1) : A.O) := by
    unfold c0R; push_cast2; cong_tac2
  have hc1 : A.cong 6 b1 (c1R true (P.red 6 b0) (P.red 6 b1) : A.O) := by unfold c1R; exact hb1
  obtain ⟨hu, Z1, Z2, Z3, T, hD, hnz, hA⟩ := P.core true hz hl hc0 hc1 hne (P.lam4 hl h4)
    (of_all checkZb (P.class_range b0) (P.class_range b1))
  rw [← P.red3, ← P.red3] at hu hA
  exact ⟨Z1, Z2, Z3, T, hD, hnz, by rw [hA, P.hilW_unit b0 b1 hu]⟩

end AtZb

/-! ## Law (67) -/

/-- **The local data of Section 8 at the two places over 2.** `β` has coordinates `b₀, b₁` in `𝒪_w = ℤ₂[σ]` over `z₇`
and `d₀, d₁` in `𝒪_w = ℤ₂[ω]` over `z̄₇`; `λ ≡ 1 (mod 4)` at both, and `β₀ ≠ 0`, as `β` is prime to `σ`. `R_v` is the
product of its three symbols, and `A_v` is `(L₁L₃(P_v), λ)_v` at any point `P_v` of `D_Λ(ℚ₂)` with `L₁L₃(P_v) ≠ 0`, as
in Cassels's formula (two-adic.md, Section 8: `A_v = (L₁L₃(P_v), λ)_v, P_v ∈ D_Λ(K_v)`). -/
structure AtTwo67 (S : Signs67) where
  A1 : Z2
  A2 : Z2
  Pz : AtZ A1
  Pzb : AtZb A2
  b0 : A1.O
  b1 : A1.O
  d0 : A2.O
  d1 : A2.O
  lam_z : Pz.red 2 (Pz.lam b0 b1) = 1
  lam_zb : Pzb.red 2 (Pzb.lam d0 d1) = 1
  b0_ne : b0 ≠ 0
  d0_ne : 2 * d0 + d1 ≠ 0
  hRz : S.Rz = Pz.R12 (Pz.lam b0 b1) (2 * b0) * Pz.hilW b0 b1
  hRzb : S.Rzb = Pzb.R12 (Pzb.lam d0 d1) (2 * d0 + d1) * Pzb.hilW d0 d1
  hAz : ∀ Z1 Z2 Z3 T, Pz.onD (Pz.lam b0 b1) Z1 Z2 Z3 T →
    2 * Pz.L1x2 (2 * b0) (2 * b1) Z2 Z3 T * Pz.L3 Z1 Z2 T ≠ 0 →
      S.Az = Pz.Av (Pz.lam b0 b1) (2 * b0) (2 * b1) Z1 Z2 Z3 T
  hAzb : ∀ Z1 Z2 Z3 T, Pzb.onD (Pzb.lam d0 d1) Z1 Z2 Z3 T →
    2 * Pzb.L1x2 (2 * d0 + d1) d1 Z2 Z3 T * Pzb.L3 Z1 Z2 T ≠ 0 →
      S.Azb = Pzb.Av (Pzb.lam d0 d1) (2 * d0 + d1) d1 Z1 Z2 Z3 T

/-- **`A_v = R_v` at both places over 2**, the finite check of `cassels7.py` -/
theorem localIdentity67 (S : Signs67) (T : AtTwo67 S) : LocalIdentity67 S where
  atZ := by
    obtain ⟨Z1, Z2, Z3, T', hD, hnz, hA⟩ := T.Pz.identity T.b0 T.b1 T.lam_z T.b0_ne
    rw [T.hAz Z1 Z2 Z3 T' hD hnz, hA, T.hRz]
  atZb := by
    obtain ⟨Z1, Z2, Z3, T', hD, hnz, hA⟩ := T.Pzb.identity T.d0 T.d1 T.lam_zb T.d0_ne
    rw [T.hAzb Z1 Z2 Z3 T' hD hnz, hA, T.hRzb]

/-- **Law (67)**: `W(p) ≡ 4 (mod 8) ⟺ (√−7/𝔭)₄ = −(z₇/𝔭)`. Formalized with the hypotheses `Sha67` (Cassels, Lemmas 5
and 8, Burungale–Tian, Burungale–Flach), `CasselsFormula67`, `Reciprocity67`, and `AtTwo67`, the local data at the
places over 2, with the facts about `ℤ₂` and `M_w` in `Z2Place`, `AtZ` and `AtZb`. -/
theorem law67 (S : Signs67) (H : Sha67 S) (C : CasselsFormula67 S) (R : Reciprocity67 S) (T : AtTwo67 S) :
    H.W % 8 = 4 ↔ S.quart = -S.zsym :=
  law67_of_identity S H C R (localIdentity67 S T)

end ThetaLaws.Pairing
