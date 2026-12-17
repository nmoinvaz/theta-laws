import ThetaLaws.Integrality.Gauss3
import ThetaLaws.Integrality.Join
import ThetaLaws.Integrality.LemmaL

/-!
# The hypotheses of the integrality theorems can hold

Models over `ℚ(i)` with `v = v₃ ∘ N` (`Gauss3.lean`):

* `settingV`: a `TheoremV.Setting` with `J_n = 3^{2n}(1 - 3^n)`, nonzero for `n ≥ 1` and tending to 0, and
  `ν_n = 2 ⋅ 3^{2n}(1 - 3^n)`; `v(λ) = 2`, so the scale is not 0.
* `cstar_model`: every premise of `theoremCstar_V` at `P = 2`, with `A ≠ B`.
* `settingL`: a `LemmaL.Setting` at `d = 5` (`N = 4`, `ζ = i`), `w₀ = 3`, where Lemma L's bound `v(Y) ≥ 2u` is attained.
-/

namespace ThetaLaws.Integrality.Models

open Lean.Grind ThetaLaws.Integrality ThetaLaws.Integrality.TheoremI ThetaLaws.Integrality.TheoremV
open ThetaLaws.Integrality.Gauss3 ThetaLaws.Integrality.Gauss3.GI
open ThetaLaws.Integrality.TheoremCstar (peval)

/-! ## Valuations of the constants -/

theorem nrm_nat (n : Nat) : nrm (OfNat.ofNat n) = ((n * n : Nat) : Int) := by
  simp only [nrm, re_ofNat, im_ofNat]; rw [Rat.intCast_natCast]; grind

theorem vG_nat (n : Nat) (hn : 0 < n) : vG (OfNat.ofNat n) = 2 * v3 n := by
  rw [vG, nrm_nat, vQ_intCast, vZ_nat, v3_mul hn hn]; omega

theorem vG_three : vG 3 = 2 := by
  have h := v3_unique 1 1 (by decide); simp only [Nat.pow_one, Nat.mul_one] at h; rw [vG_nat 3 (by decide), h]; rfl

theorem vG_two : vG 2 = 0 := by
  have h := v3_unique 0 2 (by decide); simp only [Nat.pow_zero, Nat.one_mul] at h; rw [vG_nat 2 (by decide), h]; rfl

theorem vG_four : vG 4 = 0 := by
  have h := v3_unique 0 4 (by decide); simp only [Nat.pow_zero, Nat.one_mul] at h; rw [vG_nat 4 (by decide), h]; rfl

theorem ne_of_re {x : GI} (h : x.re ≠ 0) : x ≠ 0 := fun e => h (by rw [e]; rfl)

theorem three_ne : (3 : GI) ≠ 0 := ne_of_re (by simp <;> grind)
theorem two_ne : (2 : GI) ≠ 0 := ne_of_re (by simp <;> grind)
theorem four_ne : (4 : GI) ≠ 0 := ne_of_re (by simp <;> grind)

theorem pow_ne {x : GI} (hx : x ≠ 0) : ∀ n : Nat, x ^ n ≠ 0
  | 0 => ne_of_re (by rw [pow_zero']; simp)
  | n + 1 => fun h => by
    rw [pow_succ'] at h
    rcases GI.domain _ _ h with h | h
    · exact pow_ne hx n h
    · exact hx h

theorem vG_pow {x : GI} (hx : x ≠ 0) : ∀ n : Nat, vG (x ^ n) = n * vG x
  | 0 => by rw [pow_zero', vG_one]; simp
  | n + 1 => by rw [pow_succ', vG_mul (pow_ne hx n) hx, vG_pow hx n]; simp only [Int.natCast_add]; grind

theorem inv_ne {x : GI} (hx : x ≠ 0) : inv x ≠ 0 := fun h => by
  have := mul_inv hx; rw [h] at this; exact absurd (congrArg GI.re this) (by simp; grind)

theorem vG_inv {x : GI} (hx : x ≠ 0) : vG (inv x) = - vG x := by
  have := vG_mul hx (inv_ne hx); rw [mul_inv hx, vG_one] at this; omega

theorem pow_mul_one {a b : GI} (h : a * b = 1) : ∀ n : Nat, a ^ n * b ^ n = 1
  | 0 => by rw [pow_zero', pow_zero']; exact ext' (by simp <;> grind) (by simp <;> grind)
  | n + 1 => by
    rw [pow_succ', pow_succ']
    have := pow_mul_one h n
    grind

/-! ## `Ge` arithmetic -/

theorem ge_mul {x y : GI} {a b : Int} (hx : Ge vG x a) (hy : Ge vG y b) : Ge vG (x * y) (a + b) := by
  by_cases hx0 : x = 0
  · exact Or.inl (by rw [hx0]; grind)
  by_cases hy0 : y = 0
  · exact Or.inl (by rw [hy0]; grind)
  exact Or.inr (by rw [vG_mul hx0 hy0]; have := hx.resolve_left hx0; have := hy.resolve_left hy0; omega)

theorem ge_mono {x : GI} {a b : Int} (hx : Ge vG x a) (h : b ≤ a) : Ge vG x b :=
  hx.elim Or.inl (fun h' => Or.inr (by omega))

theorem ge_pow {x : GI} {a : Int} (hx : Ge vG x a) : ∀ n : Nat, Ge vG (x ^ n) (n * a)
  | 0 => Or.inr (by rw [pow_zero', vG_one]; simp)
  | n + 1 => by rw [pow_succ']; exact ge_mono (ge_mul (ge_pow hx n) hx) (by simp only [Int.natCast_add]; grind)

theorem ge_neg {x : GI} {a : Int} (hx : Ge vG x a) : Ge vG (-x) a :=
  hx.elim (fun h => Or.inl (by rw [h]; grind)) (fun h => Or.inr (by rw [vG_neg]; exact h))

theorem ge_sub {x y : GI} {a : Int} (hx : Ge vG x a) (hy : Ge vG y a) : Ge vG (x - y) a := by
  rw [show x - y = x + -y by grind]; exact ge_add hx (ge_neg hy)

theorem ge_one : Ge vG (1 : GI) 0 := Or.inr (by rw [vG_one]; decide)
theorem ge_three : Ge vG (3 : GI) 2 := Or.inr (by rw [vG_three]; decide)
theorem ge_two : Ge vG (2 : GI) 0 := Or.inr (by rw [vG_two]; decide)

/-- `1 - 3^n` is a unit for `n ≥ 1`, so it is not 0 -/
theorem one_sub_ne (n : Nat) (hn : 1 ≤ n) : (1 : GI) - 3 ^ n ≠ 0 := by
  intro h
  have h1 : (3 : GI) ^ n = 1 := by grind
  have := vG_pow three_ne n
  rw [h1, vG_one, vG_three] at this
  omega

/-! ## Theorem V -/

/-- `λ̄⁻¹`, `ψ`-values and units of the model -/
def lambi : GI := 3
def Lfin (n : Nat) : GI := 3 ^ n
def Fn (n : Nat) : GI := 1 - 1 * lambi ^ n
def KF (n : Nat) : GI := 1 - 1 * 1 * lambi ^ n
def lp (n : Nat) : GI := inv 3 ^ n
def eps (n : Nat) : GI := lp n ^ 1 * 1
def epsi (n : Nat) : GI := 3 ^ n
def Jv (n : Nat) : GI := 1 * 1 ^ n * 1 * 1 * 1 * epsi n * Fn n * Lfin n * 1 ^ n
def nuv (n : Nat) : GI := 1 ^ n * (1 * 3 ^ (1 * n) * 1 * 1) * (1 * 1 * 1 ^ n) * KF n * (2 * Lfin n)

theorem ge_three_pow (n : Nat) : Ge vG ((3 : GI) ^ n) 0 := ge_mono (ge_pow ge_three n) (by omega)

theorem ge_Fn (n : Nat) : Ge vG (Fn n) 0 := by
  unfold Fn lambi
  exact ge_sub ge_one (ge_mono (ge_mul ge_one (ge_three_pow n)) (by omega))

theorem ge_KF (n : Nat) : Ge vG (KF n) 0 := by
  unfold KF lambi
  exact ge_sub ge_one (ge_mono (ge_mul (ge_mul ge_one ge_one) (ge_three_pow n)) (by omega))

theorem ge_one_pow (n : Nat) : Ge vG ((1 : GI) ^ n) 0 := ge_mono (ge_pow ge_one n) (by omega)

theorem ge_Jv (n : Nat) : Ge vG (Jv n) (4 * n) := by
  unfold Jv epsi Lfin
  have h3 := ge_pow ge_three n
  have := ge_mul (ge_mul (ge_mul (ge_mul (ge_mul (ge_mul (ge_mul (ge_mul ge_one (ge_one_pow n)) ge_one) ge_one)
    ge_one) h3) (ge_Fn n)) h3) (ge_one_pow n)
  exact ge_mono this (by omega)

theorem ge_nuv (n : Nat) : Ge vG (nuv n) (4 * n) := by
  unfold nuv Lfin
  have h3 := ge_pow ge_three n
  have h3' := ge_pow ge_three (1 * n)
  have hA := ge_mul (ge_mul (ge_mul ge_one h3') ge_one) ge_one
  have hB := ge_mul (ge_mul ge_one ge_one) (ge_one_pow n)
  have := ge_mul (ge_mul (ge_mul (ge_mul (ge_one_pow n) hA) hB) (ge_KF n)) (ge_mul ge_two h3)
  exact ge_mono this (by simp only [Nat.one_mul]; omega)

theorem tends_zero {x : Nat → GI} (h : ∀ n, Ge vG (x n) (4 * n)) (l : GI) (hl : l = 0) : Tends vG x l := by
  intro B
  refine ⟨B.toNat, fun n hn => ?_⟩
  rw [hl, show x n - 0 = x n by grind]
  exact ge_mono (h n) (by omega)

/-- **A `TheoremV.Setting` over `ℚ(i)`**, with `v(λ) = 2` and `J_n = 3^{2n}(1 - 3^n)` -/
def settingV : Setting OG vG where
  I := 0
  J := Jv
  lim_lambda := tends_zero ge_Jv 0 rfl
  w := id
  f := 1
  s := fun _ => 1
  fct := fun _ => 1
  κ := 1
  Ωp := 1
  Ωpi := 1
  cEi := 1
  Lam2 := fun _ => 1
  eps := eps
  epsi := epsi
  Fn := Fn
  Lfin := Lfin
  hκ := ne_of_re (by simp)
  oΩp := ge_one
  oΩpi := ge_one
  hΩp := by grind
  heps := fun n => by
    simp only [eps, epsi, lp]
    have := pow_mul_one (show inv 3 * 3 = 1 by rw [show inv 3 * 3 = 3 * inv 3 by grind]; exact mul_inv three_ne) n
    grind
  hida_tilouine_II := fun _ => rfl
  kL := fun _ => 1
  hkL := fun _ => by decide
  hLam2 := fun _ => by grind
  sc := 2
  lp := lp
  G := 1
  hG := ne_of_re (by simp)
  hlp := fun n => pow_ne (inv_ne three_ne) n
  tate_3_2_6_2 := fun n => ⟨rfl, by simp only [lp, id]; rw [vG_pow (inv_ne three_ne), vG_inv three_ne, vG_three]; omega⟩
  nu := nuv
  c := 1
  ci := 1
  oc := ge_one
  oci := ge_one
  hc := by grind
  Ω := 1
  Ωi := 1
  hΩ := by grind
  hΩc := by grind
  GK := 1
  GKi := 1
  hGK := by grind
  lam := 3
  lami := inv 3
  hlam := mul_inv three_ne
  katz_8_7_3 := vG_three
  eps1f := 1
  eps1fi := 1
  gf := 1
  gfi := 1
  heps1f := by grind
  hgf := by grind
  k1 := 1
  hk1 := by decide
  eps1f_root := by grind
  k2 := 1
  hk2 := by decide
  gf_root := by grind
  h2 := inv 2
  h2_ := mul_inv two_ne
  KF := KF
  katz_9_4_7 := fun _ => rfl
  lambi := lambi
  eta_lam := 1
  g_lb := 1
  eps_lb := 1
  ln_lam := fun n => 1 * lambi ^ n
  ln_c_lb := fun n => 1 * lambi ^ n
  ln_pb := fun n => 1 * lambi ^ n
  family := fun _ => rfl
  conj := fun _ => rfl
  crt := by grind
  pbar := fun _ => rfl
  hF := fun _ => rfl
  katz_9_4_7_factor := fun _ => rfl
  Lnu := 1 * (1 - 1 * 1)
  logs := 1
  rho_lb := 1
  eps1_lb := 1
  eps1i_lb := 1
  lim_nu := tends_zero ge_nuv _ (by grind)
  katz_10_4_10 := rfl
  rho_g := rfl
  eps1_inv := by grind
  heps1 := by grind
  eta_pb := 1
  pbar_eta := rfl
  trivial_zero := rfl

/-- the model says something: `J_n ≠ 0` for `n ≥ 1`, though `J_n → 0` and Theorem V gives `I = 0` -/
theorem settingV_J_ne (n : Nat) (hn : 1 ≤ n) : settingV.J n ≠ 0 := by
  show Jv n ≠ 0
  have h1 : (1 : GI) ≠ 0 := ne_of_re (by simp)
  have h3 := pow_ne three_ne n
  have hF : Fn n ≠ 0 := by
    simp only [Fn, lambi]; rw [show (1 : GI) - 1 * 3 ^ n = 1 - 3 ^ n by grind]; exact one_sub_ne n hn
  have h1n := pow_ne h1 n
  intro h
  simp only [Jv, epsi, Lfin] at h
  rcases GI.domain _ _ h with h | h <;> try exact h1n h
  rcases GI.domain _ _ h with h | h <;> try exact h3 h
  rcases GI.domain _ _ h with h | h <;> try exact hF h
  rcases GI.domain _ _ h with h | h <;> try exact h3 h
  rcases GI.domain _ _ h with h | h <;> try exact h1 h
  rcases GI.domain _ _ h with h | h <;> try exact h1 h
  rcases GI.domain _ _ h with h | h <;> try exact h1 h
  rcases GI.domain _ _ h with h | h
  · exact h1 h
  · exact h1n h

theorem theoremV_model : settingV.I = 0 := theoremV uval settingV

/-! ## Theorem C* with Theorem V -/

/-- a real element `⟨a, 0⟩` -/
def real (a : Rat) : GI := ⟨a, 0⟩

theorem real_pow (a : Rat) : ∀ n : Nat, real a ^ n = real (a ^ n)
  | 0 => ext' (by rw [pow_zero']; simp [real]) (by rw [pow_zero']; simp [real])
  | n + 1 => by
    rw [pow_succ', real_pow a n]
    exact ext' (by simp [real]; rw [Rat.pow_succ]; grind) (by simp [real]; grind)

theorem inv_four : inv 4 = real (1 / 4) := ext' (by simp [inv, nrm, real]; grind) (by simp [inv, nrm, real]; grind)

theorem peval_zero_c (y : GI) : ∀ L, peval (fun _ => (0 : GI)) L y = 0
  | 0 => TheoremCstar.peval_zero _ y
  | L + 1 => by rw [LemmaL.peval_last, peval_zero_c y L]; grind

/-- `ν(x) = (1 + x)((1 + x)² - 1)`, with `q(x) = 1 + x` and no polynomial part -/
def nuC (x : GI) : GI := (1 + x) * ((1 + x) ^ 2 - 1) + peval (fun _ => 0) 2 x

/-- **Theorem C\* with Theorem V holds in a model**: at `P = 2`, `ξ_k = (-1)^k`, `p = 3`, `p⁻¹ = 1/4`, `m = 2`,
the sides `A = 4^{-2}` and `B = 4^{-1}` differ and are congruent mod 3 -/
theorem cstar_model : IG (inv 4 ^ 2 - inv 4 ^ 1) := by
  have h4 : (1 + 3 : GI) = 4 := ext' (by simp <;> grind) (by simp <;> grind)
  have hp : (1 + 3) * inv 4 = 1 := by rw [h4]; exact mul_inv four_ne
  have opinv : OG (inv 4) := Or.inr (by rw [vG_inv four_ne, vG_four]; decide)
  have hpz := fun y => peval_zero_c y 2
  have hne : ∀ e : Rat, e ≠ 1 → e ≠ -1 → -((1 + (real e - 1)) ^ 2 - 1) * (1 : GI) ≠ 0 := by
    intro e h1 h2 h
    have := congrArg GI.re h
    simp [real, pow_succ', pow_zero'] at this
    grind
  refine Join.theoremCstar_V order uval GI.domain (fun _ => True) 2 (fun k => (-1) ^ k) ?_ ?_
    nuC (fun x => 1 + x) (fun _ => 1) (fun _ => 1) (fun x => -((1 + x) ^ 2 - 1) * 1) (fun _ => 0)
    (fun _ _ => rfl) (fun _ => settingV) ?_ (fun _ _ => rfl) (fun _ _ => by grind) 2 3 (inv 4)
    (Or.inr (by rw [vG_three]; decide)) opinv hp trivial trivial 1 1 1 (inv 4 ^ 2) (inv 4 ^ 1) ge_one (by grind)
    (ge_mono (ge_pow opinv 2) (by omega)) ?_ ?_ ?_ ⟨?_, ?_, Or.inl (by grind)⟩
  · intro k hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> exact ⟨by grind, trivial⟩
  · intro k l hk hl hkl h
    have := congrArg GI.re h
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl <;>
      simp [pow_succ', pow_zero'] at this hkl <;> grind
  · intro k hk
    show nuC _ = 0
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> (simp only [nuC]; rw [hpz]; grind)
  · intro x y _ _ hxy
    rw [show -(1 : GI) * (1 + x) - -1 * (1 + y) = -(x - y) by grind]; exact ge_neg hxy
  · rw [inv_four, real_pow]; exact hne _ (by grind) (by grind)
  · rw [inv_four, real_pow]; exact hne _ (by grind) (by grind)
  · show nuC _ = _; simp only [nuC]; rw [hpz]; grind
  · show nuC _ = _; simp only [nuC]; rw [hpz]; grind

/-- the two sides of the model differ -/
theorem cstar_sides_ne : inv 4 ^ 2 - inv 4 ^ 1 ≠ (0 : GI) := by
  rw [inv_four, real_pow, real_pow]
  intro h
  have := congrArg GI.re h
  simp [real] at this
  grind

/-! ## Lemma L -/

theorem i_ne : GI.i ≠ 0 := fun h => by have := congrArg GI.im h; simp [GI.i] at this

theorem i_sq : GI.i * GI.i = -1 := ext' (by simp [GI.i] <;> grind) (by simp [GI.i] <;> grind)

theorem i_four : GI.i ^ 4 = 1 := by
  have := i_sq; simp only [pow_succ', pow_zero']; grind

/-- `[α](w) = -3⁴ w + w⁵`, so `[α](3) = 0` -/
def aL (k : Nat) : GI := if k = 1 then -(3 ^ 4) else if k = 5 then 1 else 0

/-- `λ'(R, Q)` has only the tail `w(R)^m T`, with `T = 1` at `Q = t_p P_p = 0` and 0 at the other -/
def TL (r _j : Nat) : GI := if r = 0 then 1 else 0

def wRL (j : Nat) : GI := GI.i ^ j * 3

def lamQL (r j : Nat) : GI := 0 * inv (wRL j) + LemmaL.rsum 2 (fun k => 0 * wRL j ^ k) + wRL j ^ 2 * TL r j

def lamL (s r : Nat) : GI := if s = 0 then LemmaL.rsum 4 (fun j => (GI.i ^ j) ^ 2 * lamQL r j) else 0

def chiL (s : Nat) : GI := if s = 0 then 1 else -1

/-- **A `LemmaL.Setting` over `ℚ(i)`**: `d = 5`, `ζ = i`, `w₀ = 3`, `μ = 3²`, `d ↦ -3⁸` so `u = 4`, and the two lists
`t_d, t_p ∈ {0, 1}` -/
def settingL : LemmaL.Setting OG IG vG [0, 1] [0, 1] where
  N := 4
  m := 2
  hNm := rfl
  hm := by decide
  u := 4
  dd := -(3 ^ 8)
  vd := by rw [vG_neg, vG_pow three_ne, vG_three]; decide
  μ := 3 ^ 2
  h2 := inv 2
  hμ := pow_ne three_ne 2
  oh2 := Or.inr (by rw [vG_inv two_ne, vG_two]; decide)
  h2_ := mul_inv two_ne
  Δ := (3 ^ 2) ^ 12 * -1
  Δ' := -1
  Δ'i := -1
  oΔ' := ge_neg ge_one
  oΔ'i := ge_neg ge_one
  hΔ' := by grind
  serreTate := rfl
  sgn := 1
  hsgn := by grind
  lemmaA_disc := by grind
  ζ := GI.i
  hζ := i_four
  prim := by
    intro j h0 h4 h
    have h1 := congrArg GI.re h
    have h2 := congrArg GI.im h
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl <;>
      simp [GI.i, pow_succ', pow_zero'] at h1 h2 <;> grind
  a := aL
  adi := 1
  oa := fun k => by
    unfold aL
    split
    · exact ge_neg (ge_three_pow 4)
    · split
      · exact ge_one
      · exact Or.inl rfl
  oadi := ge_one
  weierstrass_degree := by simp [aL]; grind
  alpha_commutes := fun k => by
    unfold aL
    by_cases h1 : k = 1
    · subst h1; simp only [↓reduceIte]; grind
    · by_cases h5 : k = 5
      · subst h5; simp only [↓reduceIte]; have := i_four; simp only [pow_succ', pow_zero'] at this ⊢; grind
      · simp only [h1, h5, ↓reduceIte]; grind
  alpha_omega := by simp only [aL, ↓reduceIte]; grind
  w0 := 3
  formal_group := Or.inr (by rw [vG_three]; decide)
  hw0 := three_ne
  Tα := 0
  oTα := Or.inl rfl
  alpha_root := by
    rw [LemmaL.peval_filter aL 3 4 (by decide) _ (fun i _ h1 h5 => by simp [aL, h1, show i ≠ 5 from h5])]
    simp only [aL, ↓reduceIte]
    grind
  chiE := chiL
  Ed := fun _ => 0
  Ep := fun _ => 0
  Eu := fun s r => 0 + 0 + 3 ^ 2 * (lamL s r + 0)
  A := fun s r => 3 ^ 2 * (lamL s r + 0)
  lam := lamL
  sum_chiE := by simp [LemmaL.lsum, chiL]; grind
  rubin_7_12 := fun _ _ => rfl
  a1h := 0
  slope := fun _ _ => rfl
  wR := wRL
  wRi := fun j => inv (wRL j)
  teich_coord := fun _ => rfl
  hwR := fun j => mul_inv (fun h => by
    rcases GI.domain _ _ h with h | h
    · exact pow_ne i_ne j h
    · exact three_ne h)
  lamQ := lamQL
  gm1 := fun _ => 0
  g := fun _ _ => 0
  T := TL
  oT := fun r _ => by unfold TL; split; exact ge_one; exact Or.inl rfl
  chord_expansion := fun _ _ => rfl
  teich_char := fun r => by simp [LemmaL.lsum, lamL, chiL]; grind

/-- `b = (1, -1)` on `t_p ∈ {0, 1}` -/
def bL (r : Nat) : GI := if r = 0 then 1 else -1

/-- the value `Y` of Lemma L's display -/
def YL : GI :=
  settingL.h2 * LemmaL.lsum [0, 1] (fun s => LemmaL.lsum [0, 1] (fun r => settingL.chiE s * bL r * settingL.Eu s r))

/-- **Lemma L holds in the model**: `v(Y) ≥ 2u = 8` -/
theorem lemmaL_model : Ge vG YL (2 * settingL.u) :=
  (LemmaL.lemmaL order dval GI.domain settingL bL YL
    (fun r => by unfold bL; split; exact ge_one; exact ge_neg ge_one)
    (by simp [LemmaL.lsum, bL]; grind) rfl).2.2

/-- **and the bound is attained**: `Y = 2 ⋅ 3⁴`, so `v(Y) = 8` -/
theorem YL_eq : YL = 162 := by
  have hi := i_sq
  have h2 : (2 : GI) * inv 2 = 1 := mul_inv two_ne
  simp [YL, settingL, LemmaL.lsum, LemmaL.rsum, lamL, lamQL, TL, chiL, bL, wRL, List.range, List.range.loop,
    pow_succ', pow_zero']
  grind

theorem lemmaL_sharp : vG YL = 2 * settingL.u := by
  rw [YL_eq, vG_nat 162 (by decide)]
  have h := v3_unique 4 2 (by decide)
  simp only [show 3 ^ 4 * 2 = 162 by decide] at h
  rw [h]; rfl

end ThetaLaws.Integrality.Models
