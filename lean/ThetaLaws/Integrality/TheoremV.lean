import ThetaLaws.Integrality.TheoremI

/-!
# Theorem V: the vanishing (V)

`proofs/congruences-5.md`, Theorem V: `∫_G η̂ d𝓜 = 0` for `η` of finite order, conductor `𝔠 𝔭^f` with `f ≥ 1`, and
`η(𝔭̄) = 1`. What is formalized:

* the factor identifications: Katz's factor `1 - g(λ̄) ε(⟨λ⟩)/λ̄^{w_n}` is `1 - λ_n ∘ c((λ̄)) = F_n`, and the factor
  of 10.4.10, `1 - ρ(λ̄)/ε₁(λ̄)`, is `1 - η(𝔭̄) = 0`;
* the ratio `∫ λ̂_n d𝓜 = R_n ν_n` from the two interpolation formulas, also where `L_fin(0, λ_n) = 0`;
* the valuation of `R_n`, the `f w_n` terms cancelling, so `v(R_n)` does not depend on `n`;
* the vanishing from `ν_n → 0`, `∫ λ̂_n d𝓜 → ∫ η̂ d𝓜` and `v(R_n)` bounded below.

A `p`-adic limit is `Tends v x l`: `v(x_n - l) → ∞`. The ultrametric inequality is a field of `UVal`. The cited
theorems are hypotheses, the fields of `Setting`: [HT, Theorem II] with (4.13) of [BH], [Katz76] 8.7.3, 9.4.7
and 10.4.8–10.4.10, (3.2.6.2) of [Tate], and the two limits.
-/

namespace ThetaLaws.Integrality.TheoremV

open Lean.Grind ThetaLaws.Integrality ThetaLaws.Integrality.TheoremI

variable {F : Type} [CommRing F]

/-! ## Limits -/

/-- a discrete valuation with the ultrametric inequality -/
structure UVal (O : F → Prop) (v : F → Int) : Prop extends DVal O v where
  ultra : ∀ {x y : F} {m : Int}, Ge v x m → Ge v y m → Ge v (x + y) m

/-- `x_n → l` `p`-adically: `v(x_n - l) → ∞` -/
def Tends (v : F → Int) (x : Nat → F) (l : F) : Prop := ∀ B : Int, ∃ N : Nat, ∀ n, N ≤ n → Ge v (x n - l) B

namespace UVal

variable {O : F → Prop} {v : F → Int} (h : UVal O v)
include h

theorem ge_sub {x y : F} {m : Int} (hx : Ge v x m) (hy : Ge v y m) : Ge v (x - y) m := by
  rw [Ring.sub_eq_add_neg]; exact h.ultra hx (h.toDVal.ge_neg hy)

set_option linter.unusedSectionVars false in
theorem eq_zero_of_ge {x : F} (hall : ∀ B : Int, Ge v x B) : x = 0 := by
  rcases hall (v x + 1) with h0 | h1
  · exact h0
  · omega

theorem mem_add {x y : F} (hx : O x) (hy : O y) : O (x + y) :=
  h.toDVal.mem_of_ge (h.ultra (h.toDVal.ge_of_mem hx) (h.toDVal.ge_of_mem hy))

theorem mem_mul {x y : F} (hx : O x) (hy : O y) : O (x * y) :=
  h.toDVal.mem_of_ge (by
    have := h.toDVal.ge_mul (h.toDVal.ge_of_mem hx) (h.toDVal.ge_of_mem hy); rwa [Int.add_zero] at this)

theorem mem_sum {α : Type} (f : α → F) (hf : ∀ a, O (f a)) : ∀ l : List α, O ((l.map f).sum)
  | [] => by rw [List.map_nil, List.sum_nil]; exact h.toDVal.zero
  | a :: l => by rw [List.map_cons, List.sum_cons]; exact h.mem_add (hf a) (mem_sum f hf l)

end UVal

/-- **The vanishing.** If `∫ λ̂_n d𝓜 → I` (`lim_lambda`), `∫ λ̂_n d𝓜 = R_n ν_n` (`ratio`), `v(R_n) ≥ c` for all `n`,
and `ν_n → 0` (`lim_nu`), then `I = 0`. -/
theorem vanish {O : F → Prop} {v : F → Int} (hu : UVal O v) (J nu R : Nat → F) (I : F) (c : Int)
    (lim_lambda : Tends v J I) (lim_nu : Tends v nu 0) (hR : ∀ n, Ge v (R n) c) (ratio : ∀ n, J n = R n * nu n) :
    I = 0 := by
  apply hu.eq_zero_of_ge; intro B
  obtain ⟨N1, h1⟩ := lim_lambda B
  obtain ⟨N2, h2⟩ := lim_nu (B - c)
  have a := h1 (N1 + N2) (by omega)
  have b := h2 (N1 + N2) (by omega)
  rw [show nu (N1 + N2) - 0 = nu (N1 + N2) by grind] at b
  have hJ : Ge v (J (N1 + N2)) B := by
    rw [ratio]; exact hu.toDVal.ge_mono (hu.toDVal.ge_mul (hR _) b) (by omega)
  have := hu.ge_sub hJ a
  rwa [show J (N1 + N2) - (J (N1 + N2) - I) = I by grind] at this

/-! ## The factors -/

/-- **Katz's factor is `F_n`.** `λ_n((β)) = η((β)) β̄^{-w}` at `β = λ` (`family`); `λ_n ∘ c((λ̄)) = λ_n((λ))`
(`conj`); `η((m̄)) = ε(m) g(m)` at `m = λ̄`, with `ε` taken at `i_p(λ̄) = ⟨λ⟩` (`crt`, 8.7.3); `(λ) = 𝔭̄`
(`katz_8_7_3`). So `1 - g(λ̄) ε(⟨λ⟩)/λ̄^w = 1 - λ_n ∘ c((λ̄)) = 1 - λ_n(𝔭̄) = F_n`. -/
theorem factor_Fn (w : Nat) (lambi eta_lam g_lb eps_lb ln_lam ln_c_lb ln_pb Fn KF : F)
    (family : ln_lam = eta_lam * lambi ^ w) (conj : ln_c_lb = ln_lam) (crt : eta_lam = eps_lb * g_lb)
    (katz_8_7_3 : ln_pb = ln_lam) (hF : Fn = 1 - ln_pb) (katz_9_4_7_factor : KF = 1 - g_lb * eps_lb * lambi ^ w) :
    KF = 1 - ln_c_lb ∧ 1 - ln_c_lb = Fn := by
  subst family conj crt katz_8_7_3 hF katz_9_4_7_factor
  constructor <;> grind

/-- **The factor of 10.4.10 vanishes.** `ρ = g` (`rho_g`), `ε₁ = ε^{-1}` (`eps1_inv`), `η((λ)) = g(λ̄) ε(λ̄)`
(`crt`), `(λ) = 𝔭̄` and `η(𝔭̄) = 1`: `1 - ρ(λ̄)/ε₁(λ̄) = 1 - g(λ̄) ε(λ̄) = 1 - η(𝔭̄) = 0`. -/
theorem factor_zero (rho_lb eps1_lb eps1i_lb g_lb eps_lb eta_lam eta_pb : F) (rho_g : rho_lb = g_lb)
    (eps1_inv : eps1_lb * eps_lb = 1) (heps1 : eps1_lb * eps1i_lb = 1) (crt : eta_lam = eps_lb * g_lb)
    (katz_8_7_3 : eta_pb = eta_lam) (trivial_zero : eta_pb = 1) :
    1 - rho_lb * eps1i_lb = 1 - g_lb * eps_lb ∧ 1 - g_lb * eps_lb = 1 - eta_pb ∧ 1 - eta_pb = 0 := by
  have e : eps1i_lb = eps_lb := by
    calc eps1i_lb = (eps1_lb * eps_lb) * eps1i_lb := by rw [eps1_inv]; grind
      _ = (eps1_lb * eps1i_lb) * eps_lb := by grind
      _ = eps_lb := by rw [heps1]; grind
  refine ⟨by rw [rho_g, e], by rw [katz_8_7_3, crt]; grind, by rw [trivial_zero]; grind⟩

/-! ## The ratio and its valuation -/

/-- `R_n = (κ/2) (Ω_p/c)^w (Ω/c_E)^w λ_{n,𝔭}(2ϑ) ε^{-1}(⟨λ^f⟩) g(λ^f) / (ε(0, λ_{n,𝔭}) 𝒢_K λ^{f w})` -/
def R (w f : Nat) (κ h2 Ωp ci Ω cEi Lam2 eps1f gf epsi GKi lami : F) : F :=
  κ * h2 * (Ωp * ci) ^ w * (Ω * cEi) ^ w * Lam2 * eps1f * gf * epsi * GKi * lami ^ (f * w)

/-- **The ratio.** (4.13) with [HT] (`hida_tilouine_II`) and Katz 9.4.7 (`katz_9_4_7`, with the sum
`2 L_fin(0, λ_n)`) give `∫ λ̂_n d𝓜 = R_n ν_n` once Katz's factor is `F_n` (`factor`); `s = (-1)^w`,
`fct = (w - 1)!`. No division by `L_fin(0, λ_n)`. -/
theorem ratio (w f : Nat) (κ h2 Ωp c ci Ω Ωi cEi Lam2 epsi eps1f eps1fi gf gfi GK GKi lam lami s fct Fn KF Lfin
    J nu : F)
    (hc : c * ci = 1) (hΩ : Ω * Ωi = 1) (heps1f : eps1f * eps1fi = 1) (hgf : gf * gfi = 1) (hGK : GK * GKi = 1)
    (hlam : lam * lami = 1) (h2_ : 2 * h2 = 1)
    (hida_tilouine_II : J = κ * Ωp ^ w * s * fct * Lam2 * epsi * Fn * Lfin * cEi ^ w)
    (katz_9_4_7 : nu = c ^ w * (GK * lam ^ (f * w) * eps1fi * gfi) * (s * fct * Ωi ^ w) * KF * (2 * Lfin))
    (factor : KF = Fn) :
    J = R w f κ h2 Ωp ci Ω cEi Lam2 eps1f gf epsi GKi lami * nu := by
  unfold R
  rw [hida_tilouine_II, katz_9_4_7, factor]
  have p1 := pow_inv ci c (by rw [CommSemiring.mul_comm]; exact hc) w
  have p2 := pow_inv Ω Ωi hΩ w
  have p3 := pow_inv lami lam (by rw [CommSemiring.mul_comm]; exact hlam) (f * w)
  simp only [CommSemiring.mul_pow]
  generalize Ωp ^ w = A at *
  generalize ci ^ w = B at *
  generalize c ^ w = B' at *
  generalize Ω ^ w = C at *
  generalize Ωi ^ w = C' at *
  generalize cEi ^ w = D at *
  generalize lami ^ (f * w) = E at *
  generalize lam ^ (f * w) = E' at *
  have e : κ * h2 * (A * B) * (C * D) * Lam2 * eps1f * gf * epsi * GKi * E
      * (B' * (GK * E' * eps1fi * gfi) * (s * fct * C') * Fn * (2 * Lfin))
      = κ * (2 * h2) * (B * B') * (C * C') * (eps1f * eps1fi) * (gf * gfi) * (GK * GKi) * (E * E')
        * A * s * fct * Lam2 * epsi * Fn * Lfin * D := by grind
  rw [e, h2_, p1, p2, heps1f, hgf, hGK, p3]; grind

/-- a root of unity has valuation 0 -/
theorem v_root {O : F → Prop} {v : F → Int} (hv : DVal O v) {x : F} {k : Nat} (hk : 0 < k) (hx : x ^ k = 1) :
    x ≠ 0 ∧ v x = 0 := by
  have hx0 : x ≠ 0 := by
    intro h; apply hv.one_ne; rw [← hx, h, show k = (k - 1) + 1 by omega, Semiring.pow_succ]; grind
  refine ⟨hx0, ?_⟩
  have := hv.v_pow hx0 k
  rw [hx, hv.v_one] at this
  rcases Int.mul_eq_zero.1 this.symm with h | h
  · omega
  · exact h

/-- **The valuation of `R_n`.** `Ω_p` and `c` are units, `(Ω/c_E)² = 1`, and `λ_{n,𝔭}(2ϑ)`, `ε^{-1}(⟨λ^f⟩)`,
`g(λ^f)` are roots of unity. `ε(0, λ_{n,𝔭}) = λ_{n,𝔭}(p^f) 𝒢` with `v(λ_{n,𝔭}(p)) = -w s` (`tate_3_2_6_2`), and
`v(λ) = s` (`katz_8_7_3`), `s` the scale of `v(p) = 1`. The `f w s` terms cancel:
`v(R_n) = v(κ) + v(1/2) - v(𝒢) - v(𝒢_K)`, the same for every `n`. -/
theorem v_R {O : F → Prop} {v : F → Int} (hv : DVal O v) (w f : Nat) (sc : Int)
    (κ h2 Ωp Ωpi c ci Ω cEi Lam2 eps1f gf eps epsi lp G GK GKi lam lami : F) {kL k1 k2 : Nat}
    (hκ : κ ≠ 0) (h2_ : 2 * h2 = 1)
    (oΩp : O Ωp) (oΩpi : O Ωpi) (hΩp : Ωp * Ωpi = 1) (oc : O c) (oci : O ci) (hc : c * ci = 1)
    (hΩ : (Ω * cEi) ^ 2 = 1) (hkL : 0 < kL) (hLam2 : Lam2 ^ kL = 1) (hk1 : 0 < k1) (heps1f : eps1f ^ k1 = 1)
    (hk2 : 0 < k2) (hgf : gf ^ k2 = 1)
    (heps : eps * epsi = 1) (tate_3_2_6_2 : eps = lp ^ f * G ∧ v lp = -((w : Int) * sc)) (hlp : lp ≠ 0)
    (hG : G ≠ 0) (hGK : GK * GKi = 1) (hlam : lam * lami = 1) (katz_8_7_3 : v lam = sc) :
    v (R w f κ h2 Ωp ci Ω cEi Lam2 eps1f gf epsi GKi lami) = v κ + v h2 - v G - v GK := by
  unfold R
  obtain ⟨he, hvlp⟩ := tate_3_2_6_2
  have hh2 := hv.ne_zero_of_mul_eq_one (show h2 * 2 = 1 by rw [CommSemiring.mul_comm]; exact h2_)
  have hci0 := hv.ne_zero_of_mul_eq_one (show ci * c = 1 by rw [CommSemiring.mul_comm]; exact hc)
  have hΩp0 := hv.ne_zero_of_mul_eq_one hΩp
  have hQ0 : Ωp * ci ≠ 0 := hv.ne_zero_mul hΩp0 hci0
  have vQ : v (Ωp * ci) = 0 := by
    have := hv.v_inv hc
    rw [hv.mul hΩp0 hci0, hv.v_unit oΩp oΩpi hΩp, this, hv.v_unit oc oci hc]; omega
  obtain ⟨hΩ0, vΩ⟩ := v_root hv (by omega : 0 < 2) hΩ
  obtain ⟨hL0, vL⟩ := v_root hv hkL hLam2
  obtain ⟨he10, ve1⟩ := v_root hv hk1 heps1f
  obtain ⟨hg0, vg⟩ := v_root hv hk2 hgf
  have hepsi0 := hv.ne_zero_of_mul_eq_one (show epsi * eps = 1 by rw [CommSemiring.mul_comm]; exact heps)
  have hGKi0 := hv.ne_zero_of_mul_eq_one (show GKi * GK = 1 by rw [CommSemiring.mul_comm]; exact hGK)
  have hlami0 := hv.ne_zero_of_mul_eq_one (show lami * lam = 1 by rw [CommSemiring.mul_comm]; exact hlam)
  have vepsi : v epsi = (f : Int) * ((w : Int) * sc) - v G := by
    have := hv.v_inv heps
    rw [this, he, hv.mul (hv.pow_ne hlp f) hG, hv.v_pow hlp, hvlp]; grind
  have vGKi : v GKi = - v GK := hv.v_inv hGK
  have vlami : v lami = - sc := by rw [hv.v_inv hlam, katz_8_7_3]
  have n1 := hv.ne_zero_mul hκ hh2
  have n2 := hv.ne_zero_mul n1 (hv.pow_ne hQ0 w)
  have n3 := hv.ne_zero_mul n2 (hv.pow_ne hΩ0 w)
  have n4 := hv.ne_zero_mul n3 hL0
  have n5 := hv.ne_zero_mul n4 he10
  have n6 := hv.ne_zero_mul n5 hg0
  have n7 := hv.ne_zero_mul n6 hepsi0
  have n8 := hv.ne_zero_mul n7 hGKi0
  rw [hv.mul n8 (hv.pow_ne hlami0 _), hv.mul n7 hGKi0, hv.mul n6 hepsi0, hv.mul n5 hg0, hv.mul n4 he10,
    hv.mul n3 hL0, hv.mul n2 (hv.pow_ne hΩ0 w), hv.mul n1 (hv.pow_ne hQ0 w), hv.mul hκ hh2, hv.v_pow hQ0,
    hv.v_pow hΩ0, hv.v_pow hlami0, vQ, vΩ, vL, ve1, vg, vepsi, vGKi, vlami]
  push_cast
  grind

/-! ## Theorem V -/

/-- The hypotheses of Theorem V for one `η`, with `w_n = (p - 1) p^n` (`w n`). `F` stands for `ℂ_p`. -/
structure Setting (O : F → Prop) (v : F → Int) where
  /-- `∫_G η̂ d𝓜` and `∫_G λ̂_n d𝓜` -/
  I : F
  J : Nat → F
  /-- `λ̂_n → η̂` uniformly, as `x^{w_n} ∈ 1 + p^{n+1} ℤ_p` on the support -/
  lim_lambda : Tends v J I
  /-- `w_n`, `f`, and `s = (-1)^{w_n}`, `fct = (w_n - 1)!` -/
  w : Nat → Nat
  f : Nat
  s : Nat → F
  fct : Nat → F
  /-- [HT, Theorem II] with (4.13): `κ ≠ 0`, `Ω_p` a unit, `1/c_E`, `λ_{n,𝔭}(2ϑ)`, `ε(0, λ_{n,𝔭})^{±1}`, `F_n`,
  `L_fin(0, λ_n)` -/
  κ : F
  Ωp : F
  Ωpi : F
  cEi : F
  Lam2 : Nat → F
  eps : Nat → F
  epsi : Nat → F
  Fn : Nat → F
  Lfin : Nat → F
  hκ : κ ≠ 0
  oΩp : O Ωp
  oΩpi : O Ωpi
  hΩp : Ωp * Ωpi = 1
  heps : ∀ n, eps n * epsi n = 1
  hida_tilouine_II : ∀ n, J n = κ * Ωp ^ w n * s n * fct n * Lam2 n * epsi n * Fn n * Lfin n * cEi ^ w n
  /-- `λ_{n,𝔭}(2ϑ)` is a root of unity -/
  kL : Nat → Nat
  hkL : ∀ n, 0 < kL n
  hLam2 : ∀ n, Lam2 n ^ kL n = 1
  /-- (3.2.6.2) of [Tate]: `ε(0, λ_{n,𝔭}) = λ_{n,𝔭}(p^f) 𝒢`, `v(λ_{n,𝔭}(p)) = -w_n` in the scale `sc` -/
  sc : Int
  lp : Nat → F
  G : F
  hG : G ≠ 0
  hlp : ∀ n, lp n ≠ 0
  tate_3_2_6_2 : ∀ n, eps n = lp n ^ f * G ∧ v (lp n) = -((w n : Int) * sc)
  /-- [Katz76] 9.4.7, Case II: `ν_n`, his `c`, `Ω = ±c_E`, `𝒢_K`, `λ`, `ε^{-1}(⟨λ^f⟩)`, `g(λ^f)` -/
  nu : Nat → F
  c : F
  ci : F
  oc : O c
  oci : O ci
  hc : c * ci = 1
  Ω : F
  Ωi : F
  hΩ : Ω * Ωi = 1
  hΩc : (Ω * cEi) ^ 2 = 1
  GK : F
  GKi : F
  hGK : GK * GKi = 1
  lam : F
  lami : F
  hlam : lam * lami = 1
  katz_8_7_3 : v lam = sc
  eps1f : F
  eps1fi : F
  gf : F
  gfi : F
  heps1f : eps1f * eps1fi = 1
  hgf : gf * gfi = 1
  k1 : Nat
  hk1 : 0 < k1
  eps1f_root : eps1f ^ k1 = 1
  k2 : Nat
  hk2 : 0 < k2
  gf_root : gf ^ k2 = 1
  h2 : F
  h2_ : 2 * h2 = 1
  KF : Nat → F
  katz_9_4_7 : ∀ n, nu n = c ^ w n * (GK * lam ^ (f * w n) * eps1fi * gfi) * (s n * fct n * Ωi ^ w n) * KF n
    * (2 * Lfin n)
  /-- the factors: `λ̄^{-1}`, `η((λ))`, `g(λ̄)`, `ε(⟨λ⟩)`, and `λ_n((λ))`, `λ_n ∘ c((λ̄))`, `λ_n(𝔭̄)` -/
  lambi : F
  eta_lam : F
  g_lb : F
  eps_lb : F
  ln_lam : Nat → F
  ln_c_lb : Nat → F
  ln_pb : Nat → F
  family : ∀ n, ln_lam n = eta_lam * lambi ^ w n
  conj : ∀ n, ln_c_lb n = ln_lam n
  crt : eta_lam = eps_lb * g_lb
  pbar : ∀ n, ln_pb n = ln_lam n
  hF : ∀ n, Fn n = 1 - ln_pb n
  katz_9_4_7_factor : ∀ n, KF n = 1 - g_lb * eps_lb * lambi ^ w n
  /-- [Katz76] 10.4.6–10.4.10, Case II: `ν_n → 𝓛_ν(ε^{-1}/x, g)(𝒪)`, a sum of `p`-adic logarithms times
  `1 - ρ(λ̄)/ε₁(λ̄)` -/
  Lnu : F
  logs : F
  rho_lb : F
  eps1_lb : F
  eps1i_lb : F
  lim_nu : Tends v nu Lnu
  katz_10_4_10 : Lnu = logs * (1 - rho_lb * eps1i_lb)
  rho_g : rho_lb = g_lb
  eps1_inv : eps1_lb * eps_lb = 1
  heps1 : eps1_lb * eps1i_lb = 1
  /-- `η(𝔭̄) = η((λ))`, and `η(𝔭̄) = 1` -/
  eta_pb : F
  pbar_eta : eta_pb = eta_lam
  trivial_zero : eta_pb = 1

/-- **Theorem V.** `∫_G η̂ d𝓜 = 0`. -/
theorem theoremV {O : F → Prop} {v : F → Int} (hu : UVal O v) (S : Setting O v) : S.I = 0 := by
  have hv := hu.toDVal
  have hfac : ∀ n, S.KF n = S.Fn n := fun n =>
    let h := factor_Fn (S.w n) S.lambi S.eta_lam S.g_lb S.eps_lb (S.ln_lam n) (S.ln_c_lb n) (S.ln_pb n) (S.Fn n)
      (S.KF n) (S.family n) (S.conj n) S.crt (S.pbar n) (S.hF n) (S.katz_9_4_7_factor n)
    h.1.trans h.2
  have hratio : ∀ n, S.J n = R (S.w n) S.f S.κ S.h2 S.Ωp S.ci S.Ω S.cEi (S.Lam2 n) S.eps1f S.gf (S.epsi n) S.GKi
      S.lami * S.nu n := fun n =>
    ratio (S.w n) S.f S.κ S.h2 S.Ωp S.c S.ci S.Ω S.Ωi S.cEi (S.Lam2 n) (S.epsi n) S.eps1f S.eps1fi S.gf S.gfi S.GK
      S.GKi S.lam S.lami (S.s n) (S.fct n) (S.Fn n) (S.KF n) (S.Lfin n) (S.J n) (S.nu n) S.hc S.hΩ S.heps1f S.hgf
      S.hGK S.hlam S.h2_ (S.hida_tilouine_II n) (S.katz_9_4_7 n) (hfac n)
  have hR : ∀ n, Ge v (R (S.w n) S.f S.κ S.h2 S.Ωp S.ci S.Ω S.cEi (S.Lam2 n) S.eps1f S.gf (S.epsi n) S.GKi S.lami)
      (v S.κ + v S.h2 - v S.G - v S.GK) := by
    intro n; right
    rw [v_R hv (S.w n) S.f S.sc S.κ S.h2 S.Ωp S.Ωpi S.c S.ci S.Ω S.cEi (S.Lam2 n) S.eps1f S.gf (S.eps n) (S.epsi n)
      (S.lp n) S.G S.GK S.GKi S.lam S.lami S.hκ S.h2_ S.oΩp S.oΩpi S.hΩp S.oc S.oci S.hc S.hΩc (S.hkL n) (S.hLam2 n)
      S.hk1 S.eps1f_root S.hk2 S.gf_root (S.heps n) (S.tate_3_2_6_2 n) (S.hlp n) S.hG S.hGK S.hlam S.katz_8_7_3]
    exact Int.le_refl _
  have hL : S.Lnu = 0 := by
    have := (factor_zero S.rho_lb S.eps1_lb S.eps1i_lb S.g_lb S.eps_lb S.eta_lam S.eta_pb S.rho_g S.eps1_inv S.heps1
      S.crt S.pbar_eta S.trivial_zero)
    rw [S.katz_10_4_10, this.1, this.2.1, this.2.2]; grind
  have lim0 : Tends v S.nu 0 := by have := S.lim_nu; rwa [hL] at this
  exact vanish hu S.J S.nu _ S.I _ S.lim_lambda lim0 hR hratio

end ThetaLaws.Integrality.TheoremV
