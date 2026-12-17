import ThetaLaws.Integrality.CorollaryS
import ThetaLaws.Integrality.LemmaE
import ThetaLaws.Integrality.TheoremIPrime
import ThetaLaws.Integrality.TheoremV

/-!
# Joining the steps

The theorems of `CorollaryS`, `TheoremI` and `TheoremCstar` took some of the other modules' conclusions as bare
hypotheses. Here each is fed the theorem that proves it:

* Theorem V in place of the claim `ν(ξ - 1) = 0` of Theorem C\*, in the division and in the last step;
* `Phases.lemmaR` in place of the hypothesis `lemmaR` of Corollary S;
* `LemmaE.lemmaE` in place of the equation half of `lemmaE_slopes` in Theorem I part 2; with the ultrametric
  inequality, its other half, `S_e` integral, follows from integral slopes [AEC VII.3.1] and integral `ξ'_e`.
-/

namespace ThetaLaws.Integrality.Join

open Lean.Grind ThetaLaws.Integrality ThetaLaws.Integrality.TheoremI ThetaLaws.Integrality.TheoremV
open ThetaLaws.Integrality.Phases (uprod)
open ThetaLaws.Integrality.TheoremCstar (peval division last_step)
open ThetaLaws.Integrality.CorollaryS (A B X Psi F0 PeriodCase corollaryS)
open ThetaLaws.Weights (unit phi)

variable {F : Type} [CommRing F]
attribute [local instance] Semiring.natCast

/-! ## Theorem V into Theorem C\* -/

/-- **Theorem C\*, the division, with Theorem V.** As `TheoremCstar.division`, with the claim `ν(ξ_k - 1) = 0`
replaced by `ν(ξ_k - 1) = ∫_G η̂_k d𝓜` (`washington_7_1`: [Washington §7.1] at `w = 0`) and the hypotheses of
Theorem V for each `η_k` (`V k`, with `η_k(𝔭̄) = ζ ξ_k^c = 1` as its `trivial_zero`). -/
theorem division_V {O : F → Prop} {v : F → Int} (hu : UVal O v)
    (domain : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0) (M : F → Prop) (P : Nat) (ξ : Nat → F)
    (hξ : ∀ k, k < P → ξ k ^ P = 1 ∧ M (ξ k - 1)) (hdist : ∀ k l, k < P → l < P → k ≠ l → ξ k ≠ ξ l)
    (nu q vv vi Fp : F → F) (c : Nat → F)
    (washington_7_3 : ∀ x, M x → nu x = q x * ((1 + x) ^ P - 1) + peval c P x)
    (V : Nat → TheoremV.Setting O v) (washington_7_1 : ∀ k, k < P → nu (ξ k - 1) = (V k).I)
    (F_factor : ∀ x, M x → Fp x = -((1 + x) ^ P - 1) * vv x) (hv : ∀ x, M x → vv x * vi x = 1) :
    (∀ y, peval c P y = 0) ∧ ∀ x, M x → nu x = Fp x * (-(vi x) * q x) :=
  division domain M P ξ hξ hdist nu q vv vi Fp c washington_7_3
    (fun k hk => by rw [washington_7_1 k hk]; exact theoremV hu (V k)) F_factor hv

/-- **Theorem C\* for `ε = χ_E`, with Theorem V**: the division (`division_V`) and the last step
(`TheoremCstar.last_step`) give Theorem C's congruence `A ≡ B (mod p𝔇)` with no condition on `E_φ`.
`ps_congr` is `L^*(x) ≡ L^*(y)` for `L^* = -v^{-1} q`, a power series over `𝔇`. -/
theorem theoremCstar_V {O I : F → Prop} (hO : Order O I) {v : F → Int} (hu : UVal O v)
    (domain : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0) (M : F → Prop) (P : Nat) (ξ : Nat → F)
    (hξ : ∀ k, k < P → ξ k ^ P = 1 ∧ M (ξ k - 1)) (hdist : ∀ k l, k < P → l < P → k ≠ l → ξ k ≠ ξ l)
    (nu q vv vi Fp : F → F) (c : Nat → F)
    (washington_7_3 : ∀ x, M x → nu x = q x * ((1 + x) ^ P - 1) + peval c P x)
    (V : Nat → TheoremV.Setting O v) (washington_7_1 : ∀ k, k < P → nu (ξ k - 1) = (V k).I)
    (F_factor : ∀ x, M x → Fp x = -((1 + x) ^ P - 1) * vv x) (hv : ∀ x, M x → vv x * vi x = 1)
    (m : Nat) (p pinv : F) (Ip : I p) (opinv : O pinv) (hp : (1 + p) * pinv = 1)
    (hMm : M (pinv ^ m - 1)) (hM1 : M (pinv ^ 1 - 1))
    (u Om Omi Aside Bside : F) (oOmi : O Omi) (hOm : Om * Omi = 1) (oA : O Aside)
    (ps_congr : ∀ x y, M x → M y → I (x - y) → I (-(vi x) * q x - -(vi y) * q y))
    (hFm : Fp (pinv ^ m - 1) ≠ 0) (hF1 : Fp (pinv ^ 1 - 1) ≠ 0)
    (theoremC_values : nu (pinv ^ m - 1) = Fp (pinv ^ m - 1) * (u * (-Om) * Aside)
      ∧ nu (pinv ^ 1 - 1) = Fp (pinv ^ 1 - 1) * ((-Om) * Bside) ∧ I (u - 1)) :
    I (Aside - Bside) := by
  have hdiv := division_V hu domain M P ξ hξ hdist nu q vv vi Fp c washington_7_3 V washington_7_1 F_factor hv
  exact last_step hO domain m p pinv Ip opinv hp M hMm hM1 nu Fp (fun x => -(vi x) * q x) u Om Omi Aside Bside oOmi
    hOm oA ps_congr hdiv.2 hFm hF1 theoremC_values

/-! ## Lemma R into Corollary S -/

/-- **Corollary S with Lemma R.** As `CorollaryS.corollaryS`, with `W_j = W(j)` and the hypothesis `lemmaR`
replaced by the phases of `Phases.lemmaR`: [Tate (3.5.4)], (3.2.5), (3.2.6.1), (3.2.6.2), `Φ_j(π_𝔭)`
(`lam_pi_phase`) and the Hecke ratio at `√-d`. -/
theorem corollaryS_R {O I : F → Prop} (hO : Order O I) (n e j : Nat)
    (jf piR piRi eta etai Im Imi q qi cE cEi acE zE zEi r s h2 dd : F)
    (pp ppi pb pbi lamj lam0 epsj epsji eps0 eps0i lamjpi lam0pi Lj aLj : F) (W : Nat → F)
    (hpi : piR * piRi = 1) (heta : eta * etai = 1) (hq : q * qi = 1) (hpp : pp * ppi = 1) (hpb : pb * pbi = 1)
    (hIm : Im * Imi = 1) (hcE : cE * cEi = 1) (hzE : zE * zEi = 1) (h2_ : 2 * h2 = 1)
    (hej : epsj * epsji = 1) (he0 : eps0 * eps0i = 1)
    (hq4 : q ^ 4 = pp * pb) (root_j : Lj ^ 2 = W j * aLj ^ 2)
    -- the phases of Lemma R
    (Pinf Pp Pv Phi Phiv : Nat → F) (nv : Nat) (hnv : nv % 2 = 1)
    (σ ii sqp tauPh rho w wb wi wbi : F) (hσ : σ ^ 2 = 1) (hii : ii ^ 2 = -1)
    (hw : w * wi = 1) (hwbi : wb * wbi = 1) (hwb : wb = -w) (hrho : rho = w * wbi ∨ rho = wb * wi)
    (tate_3_5_4 : ∀ i, W i = Pinf i * Pp i * Pv i)
    (tate_3_2_5 : ∀ i, Pinf i = (σ * ii) ^ (2 * i + 1))
    (tate_3_2_6_2 : ∀ i, Pp i = Phi i * tauPh) (lam_pi_phase : ∀ i, Phi i = pp ^ i * pbi ^ (i + 1) * sqp)
    (tate_3_2_6_1 : ∀ i, Pv i = Phiv i ^ nv) (hecke_ratio : ∀ i, Phiv i = Phiv 0 * rho ^ i)
    -- as in `corollaryS`
    (lam_unit : lamj = lam0) (tate_eps_twist : epsj * lam0pi = eps0 * lamjpi)
    (lam_pi : lamjpi = pp ^ j * pbi ^ (1 + j) ∧ lam0pi = pbi ^ 1)
    (lemmaA_r : piR * eta ^ 2 * s = r * acE) (zeta_def : acE ^ 2 * zE ^ 2 = cE ^ 2)
    (lemmaA_zeta : zE ^ 2 = 1 ∨ zE ^ 2 = -1) (lemmaA_case : PeriodCase dd r s Im)
    (kf kfi Om Omi D ap c ci ddi : F)
    (hkf : kf * kfi = 1) (hOm : Om * Omi = 1) (hc : c * ci = 1) (hdd : dd * ddi = 1)
    (oh2 : O h2) (okf : O kf) (okfi : O kfi) (oOm : O Om) (oOmi : O Omi) (oD : O D) (opp : O pp)
    (oap : O ap) (oci : O ci) (oddi : O ddi)
    (theoremD : I (A kf Om D h2 n j - B jf piR Imi lamj epsji Lj cEi j))
    (corollaryQ_F0 : I (F0 lam0 eps0i (W 0) piR eta qi cEi - c * (-dd) ^ e * Psi kf Om h2 n))
    (ip_pi : I (pp - ap)) :
    I (c * X jf q aLj piRi etai j ^ 2 - 64 ^ j * ap ^ (2 * j) * (-ddi) ^ e * D ^ 2) :=
  corollaryS hO n e j jf piR piRi eta etai Im Imi q qi cE cEi acE zE zEi r s h2 dd pp ppi pb pbi lamj lam0 epsj
    epsji eps0 eps0i lamjpi lam0pi Lj aLj (W j) (W 0) hpi heta hq hpp hpb hIm hcE hzE h2_ hej he0 hq4 root_j
    (Phases.lemmaR W Pinf Pp Pv Phi Phiv nv hnv σ ii pp pbi sqp tauPh rho w wb wi wbi hσ hii hw hwbi hwb hrho
      tate_3_5_4 tate_3_2_5 tate_3_2_6_2 lam_pi_phase tate_3_2_6_1 hecke_ratio j)
    lam_unit tate_eps_twist lam_pi lemmaA_r zeta_def lemmaA_zeta lemmaA_case kf kfi Om Omi D ap c ci ddi hkf hOm hc
    hdd oh2 okf okfi oOm oOmi oD opp oap oci oddi theoremD corollaryQ_F0 ip_pi

/-! ## Lemma E into Theorem I part 2 -/

/-- **Lemma E feeds `lemmaE_slopes`.** For each `e`, `LemmaE.lemmaE` gives `2N Y_e = -μ S_e` with
`S_e = Σ_t ξ'_e(t) Σ_{i=1}^{N-2} λ'_{t,i}`; `S_e` is integral when the `ξ'_e(t)` are (`oxi`) and every slope is
(`aec_7_3_1`: `λ'` integral at points of order prime to `ℓ` on the good model [AEC VII.3.1]). `E_1`, `A` and `λ'` do
not depend on `e`; only `ξ'_e` does. -/
theorem slopes_of_lemmaE {O : F → Prop} {v : F → Int} (hu : UVal O v) {T : Type} (ts : List T) {N : Nat}
    (hN : 2 ≤ N) (n : Nat) (xi : Nat → T → F) (E A lam : T → Nat → F) (Y : Nat → F) (μ a1 h2 : F)
    (h2_ : 2 * h2 = 1)
    (rubin_7_15 : ∀ e, unit n e = true → Y e = h2 * (ts.map (fun t => xi e t * E t 1)).sum)
    (rubin_7_12 : ∀ t i, E t (i + 1) = E t i + E t 1 + A t i) (odd_periodic : ∀ t, E t (N - 1) = -E t 1)
    (slope : ∀ t i, A t (i + 1) = μ * (lam t (i + 1) + a1 * h2))
    (xi_sum : ∀ e, unit n e = true → (ts.map (xi e)).sum = 0)
    (oxi : ∀ e t, O (xi e t)) (aec_7_3_1 : ∀ t i, O (lam t (i + 1))) :
    ∀ e, unit n e = true → (2 * (N : F)) * Y e
      = -(μ * (ts.map (fun t => xi e t * ((List.range (N - 2)).map (fun i => lam t (i + 1))).sum)).sum)
      ∧ O ((ts.map (fun t => xi e t * ((List.range (N - 2)).map (fun i => lam t (i + 1))).sum)).sum) := by
  intro e he
  refine ⟨LemmaE.lemmaE ts hN (xi e) E A lam (Y e) μ a1 h2 h2_ (rubin_7_15 e he) rubin_7_12 odd_periodic slope
    (xi_sum e he), ?_⟩
  exact hu.mem_sum _ (fun t => hu.mem_mul (oxi e t) (hu.mem_sum _ (fun i => aec_7_3_1 t i) _)) ts

/-- **Theorem I part 2 with Lemma E.** As `TheoremI.part2_product` with `N_2 = 2N`, the hypothesis
`lemmaE_slopes` replaced by those of `LemmaE.lemmaE` and integral slopes. -/
theorem part2_product_E {O : F → Prop} {v : F → Int} (hu : UVal O v) {T : Type} (ts : List T) {N : Nat}
    (hN : 2 ≤ N) (n : Nat) (xi : Nat → T → F) (E A lam : T → Nat → F) (Y : Nat → F) (μ a1 h2 C N2i Nt : F)
    (h2_ : 2 * h2 = 1) (hN2 : (2 * (N : F)) * N2i = 1)
    (rubin_7_15 : ∀ e, unit n e = true → Y e = h2 * (ts.map (fun t => xi e t * E t 1)).sum)
    (rubin_7_12 : ∀ t i, E t (i + 1) = E t i + E t 1 + A t i) (odd_periodic : ∀ t, E t (N - 1) = -E t 1)
    (slope : ∀ t i, A t (i + 1) = μ * (lam t (i + 1) + a1 * h2))
    (xi_sum : ∀ e, unit n e = true → (ts.map (xi e)).sum = 0)
    (oxi : ∀ e t, O (xi e t)) (aec_7_3_1 : ∀ t i, O (lam t (i + 1)))
    (hNt : Nt = C * uprod n Y) :
    Ge v Nt (v C - (phi n : Nat) * v (2 * (N : F)) + (phi n : Nat) * v μ) :=
  part2_product hu.toDVal n Y
    (fun e => (ts.map (fun t => xi e t * ((List.range (N - 2)).map (fun i => lam t (i + 1))).sum)).sum)
    C (2 * (N : F)) N2i μ Nt hN2
    (slopes_of_lemmaE hu ts hN n xi E A lam Y μ a1 h2 h2_ rubin_7_15 rubin_7_12 odd_periodic slope xi_sum oxi
      aec_7_3_1) hNt

/-- **Theorem I′ at `ℓ ∤ dp`, with Lemma E**: `TheoremIPrime.at_good` with `N_P = N`, `μ = 1` (the minimal
model, good at `ℓ`), and `lemmaE_slopes` from `LemmaE.lemmaE` and integral slopes. -/
theorem at_good_E {O : F → Prop} {v : F → Int} (hu : UVal O v) {T : Type} (ts : List T) {N n m : Nat}
    (hN : 2 ≤ N) (xi : Nat → T → F) (E A lam : T → Nat → F) (Y : Nat → F) (a1 h2 : F)
    (σ w wi pb pbi Ni Nt : F) (hσ : σ ^ 2 = 1) (ow : O w) (owi : O wi) (hw : w * wi = 1)
    (opb : O pb) (opbi : O pbi) (hpb : pb * pbi = 1) (oN : O (N : F)) (oNi : O Ni) (hNi : (N : F) * Ni = 1)
    (h2_ : 2 * h2 = 1)
    (rubin_7_15 : ∀ e, unit n e = true → Y e = h2 * (ts.map (fun t => xi e t * E t 1)).sum)
    (rubin_7_12 : ∀ t i, E t (i + 1) = E t i + E t 1 + A t i) (odd_periodic : ∀ t, E t (N - 1) = -E t 1)
    (slope : ∀ t i, A t (i + 1) = 1 * (lam t (i + 1) + a1 * h2))
    (xi_sum : ∀ e, unit n e = true → (ts.map (xi e)).sum = 0)
    (oxi : ∀ e t, O (xi e t)) (aec_7_3_1 : ∀ t i, O (lam t (i + 1)))
    (const63 : Nt = σ * 2 ^ phi n * (wi ^ 2) ^ m * pbi ^ m * uprod n Y) : O Nt :=
  TheoremIPrime.at_good hu.toDVal Y _ σ w wi pb pbi (N : F) Ni h2 Nt hσ ow owi hw opb opbi hpb oN oNi hNi h2_
    (slopes_of_lemmaE hu ts hN n xi E A lam Y 1 a1 h2 h2_ rubin_7_15 rubin_7_12 odd_periodic slope xi_sum oxi
      aec_7_3_1) const63

end ThetaLaws.Integrality.Join
