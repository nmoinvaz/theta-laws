import ThetaLaws.Integrality.Basic

/-!
# Corollary S: the squared line of (56)

`proofs/congruences-4.md`, Corollary S: `c_d X_j² ≡ 64^j a_p^{2j} (-d)^{-k/2} (δ^j G_k)² (mod p)`, with
`c_d = 1` at `d ≥ 7` and `c₂ = 2`.

Names. `piR` is the real `π`, `pp`, `pb` are `π_𝔭`, `π̄_𝔭`, `eta = |η(z_d)|`, `Im = Im ϑ`, `cE = c_E`,
`acE = |c_E|`, `zE = ζ_E`, `q = p^{1/4}`, `L = L(φ_j, j+1)`, `aL = |L|`, `W = W_j`, `lam = λ_{j,𝔭}(2ϑ)`,
`eps = ε(0, λ_{j,𝔭})`, `jf = j!`, `kf = (k-1)!`, `Om = Ω_p`, `D = δ^j G_k`, `h2 = 1/2`. A trailing `i` marks an
inverse, given with its equation `x * xi = 1`; the trailing `0` marks the value at `j = 0`.
-/

namespace ThetaLaws.Integrality.CorollaryS

open Lean.Grind ThetaLaws.Integrality

variable {F : Type} [CommRing F]

theorem neg_mul_neg' (a b : F) : -a * -b = a * b := by grind

/-- `B_j = j! (π/Im ϑ)^j λ_{j,𝔭}(2ϑ) ε(0, λ_{j,𝔭})^{-1} L(φ_j, j+1)/c_E^{1+2j}`, the right side of Theorem D, and
of Theorem C at `j = 0` -/
def B (jf piR Imi lam epsi L cEi : F) (j : Nat) : F :=
  jf * (piR * Imi) ^ j * lam * epsi * L * cEi ^ (1 + 2 * j)

/-- `X_j = j! p^{(2j+1)/4} |L(φ_j, j+1)|/(π^{j+1} |η(z_d)|^{4j+2})` of cm.md -/
def X (jf q aL piRi etai : F) (j : Nat) : F :=
  jf * q ^ (2 * j + 1) * aL * piRi ^ (j + 1) * etai ^ (4 * j + 2)

/-- `A_j = (-1)^{k-1} (k-1)! (-4)^j Ω_p^{k-1} δ^j G_k/2`, the left side of Theorem D, with `n = k - 1` -/
def A (kf Om D h2 : F) (n j : Nat) : F :=
  (-1) ^ n * kf * (-4) ^ j * Om ^ n * D * h2

/-- `Ψ = ((k-1)! Ω_p^{k-1}/2)²` -/
def Psi (kf Om h2 : F) (n : Nat) : F := (kf * Om ^ n * h2) ^ 2

/-- `F_0`, the factor with `B_0² = F_0 X_0²`: `λ_{0,𝔭}(2ϑ)² ε(0, λ_{0,𝔭})^{-2} W_0 π² |η|⁴/(p^{1/2} c_E²)` -/
def F0 (lam0 eps0i W0 piR eta qi cEi : F) : F :=
  lam0 ^ 2 * eps0i ^ 2 * W0 * piR ^ 2 * eta ^ 4 * qi ^ 2 * cEi ^ 2

/-! ## The factors of `A_j²` and `B_j²` -/

/-- **Corollary S, `A_j²`**: `A_j² = 16^j Ψ (δ^j G_k)²`. -/
theorem a_sq (kf Om D h2 : F) (n j : Nat) : A kf Om D h2 n j ^ 2 = 16 ^ j * Psi kf Om h2 n * D ^ 2 := by
  have s : ((-1 : F) ^ n) ^ 2 = 1 := by
    rw [← pow_mul_comm, pow_mul_nat, show (-1 : F) ^ 2 = 1 by grind, Semiring.one_pow]
  have f : ((-4 : F) ^ j) ^ 2 = 16 ^ j := by
    rw [← pow_mul_comm, pow_mul_nat, show (-4 : F) ^ 2 = 16 by grind]
  unfold A Psi
  generalize (-1 : F) ^ n = sn at s ⊢
  generalize (-4 : F) ^ j = fj at f ⊢
  rw [← f]
  grind

/-- **Corollary S, the `ε`-factor ratio** ("as in the proof of (56)"). `λ_{j,𝔭}/λ_{0,𝔭}` is unramified, so
`ε(0, λ_{j,𝔭})/ε(0, λ_{0,𝔭}) = λ_{j,𝔭}(π_𝔭)/λ_{0,𝔭}(π_𝔭)` (`tate_eps_twist`, [Tate (3.2.6)] with `c = π_𝔭`),
and `λ_{j,𝔭}(π_𝔭) = π_𝔭^j π̄_𝔭^{-1-j}` at `j` and `0` (`lam_pi`). Then
`ε(0, λ_{j,𝔭})^{-1} = ε(0, λ_{0,𝔭})^{-1} (π̄_𝔭/π_𝔭)^j`. -/
theorem eps_ratio (j : Nat) (pp ppi pb pbi epsj epsji eps0 eps0i lamjpi lam0pi : F)
    (hpp : pp * ppi = 1) (hpb : pb * pbi = 1) (hej : epsj * epsji = 1) (he0 : eps0 * eps0i = 1)
    (tate_eps_twist : epsj * lam0pi = eps0 * lamjpi)
    (lam_pi : lamjpi = pp ^ j * pbi ^ (1 + j) ∧ lam0pi = pbi ^ 1) :
    epsji = eps0i * (pb * ppi) ^ j := by
  obtain ⟨hj, h0⟩ := lam_pi
  rw [hj, h0, Semiring.pow_add, Semiring.pow_one] at tate_eps_twist
  rw [CommSemiring.mul_pow]
  have a := pow_inv pp ppi hpp j
  have b := pow_inv pb pbi hpb j
  generalize pp ^ j = P at *
  generalize ppi ^ j = Pi at *
  generalize pb ^ j = Q at *
  generalize pbi ^ j = Qi at *
  grind

/-- **Corollary S, the period ratio**: `(π² |η(z_d)|⁴/(Im ϑ c_E²))² = 1/4` at every `d`. At `d ≥ 7`, `s = 1`,
`r⁴ = d/16` and `(Im ϑ)² = d/4`; at `d = 2`, `s = √2`, `r⁴ = 2` and `(Im ϑ)² = 2`. -/
inductive PeriodCase (dd r s Im : F) : Prop
  | ge7 : s = 1 → r ^ 4 * 16 = dd → Im ^ 2 * 4 = dd → PeriodCase dd r s Im
  | two : s ^ 2 = 2 → r ^ 4 = 2 → Im ^ 2 = 2 → PeriodCase dd r s Im

/-- **Corollary S, the period ratio**. With `π |η(z_d)|² s = r |c_E|` (Lemma A's `r`, `s = √2` at `d = 2`),
`|c_E|² ζ_E² = c_E²` (`ζ_E = c_E/|c_E|`), `ζ_E² = ±1` and `r⁴` (Lemma A), and `(Im ϑ)²`, the ratio is
`(π² |η|⁴/(Im ϑ c_E²))² = 1/4` at every `d`. -/
theorem period_ratio (dd r s Im Imi piR eta cE cEi acE zE zEi h2 : F)
    (hIm : Im * Imi = 1) (hcE : cE * cEi = 1) (hzE : zE * zEi = 1) (h2_ : 2 * h2 = 1)
    (lemmaA_r : piR * eta ^ 2 * s = r * acE) (zeta_def : acE ^ 2 * zE ^ 2 = cE ^ 2)
    (lemmaA_zeta : zE ^ 2 = 1 ∨ zE ^ 2 = -1) (lemmaA_case : PeriodCase dd r s Im) :
    (piR ^ 2 * eta ^ 4 * Imi * cEi ^ 2) ^ 2 * 4 = 1 := by
  have z4 : zEi ^ 4 = 1 := by
    rcases lemmaA_zeta with h | h
    · have : zEi ^ 4 = (zE * zEi) ^ 4 * zEi ^ 4 * (zE ^ 2) ^ 2 := by rw [h]; grind
      rw [this, hzE]; grind
    · have : zEi ^ 4 = (zE * zEi) ^ 4 * zEi ^ 4 * (zE ^ 2) ^ 2 := by rw [h]; grind
      rw [this, hzE]; grind
  have hac : acE ^ 2 = cE ^ 2 * zEi ^ 2 := by
    have : acE ^ 2 = acE ^ 2 * zE ^ 2 * zEi ^ 2 := by
      rw [show acE ^ 2 * zE ^ 2 * zEi ^ 2 = acE ^ 2 * (zE * zEi) ^ 2 by grind, hzE]; grind
    rw [this, zeta_def]
  cases lemmaA_case with
  | ge7 hs hr hI =>
    subst hs
    have e : piR ^ 2 * eta ^ 4 = r ^ 2 * acE ^ 2 := by grind
    have : (piR ^ 2 * eta ^ 4 * Imi * cEi ^ 2) ^ 2 * 4
        = (r ^ 4 * 16) * (Im * Imi) ^ 2 * Imi ^ 2 * zEi ^ 4 * (cE * cEi) ^ 4 * h2 ^ 4 * 4 := by
      rw [e, hac, hIm]; grind
    rw [this, hr, ← hI, hIm, hcE, z4]
    grind
  | two hs hr hI =>
    have e : piR ^ 2 * eta ^ 4 = r ^ 2 * cE ^ 2 * zEi ^ 2 * h2 := by
      have e2 : (piR ^ 2 * eta ^ 4) * 2 = r ^ 2 * acE ^ 2 := by grind
      rw [hac] at e2
      have : piR ^ 2 * eta ^ 4 = (piR ^ 2 * eta ^ 4) * 2 * h2 := by grind
      rw [this, e2]; grind
    have iI : Imi ^ 2 = h2 := by
      have : Imi ^ 2 = (Im * Imi) ^ 2 * h2 + Imi ^ 2 * (1 - 2 * h2) + Imi ^ 2 * h2 * (2 - Im ^ 2) := by grind
      rw [this, hIm, h2_, hI]; grind
    have : (piR ^ 2 * eta ^ 4 * Imi * cEi ^ 2) ^ 2 * 4 = r ^ 4 * (cE * cEi) ^ 4 * zEi ^ 4 * h2 ^ 2 * Imi ^ 2 * 4 := by
      rw [e]; grind
    rw [this, hr, hcE, z4, iI]
    have : (2 : F) * 1 ^ 4 * 1 * h2 ^ 2 * h2 * 4 = (2 * h2) ^ 3 := by grind
    rw [this, h2_]; grind

/-- **Corollary S, `(π̄_𝔭/π_𝔭)^j p^{-j} = π_𝔭^{-2j}`**, from `p = π_𝔭 π̄_𝔭`. -/
theorem conj_ratio (j : Nat) (pp ppi pb p pi : F) (hpp : pp * ppi = 1) (hp : p * pi = 1) (hppb : p = pp * pb) :
    (pb * ppi) ^ j * pi ^ j = ppi ^ (2 * j) := by
  have : pb * ppi * pi = ppi * ppi := by
    have : pi = pi * (pp * ppi) := by rw [hpp]; grind
    rw [this, show pb * ppi * (pi * (pp * ppi)) = (p * pi) * ppi * ppi by rw [hppb]; grind, hp]; grind
  rw [← CommSemiring.mul_pow, pow_mul_comm, this, CommSemiring.mul_pow]
  grind

/-- **Corollary S at `j = 0`**: `B_0² = F_0 X_0²`, using of `L(φ, 1)` only `L² = W |L|²`. -/
theorem b0_sq (piR piRi eta etai Imi q qi lam0 eps0i L0 aL0 W0 cEi : F)
    (hpi : piR * piRi = 1) (heta : eta * etai = 1) (hq : q * qi = 1) (root0 : L0 ^ 2 = W0 * aL0 ^ 2) :
    B 1 piR Imi lam0 eps0i L0 cEi 0 ^ 2 = F0 lam0 eps0i W0 piR eta qi cEi * X 1 q aL0 piRi etai 0 ^ 2 := by
  unfold B X F0
  simp only [Semiring.pow_zero, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Semiring.pow_one]
  have e : L0 ^ 2 = L0 * L0 := by grind
  rw [show (1 * 1 * lam0 * eps0i * L0 * cEi) ^ 2 = lam0 ^ 2 * eps0i ^ 2 * L0 ^ 2 * cEi ^ 2 by grind, root0]
  have : (piR * piRi) ^ 2 * (eta * etai) ^ 4 * (q * qi) ^ 2 = 1 := by rw [hpi, heta, hq]; grind
  grind

/-- **Corollary S, `B_j²`**: `B_j² = F_0 (4π_𝔭²)^{-j} X_j²`, written as `B_j² (4π_𝔭²)^j = F_0 X_j²`. The factors of
the page's list: `(j!)²` is common to `B_j²` and `X_j²`; `λ_{j,𝔭}(2ϑ) = λ_{0,𝔭}(2ϑ)` (`lam_unit`, as `2ϑ` is a
unit at `𝔭`); `ε(0, λ_{j,𝔭})^{-1} = ε(0, λ_{0,𝔭})^{-1} (π̄_𝔭/π_𝔭)^j` (`eps`, from `eps_ratio`);
`L(φ_j, j+1)² = W_j |L(φ_j, j+1)|²` (`root_j`), `W_j = W_0 (π_𝔭/π̄_𝔭)^j` (`lemmaR`, Lemma R); the period ratio
(`per`, from `period_ratio`); and `q⁴ = p = π_𝔭 π̄_𝔭`. -/
theorem bj_sq (j : Nat) (jf piR piRi eta etai Imi q qi cEi pp ppi pb pbi lamj lam0 epsji eps0i Lj aLj Wj W0 : F)
    (hpi : piR * piRi = 1) (heta : eta * etai = 1) (hq : q * qi = 1) (hpp : pp * ppi = 1) (hpb : pb * pbi = 1)
    (hq4 : q ^ 4 = pp * pb) (root_j : Lj ^ 2 = Wj * aLj ^ 2) (lemmaR : Wj = W0 * (pp * pbi) ^ j)
    (lam_unit : lamj = lam0) (eps : epsji = eps0i * (pb * ppi) ^ j)
    (per : (piR ^ 2 * eta ^ 4 * Imi * cEi ^ 2) ^ 2 * 4 = 1) :
    B jf piR Imi lamj epsji Lj cEi j ^ 2 * (4 * pp ^ 2) ^ j
      = F0 lam0 eps0i W0 piR eta qi cEi * X jf q aLj piRi etai j ^ 2 := by
  unfold B X F0
  have perj := pow_eq_one _ per j
  have hq4j : (q ^ j) ^ 4 = pp ^ j * pb ^ j := by
    rw [← pow_mul_comm, pow_mul_nat, hq4, CommSemiring.mul_pow]
  have bL : (jf * (piR * Imi) ^ j * lamj * epsji * Lj * cEi ^ (1 + 2 * j)) ^ 2
      = jf ^ 2 * ((piR * Imi) ^ j) ^ 2 * lamj ^ 2 * epsji ^ 2 * (Wj * aLj ^ 2) * (cEi ^ (1 + 2 * j)) ^ 2 := by
    rw [← root_j]; grind
  rw [bL, lemmaR, lam_unit, eps]
  simp only [CommSemiring.mul_pow, Semiring.pow_add, pow_mul_comm, Semiring.pow_one, pow_swap _ 2 j,
    pow_swap _ 4 j] at perj ⊢
  have i1 := pow_inv piR piRi hpi j
  have i2 := pow_inv eta etai heta j
  have i3 := pow_inv pp ppi hpp j
  have i4 := pow_inv pb pbi hpb j
  generalize piR ^ j = P at *
  generalize piRi ^ j = Pi at *
  generalize eta ^ j = E at *
  generalize etai ^ j = Ei at *
  generalize Imi ^ j = Ii at *
  generalize cEi ^ j = Ci at *
  generalize q ^ j = Q at *
  generalize pp ^ j = A1 at *
  generalize ppi ^ j = A1i at *
  generalize pb ^ j = B1 at *
  generalize pbi ^ j = B1i at *
  generalize (4 : F) ^ j = Fj at *
  grind

/-- The last step of Corollary S, with `j`-th powers as atoms: `F4 = 4^j`, `Pj = π_𝔭^j`, `Apj = a_p^j`, `E = (-d)^{k/2}`.
From `A_j ≡ B_j`, `A_j² = 16^j Ψ D²`, `B_j² (4π_𝔭²)^j = F_0 X_j²`, `F_0 ≡ c E Ψ` and `π_𝔭 ≡ a_p`, with `F_0`, `Ψ`, `E`
units: `c X_j² ≡ 64^j a_p^{2j} E^{-1} D²`. -/
theorem final_algebra {O I : F → Prop} (hO : Order O I) {Aj Bj Xj f0 f0i ψ ψi E Ei F4 Pj Apj c D : F}
    (oAj : O Aj) (oBj : O Bj) (of0i : O f0i) (hf0 : f0 * f0i = 1) (oPsi : O ψ) (oPsii : O ψi) (hPsi : ψ * ψi = 1)
    (oEi : O Ei) (hE : E * Ei = 1) (oFj : O F4) (oPj : O Pj) (oAPj : O Apj) (oD : O D)
    (theoremD : I (Aj - Bj)) (hB : Bj ^ 2 * (F4 * Pj ^ 2) = f0 * Xj ^ 2) (hA : Aj ^ 2 = F4 ^ 2 * ψ * D ^ 2)
    (corollaryQ_F0 : I (f0 - c * E * ψ)) (rj : I (Pj - Apj)) :
    I (c * Xj ^ 2 - F4 ^ 3 * Apj ^ 2 * Ei * D ^ 2) := by
  -- `X_j² = F_0^{-1} B_j² (4π_𝔭²)^j` lies in `𝔇`
  have oX2 : O (Xj ^ 2) := by
    have e : Xj ^ 2 = f0i * (Bj * Bj * (F4 * Pj ^ 2)) := by
      have : Xj ^ 2 = (f0 * f0i) * Xj ^ 2 := by rw [hf0]; grind
      rw [this, show f0 * f0i * Xj ^ 2 = f0i * (f0 * Xj ^ 2) by grind, ← hB]; grind
    rw [e]; exact hO.mul of0i (hO.mul (hO.mul oBj oBj) (hO.mul oFj (hO.pow oPj 2)))
  have s1 : I (Aj ^ 2 - Bj ^ 2) := by
    have := hO.imul (hO.add oAj oBj) theoremD
    rwa [show (Aj + Bj) * (Aj - Bj) = Aj ^ 2 - Bj ^ 2 by grind] at this
  have e : c * Xj ^ 2 - (F4 ^ 3 * Apj ^ 2 * Ei * D ^ 2)
      = (-(Ei * ψi * F4 * Pj ^ 2)) * (Aj ^ 2 - Bj ^ 2)
        + (-(Ei * ψi * Xj ^ 2)) * (f0 - c * E * ψ)
        + (Ei * ψi * F4 ^ 3 * ψ * D ^ 2 * (Pj + Apj)) * (Pj - Apj) := by
    have : c * Xj ^ 2 - (F4 ^ 3 * Apj ^ 2 * Ei * D ^ 2)
        = c * Xj ^ 2 * ((E * Ei) * (ψ * ψi)) - (F4 ^ 3 * Apj ^ 2 * Ei * D ^ 2) * (ψ * ψi) := by
      rw [hE, hPsi]; grind
    rw [this]
    have hB' := hB
    have : (-(Ei * ψi * F4 * Pj ^ 2)) * (Aj ^ 2 - Bj ^ 2) = -(Ei * ψi * F4 * Pj ^ 2) * Aj ^ 2
        + Ei * ψi * (Bj ^ 2 * (F4 * Pj ^ 2)) := by grind
    rw [this, hB', hA]
    grind
  rw [e]
  exact hO.iadd (hO.iadd (hO.imul (hO.neg (hO.mul (hO.mul (hO.mul oEi oPsii) oFj) (hO.pow oPj 2))) s1)
    (hO.imul (hO.neg (hO.mul (hO.mul oEi oPsii) oX2)) corollaryQ_F0))
    (hO.imul (hO.mul (hO.mul (hO.mul (hO.mul (hO.mul oEi oPsii) (hO.pow oFj 3)) oPsi) (hO.pow oD 2))
      (hO.add oPj oAPj)) rj)


/-- **Corollary S.** In `𝔇 ⊂ F` with `p𝔇` (`Order O I`): if Theorem D holds (`theoremD`, `A_j ≡ B_j`), Corollary Q
evaluates `F_0 ≡ c_d (-d)^{k/2} Ψ` (`corollaryQ_F0`), and `π_𝔭 ≡ a_p` (`ip_pi`, as `i_p` induces `𝔭̄`), then

`c_d X_j² ≡ 64^j a_p^{2j} (-d)^{-k/2} (δ^j G_k)² (mod p𝔇)`,

with `n = k - 1`, `e = k/2`, `c = c_d`, `dd = d` and `ddi = 1/d`. `B_j² (4π_𝔭²)^j = F_0 X_j²` comes from `bj_sq`,
with the `ε` ratio of `eps_ratio` and the period ratio of `period_ratio` at both kinds of `d`. `X_j²` is shown to lie
in `𝔇`, as `F_0` is a unit.

Hypotheses: `theoremD` stands for Theorem D of congruences.md (Hida–Tilouine's measure and Betina–Hsieh (4.13));
`corollaryQ_F0` for Corollary Q's evaluation of `F_0` (Theorem C, Lemmas W and H, Wilson); `lemmaR` for Lemma R;
`tate_eps_twist` for [Tate (3.2.6)] and `lam_pi` for `λ_{j,𝔭}(π_𝔭) = π_𝔭^j π̄_𝔭^{-1-j}`, both from the proof of
(56); `lam_unit` for `2ϑ` being a unit at `𝔭`; `lemmaA_r`, `lemmaA_zeta`, `lemmaA_case` for Lemma A and
`Im ϑ = √|D_K|/2`; `root_j` for `L = W_j L̄`; `hq4` for `q = p^{1/4}`, `p = π_𝔭 π̄_𝔭`. Weaker than the page: `F`
is any commutative ring, and the integrality of `Ω_p`, `(k-1)!`, `δ^j G_k`, `π_𝔭`, `a_p`, `1/c_d`, `1/d` and the
inverses of `Ω_p`, `(k-1)!` are hypotheses. -/
theorem corollaryS {O I : F → Prop} (hO : Order O I) (n e j : Nat)
    -- the field identities
    (jf piR piRi eta etai Im Imi q qi cE cEi acE zE zEi r s h2 dd : F)
    (pp ppi pb pbi lamj lam0 epsj epsji eps0 eps0i lamjpi lam0pi Lj aLj Wj W0 : F)
    (hpi : piR * piRi = 1) (heta : eta * etai = 1) (hq : q * qi = 1) (hpp : pp * ppi = 1) (hpb : pb * pbi = 1)
    (hIm : Im * Imi = 1) (hcE : cE * cEi = 1) (hzE : zE * zEi = 1) (h2_ : 2 * h2 = 1)
    (hej : epsj * epsji = 1) (he0 : eps0 * eps0i = 1)
    (hq4 : q ^ 4 = pp * pb) (root_j : Lj ^ 2 = Wj * aLj ^ 2) (lemmaR : Wj = W0 * (pp * pbi) ^ j)
    (lam_unit : lamj = lam0) (tate_eps_twist : epsj * lam0pi = eps0 * lamjpi)
    (lam_pi : lamjpi = pp ^ j * pbi ^ (1 + j) ∧ lam0pi = pbi ^ 1)
    (lemmaA_r : piR * eta ^ 2 * s = r * acE) (zeta_def : acE ^ 2 * zE ^ 2 = cE ^ 2)
    (lemmaA_zeta : zE ^ 2 = 1 ∨ zE ^ 2 = -1) (lemmaA_case : PeriodCase dd r s Im)
    -- the congruences in 𝔇
    (kf kfi Om Omi D ap c ci ddi : F)
    (hkf : kf * kfi = 1) (hOm : Om * Omi = 1) (hc : c * ci = 1) (hdd : dd * ddi = 1)
    (oh2 : O h2) (okf : O kf) (okfi : O kfi) (oOm : O Om) (oOmi : O Omi) (oD : O D) (opp : O pp)
    (oap : O ap) (oci : O ci) (oddi : O ddi)
    (theoremD : I (A kf Om D h2 n j - B jf piR Imi lamj epsji Lj cEi j))
    (corollaryQ_F0 : I (F0 lam0 eps0i W0 piR eta qi cEi - c * (-dd) ^ e * Psi kf Om h2 n))
    (ip_pi : I (pp - ap)) :
    I (c * X jf q aLj piRi etai j ^ 2 - 64 ^ j * ap ^ (2 * j) * (-ddi) ^ e * D ^ 2) := by
  -- the exact identity in `F`
  have eps := eps_ratio j pp ppi pb pbi epsj epsji eps0 eps0i lamjpi lam0pi hpp hpb hej he0 tate_eps_twist lam_pi
  have per := period_ratio dd r s Im Imi piR eta cE cEi acE zE zEi h2 hIm hcE hzE h2_ lemmaA_r zeta_def
    lemmaA_zeta lemmaA_case
  have hB := bj_sq j jf piR piRi eta etai Imi q qi cEi pp ppi pb pbi lamj lam0 epsji eps0i Lj aLj Wj W0
    hpi heta hq hpp hpb hq4 root_j lemmaR lam_unit eps per
  have hA := a_sq kf Om D h2 n j
  -- memberships
  have o4 : O 4 := hO.ofNat 4
  have oAj : O (A kf Om D h2 n j) := by
    unfold A
    exact hO.mul (hO.mul (hO.mul (hO.mul (hO.mul (hO.pow (hO.neg hO.one) n) okf) (hO.pow (hO.neg o4) j))
      (hO.pow oOm n)) oD) oh2
  have oBj : O (B jf piR Imi lamj epsji Lj cEi j) := by
    have e : B jf piR Imi lamj epsji Lj cEi j
        = A kf Om D h2 n j - (A kf Om D h2 n j - B jf piR Imi lamj epsji Lj cEi j) := by grind
    rw [e]; exact hO.sub oAj (hO.le theoremD)
  have oPsi : O (Psi kf Om h2 n) := by
    unfold Psi; exact hO.pow (hO.mul (hO.mul okf (hO.pow oOm n)) oh2) 2
  have hPsi : Psi kf Om h2 n * (kfi * Omi ^ n * 2) ^ 2 = 1 := by
    unfold Psi
    have hM := pow_inv Om Omi hOm n
    generalize Om ^ n = M at *
    generalize Omi ^ n = Mi at *
    have : (kf * M * h2) ^ 2 * (kfi * Mi * 2) ^ 2 = ((kf * kfi) * (M * Mi) * (2 * h2)) ^ 2 := by grind
    rw [this, hkf, hM, h2_]; grind
  have oPsii : O ((kfi * Omi ^ n * 2) ^ 2) := hO.pow (hO.mul (hO.mul okfi (hO.pow oOmi n)) (hO.ofNat 2)) 2
  have hE : (-dd) ^ e * (-ddi) ^ e = 1 := pow_inv _ _ (by rw [neg_mul_neg', hdd]) e
  have oEi : O ((-ddi) ^ e) := hO.pow (hO.neg oddi) e
  -- `F_0` is a unit, as it is congruent to the unit `c_d (-d)^{k/2} Ψ`
  obtain ⟨f0i, of0i, hf0⟩ := hO.unit_of_congr
    (hO.mul (hO.mul oci oEi) oPsii) (by
      have : c * (-dd) ^ e * Psi kf Om h2 n * (ci * (-ddi) ^ e * (kfi * Omi ^ n * 2) ^ 2)
          = (c * ci) * ((-dd) ^ e * (-ddi) ^ e) * (Psi kf Om h2 n * (kfi * Omi ^ n * 2) ^ 2) := by grind
      rw [this, hc, hE, hPsi]; grind) corollaryQ_F0
  -- powers of `j` as atoms
  have h4 : (4 * pp ^ 2) ^ j = 4 ^ j * (pp ^ j) ^ 2 := by rw [CommSemiring.mul_pow, pow_swap]
  have h16 : (16 : F) ^ j = (4 ^ j) ^ 2 := by rw [show (16 : F) = 4 ^ 2 by grind, pow_swap]
  have h64 : (64 : F) ^ j = (4 ^ j) ^ 3 := by rw [show (64 : F) = 4 ^ 3 by grind, pow_swap]
  have hap : ap ^ (2 * j) = (ap ^ j) ^ 2 := pow_mul_comm ap 2 j
  have rj : I (pp ^ j - ap ^ j) := hO.ipow opp oap ip_pi j
  have oFj : O ((4 : F) ^ j) := hO.pow o4 j
  have oPj : O (pp ^ j) := hO.pow opp j
  have oAPj : O (ap ^ j) := hO.pow oap j
  rw [h4] at hB
  rw [h16] at hA
  rw [h64, hap]
  exact final_algebra hO oAj oBj of0i hf0 oPsi oPsii hPsi oEi hE oFj oPj oAPj oD theoremD hB hA corollaryQ_F0 rj

end ThetaLaws.Integrality.CorollaryS
