import ThetaLaws.Integrality.Basic
import ThetaLaws.Weights.Basic

/-!
# Lemma R and Lemma W′: products of local phases

`proofs/congruences-4.md`, Lemma R (root numbers in weight `2j + 2`) and Lemma W′ (the root numbers of (63)). A root
number is the product of the phases of the local constants [Tate (3.5.4)], one factor for `∞`, for `𝔭` and for the
prime `v` over `d`; the phases at the other places are 1. Each local phase is given by Tate's formulas as a
hypothesis, and Lean checks the products. Products over `e` run over the units mod `n`, with `unit`, `phi` and
`usum` of `ThetaLaws.Weights.Basic`.
-/

namespace ThetaLaws.Integrality.Phases

open Lean.Grind ThetaLaws.Integrality
open ThetaLaws.Weights (unit phi usum unit_self unit_reflect usum_id)

variable {F : Type} [CommRing F]

/-! ## Products over the units mod `n` -/

/-- `∏ g(e)` over the units `e` in `[0, n)` -/
def uprod (n : Nat) (g : Nat → F) : F := ((List.range n).map (fun e => if unit n e then g e else 1)).prod

theorem lprod_append : ∀ l₁ l₂ : List F, (l₁ ++ l₂).prod = l₁.prod * l₂.prod
  | [], l₂ => by simp only [List.nil_append, List.prod_nil]; grind
  | x :: l₁, l₂ => by simp only [List.cons_append, List.prod_cons, lprod_append l₁ l₂]; grind

theorem lprod_mul (f g : Nat → F) : ∀ l : List Nat,
    (l.map (fun e => f e * g e)).prod = (l.map f).prod * (l.map g).prod
  | [] => by simp only [List.map_nil, List.prod_nil]; grind
  | e :: l => by simp only [List.map_cons, List.prod_cons, lprod_mul f g l]; grind

theorem uprod_mul (n : Nat) (f g : Nat → F) : uprod n (fun e => f e * g e) = uprod n f * uprod n g := by
  unfold uprod
  rw [← lprod_mul]
  congr 1
  apply List.map_congr_left
  intro e _
  cases unit n e <;> simp <;> grind

theorem lprod_ite_const (P : Nat → Bool) (x : F) : ∀ l : List Nat,
    (l.map (fun e => if P e then x else 1)).prod = x ^ (l.countP P)
  | [] => by simp only [List.map_nil, List.prod_nil, List.countP_nil, Semiring.pow_zero]
  | e :: l => by
    simp only [List.map_cons, List.prod_cons, List.countP_cons, lprod_ite_const P x l]
    cases P e <;> simp [Semiring.pow_add, Semiring.pow_one] <;> grind

theorem uprod_const (n : Nat) (x : F) : uprod n (fun _ => x) = x ^ phi n := lprod_ite_const _ x _

theorem lprod_ite_pow (P : Nat → Bool) (y : F) (a : Nat → Nat) : ∀ l : List Nat,
    (l.map (fun e => if P e then y ^ a e else 1)).prod = y ^ (l.map (fun e => if P e then a e else 0)).sum
  | [] => by simp only [List.map_nil, List.prod_nil, List.sum_nil, Semiring.pow_zero]
  | e :: l => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons, lprod_ite_pow P y a l, Semiring.pow_add]
    cases P e <;> simp [Semiring.pow_zero] <;> grind

theorem uprod_pow (n : Nat) (y : F) (a : Nat → Nat) : uprod n (fun e => y ^ a e) = y ^ usum n a :=
  lprod_ite_pow _ y a _

/-- the pairing of `e` with `n - e` in `[0, n]`, with the middle term `n/2` where `n` is even -/
theorem prod_pair (n : Nat) : ∀ h : Nat → F, ((List.range (n + 1)).map h).prod
    = ((List.range ((n + 1) / 2)).map (fun e => h e * h (n - e))).prod * (if n % 2 = 0 then h (n / 2) else 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    match n with
    | 0 => simp [List.range_succ]; grind
    | 1 => simp [List.range_succ]; grind
    | m + 2 =>
      have hl : ((List.range (m + 2 + 1)).map h).prod
          = h 0 * (((List.range (m + 1)).map (fun e => h (e + 1))).prod * h (m + 2)) := by
        rw [List.range_succ_eq_map, List.range_succ, List.map_cons, List.prod_cons, List.map_map, List.map_append,
          lprod_append]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Function.comp_def,
          Nat.succ_eq_add_one]
        grind
      rw [hl, ih m (by omega) (fun e => h (e + 1))]
      rw [show (m + 2 + 1) / 2 = (m + 1) / 2 + 1 by omega, List.range_succ_eq_map, List.map_cons, List.prod_cons,
        List.map_map]
      have hc : (List.range ((m + 1) / 2)).map ((fun e => h e * h (m + 2 - e)) ∘ Nat.succ)
          = (List.range ((m + 1) / 2)).map (fun e => h (e + 1) * h (m - e + 1)) := by
        apply List.map_congr_left
        intro e he
        have := List.mem_range.1 he
        simp only [Function.comp, Nat.succ_eq_add_one]
        rw [show m + 2 - (e + 1) = m - e + 1 by omega]
      rw [hc, show (m + 2) % 2 = m % 2 by omega, show (m + 2) / 2 = m / 2 + 1 by omega, Nat.sub_zero]
      generalize ((List.range ((m + 1) / 2)).map (fun e => h (e + 1) * h (m - e + 1))).prod = P
      grind

/-- the pairing on the units: `∏_e g(e) = ∏_{e < n/2} g(e) g(n - e)` for `n ≥ 3` -/
theorem uprod_pair {n : Nat} (hn : 3 ≤ n) (g : Nat → F) :
    uprod n g = ((List.range ((n + 1) / 2)).map (fun e => if unit n e then g e * g (n - e) else 1)).prod := by
  let H : Nat → F := fun e => if unit n e then g e else 1
  have h1 : uprod n g = ((List.range (n + 1)).map H).prod := by
    rw [List.range_succ, List.map_append, lprod_append]
    simp [H, unit_self (show 2 ≤ n by omega), uprod]
    grind
  rw [h1, prod_pair n H]
  have hmid : (if n % 2 = 0 then H (n / 2) else 1) = 1 := by
    by_cases hn2 : n % 2 = 0
    · have hu : unit n (n / 2) = false := by
        have hd : n / 2 ∣ n := ⟨2, by omega⟩
        simp [unit, Nat.gcd_eq_left hd]; omega
      simp [hn2, H, hu]
    · simp [hn2]
  rw [hmid]
  have : (List.range ((n + 1) / 2)).map (fun e => H e * H (n - e))
      = (List.range ((n + 1) / 2)).map (fun e => if unit n e then g e * g (n - e) else 1) := by
    apply List.map_congr_left
    intro e he
    have := List.mem_range.1 he
    simp only [H, unit_reflect (show e ≤ n by omega)]
    cases unit n e <;> simp <;> grind
  rw [this]; grind

/-- `φ(n) = 2c`, with `c` the number of units below `n/2`, for `n ≥ 3` -/
theorem phi_half {n : Nat} (hn : 3 ≤ n) : phi n = 2 * (List.range ((n + 1) / 2)).countP (unit n) := by
  have h := uprod_pair hn (fun _ => (2 : Int))
  rw [uprod_const] at h
  have h4 : ((List.range ((n + 1) / 2)).map (fun e => if unit n e then (2 : Int) * 2 else 1)).prod
      = ((2 : Int) * 2) ^ (List.range ((n + 1) / 2)).countP (unit n) := lprod_ite_const _ _ _
  rw [h4, show (2 : Int) * 2 = 2 ^ 2 by decide, ← pow_mul_nat] at h
  have h' : 2 ^ phi n = 2 ^ (2 * (List.range ((n + 1) / 2)).countP (unit n)) := by
    apply Int.ofNat.inj
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.natCast_pow, Int.natCast_pow]
    exact h
  exact (Nat.pow_right_inj (by decide)).1 h'

theorem phi_even {n : Nat} (hn : 3 ≤ n) : phi n % 2 = 0 := by rw [phi_half hn]; omega

/-- `Σ_e e ≡ 0 (mod n)`, over the units mod `n ≥ 3` -/
theorem usum_id_mod {n : Nat} (hn : 3 ≤ n) : usum n (fun e => e) % n = 0 := by
  have h := usum_id (show 2 ≤ n by omega)
  rw [phi_half hn] at h
  have : usum n (fun e => e) = n * (List.range ((n + 1) / 2)).countP (unit n) := by
    rw [Nat.mul_left_comm] at h; omega
  rw [this, Nat.mul_mod_right]

/-! ## Lemma R -/

/-- **Lemma R.** `W_j = W_0 (π_𝔭/π̄_𝔭)^j`, from the phases place by place, against `j = 0`:

* `∞`: `i^{±(2j+1)}` against `i^{±1}` (`tate_3_2_5`, `σ = ±1`, `ii² = -1`), a ratio `(-1)^j`;
* `𝔭`: `Φ_j(π_𝔭) τ/|τ|` (`tate_3_2_6_2`, with `c = π_𝔭`), `Φ_j(π_𝔭) = π_𝔭^j π̄_𝔭^{-1-j} √p` (`lam_pi`), `τ` the
  same for all `j`: a ratio `(π_𝔭/π̄_𝔭)^j`;
* `v` over `d`: `Φ_{j,v}(ϖ_v)^{n_v}` (`tate_3_2_6_1`, `n_v` odd: 1, or 3 at `d = 2`), with
  `Φ_{j,v}(ϖ_v) = Φ_{0,v}(ϖ_v) ρ^j` (`hecke_ratio`), `ρ = (ϖ/ϖ̄)^{±1}` and `ϖ̄ = -ϖ` at `ϖ = √-d`: a ratio `(-1)^j`.

`tate_3_5_4` stands for [Tate (3.5.4)] as in Lemma W: the root number is the product of the phases, which are 1
elsewhere. Weaker than the page: the phases are elements of a commutative ring given by these formulas. -/
theorem lemmaR (W Pinf Pp Pv Phi Phiv : Nat → F) (nv : Nat) (hnv : nv % 2 = 1)
    (σ ii pp pbi sqp tauPh rho w wb wi wbi : F) (hσ : σ ^ 2 = 1) (hii : ii ^ 2 = -1)
    (hw : w * wi = 1) (hwbi : wb * wbi = 1) (hwb : wb = -w) (hrho : rho = w * wbi ∨ rho = wb * wi)
    (tate_3_5_4 : ∀ i, W i = Pinf i * Pp i * Pv i)
    (tate_3_2_5 : ∀ i, Pinf i = (σ * ii) ^ (2 * i + 1))
    (tate_3_2_6_2 : ∀ i, Pp i = Phi i * tauPh) (lam_pi : ∀ i, Phi i = pp ^ i * pbi ^ (i + 1) * sqp)
    (tate_3_2_6_1 : ∀ i, Pv i = Phiv i ^ nv) (hecke_ratio : ∀ i, Phiv i = Phiv 0 * rho ^ i)
    (j : Nat) : W j = W 0 * (pp * pbi) ^ j := by
  have r1 : rho = -1 := by
    rw [hwb] at hwbi
    rcases hrho with h | h <;> rw [h] <;> grind
  have s2 : (σ * ii) ^ 2 = -1 := by rw [CommSemiring.mul_pow, hσ, hii]; grind
  have hinf : Pinf j = Pinf 0 * (-1) ^ j := by
    rw [tate_3_2_5, tate_3_2_5, Nat.mul_zero, Nat.zero_add, Semiring.pow_add, pow_mul_nat, s2]; grind
  have hp : Pp j = Pp 0 * (pp * pbi) ^ j := by
    rw [tate_3_2_6_2, tate_3_2_6_2, lam_pi, lam_pi, CommSemiring.mul_pow, Semiring.pow_add]; grind
  have hodd : (-1 : F) ^ nv = -1 := by
    obtain ⟨c, hc⟩ : ∃ c, nv = 2 * c + 1 := ⟨nv / 2, by omega⟩
    rw [hc, Semiring.pow_add, pow_mul_nat, show ((-1 : F) ^ 2) = 1 by grind, Semiring.one_pow]; grind
  have hv : Pv j = Pv 0 * (-1) ^ j := by
    rw [tate_3_2_6_1, tate_3_2_6_1, hecke_ratio j, hecke_ratio 0, r1, CommSemiring.mul_pow, CommSemiring.mul_pow,
      pow_swap (-1) j nv, hodd, Semiring.pow_zero, Semiring.one_pow]
  rw [tate_3_5_4, tate_3_5_4, hinf, hp, hv]
  have : ((-1 : F) ^ j) * ((-1) ^ j) = 1 := by
    rw [← CommSemiring.mul_pow, show (-1 : F) * -1 = 1 by grind, Semiring.one_pow]
  generalize (-1 : F) ^ j = s at this ⊢
  grind

/-! ## Lemma W′ -/

/-- **Lemma W′, at `∞`**: `∏_e (±i) = (±i)^f = (-1)^{f/2}`, `f = φ(n)` even. -/
theorem w_inf {n : Nat} (hn : 3 ≤ n) (σ ii : F) (hσ : σ ^ 2 = 1) (hii : ii ^ 2 = -1) :
    uprod n (fun _ => σ * ii) = (-1) ^ (phi n / 2) := by
  rw [uprod_const, phi_half hn, show 2 * (List.range ((n + 1) / 2)).countP (unit n) / 2
    = (List.range ((n + 1) / 2)).countP (unit n) by omega, pow_mul_nat, CommSemiring.mul_pow, hσ, hii]
  grind

/-- **Lemma W′, the pairing of Gauss sums**: if `τ_e τ_{n-e} = χ(-1)^e p` for each unit `e` (`gauss_pair`,
`g(ψ) g(ψ̄) = ψ(-1) p`), and `χ(-1)^e = χ(-1)` (`e` odd or `χ` even), then `∏_e τ_e = (χ(-1) p)^{f/2}`. -/
theorem gauss_prod {n : Nat} (hn : 3 ≤ n) (tau : Nat → F) (s p : F)
    (hs : ∀ e, unit n e = true → s ^ e = s)
    (gauss_pair : ∀ e, e < n → unit n e = true → tau e * tau (n - e) = s ^ e * p) :
    uprod n tau = (s * p) ^ (phi n / 2) := by
  rw [uprod_pair hn, phi_half hn, show 2 * (List.range ((n + 1) / 2)).countP (unit n) / 2
    = (List.range ((n + 1) / 2)).countP (unit n) by omega, ← lprod_ite_const]
  congr 1
  apply List.map_congr_left
  intro e he
  have := List.mem_range.1 he
  by_cases hu : unit n e = true
  · simp only [hu, ↓reduceIte]; rw [gauss_pair e (by omega) hu, hs e hu]
  · simp [hu]

/-- **Lemma W′, at `𝔭`**: `Φ_e(π_𝔭) = χ_E(π_𝔭) π_𝔭/|π_𝔭|` for every `e` (`phi_pi`, `χ_E(π_𝔭)² = 1`,
`|π_𝔭|² = p = π_𝔭 π̄_𝔭`), and the phases `Φ_e(π_𝔭) τ_e/|τ_e|` (`tate_3_2_6_2`, `|τ_e|² = p`) multiply to
`(π_𝔭/π̄_𝔭)^{f/2}`, as the Gauss sums pair to `(χ(-1) p)^{f/2}` with `χ` even (`gauss_pair`). -/
theorem w_p {n : Nat} (hn : 3 ≤ n) (Pp tau : Nat → F) (Phi chiE pp pb pbi ab abi tab tabi : F)
    (hpb : pb * pbi = 1) (hab : ab * abi = 1) (htab : tab * tabi = 1) (hchi : chiE ^ 2 = 1)
    (habs : ab ^ 2 = pp * pb) (htabs : tab ^ 2 = pp * pb) (phi_pi : Phi = chiE * pp * abi)
    (tate_3_2_6_2 : ∀ e, Pp e = Phi * (tau e * tabi))
    (gauss_pair : ∀ e, e < n → unit n e = true → tau e * tau (n - e) = pp * pb) :
    uprod n Pp = (pp * pbi) ^ (phi n / 2) := by
  have hg := gauss_prod hn tau 1 (pp * pb) (fun e _ => Semiring.one_pow e)
    (fun e he hu => by rw [gauss_pair e he hu, Semiring.one_pow]; grind)
  have e1 : uprod n Pp = uprod n (fun _ => Phi * tabi) * uprod n tau := by
    rw [← uprod_mul]; unfold uprod; congr 1; apply List.map_congr_left; intro e _
    rw [tate_3_2_6_2]; grind
  rw [e1, uprod_const, hg]
  have hf : phi n = 2 * (phi n / 2) := by have := phi_even hn; omega
  rw [hf, pow_mul_nat, show 2 * (phi n / 2) / 2 = phi n / 2 by omega, ← CommSemiring.mul_pow]
  congr 1
  rw [phi_pi]
  have h1 : abi ^ 2 * (pp * pb) = 1 := by rw [← habs]; grind
  have h2 : tabi ^ 2 * (pp * pb) = 1 := by rw [← htabs]; grind
  have : (chiE * pp * abi * tabi) ^ 2 * (1 * (pp * pb))
      = (chiE * pp * abi * tabi) ^ 2 * (1 * (pp * pb)) * (pb * pbi) := by rw [hpb]; grind
  rw [this, show (chiE * pp * abi * tabi) ^ 2 * (1 * (pp * pb)) * (pb * pbi)
    = chiE ^ 2 * (abi ^ 2 * (pp * pb)) * (tabi ^ 2 * (pp * pb)) * pp * pbi by grind, h1, h2, hchi]
  grind

/-- **Lemma W′, at `v = (√-d)`**: the phase is `Φ_{e,v}(-d) τ_v/|τ_v|` (`tate_3_2_6_2`, `c = -d`), with
`(τ_v/|τ_v|)² = Φ_{e,v}(-1) = -1` (`tate_tau_sq`, by triviality on `-1`) and `Φ_{e,v}(-d) = -y^{2e}`,
`y = χ(√-d)^{±1}` of order dividing `n` (`triv_sqrt`, by triviality on `√-d`). As `2 Σ_e e = n f`, the product is
`(-1)^{f/2}`. -/
theorem w_v {n : Nat} (hn : 3 ≤ n) (Pv : Nat → F) (y uv : F) (hy : y ^ n = 1) (tate_tau_sq : uv ^ 2 = -1)
    (tate_3_2_6_2 : ∀ e, Pv e = -(y ^ (2 * e)) * uv) :
    uprod n Pv = (-1) ^ (phi n / 2) := by
  have e1 : uprod n Pv = uprod n (fun _ => -uv) * uprod n (fun e => y ^ (2 * e)) := by
    rw [← uprod_mul]; unfold uprod; congr 1; apply List.map_congr_left; intro e _
    rw [tate_3_2_6_2]; grind
  have hs : usum n (fun e => 2 * e) = n * phi n := by
    rw [ThetaLaws.Weights.usum_mul, usum_id (show 2 ≤ n by omega)]
  rw [e1, uprod_const, uprod_pow, hs, pow_mul_nat, hy, Semiring.one_pow]
  have hf : phi n = 2 * (phi n / 2) := by have := phi_even hn; omega
  rw [hf, pow_mul_nat, show 2 * (phi n / 2) / 2 = phi n / 2 by omega]
  rw [show (-uv) ^ 2 = uv ^ 2 by grind, tate_tau_sq]; grind

/-- **Lemma W′.** In (63), `∏_e W_e = (π_𝔭/π̄_𝔭)^{f/2}`, `f = φ(n)`, `n ≥ 3`. `tate_3_5_4`: each `W_e` is the product
of its phases at `∞`, `𝔭` and `v`, those at `v ∣ 2` being 1 (`Φ_e` unramified there, `n_v = 0`). The three products
are `w_inf`, `w_p` and `w_v`. Weaker than the page: the phases are elements of a commutative ring given by Tate's
formulas, and the evaluations of `Φ_{e,v}(-1)` and `Φ_{e,v}(-d)` by triviality on `K^*` are hypotheses. -/
theorem lemmaW' {n : Nat} (hn : 3 ≤ n) (W Pinf Pp Pv tau : Nat → F)
    (σ ii Phi chiE pp pb pbi ab abi tab tabi y uv : F)
    (hσ : σ ^ 2 = 1) (hii : ii ^ 2 = -1)
    (hpb : pb * pbi = 1) (hab : ab * abi = 1) (htab : tab * tabi = 1) (hchi : chiE ^ 2 = 1)
    (habs : ab ^ 2 = pp * pb) (htabs : tab ^ 2 = pp * pb) (phi_pi : Phi = chiE * pp * abi)
    (hy : y ^ n = 1) (tate_tau_sq : uv ^ 2 = -1)
    (tate_3_5_4 : ∀ e, W e = Pinf e * Pp e * Pv e)
    (tate_3_2_5 : ∀ e, Pinf e = σ * ii)
    (tate_3_2_6_2_p : ∀ e, Pp e = Phi * (tau e * tabi))
    (gauss_pair : ∀ e, e < n → unit n e = true → tau e * tau (n - e) = pp * pb)
    (tate_3_2_6_2_v : ∀ e, Pv e = -(y ^ (2 * e)) * uv) :
    uprod n W = (pp * pbi) ^ (phi n / 2) := by
  have e1 : uprod n W = uprod n Pinf * uprod n Pp * uprod n Pv := by
    rw [← uprod_mul, ← uprod_mul]; unfold uprod; congr 1; apply List.map_congr_left; intro e _
    rw [tate_3_5_4]
  have hinf : uprod n Pinf = (-1) ^ (phi n / 2) := by
    rw [← w_inf hn σ ii hσ hii]; unfold uprod; congr 1; apply List.map_congr_left; intro e _; rw [tate_3_2_5]
  rw [e1, hinf, w_p hn Pp tau Phi chiE pp pb pbi ab abi tab tabi hpb hab htab hchi habs htabs phi_pi tate_3_2_6_2_p
    gauss_pair, w_v hn Pv y uv hy tate_tau_sq tate_3_2_6_2_v]
  have : ((-1 : F) ^ (phi n / 2)) * ((-1) ^ (phi n / 2)) = 1 := by
    rw [← CommSemiring.mul_pow, show (-1 : F) * -1 = 1 by grind, Semiring.one_pow]
  generalize (-1 : F) ^ (phi n / 2) = s at this ⊢
  grind

/-- **Lemma W′, the conclusion**: `Ñ/\overline{Ñ} = (π̄_𝔭/π_𝔭)^{f/2} ∏_e W_e = 1`, so `Ñ` is real. -/
theorem real_of_lemmaW' {n : Nat} (W : Nat → F) (pp ppi pb pbi : F) (hpp : pp * ppi = 1) (hpb : pb * pbi = 1)
    (hW : uprod n W = (pp * pbi) ^ (phi n / 2)) :
    (pb * ppi) ^ (phi n / 2) * uprod n W = 1 := by
  rw [hW, ← CommSemiring.mul_pow]
  have : pb * ppi * (pp * pbi) = 1 := by
    rw [show pb * ppi * (pp * pbi) = (pp * ppi) * (pb * pbi) by grind, hpp, hpb]; grind
  rw [this, Semiring.one_pow]

end ThetaLaws.Integrality.Phases
