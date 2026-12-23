import ThetaLaws.Integrality.Basic
import ThetaLaws.Integrality.CorollaryS
import ThetaLaws.Integrality.Phases
import ThetaLaws.Integrality.TheoremI
import ThetaLaws.Integrality.LemmaE
import ThetaLaws.Integrality.TheoremCstar
import ThetaLaws.Integrality.LemmaL
import ThetaLaws.Integrality.TheoremIPrime
import ThetaLaws.Integrality.TheoremV
import ThetaLaws.Integrality.Join
import ThetaLaws.Integrality.Gauss3
import ThetaLaws.Integrality.Models
import ThetaLaws.Integrality.Axioms

/-!
# The algebra of `proofs/congruences-4.md` and `proofs/congruences-5.md`

Core Lean only, no Mathlib. No module of `ThetaLaws.Congruences` is imported; `Phases.lean` imports
`ThetaLaws.Weights.Basic` for the units mod `n` (`unit`, `phi`, `usum`, `usum_id`). Cited theorems are named
hypotheses. `Order O I` (`Basic.lean`) models `𝔇 ⊂ ℂ_p` and `p𝔇` in a commutative ring `F` standing for `ℂ_p`.

## Corollary S, the squared line of (56) (`CorollaryS.lean`)

* **`A_j²`**: `CorollaryS.a_sq`, `A_j² = 16^j Ψ (δ^j G_k)²`.
* **The `ε`-factor ratio**: `CorollaryS.eps_ratio`, `ε(0, λ_{j,𝔭})^{-1} = ε(0, λ_{0,𝔭})^{-1} (π̄_𝔭/π_𝔭)^j`.
* **The period ratio**: `CorollaryS.period_ratio`, `(π² |η|⁴/(Im ϑ c_E²))² = 1/4` at `d ≥ 7` and at `d = 2`.
* **`(π̄_𝔭/π_𝔭)^j p^{-j} = π_𝔭^{-2j}`**: `CorollaryS.conj_ratio`.
* **`B_0² = F_0 X_0²`**: `CorollaryS.b0_sq`.
* **`B_j² = F_0 (4π_𝔭²)^{-j} X_j²`**: `CorollaryS.bj_sq`, the `(j!)²` cancelling.
* **Corollary S**: `CorollaryS.corollaryS`, `c_d X_j² ≡ 64^j a_p^{2j} (-d)^{-k/2} (δ^j G_k)² (mod p𝔇)`.

## Lemma R and Lemma W′, products of local phases (`Phases.lean`)

Each local phase is given by Tate's formulas as a hypothesis (`tate_3_5_4`: the root number is the product of the
phases; `tate_3_2_5` at `∞`; `tate_3_2_6_2` at a place of conductor exponent 1; `tate_3_2_6_1` at an unramified place),
and Lean checks the products.

* **Lemma R**: `Phases.lemmaR`, `W_j = W_0 (π_𝔭/π̄_𝔭)^j`, from the ratios `(-1)^j` at `∞`, `(π_𝔭/π̄_𝔭)^j` at `𝔭` and
  `(-1)^j` at `v` (`n_v` odd). It discharges the hypothesis `lemmaR` of `CorollaryS.corollaryS`.
* **Products over the units mod `n`**: `Phases.uprod`; the pairing `e ↔ n - e`, `Phases.uprod_pair`;
  `φ(n) = 2 · #{units below n/2}`, `Phases.phi_half`; `Σ_e e ≡ 0 (mod n)`, `Phases.usum_id_mod`, all for `n ≥ 3`.
* **The pairing of Gauss sums**: `Phases.gauss_prod`, `∏_e τ_e = (χ(-1) p)^{f/2}` from `τ_e τ_{n-e} = χ(-1)^e p`.
* **Lemma W′**: `Phases.w_inf` (`(±i)^f = (-1)^{f/2}`), `Phases.w_p` (`(π_𝔭/π̄_𝔭)^{f/2}`), `Phases.w_v`
  (`(-1)^{f/2}`, from `2 Σ_e e = n f`), and `Phases.lemmaW'`, `∏_e W_e = (π_𝔭/π̄_𝔭)^{f/2}`;
  `Phases.real_of_lemmaW'`, `Ñ/\overline{Ñ} = 1`.

## Theorem I, the constant and the valuations (`TheoremI.lean`)

A discrete valuation is `TheoremI.DVal O v`: `v` is additive on products of nonzero elements and `O` is its valuation
ring; `TheoremI.Ge v x m` reads `v(x) ≥ m`, with `v(0) = ∞`.

* **The constant**: `TheoremI.prod_V`, `∏_e V_e = (2 d^{-1/4} κ^{1/4} q^{1/4} ζ_E/g)^f ∏_e Y_e` from Lemma A as
  `c/r = 2 d^{-1/4}`; `TheoremI.const61_split` (`(-1)^{f/4} 2^f d^{-f/4} π̄_𝔭^{-f/2} ∏ Y_e`),
  `TheoremI.const61_inert` (`p^{-f/2}`), `TheoremI.const62` (times `i^{f/2}`), `TheoremI.i_root`
  (`i^{f/2} d^{-f/4} = (-1/√-d)^{f/2}`), `TheoremI.const63` (`(-d)^{-f/2}`).
* **Part 1**: `TheoremI.part1_galois`, `∏_e χ'(u)^{be} = 1` and `χ_E(ū)^f = 1`, from `Σ_e e ≡ 0 (mod n)`, `f` even.
* **Part 2**: `TheoremI.part2_product`, `v(Ñ) ≥ v(C) - f v(2N_P) + f v(μ)`; `TheoremI.v_mu`, `12 v(μ) = v(Δ_E)`;
  `TheoremI.part2_d` (`ℓ = d ≥ 7`: `v(μ) = t` cancels `d^{-f/4}`), `TheoremI.part2_two` (`d = ℓ = 2`: `v(μ) = 3t`,
  `2^{3f/4}` against `2^{-f}`), `TheoremI.part2_good` (`μ = 1`).
* **Part 3**: `TheoremI.part3`, `v(∏_e L(φ_e, 1)/c_E) ≥ -f/2` and `π̄_𝔭^{-f/2} ∏_e Y_e ∈ 𝔇`, using
  `Phases.gauss_prod`.

## Lemma E, the torsion formula (`LemmaE.lean`)

* **The telescoping**: `LemmaE.telescoping`, `N E_1(Q) = -Σ_{i=1}^{N-2} A(iQ, Q)` from the cocycle
  `E_1(u + v) = E_1(u) + E_1(v) + A(u, v)` (`rubin_7_12`) and `E_1((N-1)Q) = -E_1(Q)`.
* **The chord and the tangent**: `LemmaE.chord`, `(℘'(u) - ℘'(v))/(2(℘(u) - ℘(v))) = λ + a_1/2`, and `LemmaE.tangent`,
  `℘''/(2℘') = λ + a_1/2`, from `℘ = x + b_2/12`, `℘' = 2y + a_1 x + a_3`, `℘'' = 6℘² - g_2/2`.
* **The model**: `LemmaE.weierstrass`, `℘'² = 4℘³ - g_2 ℘ - g_3` on the curve, with `g_2 = c_4/12`, `g_3 = c_6/216`.
* **The sum**: `LemmaE.lemmaE`, `2N Y_e = -μ Σ_t ξ'_e(t) Σ_i λ'_{t,i}`, the `a'_1` terms summing to 0: the form
  `TheoremI.part2_product` takes as `lemmaE_slopes`.

## Theorem C\*, the trivial zeros (`TheoremCstar.lean`), partly

Power series over `𝔇` are modeled by their values on the maximal ideal.

* **The root step of the division**: `TheoremCstar.factor` (the factor theorem) and `TheoremCstar.roots_zero` (degree
  `< N` with `N` distinct roots in a domain is zero); `TheoremCstar.division`: with `ν = q ω_e + r`, `deg r < p^e`
  (`washington_7_3`) and the claim `ν(ξ - 1) = 0`, `r = 0` and `ν = F L^*`.
* **The last step**: `TheoremCstar.last_step`, `T_m ≡ T_1` and `L^*(T_m) ≡ L^*(T_1)` give Theorem C's congruence.
* **The valuation of `R_n`**: `TheoremCstar.v_R`, `v(R_n) = -v(𝒢) - v(P)` for every `n`.
* The claim `ν(ξ - 1) = 0` is the hypothesis `claim` here. For `ε = χ_E` it is Theorem V, fed in by
  `Join.division_V` and `Join.theoremCstar_V`.

## Lemma L, the `√-d`-part in (63) (`LemmaL.lean`), from `proofs/congruences-5.md`

Valuations are scaled: `v(d) = 4u`, so `u` stands for `1/4`.

* **The split formula**: `LemmaL.split_formula`, `Y_e = (1/2) Σ_{t_d, t_p} χ_E(t_d) χ^e(t_p) A(t_d P_d, t_p P_p)`,
  both `E_1` terms cancelling by the character sums; `LemmaL.good_model`, `2Y_e = μ Σ_{t_p} χ^e(t_p) S(t_p P_p)`,
  the `a'_1/2` terms cancelling.
* **The character filter**: `LemmaL.char_filter`, `Σ_{ζ ∈ μ_N} ζ^n` is `N` when `N ∣ n` and 0 otherwise; and
  `LemmaL.coeff_filter`, `a_i ζ^i = ζ a_i` forces `a_i = 0` unless `i ≡ 1 (mod N)`.
* **The Newton-polygon step**: `LemmaL.newton`, `(d - 1) v(w(R)) = v(a_1)` at a nonzero root of `[α]` in the disc,
  with `a_d` a unit and only `i ≡ 1 (mod d - 1)`.
* **The sum**: `LemmaL.sum_S`, `S(Q) = w_0^m Σ_j T_j` with `m = (d-1)/2`: the filter removes the pole and the powers
  below `m`, for `d ≥ 5`. `LemmaL.bound_S`: `v(w_0^m) = u`, so `v_d(S(Q)) ≥ 1/4`.
* **Lemma L**: `LemmaL.lemmaL`, the formula and `v_d(Y_e) ≥ 1/2`. Its `e`-free hypotheses are the fields of
  `LemmaL.Setting`: [ST] (`serreTate`), [AEC] (`weierstrass_degree`, `formal_group`, `chord_expansion`), the
  Teichmüller coordinate (`teich_coord`, `teich_char`), Rubin 7.12 and Lemma E's slope, and Lemma A's `Δ_E = ±d³`.

## Theorem I′, `Ñ ∈ ℤ` in (63) (`TheoremIPrime.lean`), from `proofs/congruences-5.md`

* **At `d`**: `TheoremIPrime.at_d`, `v_d((-d)^{-f/2}) = -f/2` against `v_d(∏_e Y_e) ≥ f/2`;
  `TheoremIPrime.at_d_full`, the same from `TheoremI.const63` and `LemmaL.lemmaL`, with no hypothesis on `Y_e`
  beyond Rubin 7.15.
* **At `p`**: `TheoremIPrime.at_p`, `TheoremI.part3` with the constant of (63); its `theoremC` holds at every split
  `p` by Theorem C\* with Theorem V.
* **At `ℓ ∤ dp`**: `TheoremIPrime.at_good`, `TheoremI.part2_good` with the constant of (63).
* `IntegralAtEveryPrime.theoremIPrime_int` (`IntegralAtEveryPrime.lean`): `Ñ ∈ ℚ` (`Ñ q.den = q.num`) integral at `d` (`at_d_full`),
  at `p` (`at_p`) and at every other prime (`Join.at_good_E`) has `q.den = 1` and `Ñ = q.num`, with `UVal` at each prime that
  extends the `ℓ`-adic valuation of `ℚ`; `den_one_of_no_prime` is the step on `Rat`.

## Theorem V, the vanishing (V) (`TheoremV.lean`), from `proofs/congruences-5.md`

A `p`-adic limit is `TheoremV.Tends`, `v(x_n - l) → ∞`; `TheoremV.UVal` adds the ultrametric inequality to `DVal`.

* **The factors**: `TheoremV.factor_Fn`, Katz's `1 - g(λ̄) ε(⟨λ⟩)/λ̄^{w_n}` is `1 - λ_n ∘ c((λ̄)) = F_n`;
  `TheoremV.factor_zero`, `1 - ρ(λ̄)/ε₁(λ̄) = 1 - g(λ̄) ε(λ̄) = 1 - η(𝔭̄) = 0`.
* **The ratio**: `TheoremV.ratio`, `∫ λ̂_n d𝓜 = R_n ν_n` from (4.13) with [HT] and Katz 9.4.7, with no division by
  `L_fin(0, λ_n)`.
* **The valuation of `R_n`**: `TheoremV.v_R`, `v(R_n) = v(κ) + v(1/2) - v(𝒢) - v(𝒢_K)`, the `f w_n` terms cancelling.
* **The vanishing**: `TheoremV.vanish`, `I = 0` from `∫ λ̂_n d𝓜 → I`, `ν_n → 0` and `v(R_n)` bounded below.
* **Theorem V**: `TheoremV.theoremV`, `∫_G η̂ d𝓜 = 0`. Its hypotheses are the fields of `TheoremV.Setting`:
  [HT, Theorem II] (`hida_tilouine_II`), Katz 9.4.7 (`katz_9_4_7`, `katz_9_4_7_factor`), 8.7.3 (`katz_8_7_3`),
  10.4.10 (`katz_10_4_10`), Tate (3.2.6.2) (`tate_3_2_6_2`), and the limits `lim_lambda` and `lim_nu`.

## Joining the steps (`Join.lean`)

* **Theorem V into Theorem C\***: `Join.division_V` and `Join.theoremCstar_V`, the hypothesis `claim` replaced by
  `ν(ξ_k - 1) = ∫ η̂_k d𝓜` ([Washington §7.1]) and Theorem V's `Setting` for each `η_k`.
* **Lemma R into Corollary S**: `Join.corollaryS_R`, the hypothesis `lemmaR` replaced by the phases of
  `Phases.lemmaR` (Tate (3.5.4), (3.2.5), (3.2.6.1), (3.2.6.2), `Φ_j(π_𝔭)`, the Hecke ratio).
* **Lemma E into Theorem I part 2**: `Join.slopes_of_lemmaE` proves `lemmaE_slopes` from the hypotheses of
  `LemmaE.lemmaE`, integral `ξ'_e` and integral slopes [AEC VII.3.1], with the ultrametric inequality;
  `Join.part2_product_E` and `Join.at_good_E` use it.

## The hypotheses can hold (`Gauss3.lean`, `Models.lean`)

A theorem whose hypotheses contradict each other says nothing, and a clean build cannot tell. These models satisfy
the hypotheses over `ℚ(i)` with `v = v₃ ∘ N`, so the theorems they feed are not vacuous:

* `Gauss3.uval`, `Gauss3.order`: `v₃ ∘ N` is a discrete valuation with the ultrametric inequality on `ℚ(i)`, and
  `(𝒪, 3𝒪)` is an `Order`, as 3 is inert (`Gauss3.inert_rat`, `v₃(a² + b²) = 2 min(v₃ a, v₃ b)`).
* `Models.settingV`, `settingV_J_ne`: a `TheoremV.Setting` with `v(λ) = 2` and `J_n = 3^{2n}(1 - 3^n)`, nonzero for
  `n ≥ 1`, so `theoremV` turns a nonzero sequence into `I = 0`.
* `Models.cstar_model`, `cstar_sides_ne`: every premise of `Join.theoremCstar_V` at `P = 2`, with `A ≠ B`.
* `Models.settingL`, `lemmaL_model`, `lemmaL_sharp`: a `LemmaL.Setting` at `d = 5`, `ζ = i`, `w₀ = 3`, where
  `Y = 2 ⋅ 3⁴` and Lemma L's bound `v(Y) ≥ 2u = 8` is attained.

The other theorems take their cited facts as arguments, not as structures, and are not checked here.

`Axioms.lean` prints the axioms of each main theorem.
-/
