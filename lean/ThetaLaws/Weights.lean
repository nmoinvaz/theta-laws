import ThetaLaws.Weights.Basic
import ThetaLaws.Weights.InertP
import ThetaLaws.Weights.Dv
import ThetaLaws.Weights.TwoAdic
import ThetaLaws.Weights.TwoAdicSeq
import ThetaLaws.Weights.Reach137
import ThetaLaws.Weights.Reach152
import ThetaLaws.Weights.Law156
import ThetaLaws.Weights.PAdic
import ThetaLaws.Weights.Models

/-!
# The finite arithmetic of the weights pages

Core Lean only, no Mathlib. These modules prove the arithmetic, combinatorics and algebra of the proofs on
`proofs/inert-p.md`, `proofs/weights-2-adic.md` and `proofs/weights-p-adic.md` that are ours. Cited theorems
are explicit hypotheses, named after their source. `ThetaLaws/Weights/Axioms.lean` prints the axioms of each
main theorem.

## `proofs/inert-p.md`: formalized for every prime `p ≥ 5` and every `n`

`InertP.Setting` is a prime `p ≥ 5` with `nM = p² - 1`, `M` odd and `M > 1`; `f = phi n`, `k e = eM + 1`,
`sig e = p(n - e) mod n` is `e' ≡ -pe`, and `r e` is the residue of `1 - peM` mod `p² - 1`.

**Setting** (`n`, `f`):

* `eight_dvd_n`: `v₂(n) ≥ 3`, as `8 ∣ p² - 1` and `M` is odd.
* `four_dvd_f`, from `four_dvd_phi`: `4 ∣ φ(n)` where `8 ∣ n`, as the shift by `n/4` keeps the units.

**Proposition P′** (the weights `r_e`):

* `r_eq`: `r_e = k_{e'}`, with `sig_add`: `n ∣ e' + pe`.
* `sig_unit`, `sig_sig`, `sig_ne`: `e ↦ e'` maps units to units, is an involution, so permutes them, and
  has no fixed point, since a fixed point needs `n ∣ p + 1`, which makes `M` even.
* `r_even_ge`, from `k_even`, `k_ge_four`: each `r_e` is even and at least 4.
* `sum_r`: `2 Σ_e (r_e - 1) = (p² - 1) f`, through `sig_reflect`: `e' + (n - e)' = n`.
* `sum_k`, `sum_k_eq`: `Σ_e k_e = (p² - 1)f/2 + f`, through `usum_id`: `2 Σ_e e = n φ(n)`.

**Coverage** (the last paragraph of Proposition P′):

* `cover_12`, `cover_12_r`: no `k_e`, equivalently no `r_e`, is `≡ 1, 2 (mod p)` exactly when `p > 2n`.
* `cover_123`, `cover_123_r`: none is `≡ 1, 2, 3` exactly when `p > 3n`.
* `zero_only`, `zero_only_r`: an `r_e ≡ 0` occurs only where `p < n`, with `e = p` giving `k_e ≡ 1` there.
* `forall_r_iff`: a statement about every `r_e` is one about every `k_e`.

**Lemma R** (Rubin's Lemma 13 at `q = p²`, `j(n, k) = ⌊p(n' + k - 2)/(q - 1)⌋`):

* `jf_one_ge`, `jf_one_nonneg`, `l1_residue`, `d1_terms`: the terms `l ≥ 1` of `d(1)` lie in `πA` where
  `r ≢ 2 (mod p)`.
* `j_r_zero`: `j(r, 0) = 0`, so `ι(r) = 0`, where `r ≢ 0, 1`.
* `j_zero_r`, `jf_mono`: `j(0, r) = a` for `r = ap + b`, `2 ≤ b ≤ p - 1`, and `j(l(q - 1), r) ≥ j(0, r)`.
* `legendre`, from `fact_split`: `p^a ∥ r!` for `r = ap + b < p²`, so `v_p(r!) = a = j(0, r)`.

**Theorem R** (the exponent arithmetic):

* `r_even_of_s_odd`: `r ≡ 1 - ps` is even for odd `s`.
* `chi_trivial_iff`, `chi_omegaK_iff`: `χ' = 1` only at `s = p`, and `χ' = ω_K^{-1}` only at `s = p² - 2`.
* `u_pow`, `u_pow_sum_r`: `u^{Σ(r_e - 1)} = π^{f/2}` in any commutative ring where `u^{p² - 1} = -π`.
* `two_pow_sum_k`: `2^{Σ k_e} ≡ 2^f (mod p)`.
* `pow_sum_k_div_four`: `x^{Σ k_e/4} ≡ x^{f/4} (mod p)` for `x` prime to `p`, so
  `(-d)^{-Σ k_e/4} ≡ (-d)^{-f/4}`.
* `fermat` (Basic): Fermat's little theorem, proved here.

Weaker than the page: the congruences of Theorem R themselves, and Rubin's Theorem 4, Lemma 13 and
Theorem 23, are not formalized; only the arithmetic the page adds to them is.

## `proofs/weights-2-adic.md`: formalized with hypotheses

Valuations are `Dv 2 m x`, `x ∈ 2^m R`, in any commutative ring `R` standing for `𝔇` (module `Dv`). Hypotheses:
`HidaTilouineIE`, `HidaTilouineTwistIE` and `HidaTilouineSeqIE` stand for Hida–Tilouine, Theorem 5.1 and (5.6a)
at `p = 2`, with Lemmas 0 and 1, as the inclusion–exclusion of Lemma 2 they give; `TwoDVR` stands for `𝔇` being
a discrete valuation ring with uniformizer 2; `fUTable` is the table of (123), entered as data.

**Lemma 0**: `lemma0`, `β² ≡ 1 (mod 8)` and `χ₋₄(N) N ≡ 1 (mod 4)` for odd `β`, `N`.

**Lemma 2**: `HidaTilouineIE.floor`, (a) `v(Y(λ)) ≥ |S|`, and `HidaTilouineTwistIE.congr`, (b)
`v(Y(λψ^n) - Y(λ)) ≥ |S| + v₂(n) + 1`, by induction on `|S|`; `Dv.prod_sub_prod` bounds the differences of the
Euler products, `v(∏ a'_t - ∏ a_t) ≥ (|S ∖ T| - 1) + (v₂(n) + 2)`, and `euler_diff` turns that into the bound
the hypothesis asks.

**Lemma 3**: `lemma3_const`, `(4/7)^j (7/16)^{j+1/2} = √7 ⋅ 4^{-j-1}` squared; `lemma3_wp`,
`v(W_p) = a(j + 1/2)`; `lemma3_val`, the assembly; `lemma3_norms`, `N(1 ∓ z₇) = 2, 4`; `lemma3_vE0`,
`v(E_0) = g + m`.

**Lemma E**: `lemmaE`, `f_u = 1 + e - g` at the 32 classes, by `decide`, with `g` and `e` recomputed from the
root of `x² - x + 2` in `ℤ₂` mod `2^10` and `f_u` from `fUTable`, the table of (123) in `docs/cm4.md`.

**Theorem 1, (134), (135)**: `theorem1`, the floor and `min(δ_{j'}(u'), b) = min(δ_j(u) + [j = 0]m, b)` read on
`Y`; `delta_one`, the case `b = 1` of (134) and (135); `delta_eq`, `δ_j(u) + [j = 0]m = v(Y_j) - (k + e)` from
Lemmas 3 and E.

**Proposition R**, each `F_j` reached in every class (module `Reach137`): `wits`, one prime `𝔫 = (λ)` in each of
the 32 classes, and `wits_check`, by `decide +kernel`: `p` prime of the parity's residue mod 4, `N(λ) = p`, `λ` a
square mod `√−7`, its bits read in `ℤ₂` at both places, kernels of order 2 for Lemma 11's matrices `selmer7` (so
`dim Sel₂ = 2`), and `D = uwλ` a square at each good place; `wits_cover`, every class has one; `pointsE_eq`,
`#Ẽ(𝔽₂) = 2` for 49a1. `reach_step`: from `theorem1` at `c ≥ 1`, `Y_j(u_j)` is exactly at `2^{|S|}` where `Y₀(u)`
is. `reach`: at a witness, with `AtWit` (Lemma 11's matrix of local conditions at every unit, the cited theorems of
(123), the trace of a quadratic twist at the good places, Lemma 3 at `j = 0`, and the measure at `(0, j)`),
`ρ = 0`, `δ₀(u) = 0`, `m = 0`, and `Y_j(u_j)` exactly at `2^{k+e}` for every `j ≥ 1`, which is `δ_j(u_j) = 0` by
`delta_eq`.

**The display after (137)**: `prop2_units`, `ᾱ(1 - α) ≡ 1, 3 (mod 8)`; `e0_factor`, `(2 - α)ᾱ(1 - α) = -2N`;
`e0_residue`, `∏ n_𝔮 u_𝔮 ≡ 6^m (mod 2^{m+3})`; `six_pow`, `3^m ≡ ±1 (mod 4)` and `6^m ≡ ±2^m (mod 8)` at
`m ≤ 2`; `b_le`, `b ≤ j'`. `e0_factor_page_false`: the page's `1 - α/2 = -(N_𝔮/2)/(ᾱ(1 - α))` is off by a
factor 2; the factor is `-N_𝔮/(ᾱ(1 - α))`, and `E_0/2^g ≡ ±6^m` holds as stated.

**Lemma 5** (module `TwoAdicSeq`): `InC` is the class `𝒞`. `InC.add`, `InC.mul`: closed under sums and
products, `InC.mul` through `InD.mul'`, `InD a ⋅ InD b ⊆ InD (a + b)`, and `nab2_mul`; `InC.const`,
`InC.of_two_mul` (the moments), `InC.geom`, `InC.halfSeq` (`(1 - cρ^j)/2`, with `two_halfSeq`);
`HidaTilouineSeqIE.inC`, `(M_j) ∈ 𝒞`; `InC.twist`, `P_j = M_j w₀^{-j} ∈ 𝒞`.

**Theorem 2**: `Zseq_eq`, `Z_j/C₀ = A_j P_j + (-1)^j q_j P_j`; `theorem2a`, (a) `v(∇^ℓ Z_j) ≥ ℓ`;
`theorem2_residue`, `theorem2_even`, `theorem2_odd`, the residues mod `2^{ℓ+1}`, through `nab_sgn`
(`∇((-1)^j f) = -(-1)^j (2 + ∇) f`) and `Tpow_expand`; `theorem2b`, `theorem2b'`, (b); `c_core`, `theorem2c`,
(c), `κ² ≡ ρ (mod 8)`.

**(152)**: `law152`, `v(∇^ℓ Z_j) ≥ 2⌈ℓ/2⌉` in a run, from (a), (c), the sign convention `Z_j ≡ Z_{j+1} (mod 4)`
and `∇³ Z_0 ≡ 0 (mod 16)`, which steps.py checks at one `𝔫` per class. `lemma6_parity`: the conductor parities
of Lemma 6.

**Proposition S**, the bound of (152) reached at every `ℓ` (module `Reach152`): `InG a`, `v(∇^i f_j) ≥ 2i + a`,
closed under sums and, with `a` adding, under products (`InG.mul'`); `InG.geom`, `InG.two_halfSeq`; `inG_M`,
Lemma 2's inclusion–exclusion puts `2^{|S|} M` in `InG 0` where each term has `|F| + |T| ≤ |S|`; `inG_AB`, so
`2^c A` and `2^c B` with `c = |S| + 1`. `InG.tpow`, `InG.vOp`: `T = 2 + ∇` raises `a` by 1, and
`V_n = T^{2^n} - 2^{2^n}` by `2^n + n + 1`; `tpow_period`, `T^{ℓ+P} B_0 ≡ 2^P T^ℓ B_0 (mod 2^{ℓ+P+2})` at
`P = 2^{c+1}`; `exact_iff_T`, `period`: from `ℓ = c + 2` on, `v(∇^ℓ Z_0) ≥ ℓ + k` for `k ≤ 2` has period `P`;
`reach_odd`, `reach_odd_run`, `reach_even_run` (Theorem 2 (b)). `nab_intCast`, `nab_agree`, `dv_of_int`,
`not_dv_of_int`, `nab_data`: levels from residues mod `2^48`. `zs11`, the residues of `Z_0, …, Z_11` at
`p = 11`, `u = 2`, `k₃` odd, from reach152.py, and `zf_levels`, their levels, by `decide +kernel`; `reached`:
there `v(∇^ℓ Z_0) = 2⌈ℓ/2⌉` at every `ℓ ≥ 1`.

**(156)**, where the odd bound of (152) is reached (module `Law156`), Theorem 4: `zseq_split`, `nab_zseq`,
`Z_j/C₀ = (1 + t) P_j - κ (GP)_j + (-1)^j (-t P_j + κ (GP)_j)` with `G_j = (1 - ρ^j)/2`; `InC2`, `inC2_G`,
`InC2.mul`: `GP ∈ 2𝒞` where `ρ ≡ 1 (mod 8)`; `T4_sub`, `T2_sub`, `tpow_shift`; `period4`, `∇^{ℓ+4} Z_j ≡
16 ∇^ℓ Z_j (mod 2^{ℓ+6})` where `t` is odd and `v(∇^m P) ≥ m + 2` from `m = 4` on; `period2`, `∇^{ℓ+2} Z_j ≡
4 ∇^ℓ Z_j (mod 2^{ℓ+4})` where `t` is even, from `ℓ = max(2, m₀)` on; `inD_of_inG`, that growth from
`2^s P ∈ InG 0` at `m₀ = s + 2`. `Z2`, values in `ℤ₂` with residues 0 and 1; `alt_core`, `t_res`, `r_even`
(`ρ ≡ 1 (mod 8)` from (152) at `ℓ = 3`); `law156_alt`, `law156_const`, the level `ℓ + 1` at odd `ℓ ≥ 3`
alternates in `j` or is constant as `∇² Z_0 mod 8` says; `law156_odd`, `law156_even`, its period 4 and 2 in `ℓ`.

Weaker than the page: Theorem A, Lemma 1 and the measure are hypotheses; Lemma 4, the square roots and units
`C₀`, `C₁`, `w`, and the rest of Lemma 6 (that `κ²` and `ρ` depend only on the class) are not formalized, so
`Z_j` enters through `Zseq`; in `Law156` the values `Z_j ∈ ℤ₂` enter as the set `S` of `Z2`, and `|S| ≤ 2` as
the growth `v(∇^m P) ≥ m + 2` from `m = 4` on; the values `X_j` of heegner49.py are numerical and enter only in `reached`, as the
hypothesis `Z_j ≡ zs11_j (mod 2^48)`; `|F| + |T| ≤ |S|` of Lemma 2 is a hypothesis of `inG_M`, and no model shows
the hypotheses of `reached` hold together; `Dv` reads valuations as divisibility, so `δ` is not a function here.

## `proofs/weights-p-adic.md`: partly formalized, with hypotheses

Module `PAdic`. Congruences in `𝔇` are `Dv p m (x - y)`; residues in `ℤ_p` are integers mod `p`. Hypotheses:
`KatzMeasure` stands for Theorem W, that is Hida–Tilouine's Theorem II with Steps 1–6, Tate's local constants
and Lemma H; `local_factor` takes Tate's (3.2.6.2) and `g_p² = (-1/p)p`; `assembly48` takes the congruence that
Betina–Hsieh (4.13) gives and Lemma H; `B_one_mod_four`, `B_three_mod_four` take Euler's criterion for `c_p`
and 2, and the sign of the Gauss sum; `curves` and `counter138` are data.

**Theorem W, Steps 1–6** (partly formalized: the arithmetic of each step):

* Step 1: `step1_four_dvd`, `step1_unit_pow`, `step1_shift`: `χ` is well defined and
  `λ_{j₀ + (p-1)t} = λ_{j₀} χ^t`.
* Step 2: `step2_avatar`: `χ̂ ≡ 1 (mod p)` at every Frobenius, by `fermat`.
* Step 3: `step3_table`: `Δ_E` and `j(E)` recomputed from the coefficients, and `r^{12} = |Δ_E|/2^{12}`
  (`× 2^6` at `d = 2`) for the table's `r⁴`.
* Step 4: `lemmaH_traces`, the trace argument over `ℚ(i)`. The formal-group part of Lemma H is not
  formalized.
* Step 5: `lemmaR_infinity`, `step1_shift`: `W_{j+p-1} = W_j (γ/γ̄)^{p-1}` from its factors.
* Step 6: `step6_kappa`, `κ = y^{(p-1)/2}`; `step6_euler`, `κ ≡ ±1 (mod p)`.

**The laws**:

* (148): `law148`, the signs agree on a class and `∇^ℓ Z ≡ 0 (mod p^ℓ)`, from `KatzMeasure`.
* (138): `law138_step`, `E_{j+p-1} X_{j+p-1} ≡ ±[a_𝔮²] E_j X_j`; `euler_factor_one`, `E_m ≡ 1` at `m ≥ 1`;
  `e0_factor_split`, the factor `1 - 1/ᾱ ≡ -N_𝔮/a_𝔮` of `E_0`; `counter138_check`, the counterexample to
  `E_j = 1` at `(7, 19)`, on data.
* (139) at `a = 1`: `e0_factor_zero`, `p ∣ N_𝔮` gives `ᾱ ≡ 1`, so `E_0 ≡ 0`; `law139_one`, `X_{p-1} ≡ 0 (mod p)`
  from the step of (138) at `j = 0`, with `X_0` integral by Lemma I.
* (142): `law142`, `Y_{t+3} ≡ Y_t (mod 9)`; `cube_mod_nine`, `u³ ≡ 1 (mod 9)`; `sq_mod_three`, `[a_𝔮²] = 1`.

**(48) and (49) at split `p`**:

* `avatar_AB`: `λ̂_A ≡ λ̂_B` at every Frobenius, by Euler's criterion read as `x^{(p-1)/2}` and `fermat`.
* `local_factor`: `λ_{B,𝔓}(2ϑ)/ε = p^j ψ(𝔮̄)^{-(2j+1)} (c_p/p) g_p`.
* `i_pow`: `i^{p-1} = (-1)^{(p-1)/2}`, the periods.
* `assembly48`: `V(k + j) ≡ P a_p^{-2j} W_j`.
* `B_core`, `B_one_mod_four`, `B_three_mod_four`, `sign_one_mod_four`, `sign_three_mod_four`: `B ≡ (-1/p)`.
* `sign_P`: `P ≡ (-1/p)^j`, which is (49), and (48) at `j = 0`.

Weaker than the page: Theorem W's assembly of `A_j` from Theorem II (the real and complex factors), Lemma H's
formal groups, Lemma I and the values `X_j` are not formalized; `KatzMeasure` takes Theorem W whole for (148),
(138) and (142).
## The hypotheses can hold (`Models.lean`)

Each structure that stands for a cited theorem has a model where it says something, together with the other
premises of the laws that use it, so none of these laws is vacuous:

* `htTwist`, `htTwist_sharp`: `HidaTilouineTwistIE ℤ ℕ` with `Y λ = 2^|S|`, so `v(Y) = |S|` exactly, for
  `theorem1` and `delta_one`; `htSeq`: `HidaTilouineSeqIE ℤ ℕ` with constant moments.
* `twoDVR_int`, `theorem2b_consistent`, `law152_consistent`: `ℤ` is a `TwoDVR`, with every premise of
  `theorem2b` and (152).
* `katz9three`, `law139_consistent`: the measure `Y = 3` over `ℤ/9`, with every premise of (139) at `a = 1`.
* `katz9`, `law148_consistent`, `law142_consistent`, `law138_consistent`: a `KatzMeasure` over `ℤ/9` at `p = 3`,
  where 2 is a unit and `p` is not, with every premise of (148), (142) and the step of (138).
* `setting5`: the inert setting at `p = 5`.
-/
