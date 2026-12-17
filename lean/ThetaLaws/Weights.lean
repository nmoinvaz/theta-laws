import ThetaLaws.Weights.Basic
import ThetaLaws.Weights.InertP
import ThetaLaws.Weights.Dv
import ThetaLaws.Weights.TwoAdic
import ThetaLaws.Weights.TwoAdicSeq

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
Euler products, `v(∏ a'_t - ∏ a_t) ≥ (|S ∖ T| - 1) + (v₂(n) + 2)`.

**Lemma 3**: `lemma3_const`, `(4/7)^j (7/16)^{j+1/2} = √7 ⋅ 4^{-j-1}` squared; `lemma3_wp`,
`v(W_p) = a(j + 1/2)`; `lemma3_val`, the assembly; `lemma3_norms`, `N(1 ∓ z₇) = 2, 4`; `lemma3_vE0`,
`v(E_0) = g + m`.

**Lemma E**: `lemmaE`, `f_u = 1 + e - g` at the 32 classes, by `decide`, with `g` and `e` recomputed from the
root of `x² - x + 2` in `ℤ₂` mod `2^10` and `f_u` from `fUTable`.

**Theorem 1, (134), (135)**: `theorem1`, the floor and `min(δ_{j'}(u'), b) = min(δ_j(u) + [j = 0]m, b)` read on
`Y`; `delta_one`, the case `b = 1` of (134) and (135); `delta_eq`, `δ_j(u) + [j = 0]m = v(Y_j) - (k + e)` from
Lemmas 3 and E.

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

Weaker than the page: Theorem A, Lemma 1 and the measure are hypotheses; Lemma 4, the square roots and units
`C₀`, `C₁`, `w`, and the rest of Lemma 6 (that `κ²` and `ρ` depend only on the class) are not formalized, so
`Z_j` enters through `Zseq`; the values `X_j` of heegner49.py are numerical and not entered; `Dv` reads
valuations as divisibility, so `δ` is not a function here.
-/
