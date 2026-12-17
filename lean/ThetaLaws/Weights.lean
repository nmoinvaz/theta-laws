import ThetaLaws.Weights.Basic
import ThetaLaws.Weights.InertP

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
-/
