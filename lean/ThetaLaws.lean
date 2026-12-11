import ThetaLaws.Eisenstein
import ThetaLaws.Residue
import ThetaLaws.Constants
import ThetaLaws.Expansion
import ThetaLaws.Twist
import ThetaLaws.Poisson

/-!
# The finite arithmetic behind law (19)

Core Lean only, no Mathlib. The proof of law (19) in `README.md` ("### Law (19)") has analytic steps and
finite ones. This library formalizes the finite ones, where a sign or a constant could slip.

Formalized so far, in `ThetaLaws/Eisenstein.lean` (`ℤ[ω]` as integer pairs):

* `norm_mul`, `norm_add_two`, `norm_comb`, `conj_mul_comb`, `norm_alpha`: the norm identities of the Poisson
  bullets, `N(γ + 2δ) = N(γ) + 2 Tr(γ̄δ) + 4N(δ)`, `α = q̄γ` and `N(α) = pN(γ)`.
* `parity_odd`: for odd `m`, `(-1)^t = (-1)^{(N(γ) - p)/2}`.
* `parity_even`: for even `m`, `(-1)^t = +1` exactly on `γ/2 ∈ 2ℤ[ω] ∪ (q + 2ℤ[ω])`.
* `w_permutes_odd_classes`: multiplying by `ω` permutes the three odd classes mod 2 and keeps the norm.
* `cube_sum`, `three_term_sum`, `orbit_sum`, `conj_w`: the cube-root sums of "Summing against φ".
-/
