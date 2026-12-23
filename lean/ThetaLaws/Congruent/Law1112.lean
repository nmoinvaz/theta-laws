/-!
# Laws (11) and (12), the theta side: `proofs/congruent-hexagonal.md`, "## Laws (5), (6), (11) and (12) on the theta side"

Core Lean, no Mathlib. The proof of (11) and (12) runs the steps of (5) over `ℤ[ω]`: Katz's comparison at the canonical
level structure of level `p²`, the automorphy of (8), and the period with the Chowla–Selberg constant `R⁶ = -27i/1024`.
Those steps give, modulo a prime `𝔓 ∣ q̄`, the two congruences

```
2√3 M_p  ≡ C_p  T_{θ₄}(√-3),   C_p  = 2^m ε (w/p) / ((2/𝔓₀)₁₂ R^k (-√-3/q)₂)
2   M'_p ≡ C'_p T_{θ₃}(√-3),   C'_p = (-2/p)(2w/p) 2^{m-k} ε / ((2/q)₃ R^k (-√-3/q)₂)
```

with `p = 12n + 1`, `m = (p-1)/4 = 3n`, `k = (p-1)/2 = 6n`, `q* = s + tω ≡ 1 (mod 2√-3)` of norm `p`, `w = 2s - t`,
`ε = q*/q`, and `√-3 ↦ -b`, `i ↦ ι`, `ω ↦ ω₁` at `𝔓` (`ω ↦ ω₁⁻¹ = ω₁²` at the prime `q`). They are the hypotheses
`chain11` and `chain12` (`proofs/katz`, [hex_chain_check.py](../../../proofs/katz/hex_chain_check.py) and `qcheck_hex*.py`).
This file proves what is left: that `C_p ≡ (3/i)^m` and `C'_p ≡ (2/p)(-96/i)^m`, which is (11) and (12).

## Formalized, by step

* `law11_core`, `law12_core`: from the chain, in any commutative ring `R` that has the residue field's facts as hypotheses:
  `(2/𝔓₀)₁₂ ≡ 2^{(p-1)/12}` at `ζ₁₂ ↦ -βω₁⁻¹` with `β = ((p-1)/2)!` (`β² = -1`, Wilson); `(2/q)₃ = q/q* = ε⁻¹` with
  `(2/q)₃ ≡ 2^{(p-1)/3} (mod q)`; Euler's criterion for `(w/p)`, `(-√-3/q)₂`, `(-2/p)`, `(2w/p)`, `(2/p)`; `(t/p) = 1`;
  Fermat for 2; `(3/p) = 1`; and `R⁶ = -27i/1024` as `2^10 Q = -27 ι`.
* `w_eq`: `q* ≡ 0` at `q` and `2ω + 1 = -b` give `w + tb = 0` in `R`, so `(w/p) = (-b/p) (t/p)`; with `(t/p) = 1` the signs
  `(w/p)` and `(-√-3/q)₂` agree (`sign_eq`).
* `rho_mul`: the image at `𝔓` of `(2/𝔓₀)₁₂` times `2^n` is `(-1)^j = 2^{6n}` when `ι = β`, and 1 when `ι = -β`: this is why
  `i ≡ ((p-1)/2)!` is forced at `p ≡ 13 (mod 24)`, where `(2/p) = -1`; at `p ≡ 1 (mod 24)` either root works (`law11_core`).
* `law11_page`, `law12_page`: the page's forms. (11): `2√3 M_p = (-3)^{(p-1)/8} w((p-1)/12)` at `p ≡ 1 (mod 24)` and
  `2i M_p = (-3)^{(p-5)/8} w((p-1)/12)` at `p ≡ 13 (mod 24)`, with `w(k) = (16√3)^{3k} T_{θ₄}(√-3)` and `σ² = 3` derived. (12):
  `2M'_p = (2/p) (2ω+1)^m (32√3)^m T_{θ₃}(√-3)` at `𝔓 ∣ q̄`, the conjugate of the page's congruence mod `q`.
* `t_residue`: from `4p = w² + 3t²`, `s` odd, `t` even, and the laws of the Jacobi symbol, `(t/p) = 1`; `second_supp`:
  `(2/p) = (-1)^n`.
* `model13`, `model13_ok`: every hypothesis holds in `ℤ/13` (`n = 1`, `q* = 3 + 4ω`, `ω₁ = 3`, `ι = β = 5`, `√3 = 4`,
  `T = 1`, `M = 12`, `M' = 7`), and `mutant_iota`, `mutant_eps`, `mutant_wp`, `mutant_eps12`, `mutant_two`: with `ι = -β`
  at `p = 13`, or `ε`, `(w/p)` or `(2/p)` dropped from the chain, the chain holds for some `M` but the page's formula fails.

## Not formalized

Katz's `q`-expansion principle at level `4p²` and Guerzhoy–Mertens–Rolen's Proposition 3.2, the action of `γ` on
`τ_p`, Stickelberger's congruence and the 2-isogeny, the Chowla–Selberg constant `R⁶ = -27i/1024`, Euler's criterion
for the symbols (as congruences), Wilson's theorem and cubic reciprocity for 2 enter as hypotheses. That `Q_p ≡ 1 (mod 𝔓)`
and that `M_p`, `M'_p` are the integers of (9) and (10) are not formalized.
-/

import ThetaLaws.Congruent.Jacobi
