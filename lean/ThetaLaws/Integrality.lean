import ThetaLaws.Integrality.Basic
import ThetaLaws.Integrality.CorollaryS
import ThetaLaws.Integrality.Axioms

/-!
# The algebra of `proofs/congruences-4.md`: Corollary S, Lemmas R and W′, and Theorem I

Core Lean only, no Mathlib, and no module of `ThetaLaws.Congruences` is imported. Cited theorems are named
hypotheses. `Order O I` (`Basic.lean`) models `𝔇 ⊂ ℂ_p` and `p𝔇` in a commutative ring `F` standing for `ℂ_p`.

## Corollary S, the squared line of (56) (`CorollaryS.lean`)

* **`A_j²`**: `CorollaryS.a_sq`, `A_j² = 16^j Ψ (δ^j G_k)²`.
* **The `ε`-factor ratio**: `CorollaryS.eps_ratio`, `ε(0, λ_{j,𝔭})^{-1} = ε(0, λ_{0,𝔭})^{-1} (π̄_𝔭/π_𝔭)^j`.
* **The period ratio**: `CorollaryS.period_ratio`, `(π² |η|⁴/(Im ϑ c_E²))² = 1/4` at `d ≥ 7` and at `d = 2`.
* **`(π̄_𝔭/π_𝔭)^j p^{-j} = π_𝔭^{-2j}`**: `CorollaryS.conj_ratio`.
* **`B_0² = F_0 X_0²`**: `CorollaryS.b0_sq`.
* **`B_j² = F_0 (4π_𝔭²)^{-j} X_j²`**: `CorollaryS.bj_sq`, the `(j!)²` cancelling.
* **Corollary S**: `CorollaryS.corollaryS`, `c_d X_j² ≡ 64^j a_p^{2j} (-d)^{-k/2} (δ^j G_k)² (mod p𝔇)`.

`Axioms.lean` prints the axioms of each main theorem.
-/
