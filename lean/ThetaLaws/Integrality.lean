import ThetaLaws.Integrality.Basic
import ThetaLaws.Integrality.CorollaryS
import ThetaLaws.Integrality.Phases
import ThetaLaws.Integrality.Axioms

/-!
# The algebra of `proofs/congruences-4.md`: Corollary S, Lemmas R and W′, and Theorem I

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

`Axioms.lean` prints the axioms of each main theorem.
-/
