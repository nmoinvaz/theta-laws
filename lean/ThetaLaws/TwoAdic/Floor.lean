/-!
# From the Selmer rank to the 2-adic valuation

`proofs/two-adic.md`, Sections 2 and 3: Theorem 1, Lemmas 5 and 6, and the step that turns them into a law of the
shape of (123)–(125). The BSD formula and the 2-converse are cited theorems, so they enter as hypotheses, one field
each, named after their source. What Lean proves is the step from them to the law.
-/

namespace ThetaLaws.TwoAdic

/-- What the laws need of one twist `E_D`: whether `L(φ_u, 1) = 0`, and where it is not, `v₂(V_u)` and `v₂|Ш(E_D/K)|`;
and `ρ`, with `dim Sel₂(E_D/K) = t + 2ρ`, `t = dim E_D(K)[2]`. -/
structure Twist where
  Lzero : Prop
  v2V : Int
  v2Sha : Nat
  rho : Nat

/-- The cited theorems at one twist, with `f` the floor of its law. -/
structure Cited (x : Twist) (f : Int) : Prop where
  /-- **Burungale–Flach**, [arXiv:2206.09874](https://arxiv.org/abs/2206.09874), Corollary 1 and the remark after
  it: for `E'/K` with CM by `𝒪_K` and `L(E'/K, 1) ≠ 0`, `E'(K)` and Ш are finite and
  `L(E'/K, 1)/Ω(E') = |Ш| ∏ c_v / |E'(K)|²`. With Lemmas 1–4 and the local factors of `bridge.py` this is Theorem 1
  of `two-adic.md`, which gives `v₂(V_u) = f + ½ v₂|Ш|` where `L ≠ 0`. This field stands for that whole chain:
  the citation, the Néron period of Lemma 4, and the Tate-algorithm tables of `bridge.py`. -/
  burungaleFlach : ¬ x.Lzero → 2 * x.v2V = 2 * f + x.v2Sha
  /-- **Cassels**: the Cassels–Tate pairing on a finite Ш is alternating (J. W. S. Cassels, *Arithmetic on curves
  of genus 1*, III and IV, 1962). `two-adic.md` uses it in Lemma 5 without a reference, and names Cassels for the
  same fact in (81): `E_D(K)` is finite, `dim Ш[2] = 2ρ`, `Ш[2^∞] ≅ M × M` with `dim M[2] = ρ`, so `v₂|Ш| ≥ 2ρ`,
  and `v₂|Ш| = 0` exactly where `ρ = 0`. This field stands for Lemma 5: the pairing and the finite group theory
  after it. -/
  cassels : ¬ x.Lzero → 2 * x.rho ≤ x.v2Sha ∧ (x.v2Sha = 0 ↔ x.rho = 0)
  /-- **Burungale–Tian**, [arXiv:2506.03465](https://arxiv.org/abs/2506.03465), Theorem 1.1: for `E'` over an
  imaginary quadratic `K` with CM by an order of `K`, `corank Sel_{p^∞}(E'/K) = 0` implies `L(E'/K, 1) ≠ 0`. With
  the step of Lemma 6 (`dim Sel₂ = t` makes the rank 0 and `Ш[2] = 0`), `ρ = 0` gives `L(φ_u, 1) ≠ 0`. -/
  burungaleTian : x.rho = 0 → ¬ x.Lzero

/-- **The floor law** (the proof of (123)–(125) in `two-adic.md`, Section 3): where `L = 0`, `ρ ≥ 1`; where `L ≠ 0`,
`v₂(V_u) ≥ f + ρ`, with equality to `f` exactly at `ρ = 0`. -/
theorem floor_law {x : Twist} {f : Int} (h : Cited x f) :
    (x.Lzero → 1 ≤ x.rho) ∧ (¬ x.Lzero → f + x.rho ≤ x.v2V ∧ (x.v2V = f ↔ x.rho = 0)) := by
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · rcases Nat.eq_zero_or_pos x.rho with h0 | h0
    · exact absurd hz (h.burungaleTian h0)
    · exact h0
  · have e := h.burungaleFlach hz
    have ⟨c1, c2⟩ := h.cassels hz
    refine ⟨by omega, ⟨fun hv => ?_, fun hr => ?_⟩⟩
    · exact c2.mp (by omega)
    · have := c2.mpr hr
      omega

/-- The value is at the floor exactly where `ρ = 0`; elsewhere it vanishes or is past the floor. -/
theorem at_floor_iff {x : Twist} {f : Int} (h : Cited x f) :
    ((¬ x.Lzero ∧ x.v2V = f) ↔ x.rho = 0) ∧ (x.rho ≠ 0 → x.Lzero ∨ f + 1 ≤ x.v2V) := by
  have ⟨hz, hnz⟩ := floor_law h
  refine ⟨⟨fun ⟨a, b⟩ => (hnz a).2.mp b, fun hr => ?_⟩, fun hr => ?_⟩
  · have a := h.burungaleTian hr
    exact ⟨a, (hnz a).2.mpr hr⟩
  · by_cases a : x.Lzero
    · exact Or.inl a
    · have := (hnz a).1
      omega

/-- Past the floor by at least `r` wherever `ρ ≥ r`: the value vanishes or has `v₂(V_u) ≥ f + r`. -/
theorem past_floor {x : Twist} {f : Int} (h : Cited x f) {r : Nat} (hr : r ≤ x.rho) :
    x.Lzero ∨ f + r ≤ x.v2V := by
  by_cases a : x.Lzero
  · exact Or.inl a
  · have := ((floor_law h).2 a).1
    omega

end ThetaLaws.TwoAdic
