/-!
# Lemma 9 and the laws over `ℚ(i)` and `ℚ(√−3)`

`proofs/two-adic.md`, Sections 5 and 6: Lemma 9, and the steps from it to (120), (121) and (126), and from Ш a square
to (128) and (129). Over `ℚ(i)`, `2 = −i(1+i)²`, so `Ш[2^∞] = Ш[(1+i)^∞]`, a finite module over the discrete
valuation ring `ℤ₂[i]`: `⊕ⱼ 𝒪/(1+i)^(aⱼ)` with every `aⱼ ≥ 1`, of order `2^(Σ aⱼ)`, with `σ − 1` summands, where `σ`
is the dimension of `Sel_(1+i)`. The cited theorems and that structure enter as hypotheses; Lean proves the counting.
-/

namespace ThetaLaws.TwoAdic

/-- A sum of `m` terms, each at least 1, is at least `m`. -/
theorem length_le_sum {as : List Nat} (h : ∀ a ∈ as, 1 ≤ a) : as.length ≤ as.sum := by
  induction as with
  | nil => simp
  | cons a t ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    simp only [List.length_cons, List.sum_cons]
    omega

/-- A sum of terms, each at least 1, is 0 exactly when there are none. -/
theorem sum_eq_zero_iff {as : List Nat} (h : ∀ a ∈ as, 1 ≤ a) : as.sum = 0 ↔ as.length = 0 := by
  cases as with
  | nil => simp
  | cons a t =>
    have ha := h a (List.mem_cons_self ..)
    simp only [List.sum_cons, List.length_cons]
    omega

/-- **The step of Lemma 9 (1)**: if `Ш[(1+i)^∞]` has `σ − 1` cyclic summands, each of order at least 2, and its order
is a square, then `v₂|Ш| ≥ 2⌊σ/2⌋`, and `v₂|Ш| = 0` exactly where `σ = 1`. -/
theorem sha_bound {σ v : Nat} {as : List Nat} (hlen : as.length + 1 = σ) (hpos : ∀ a ∈ as, 1 ≤ a)
    (hsum : v = as.sum) (heven : v % 2 = 0) : 2 * (σ / 2) ≤ v ∧ (v = 0 ↔ σ = 1) := by
  have h1 := length_le_sum hpos
  have h2 := sum_eq_zero_iff hpos
  constructor
  · omega
  · constructor
    · intro hv
      have := h2.mp (by omega)
      omega
    · intro hs
      have := h2.mpr (by omega)
      omega

/-- What Lemma 9 needs of one twist `E_D` over `ℚ(i)`: whether `L = 0`, and where it is not, `v₂|Ш|` and the
exponents `aⱼ` of `Ш[(1+i)^∞]`; and `σ = dim Sel_(1+i)`. -/
structure QiTwist where
  Lzero : Prop
  v2Sha : Nat
  as : List Nat
  sigma : Nat

/-- The cited facts at one twist over `ℚ(i)`, shared by (120), (121) and (126). -/
structure QiCited (x : QiTwist) : Prop where
  /-- **The descent sequence and the structure of `Ш[(1+i)^∞]`**: `E_D(K)/(1+i)` has dimension 1 and injects into
  `Sel_(1+i)`, whose quotient is `Ш[1+i]` (Lemma 3 gives `E_D(K)[2^∞] = 𝒪/(1+i)^a`, `a ≥ 1`); a finite module over
  the discrete valuation ring `ℤ₂[i]` is `⊕ⱼ 𝒪/(1+i)^(aⱼ)`, of order `2^(Σ aⱼ)`, and its `(1+i)`-torsion has one
  dimension per summand. -/
  structureDVR : ¬ x.Lzero → x.as.length + 1 = x.sigma ∧ (∀ a ∈ x.as, 1 ≤ a) ∧ x.v2Sha = x.as.sum
  /-- **Cassels**: the Cassels–Tate pairing on a finite Ш is alternating, so `|Ш|` is a square (J. W. S. Cassels,
  *Arithmetic on curves of genus 1*, IV, 1962). -/
  cassels : ¬ x.Lzero → x.v2Sha % 2 = 0
  /-- **Burungale–Tian**, [arXiv:2506.03465](https://arxiv.org/abs/2506.03465), Theorem 1.1, with Lemma 9 (2): at
  `σ = 1`, `E_D(K)/(1+i)` fills `Sel_(1+i)`, so the rank is 0 and `Ш[1+i] = 0`, so `Sel_(2^∞) = 0` and
  `L(E_D/K, 1) ≠ 0`. -/
  burungaleTian : x.sigma = 1 → ¬ x.Lzero
  /-- `E_D(K)/(1+i) ⊆ Sel_(1+i)` is not 0, so `σ ≥ 1`. -/
  sigma_pos : 1 ≤ x.sigma

/-- **Lemma 9**: where `L ≠ 0`, `v₂|Ш| ≥ 2⌊σ/2⌋`, and `v₂|Ш| = 0` exactly where `σ = 1`; and `σ = 1` forces
`L ≠ 0`. -/
theorem lemma9 {x : QiTwist} (h : QiCited x) :
    (x.Lzero → 2 ≤ x.sigma) ∧ (¬ x.Lzero → 2 * (x.sigma / 2) ≤ x.v2Sha ∧ (x.v2Sha = 0 ↔ x.sigma = 1)) := by
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · have := h.sigma_pos
    by_cases h1 : x.sigma = 1
    · exact absurd hz (h.burungaleTian h1)
    · omega
  · have ⟨hl, hp, hs⟩ := h.structureDVR hz
    exact sha_bound hl hp hs (h.cassels hz)

/-- **(120), (121)**: with Theorem 1, `2 v₂(V_u) = 2 (k + f_u) + v₂|Ш|` where `L ≠ 0` (`theorem1`), and Lemma 10,
`σ' = σ`. Where `L ≠ 0`, `v₂(V_u) ≥ k + f_u + ⌊σ/2⌋`, with `v₂(V_u) = k + f_u` exactly where `σ = 1`; where
`L = 0`, `σ ≥ 2`. (120) is the line at `u = 1`, `k₅` even, where `f_u = 1`. -/
theorem law121 {x : QiTwist} (h : QiCited x) {f v : Int} (theorem1 : ¬ x.Lzero → 2 * v = 2 * f + x.v2Sha) :
    (x.Lzero → 2 ≤ x.sigma) ∧ (¬ x.Lzero → f + (x.sigma / 2 : Nat) ≤ v ∧ (v = f ↔ x.sigma = 1)) := by
  have ⟨hz, hnz⟩ := lemma9 h
  refine ⟨hz, fun a => ?_⟩
  have e := theorem1 a
  have ⟨b, c⟩ := hnz a
  refine ⟨by omega, ⟨fun hv => c.mp (by omega), fun hs => ?_⟩⟩
  have := c.mpr hs
  omega

/-- **(126)**: over `ℚ(i)` for `y² = x³ + Dx`, Burungale–Flach with the period of Section 6 and the Tamagawa numbers
of Tate's algorithm give `v = f + v₂|Ш|` where `L ≠ 0` (`bsd126`), with `v = v₂(|V_D|²)`. Then `v ≥ f + 2⌊σ/2⌋`,
`v ≡ f (mod 2)`, and `v = f` exactly where `σ = 1`; where `L = 0`, `σ ≥ 2`. -/
theorem law126 {x : QiTwist} (h : QiCited x) {f v : Int} (bsd126 : ¬ x.Lzero → v = f + x.v2Sha) :
    (x.Lzero → 2 ≤ x.sigma) ∧
      (¬ x.Lzero → f + 2 * (x.sigma / 2 : Nat) ≤ v ∧ (v - f) % 2 = 0 ∧ (v = f ↔ x.sigma = 1)) := by
  have ⟨hz, hnz⟩ := lemma9 h
  refine ⟨hz, fun a => ?_⟩
  have e := bsd126 a
  have ⟨b, c⟩ := hnz a
  have ev := h.cassels a
  refine ⟨by omega, by omega, ⟨fun hv => c.mp (by omega), fun hs => ?_⟩⟩
  have := c.mpr hs
  omega

/-- **(128), (129)**: over `ℚ(√−3)` for `y² = x³ + D`, Burungale–Flach gives `v₃ = f₃ + v₃|Ш|` and
`v₂ = f₂ + v₂|Ш|` where `L ≠ 0` (`bsd`), and `|Ш|` is a square (`cassels`). So `vₗ ≥ fₗ` and `vₗ ≡ fₗ (mod 2)`. -/
theorem law128 {Lzero : Prop} {f v : Int} {w : Nat} (bsd : ¬ Lzero → v = f + w) (cassels : ¬ Lzero → w % 2 = 0) :
    ¬ Lzero → f ≤ v ∧ (v - f) % 2 = 0 := by
  intro a
  have e := bsd a
  have c := cassels a
  omega

/-! ## The hypotheses can hold -/

/-- a twist with `L ≠ 0` and `σ` given by its exponents -/
def qiModel (as : List Nat) : QiTwist := { Lzero := False, v2Sha := as.sum, as := as, sigma := as.length + 1 }

/-- `QiCited` holds wherever the exponents are at least 1 and have an even sum -/
theorem qiModel_cited {as : List Nat} (hp : ∀ a ∈ as, 1 ≤ a) (he : as.sum % 2 = 0) : QiCited (qiModel as) :=
  { structureDVR := fun _ => ⟨rfl, hp, rfl⟩, cassels := fun _ => he, burungaleTian := fun _ => id,
    sigma_pos := Nat.le_add_left 1 _ }

/-- a twist with `L = 0` and `σ = 2` -/
def qiZero : QiTwist := { Lzero := True, v2Sha := 0, as := [], sigma := 2 }

theorem qiZero_cited : QiCited qiZero :=
  { structureDVR := fun h => absurd trivial h, cassels := fun h => absurd trivial h,
    burungaleTian := fun h => absurd h (by decide), sigma_pos := by decide }

/-- **The hypotheses can hold together**: `QiCited` at `σ = 1` with `L ≠ 0` and `Ш[2^∞] = 0`, at `σ = 3` with
`Ш[2^∞] = (𝒪/(1+i))²`, and at `σ = 2` with `L = 0`. `theorem1` and `bsd126` then hold with `v = f + v₂|Ш|/2` and
`v = f + v₂|Ш|`, as `v` is free. -/
theorem laws_qi_consistent :
    (QiCited (qiModel []) ∧ (qiModel []).sigma = 1 ∧ (qiModel []).v2Sha = 0) ∧
      (QiCited (qiModel [1, 1]) ∧ (qiModel [1, 1]).sigma = 3 ∧ (qiModel [1, 1]).v2Sha = 2) ∧
      (QiCited qiZero ∧ qiZero.Lzero) :=
  ⟨⟨qiModel_cited (by simp) rfl, rfl, rfl⟩, ⟨qiModel_cited (by simp) (by decide), rfl, rfl⟩, ⟨qiZero_cited, trivial⟩⟩

end ThetaLaws.TwoAdic
