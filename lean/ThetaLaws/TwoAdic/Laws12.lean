import ThetaLaws.TwoAdic.Lemma12
import ThetaLaws.TwoAdic.Floor

/-!
# Lemma 12 and (111)–(115), (118) over `ℚ(√−3)`

`Lemma12Setting` is one `𝔫`: the line of `cases3` and its class of the sums, the bits and symbols `β`, and the
dimensions of `Sel₂` over `𝔽₂` and `𝔽₄`, with two named hypotheses: the `𝔽₄`-structure of `Sel₂` and the
identification of `Sel₂` with the kernel of its matrix. `lemma12` proves `dim_𝔽₄ Sel₂ = 1 + corank M`, as
`|ker M| = 4^corank M`. `CitedY` is `Cited` for `Y_u = 2^(2/3) V²`, which doubles `v₂`, and `redei3_law` joins the
two: `|ker M| = 4^ρ`, the value is at the floor `g` exactly where `M` (or `M̂`) is invertible, and elsewhere it
vanishes or is at least `g + 2ρ`. That is (111)–(115) and (118) over `ℚ(√−3)`.
-/

namespace ThetaLaws.TwoAdic

/-- The cited theorems for `Y_u`, with `g` the floor of its law: as `Cited`, with `v₂(Y_u) = g + v₂|Ш|`. -/
structure CitedY (x : Twist) (g : Int) : Prop where
  /-- **Burungale–Flach**, as in `Cited.burungaleFlach`: Theorem 1 of `two-adic.md` and the constants of
  `bridge.py` give `v₂(Y_u) = g + v₂|Ш|` where `L ≠ 0`, the (124) row of its table -/
  burungaleFlach : ¬ x.Lzero → x.v2V = g + x.v2Sha
  /-- **Cassels**, as in `Cited.cassels`: Lemma 5 -/
  cassels : ¬ x.Lzero → 2 * x.rho ≤ x.v2Sha ∧ (x.v2Sha = 0 ↔ x.rho = 0)
  /-- **Burungale–Tian**, as in `Cited.burungaleTian`: Lemma 6 -/
  burungaleTian : x.rho = 0 → ¬ x.Lzero

theorem floorY_law {x : Twist} {g : Int} (h : CitedY x g) :
    ((¬ x.Lzero ∧ x.v2V = g) ↔ x.rho = 0) ∧ (x.Lzero ∨ g + 2 * x.rho ≤ x.v2V) := by
  refine ⟨⟨fun ⟨a, b⟩ => ?_, fun hr => ?_⟩, ?_⟩
  · have e := h.burungaleFlach a
    exact (h.cassels a).2.mp (by omega)
  · have a := h.burungaleTian hr
    have e := h.burungaleFlach a
    have := (h.cassels a).2.mpr hr
    exact ⟨a, by omega⟩
  · by_cases a : x.Lzero
    · exact Or.inl a
    · have e := h.burungaleFlach a
      have := (h.cassels a).1
      right; omega

/-- One `𝔫` of Lemma 12: the line and class of the sums, the bits and symbols, and the Selmer dimensions. -/
structure Lemma12Setting where
  c : Case3
  hc : c ∈ cases3
  β : Bits3
  hS : β.sums = c.S
  /-- `dim_𝔽₄ Sel₂(E_D/K)` -/
  selF4 : Nat
  /-- `dim_𝔽₂ Sel₂(E_D/K)` -/
  selDim : Nat
  /-- **`𝔽₄`-structure**: `[ζ]` acts on `Sel₂` by `(X₁, X₂) ↦ (X₁X₂, X₁)`, so `X₂ + wX₁` makes it an `𝔽₄`-space -/
  f4 : selDim = 2 * selF4
  /-- **Schaefer and reciprocity**: the proof of Lemma 12, that `Sel₂` is the kernel of the matrix of
  `redei3.selmer_form`, realized with its own row sums. It stands for the image at each `𝔭_i`, the symbols of
  `−1, 2, √−3` by Hilbert reciprocity, the sesquilinear form `H`, and the images at 2 and `√−3`, of orders 16 and 4
  by Schaefer's Lemma 3.8 ([arXiv:1507.08324](https://arxiv.org/abs/1507.08324)), found by `heegner34.py`'s point
  search and exported in `Redei3Data.lean`. -/
  schaefer : 4 ^ selF4 = kerN c.selmer (β.real c.selmer.s)

theorem pow4_inj {a b : Nat} (h : 4 ^ a = 4 ^ b) : a = b := by
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · have := Nat.pow_lt_pow_right (by decide : 1 < 4) hab; omega
  · exact hab
  · have := Nat.pow_lt_pow_right (by decide : 1 < 4) hab; omega

/-- **Lemma 12**: `4^dim_𝔽₄ Sel₂ = 4 |ker M|`, with `M̂` for `M` where there is a border -/
theorem lemma12 (x : Lemma12Setting) : 4 ^ x.selF4 = kerN x.c.page (x.β.real x.c.page.s) * 4 := by
  rw [x.schaefer]
  exact lemma12_count x.c x.hc x.β x.hS

/-- **(111)–(115) and (118) over `ℚ(√−3)`**: with `dim Sel₂ = 2 + 2ρ` (Lemma 3 and the definition of `ρ`) and the
cited theorems at the floor `g` of the line, `|ker M| = 4^ρ`, so `ρ = corank M`; the value is at the floor exactly
where `M` is invertible; and where `L ≠ 0`, `v₂(Y_u) ≥ g + 2ρ`. Formalized with the hypotheses of `Lemma12Setting`
and `CitedY`. -/
theorem redei3_law (x : Lemma12Setting) (t : Twist) {g : Int} (lemma3 : x.selDim = 2 + 2 * t.rho)
    (h : CitedY t g) :
    kerN x.c.page (x.β.real x.c.page.s) = 4 ^ t.rho ∧
      ((¬ t.Lzero ∧ t.v2V = g) ↔ kerN x.c.page (x.β.real x.c.page.s) = 1) ∧
      (t.Lzero ∨ g + 2 * t.rho ≤ t.v2V) := by
  have e := lemma12 x
  have hs : x.selF4 = 1 + t.rho := by have := x.f4; omega
  rw [hs, Nat.pow_add, Nat.pow_one, Nat.mul_comm] at e
  have hk : kerN x.c.page (x.β.real x.c.page.s) = 4 ^ t.rho := by omega
  refine ⟨hk, ?_, (floorY_law h).2⟩
  rw [(floorY_law h).1, hk]
  constructor
  · intro h0; rw [h0]
  · intro h1
    rcases Nat.eq_zero_or_pos t.rho with h0 | h0
    · exact h0
    · have := Nat.pow_le_pow_right (by decide : 0 < 4) h0; simp at this; omega

/-- the lines of `cases3`: (111)–(115), with the four lines of (114) and of (115) -/
theorem cases3_laws : (cases3.map (·.law)).eraseDups = [111, 112, 113, 114, 115] := by decide +kernel

end ThetaLaws.TwoAdic
