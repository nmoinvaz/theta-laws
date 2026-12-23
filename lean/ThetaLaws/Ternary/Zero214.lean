/-!
# Law (214): the finite step of the zeros of Hopkins's sum

`docs/inert-2.md`, "Hopkins's sum" (the proof of (214) is written there, in the bullets under the statement; there is no
page in `proofs/`). The proof has these steps:

1. `u, v` as in (214) exist exactly when the hermitian lattice `Λ_Q` is `𝒪_K²` (`Lattice214.lattice_step`, from the primality of the
   elements of norm `p` and the unimodularity of the form on `Λ_Q`);
2. (`⇐`) on `𝒪_K/2` the form `q(z) = N(z) mod 2` is `x² + xy + c₀y²` in `z = x + yω`, `c₀ = (d+1)/4`; where `c₀` is odd
   it is 1 at every `z ≠ 0`, so `q` is odd, the characteristic of `𝒪_K²` is `q ⊕ q`, and the theta constant vanishes;
   at `d = 7`, `c₀` is even and `q` is even;
3. (`⇒`) `θ_Q(τ) = 0` gives `χ₁₀ = 0`, so the surface is a product of elliptic curves (Malmendier–Shaska, Prop. 2.2, after
   Gritsenko and Nikulin), so `Λ_Q = L₁ ⊥ L₂` with `L_i = 𝒪_K u_i` (class number 1) and `h(u_i, u_i) = 1`.

Proved here: step 2's finite part. `odd_form`: at `c₀` odd, `N(x, y)` is odd at every `(x, y)` not both even
(`q` takes the value 1 at the 3 nonzero classes: one zero in `𝔽₂²`, `zeros_odd`); `even_form`: at `c₀` even, `N(0, 1)`
is even at a nonzero class (3 zeros, `zeros_even`); `c0_parity`: `c₀ = (d+1)/4` is odd exactly at `d ≡ 3 (mod 8)`, so for
`d = 11, 19, 43, 67, 163` and not at `d = 7` (`six_fields`); and the skeleton `law214`: with the cited steps as hypotheses,
`θ_Q = 0` exactly when `u, v` exist, where `⇐` uses `c₀` odd.

Not proved: the vanishing of the theta constant at an odd characteristic, Igusa's `χ₁₀`, Malmendier–Shaska and the splitting of
`Λ_Q`: they are the hypotheses of `law214`. The lattice step is proved in `Lattice214.lean` from two hypotheses (the unimodularity
of the form on `Λ_Q` and the primality of the elements of norm `p`).
-/

namespace ThetaLaws.Ternary.Zero214

/-- the norm `N(x + yω)` of `𝒪_K = ℤ[ω]`, `ω = (1 + √-d)/2`, with `c₀ = (d+1)/4` -/
def nf (c0 x y : Int) : Int := x * x + x * y + c0 * (y * y)

theorem odd_form {c0 x y : Int} (hc : c0 % 2 = 1) (hxy : x % 2 = 1 ∨ y % 2 = 1) : nf c0 x y % 2 = 1 := by
  unfold nf
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [Int.add_emod, Int.mul_emod, hx, hy, hc] <;> omega

theorem even_form {c0 : Int} (hc : c0 % 2 = 0) : nf c0 0 1 % 2 = 0 := by
  unfold nf; simp [hc]

/-- the zeros of `q` on `𝔽₂²`: one (odd) at `c₀` odd, three (even) at `c₀` even -/
def zeros (c0 : Int) : Nat := ((([0, 1] : List Int).flatMap fun x => ([0, 1] : List Int).map fun y => (x, y)).filter
  fun z => nf c0 z.1 z.2 % 2 = 0).length

theorem zeros_odd : zeros 1 = 1 := by decide
theorem zeros_even : zeros 0 = 3 := by decide

theorem c0_parity (d : Nat) (hd : d % 4 = 3) : ((d + 1) / 4) % 2 = 1 ↔ d % 8 = 3 := by omega

theorem six_fields : ([7, 11, 19, 43, 67, 163].map fun d : Nat => ((d + 1) / 4) % 2) = [0, 1, 1, 1, 1, 1] := by decide

/-- **(214).** `P`: `u, v` exist; `L`: `Λ_Q ≅ 𝒪_K²`; `Z`: `θ_Q(τ) = 0`; `X`: `χ₁₀ = 0`; `E`: a product of elliptic curves.
The cited steps are the hypotheses; `h2` uses `c₀` odd. -/
theorem law214 {P L Z X E : Prop} (c0 : Int) (hodd : c0 % 2 = 1)
    (h1 : P ↔ L) (h2 : c0 % 2 = 1 → L → Z) (h3 : Z → X) (h4 : X → E) (h5 : E → L) : Z ↔ P :=
  ⟨fun hz => h1.2 (h5 (h4 (h3 hz))), fun hp => h2 hodd (h1.1 hp)⟩

/-- at `d = 7` (`c₀ = 2`) the form is even, so `⇐` of the proof has no parity to use: `N(0, 1) = 2` -/
theorem mutant_d7 : ¬ (∀ x y : Int, (x % 2 = 1 ∨ y % 2 = 1) → nf 2 x y % 2 = 1) := fun h => by
  have := h 0 1 (Or.inr rfl); simp [nf] at this

/-- with `c₀` even there is a nonzero class on which `q` vanishes -/
theorem mutant_even : nf 2 0 1 % 2 = 0 := by decide

end ThetaLaws.Ternary.Zero214

#print axioms ThetaLaws.Ternary.Zero214.odd_form
#print axioms ThetaLaws.Ternary.Zero214.even_form
#print axioms ThetaLaws.Ternary.Zero214.zeros_odd
#print axioms ThetaLaws.Ternary.Zero214.zeros_even
#print axioms ThetaLaws.Ternary.Zero214.c0_parity
#print axioms ThetaLaws.Ternary.Zero214.six_fields
#print axioms ThetaLaws.Ternary.Zero214.law214
#print axioms ThetaLaws.Ternary.Zero214.mutant_d7
#print axioms ThetaLaws.Ternary.Zero214.mutant_even
