import ThetaLaws.Ternary.Periods28

/-!
# Complex moduli in Step 4 of `twists-28.md`

`ℂ` is modeled as `R × R` over an ordered field `R` standing for `ℝ`, with `|z|² = x² + y²`. Step 4 takes moduli
of (30) and the first line of (31): by (7), `Q_q² = ρ g` with `|ρ| = 1` and `g` a generator of `q`, so
`|Q_q|² = √n`, and the other factors of the lines have modulus 1. A line holds up to a factor of modulus 1 exactly
when its squared form holds, and that is `Z₁`, `Z₂` or `Z₃` by `step4_first` and `step4_second`.
-/

open Lean.Grind Std

namespace ThetaLaws.Ternary

section Moduli

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- `z w` in `ℂ = R × R` -/
def cmul (z w : R × R) : R × R := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- `|z|²` -/
def nrm (z : R × R) : R := z.1 * z.1 + z.2 * z.2

/-- a real number in `ℂ` -/
def ofR (r : R) : R × R := (r, 0)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem nrm_mul (z w : R × R) : nrm (cmul z w) = nrm z * nrm w := by
  simp only [nrm, cmul]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem nrm_ofR (r : R) : nrm (ofR r) = r * r := by
  simp only [nrm, ofR]; grind

theorem nrm_nonneg (z : R × R) : 0 ≤ nrm z := by
  have h1 := OrderedRing.sq_nonneg (a := z.1)
  have h2 := OrderedRing.sq_nonneg (a := z.2)
  simp only [nrm]; grind

theorem nrm_eq_zero {z : R × R} (h : nrm z = 0) : z = (0, 0) := by
  have h1 := OrderedRing.sq_nonneg (a := z.1)
  have h2 := OrderedRing.sq_nonneg (a := z.2)
  simp only [nrm] at h
  have e1 : z.1 = 0 := by
    by_cases hz : z.1 = 0
    · exact hz
    · have := OrderedRing.sq_pos hz; grind
  have e2 : z.2 = 0 := by
    by_cases hz : z.2 = 0
    · exact hz
    · have := OrderedRing.sq_pos hz; grind
  cases z; simp only at e1 e2; rw [e1, e2]

/-- **`|Q_q|² = √n`, from (7).** `Q² = ρ g` with `|ρ|² = 1` and `|g|² = n`, the norm of `q = (g)`; `√n` is `sn`. -/
theorem modulus_Q {Q ρ g : R × R} {n sn : R} (h7 : cmul Q Q = cmul ρ g) (hρ : nrm ρ = 1) (hg : nrm g = n)
    (hn : 0 < n) (hsn : 0 < sn) (hsn2 : sn * sn = n) : nrm Q = sn := by
  have e : nrm Q * nrm Q = n := by rw [← nrm_mul, h7, nrm_mul, hρ, hg]; grind
  have h0 : nrm Q ≠ 0 := by intro h; rw [h] at e; grind
  have hp : 0 < nrm Q := by have := nrm_nonneg Q; grind
  exact pos_sq_inj hp hsn (by rw [e, hsn2])

/-- `q = (h + v√-3)` has norm `h² + 3v²` -/
theorem nrm_gen (A : Roots R) (h v : R) : nrm (h, v * A.s3) = h * h + 3 * (v * v) := by
  have := A.s3_sq; simp only [nrm]; grind

/-- **A line up to a factor of modulus 1 is its squared form.** With `|Q|² = √n`:
`θ = c x ζ Q` for some `|ζ| = 1` exactly when `|θ|² = c² x² √n`. -/
theorem unit_line_iff {θ Q : R × R} {c x sn : R} (hQ : nrm Q = sn) (hsn : 0 < sn) :
    (∃ ζ : R × R, nrm ζ = 1 ∧ θ = cmul (ofR (c * x)) (cmul ζ Q)) ↔ nrm θ = c * c * (x * x) * sn := by
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    rw [nrm_mul, nrm_mul, nrm_ofR, hζ, hQ]; grind
  · intro h
    by_cases hc : c * x = 0
    · refine ⟨(1, 0), by simp only [nrm]; grind, ?_⟩
      have : nrm θ = 0 := by rw [h]; grind
      rw [nrm_eq_zero this]
      simp only [cmul, ofR, hc]; grind
    · have hN : nrm (cmul (ofR (c * x)) Q) ≠ 0 := by
        rw [nrm_mul, nrm_ofR, hQ]
        have := mul_ne_zero' hc hc; have := mul_ne_zero' this (show sn ≠ 0 by grind); exact this
      let w := cmul (ofR (c * x)) Q
      let d := nrm w
      refine ⟨((θ.1 * w.1 + θ.2 * w.2) / d, (θ.2 * w.1 - θ.1 * w.2) / d), ?_, ?_⟩
      · have hd : d = c * c * (x * x) * sn := by
          show nrm (cmul (ofR (c * x)) Q) = _; rw [nrm_mul, nrm_ofR, hQ]; grind
        have hw : nrm w = d := rfl
        simp only [nrm] at h hw ⊢
        have hd0 : d ≠ 0 := hN
        have key : (θ.1 * w.1 + θ.2 * w.2) * (θ.1 * w.1 + θ.2 * w.2) + (θ.2 * w.1 - θ.1 * w.2) * (θ.2 * w.1 - θ.1 * w.2)
            = (θ.1 * θ.1 + θ.2 * θ.2) * (w.1 * w.1 + w.2 * w.2) := by grind
        rw [h, hw, ← hd] at key
        have : (θ.1 * w.1 + θ.2 * w.2) / d * ((θ.1 * w.1 + θ.2 * w.2) / d) +
            (θ.2 * w.1 - θ.1 * w.2) / d * ((θ.2 * w.1 - θ.1 * w.2) / d) =
            ((θ.1 * w.1 + θ.2 * w.2) * (θ.1 * w.1 + θ.2 * w.2) +
              (θ.2 * w.1 - θ.1 * w.2) * (θ.2 * w.1 - θ.1 * w.2)) / (d * d) := by grind
        rw [this, key]; grind
      · have hw : nrm w = d := rfl
        have hd0 : d ≠ 0 := hN
        have e : cmul (ofR (c * x)) (cmul ((θ.1 * w.1 + θ.2 * w.2) / d, (θ.2 * w.1 - θ.1 * w.2) / d) Q) =
            cmul w ((θ.1 * w.1 + θ.2 * w.2) / d, (θ.2 * w.1 - θ.1 * w.2) / d) := by
          simp only [w, cmul, ofR]; grind
        rw [e]
        simp only [nrm] at hw
        cases θ with
        | mk a b =>
          simp only [cmul, Prod.mk.injEq]
          constructor
          · have : w.1 * ((a * w.1 + b * w.2) / d) - w.2 * ((b * w.1 - a * w.2) / d) =
                a * (w.1 * w.1 + w.2 * w.2) / d := by grind
            rw [this, hw]; grind
          · have : w.1 * ((b * w.1 - a * w.2) / d) + w.2 * ((a * w.1 + b * w.2) / d) =
                b * (w.1 * w.1 + w.2 * w.2) / d := by grind
            rw [this, hw]; grind

/-- **Step 4, (30) first line, through its modulus.** `n ≡ 1 (mod 4)` squarefree with every prime factor
`≡ 1 (mod 3)`; `θ = θ(τ)`, `w = J(n) - 2K(n)`, `sc = √c₂`, and `Q = Q_q` with `Q² = ρ g` by (7). The factors
`(2/q)₃ (-1)^{(h-1)/2} ι` of the line are a `ζ` of modulus 1. Then (30) up to such a factor,
`θ = (√3/2) √c₂ θ₄ w ζ Q`, holds exactly when `Z₁(n)`: `L(E^{(n)}, 1) √(9 + 6√3) n = π |θ|²`, given (29) at
`d = n` and the period `Ω⁺`. -/
theorem step4_first_moduli (A : Roots R) {θ Q ρ g : R × R} {L pi th4 n sn sc c2 w Op : R} (hpi : 0 < pi)
    (h7 : cmul Q Q = cmul ρ g) (hρ : nrm ρ = 1) (hg : nrm g = n) (hn : 0 < n) (hsn : 0 < sn) (hsn2 : sn * sn = n)
    (hsc : sc * sc = c2) (h29 : 8 * L * sn = Op * c2 * w ^ 2) (per : Op * A.r = 6 * pi * th4 ^ 2) :
    (∃ ζ : R × R, nrm ζ = 1 ∧ θ = cmul (ofR (A.s3 / 2 * sc * th4 * w)) (cmul ζ Q)) ↔
      L * A.r * n = pi * nrm θ := by
  have hQ := modulus_Q h7 hρ hg hn hsn hsn2
  rw [unit_line_iff hQ hsn, ← hsn2]
  have h3 := A.s3_sq
  have e : A.s3 / 2 * sc * th4 * (A.s3 / 2 * sc * th4) * (w * w) * sn = 3 / 4 * c2 * th4 ^ 2 * w ^ 2 * sn := by
    rw [← hsc]; grind
  rw [e]
  exact step4_first A hpi h29 per

/-- **Step 4, (30) second line and (31) first line, through their moduli.** `Y` is `θ(τ + ½)` at
`n ≡ 1 (mod 4)`, or the left side of (31) at `n ≡ 3 (mod 4)`; `g' = I(2n) - J(2n)`, which is `J'(n) - 3K'(n)` by
`law31_second`. The factors `(2/q)₃ ∏ ν_p`, and in (31) `i^{(b+1)/2} (-1)^{(v-1)/2}`, are a `ζ` of modulus 1. Then
the line up to such a factor, `Y = ¼ θ₃ g' ζ Q`, holds exactly when `Z₂(n)` (or `Z₃(n)`):
`L(E^{(-2n)}, 1) 12^{1/4} n = π |Y|²`, given (29) at `2n` and `period_minus`. -/
theorem step4_second_moduli (A : Roots R) {Y Q ρ gq : R × R} {L pi th3 n sn g Om : R} (hpi : 0 < pi)
    (h7 : cmul Q Q = cmul ρ gq) (hρ : nrm ρ = 1) (hg : nrm gq = n) (hn : 0 < n) (hsn : 0 < sn) (hsn2 : sn * sn = n)
    (h29 : 16 * L * A.s2 * sn = Om * g ^ 2) (hOm : Om * A.f = pi * th3 ^ 2 * A.s2) :
    (∃ ζ : R × R, nrm ζ = 1 ∧ Y = cmul (ofR (th3 / 4 * g)) (cmul ζ Q)) ↔ L * A.f * n = pi * nrm Y := by
  have hQ := modulus_Q h7 hρ hg hn hsn hsn2
  rw [unit_line_iff hQ hsn, ← hsn2]
  have e : th3 / 4 * (th3 / 4) * (g * g) * sn = 1 / 16 * th3 ^ 2 * g ^ 2 * sn := by grind
  rw [e]
  exact step4_second A hpi h29 hOm

end Moduli

end ThetaLaws.Ternary
