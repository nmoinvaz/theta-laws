/-!
# Lemma K: the exact `κ_d` of (56)

`proofs/congruences.md`, Lemma K, and `proofs/congruences/kappa.py`. For the curves `E` of (53) and (55),
`G₂^*(Λ_E) = -Σ_{t ≠ 0} ℘(t)/(2d)` over the kernel of `√-d`, which is the kernel of the unique rational
`d`-isogeny. With `℘ = x + b₂/12`, `Σ_{t ≠ 0} ℘(t)` is twice the sum of the roots of the kernel polynomial `h` plus
`n b₂/12` for each, once at `d = 2`. Then `κ_d = G₂^* G₄/G₆`, with `G₄ = c₄/720` and `G₆ = c₆/30240`.

Lean recomputes `b₂, c₄, c₆` from the models, and `κ_d` exactly in `ℚ`, and compares it with the table of (56).
Entered: the degree `n` and the coefficient of `x^{n-1}` of the monic kernel polynomial, from PARI's `ellisomat`
(`kerpol.py` in the scratch directory, the polynomial `kappa.py` uses).
-/

namespace ThetaLaws.Congruences.Kappa

/-- a curve `[a₁, a₂, a₃, a₄, a₆]` of (53) or (55), with `n = deg h` and `h₁` the coefficient of `x^{n-1}` in the
monic kernel polynomial `h` of its rational `d`-isogeny -/
structure Curve where
  d : Nat
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a6 : Int
  n : Nat
  h1 : Int

namespace Curve

variable (C : Curve)

def b2 : Int := C.a1 * C.a1 + 4 * C.a2
def b4 : Int := 2 * C.a4 + C.a1 * C.a3
def b6 : Int := C.a3 * C.a3 + 4 * C.a6
def c4 : Int := C.b2 * C.b2 - 24 * C.b4
def c6 : Int := -C.b2 * C.b2 * C.b2 + 36 * C.b2 * C.b4 - 216 * C.b6

/-- `Σ_{t ≠ 0} ℘(t)` over the kernel: `Σ x = -h₁` over the roots of `h`, each root twice but at `d = 2` -/
def sumP : Rat :=
  let sp : Rat := (-C.h1 : Rat) + (C.n : Rat) * (C.b2 : Rat) / 12
  if C.d = 2 then sp else 2 * sp

/-- `G₂^* = -Σ ℘/(2d)` -/
def g2s : Rat := -C.sumP / (2 * (C.d : Rat))

def kappa : Rat := C.g2s * ((C.c4 : Rat) / 720) / ((C.c6 : Rat) / 30240)

end Curve

/-- the curves of `kappa.py`, with `n` and `h₁` from `ellisomat` -/
def curves : List Curve :=
  [⟨2, 0, 1, 0, -3, 1, 1, -1⟩, ⟨7, 1, -1, 0, -2, -1, 3, 1⟩, ⟨11, 0, -1, 1, -7, 10, 5, -9⟩,
   ⟨19, 0, 0, 1, -38, 90, 9, -38⟩, ⟨43, 0, 0, 1, -860, 9707, 21, -516⟩,
   ⟨67, 0, 0, 1, -7370, 243528, 33, -2546⟩, ⟨163, 0, 0, 1, -2174420, 1234136692, 81, -118012⟩]

/-- the table of (56) -/
def table : List Rat :=
  [5 / 4, 5 / 6, 16 / 11, 112 / 57, 320 / 129, 16720 / 6231, 38632640 / 12979527]

/-- `c₄` and `c₆` agree with PARI's, as `kappa.py` prints them -/
theorem c4_c6 : curves.map (fun C => (C.c4, C.c6)) =
    [(160, -1792), (105, 1323), (352, -6776), (1824, -77976), (41280, -8387064), (353760, -210408408),
     (104372160, -1066294102104)] := by decide +kernel

/-- **Lemma K, the values.** `κ_d = G₂^* G₄/G₆` is the table of (56) at all seven `d`. -/
theorem kappa_table : curves.map Curve.kappa = table := by decide +kernel

/-- `sgn c₆` is `+1` at `d = 7` and `-1` at the other six, which is `ζ_E²` by Lemma A, the last step of (56) -/
theorem c6_sign : curves.map (fun C => decide (0 < C.c6)) = [false, true, false, false, false, false, false] := by
  decide +kernel

theorem kappa_zip : (curves.zip table).all (fun p => p.1.kappa == p.2) = true := by decide +kernel

/-- **Lemma K.** For each curve `C` with table value `κ`, if `G₂^*` is `-Σ ℘/(2d)` over the kernel
(`zagier_hecke`, Hecke's trick [Zagier, §2.3] applied to `Λ_E ⊂ Λ_E/√-d` in the proof of Lemma K), and `Σ ℘` is
computed from the kernel polynomial (`pari_ellisomat`: `h` is the kernel polynomial of the unique rational
`d`-isogeny, whose roots are the `℘(P_s) - b₂/12`), then `G₂^* G₄/G₆ = κ`.

Weaker than the page: the analytic step and the identification of `h` are hypotheses, and `G₄ = c₄/720`,
`G₆ = c₆/30240` are taken as in `kappa.py`; Lean does the arithmetic. -/
theorem lemmaK (C : Curve) (κ : Rat) (hC : (C, κ) ∈ curves.zip table) (G2s sumP : Rat)
    (pari_ellisomat : sumP = C.sumP) (zagier_hecke : G2s = -sumP / (2 * (C.d : Rat))) :
    G2s * ((C.c4 : Rat) / 720) / ((C.c6 : Rat) / 30240) = κ := by
  subst pari_ellisomat
  subst zagier_hecke
  have h := List.all_eq_true.1 kappa_zip (C, κ) hC
  simp only [beq_iff_eq] at h
  exact h

end ThetaLaws.Congruences.Kappa
