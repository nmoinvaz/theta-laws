import ThetaLaws.Sqrt2.Law168

/-!
# Laws (172) and (173): `proofs/sqrt-2-congruences.md`, "## Laws (172) and (173)"

`𝒟^[M+h] f ≡ ε (𝒟^[M] f + (2M + δ − 1) P 𝒟^[M−1] f) mod p` for `M ≥ 1 − δ`, `h = (p − 1)/2`, with `f = θ₄` or `θ₃`
(`δ = 0`, weight `1/2`, `ε = 2^(−h)`) and `f = η³` (`δ = 1`, weight `3/2`, `ε = 8^(−h)`). Core Lean only.

The setting is that of `ThetaLaws/Eta27.lean`: modular forms are elements of a commutative ring with a derivation
`D = q d/dq`, weights are doubled, `κ = 1 + 2δ`, and `𝒟^[r]` is `DiffRing.dd`, built from any `P`. Working mod `p`
is the hypothesis `2h + 1 = 0`, which `two_h_add_one` derives from `p = 0` in the ring. `Dⁿ f` is `DiffRing.par κ 0 f n`.

## Formalized, by step of the proof

* `step`: Step 2 of the proof, the induction step. With `c_m = 𝒟^[m+1] f + (2m + 1 + δ) P 𝒟^[m] f`, the recursion of
  `𝒟^[m+2+h]` carries `c_m, c_{m+1}` to `c_{m+2}`, at `2h + 1 = 0`.
* `first`: the same at the first step, where the weight of `𝒟^[h]` vanishes at `δ = 0`.
* `base0` and `base1`: Step 1, the base. Fermat's `D^{h+1} f = ε Df` and `D^h f = ε f`, hypotheses on the
  `q`-expansions, become `𝒟^[h+1] f = ε c₀` and `𝒟^[h] f = ε f` through Law168's `par_zero`.
* `shift0` and `shift1`: the congruence for every `M ≥ 1`, at `δ = 0` and `δ = 1`.
* `two_h_add_one`: `p = 0` gives `2h + 1 = 0`.
* `law172_consistent`: the hypotheses hold in `𝔽₃` with the zero derivation, `h = 1`.

## Not formalized

Step 3: `E_{p+1} ≡ E₂` and `E_{p−1} ≡ 1` mod `p`, the passage to polynomials in `x` and `u`, and the division by the
Hasse polynomial; the algebra after them, from `U ≡ V E_{p−1}` to the recursion of (175), is in `Law175.lean`. Step 4: Deuring's
theorem at the CM points. The consequences: Wilson and the factorials.
-/

namespace ThetaLaws.Sqrt2.Law172

open ThetaLaws.Eta27 ThetaLaws.Sqrt2.Law168

section shift

variable {A : DiffRing}

/-- `c_m = 𝒟^[m+1] f + (2m + 1 + δ) P 𝒟^[m] f` -/
def cc (κ δ : Int) (P f : A.R) (m : Nat) : A.R :=
  A.dd κ P f (m + 1) + ((2 * (m : Int) + 1 + δ : Int) : A.R) * P * A.dd κ P f m

/-- the recursion of `𝒟^[n+2]`, with its integer weights cast to the ring -/
theorem dd_rec (κ : Int) (P f : A.R) (n : Nat) :
    A.dd κ P f (n + 2) = A.D (A.dd κ P f (n + 1)) - ((κ : A.R) + 4 * ((n : A.R) + 1)) * P * A.dd κ P f (n + 1) -
      ((n : A.R) + 1) * ((κ : A.R) + 2 * (n : A.R)) * A.Qf P * A.dd κ P f n := by
  simp only [DiffRing.dd, Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_natCast,
    Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_one]
  grind

/-- `dd_succ` with its weights cast to the ring, at `r + 1` -/
theorem D_dd (κ : Int) (P f : A.R) (r : Nat) :
    A.D (A.dd κ P f (r + 1)) = A.dd κ P f (r + 2) + ((κ : A.R) + 4 * ((r : A.R) + 1)) * P * A.dd κ P f (r + 1) +
      ((r : A.R) + 1) * ((κ : A.R) + 2 * (r : A.R)) * A.Qf P * A.dd κ P f r := by
  rw [dd_rec]; grind

theorem D_dd_zero (κ : Int) (P f : A.R) : A.D (A.dd κ P f 0) = A.dd κ P f 1 + (κ : A.R) * P * A.dd κ P f 0 := by
  simp only [DiffRing.dd]; grind

theorem D_cc (κ δ : Int) (P f : A.R) (m : Nat) :
    A.D (cc κ δ P f m) = A.D (A.dd κ P f (m + 1)) + ((2 * (m : Int) + 1 + δ : Int) : A.R) *
      (A.D P * A.dd κ P f m + P * A.D (A.dd κ P f m)) := by
  rw [cc, A.D_add, A.D_mul, A.D_cmul]; grind

/-- **Step 2**, the induction step: at `2h + 1 = 0`, `c` satisfies the recursion of `𝒟^[m+h]` -/
theorem step (δ : Int) (hδ : δ = 0 ∨ δ = 1) (h : Nat) (hh : 2 * (h : A.R) + 1 = 0) (P f : A.R) (m : Nat) :
    A.D (cc (1 + 2 * δ) δ P f (m + 1)) -
        (((1 + 2 * δ : Int) : A.R) + 4 * ((m : A.R) + 1 + (h : A.R) + 1)) * P * cc (1 + 2 * δ) δ P f (m + 1) -
        ((m : A.R) + 1 + (h : A.R) + 1) * (((1 + 2 * δ : Int) : A.R) + 2 * ((m : A.R) + 1 + (h : A.R))) *
          A.Qf P * cc (1 + 2 * δ) δ P f m =
      cc (1 + 2 * δ) δ P f (m + 2) := by
  rw [D_cc, D_dd, D_dd]
  simp only [cc, DiffRing.Qf, Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_natCast,
    Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_one, Lean.Grind.Ring.intCast_one]
  rcases hδ with rfl | rfl
  · simp only [Lean.Grind.Ring.intCast_zero]; grind
  · simp only [Lean.Grind.Ring.intCast_one]; grind

/-- the first step: the weight of `𝒟^[h]` is `(h + 1)(2h + 1) = 0` at `δ = 0`, and `𝒟^[h] = ε f` at `δ = 1` -/
theorem first (δ : Int) (hδ : δ = 0 ∨ δ = 1) (h : Nat) (hh : 2 * (h : A.R) + 1 = 0) (P f : A.R) :
    A.D (cc (1 + 2 * δ) δ P f 0) -
        (((1 + 2 * δ : Int) : A.R) + 4 * ((h : A.R) + 1)) * P * cc (1 + 2 * δ) δ P f 0 -
        ((h : A.R) + 1) * (((1 + 2 * δ : Int) : A.R) + 2 * (h : A.R)) * A.Qf P * A.dd (1 + 2 * δ) P f 0 =
      cc (1 + 2 * δ) δ P f 1 := by
  rw [D_cc, D_dd, D_dd_zero]
  simp only [cc, DiffRing.Qf, Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_mul,
    Lean.Grind.Semiring.natCast_one, Lean.Grind.Ring.intCast_one, Lean.Grind.Semiring.natCast_zero]
  rcases hδ with rfl | rfl
  · simp only [Lean.Grind.Ring.intCast_zero]; grind
  · simp only [Lean.Grind.Ring.intCast_one]; grind

/-- the induction, from `𝒟^[h+1] f = ε c₀` and the weighted `𝒟^[h] f` -/
theorem shift (δ : Int) (hδ : δ = 0 ∨ δ = 1) (h : Nat) (hh : 2 * (h : A.R) + 1 = 0) (P f ε : A.R)
    (hε : A.D ε = 0) (h0 : A.dd (1 + 2 * δ) P f (h + 1) = ε * cc (1 + 2 * δ) δ P f 0)
    (hT : ((h : A.R) + 1) * (((1 + 2 * δ : Int) : A.R) + 2 * (h : A.R)) * A.Qf P * A.dd (1 + 2 * δ) P f h =
      ((h : A.R) + 1) * (((1 + 2 * δ : Int) : A.R) + 2 * (h : A.R)) * A.Qf P * (ε * A.dd (1 + 2 * δ) P f 0)) :
    ∀ m, A.dd (1 + 2 * δ) P f (m + 1 + h) = ε * cc (1 + 2 * δ) δ P f m := by
  have pair : ∀ m, A.dd (1 + 2 * δ) P f (m + 1 + h) = ε * cc (1 + 2 * δ) δ P f m ∧
      A.dd (1 + 2 * δ) P f (m + 2 + h) = ε * cc (1 + 2 * δ) δ P f (m + 1) := by
    intro m
    induction m with
    | zero =>
      have e0 : 0 + 1 + h = h + 1 := by omega
      refine ⟨by rw [e0]; exact h0, ?_⟩
      have e : 0 + 2 + h = h + 2 := by omega
      rw [e, dd_rec, h0, A.D_mul, hε, ← first δ hδ h hh P f]
      rw [hT]; grind
    | succ m ih =>
      refine ⟨by rw [show m + 1 + 1 + h = m + 2 + h by omega]; exact ih.2, ?_⟩
      have e : m + 1 + 2 + h = (m + 1 + h) + 2 := by omega
      rw [e, dd_rec, show m + 1 + h + 1 = m + 2 + h by omega, ih.2, ih.1, A.D_mul, hε, ← step δ hδ h hh P f m]
      simp only [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_one]
      grind
  exact fun m => (pair m).1

/-- **Step 1**, the base at `δ = 0`: Fermat's `D^{h+1} f = ε Df` gives `𝒟^[h+1] f = ε c₀` -/
theorem base0 (h : Nat) (hh : 2 * (h : A.R) + 1 = 0) (P f ε : A.R) (hF : A.par 1 0 f (h + 1) = ε * A.D f) :
    A.dd (1 + 2 * 0) P f (h + 1) = ε * cc (1 + 2 * 0) 0 P f 0 := by
  have hp := par_zero 1 P f (h + 1) (by omega)
  rw [show h + 1 - 1 = h by omega, Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_mul,
    Lean.Grind.Ring.intCast_natCast, Lean.Grind.Ring.intCast_one, Lean.Grind.Ring.intCast_ofNat] at hp
  rw [show (1 + 2 * 0 : Int) = 1 by decide, cc]
  simp only [DiffRing.dd]
  rw [show (2 : A.R) * (h : A.R) = 2 * (h : A.R) from rfl] at hp
  have z : (1 : A.R) + 2 * (h : A.R) = 0 := by grind
  rw [z, hF] at hp
  simp only [Lean.Grind.Ring.intCast_one, Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_mul,
    Lean.Grind.Ring.intCast_zero, Lean.Grind.Semiring.natCast_zero]
  grind

/-- **Step 1**, the base at `δ = 1`: Fermat's `D^h f = ε f` gives `𝒟^[h] f = ε f` -/
theorem base1 (h : Nat) (h1 : 1 ≤ h) (hh : 2 * (h : A.R) + 1 = 0) (P f ε : A.R) (hF : A.par 3 0 f h = ε * f) :
    A.dd (1 + 2 * 1) P f h = ε * A.dd (1 + 2 * 1) P f 0 := by
  have hp := par_zero 3 P f h h1
  rw [show (1 + 2 * 1 : Int) = 3 by decide]
  have hc : (((3 + 2 * ((h - 1 : Nat) : Int)) : Int) : A.R) = 0 := by
    rw [show (3 + 2 * ((h - 1 : Nat) : Int)) = 2 * (h : Int) + 1 by omega, Lean.Grind.Ring.intCast_add,
      Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_natCast, Lean.Grind.Ring.intCast_one,
      Lean.Grind.Ring.intCast_ofNat]
    exact hh
  rw [hc, hF] at hp
  simp only [DiffRing.dd]
  grind

/-- (172) and (173) at `δ = 0`, `f = θ₄` or `θ₃`: `𝒟^[m+1+h] f = ε (𝒟^[m+1] f + (2m + 1) P 𝒟^[m] f)` -/
theorem shift0 (h : Nat) (hh : 2 * (h : A.R) + 1 = 0) (P f ε : A.R) (hε : A.D ε = 0)
    (hF : A.par 1 0 f (h + 1) = ε * A.D f) (m : Nat) :
    A.dd 1 P f (m + 1 + h) = ε * (A.dd 1 P f (m + 1) + ((2 * (m : Int) + 1 : Int) : A.R) * P * A.dd 1 P f m) := by
  have hT : ((h : A.R) + 1) * (((1 + 2 * 0 : Int) : A.R) + 2 * (h : A.R)) * A.Qf P * A.dd (1 + 2 * 0) P f h =
      ((h : A.R) + 1) * (((1 + 2 * 0 : Int) : A.R) + 2 * (h : A.R)) * A.Qf P * (ε * A.dd (1 + 2 * 0) P f 0) := by
    have z : (((1 + 2 * 0 : Int) : A.R) + 2 * (h : A.R)) = 0 := by
      rw [show (1 + 2 * 0 : Int) = 1 by decide, Lean.Grind.Ring.intCast_one]; grind
    rw [z]; grind
  have := shift 0 (Or.inl rfl) h hh P f ε hε (base0 h hh P f ε hF) hT m
  rw [show (1 + 2 * 0 : Int) = 1 by decide, cc, show (2 * (m : Int) + 1 + 0 : Int) = 2 * (m : Int) + 1 by omega]
    at this
  exact this

/-- (172) at `δ = 1`, `f = η³`: `𝒟^[m+1+h] f = ε (𝒟^[m+1] f + (2m + 2) P 𝒟^[m] f)` -/
theorem shift1 (h : Nat) (h1 : 1 ≤ h) (hh : 2 * (h : A.R) + 1 = 0) (P f ε : A.R) (hε : A.D ε = 0)
    (hF : A.par 3 0 f h = ε * f) (m : Nat) :
    A.dd 3 P f (m + 1 + h) = ε * (A.dd 3 P f (m + 1) + ((2 * (m : Int) + 2 : Int) : A.R) * P * A.dd 3 P f m) := by
  have hb := base1 h h1 hh P f ε hF
  have hd : A.dd (1 + 2 * 1) P f h = ε * A.dd (1 + 2 * 1) P f 0 := hb
  have h0 : A.dd (1 + 2 * 1) P f (h + 1) = ε * cc (1 + 2 * 1) 1 P f 0 := by
    have e : (h - 1) + 2 = h + 1 := by omega
    rw [← e, dd_rec, show h - 1 + 1 = h by omega, hd, A.D_mul, hε, D_dd_zero]
    have z : ((h - 1 : Nat) : A.R) + 1 = (h : A.R) := by
      have c : ((h - 1 + 1 : Nat) : A.R) = ((h - 1 : Nat) : A.R) + 1 := by
        rw [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_one]
      rw [show h - 1 + 1 = h by omega] at c
      exact c.symm
    simp only [cc, Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_one,
      Lean.Grind.Semiring.natCast_zero]
    grind
  have := shift 1 (Or.inr rfl) h hh P f ε hε h0 (by rw [hd]) m
  rw [show (1 + 2 * 1 : Int) = 3 by decide, cc, show (2 * (m : Int) + 1 + 1 : Int) = 2 * (m : Int) + 2 by omega]
    at this
  exact this

end shift

/-- mod `p`: `2h + 1 = 0` for `h = (p − 1)/2` in a ring where `p = 0` -/
theorem two_h_add_one {A : DiffRing} (p : Nat) (hp : p % 2 = 1) (hpR : (p : A.R) = 0) :
    2 * (((p - 1) / 2 : Nat) : A.R) + 1 = 0 := by
  have e : p = 2 * ((p - 1) / 2) + 1 := by omega
  have c : ((2 * ((p - 1) / 2) + 1 : Nat) : A.R) = 2 * (((p - 1) / 2 : Nat) : A.R) + 1 := by
    rw [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_mul, Lean.Grind.Semiring.natCast_one]
    grind
  rw [← c, ← e]
  exact hpR

/-- `𝔽₃` with the zero derivation -/
abbrev f3Ring : DiffRing where
  R := Fin 3
  D := fun _ => 0
  D_add := fun _ _ => by grind
  D_mul := fun _ _ => by grind

/-- the hypotheses of `shift0` and `shift1` hold at `p = 3`, `h = 1`, in `𝔽₃` with the zero derivation -/
theorem law172_consistent : ∃ A : DiffRing, ∃ h : Nat, (0 : A.R) ≠ 1 ∧ 1 ≤ h ∧ 2 * (h : A.R) + 1 = 0 ∧
    ∃ f ε : A.R, A.D ε = 0 ∧ A.par 1 0 f (h + 1) = ε * A.D f ∧ A.par 3 0 f h = ε * f := by
  refine ⟨f3Ring, 1, by decide, Nat.le_refl 1, by decide, 1, 0, rfl, by decide, by decide⟩

end ThetaLaws.Sqrt2.Law172
