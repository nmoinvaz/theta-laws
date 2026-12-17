import ThetaLaws.TwoAdic.Laws12

/-!
# The hypotheses of Lemma 12 can hold

`redei3_law_consistent` gives, at each of the 56 cases and each floor `g`, a `Lemma12Setting`, a `Twist`, `lemma3`
and `CitedY` together, so `lemma12` and `redei3_law` are not vacuous. The setting has one prime with the case's bits,
where the Selmer matrix has `4^dim` kernel vectors, `dim ≥ 1`, checked by `decide`. The twist has `L ≠ 0`,
`v₂|Ш| = 2ρ` and `v₂(Y_u) = g + 2ρ`.
-/

namespace ThetaLaws.TwoAdic

/-- one prime with bits `S`: there is no pair of primes, so reciprocity asks nothing -/
def bits3One (S : List F4) : Bits3 :=
  { k := 1, e := fun j _ => getK S j != 0, c := fun _ _ => false, recip := by intro i j hi hj hne; omega }

/-- the exponent `n ≤ 7` with `4^n = N`, or 0 -/
def exp4 (N : Nat) : Nat := ((List.range 8).find? fun n => 4 ^ n == N).getD 0

/-- the kernel size of the Selmer matrix at one prime -/
def Case3.selN (c : Case3) : Nat := kerN c.selmer ((bits3One c.S).real c.selmer.s)

/-- the case's `𝔽₄`-dimension at one prime -/
def Case3.selOne (c : Case3) : Nat := exp4 c.selN

/-- at one prime the sums are `S`, the dimension is at least 1, and the kernel has `4^dim` vectors -/
def Case3.oneOK (c : Case3) : Bool :=
  (bits3One c.S).sums == c.S && decide (1 ≤ c.selOne) && c.selN == 4 ^ c.selOne

theorem cases3_oneOK : cases3.all Case3.oneOK = true := by decide +kernel

/-- **A setting at every case**: one prime with the case's bits satisfies `f4` and `schaefer` -/
def Case3.setting (c : Case3) (hc : c ∈ cases3) : Lemma12Setting :=
  have h := List.all_eq_true.mp cases3_oneOK c hc
  { c := c, hc := hc, β := bits3One c.S,
    hS := by
      simp only [Case3.oneOK, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.1
    selF4 := c.selOne, selDim := 2 * c.selOne, f4 := rfl,
    schaefer := by
      simp only [Case3.oneOK, Bool.and_eq_true, beq_iff_eq] at h
      exact h.2.symm }

theorem Case3.setting_one (c : Case3) (hc : c ∈ cases3) : 1 ≤ c.selOne := by
  have h := List.all_eq_true.mp cases3_oneOK c hc
  simp only [Case3.oneOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

/-- a twist at `ρ` and floor `g` where the value does not vanish, `v₂|Ш| = 2ρ` and `v₂(Y_u) = g + 2ρ` -/
def twistY (r : Nat) (g : Int) : Twist := { Lzero := False, v2V := g + 2 * r, v2Sha := 2 * r, rho := r }

/-- `CitedY` holds at every `ρ` and floor -/
theorem citedY_twistY (r : Nat) (g : Int) : CitedY (twistY r g) g where
  burungaleFlach := fun _ => by simp only [twistY]; omega
  cassels := fun _ => by simp only [twistY]; omega
  burungaleTian := fun _ h => h

/-- **The hypotheses of `redei3_law` hold together**: at every case of the 56 and every floor `g` there are a
setting, a twist, `lemma3` and `CitedY` -/
theorem redei3_law_consistent (c : Case3) (hc : c ∈ cases3) (g : Int) :
    ∃ (x : Lemma12Setting) (t : Twist), x.c = c ∧ x.selDim = 2 + 2 * t.rho ∧ CitedY t g :=
  ⟨c.setting hc, twistY (c.selOne - 1) g, rfl,
    by have := c.setting_one hc; simp only [Case3.setting, twistY]; omega, citedY_twistY _ g⟩

end ThetaLaws.TwoAdic
