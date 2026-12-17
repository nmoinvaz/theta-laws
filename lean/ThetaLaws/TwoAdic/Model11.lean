import ThetaLaws.TwoAdic.Laws11

/-!
# The hypotheses of Lemma 11 can hold

`redei7_law_consistent` gives, at each of the 160 cases and each floor `f`, a `Lemma11Setting`, a `Twist`, `lemma3`
and `Cited` together, so `lemma11` and `redei7_law` are not vacuous. The setting has one prime with the case's bits,
where the six Selmer matrices of `schaefer` (`t` the line's `t`, `a` or `a'`, and `iso = 0, 1`) have one kernel
size, 2 or 4, checked by `decide`. The twist has `L ≠ 0`, `v₂|Ш| = 2ρ` and `v₂(V_u) = f + ρ`.
-/

namespace ThetaLaws.TwoAdic

/-- one prime with bits `S`: there is no pair of primes, so reciprocity asks nothing -/
def bits7One (S : List Bool) : Bits7 :=
  { k := 1, e := fun j _ => getK S j, c := fun _ _ => false, recip := by intro i j hi hj hne; omega }

/-- the kernel size of the Selmer matrix at `t` and `iso`, realized with `t` and its own row sums -/
def Case7.selN (c : Case7) (β : Bits7) (t : String) (iso : Nat) : Nat :=
  kerN (selmer7 c.u c.k3odd t c.S iso) (β.real (vec7 t) (selmer7 c.u c.k3odd t c.S iso).s)

/-- the exponent `n ≤ 7` with `2^n = N`, or 0 -/
def exp2 (N : Nat) : Nat := ((List.range 8).find? fun n => 2 ^ n == N).getD 0

/-- the case's dimension at one prime: the exponent of the kernel at `t = a`, `iso = 0` -/
def Case7.selOne (c : Case7) : Nat := exp2 (c.selN (bits7One c.S) "a0" 0)

/-- at one prime the sums are `S`, the dimension is at least 1, and all six kernels have size `2^dim` -/
def Case7.oneOK (c : Case7) : Bool :=
  (bits7One c.S).sums == c.S && decide (1 ≤ c.selOne) &&
    [c.t, "a0", "a1"].all fun t => [0, 1].all fun iso => c.selN (bits7One c.S) t iso == 2 ^ c.selOne

theorem cases7_oneOK : cases7.all Case7.oneOK = true := by decide +kernel

/-- **A setting at every case**: one prime with the case's bits satisfies `split` and `schaefer` -/
def Case7.setting (c : Case7) (hc : c ∈ cases7) : Lemma11Setting :=
  have h := List.all_eq_true.mp cases7_oneOK c hc
  { c := c, hc := hc, β := bits7One c.S,
    hS := by
      simp only [Case7.oneOK, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.1
    sel := fun _ => c.selOne, selDim := 2 * c.selOne, split := by omega,
    schaefer := by
      intro t ht iso hi
      simp only [Case7.oneOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
      have hm : iso ∈ [0, 1] := by
        match iso, hi with
        | 0, _ => simp
        | 1, _ => simp
      exact (h.2 t ht iso hm).symm }

theorem Case7.setting_one (c : Case7) (hc : c ∈ cases7) : 1 ≤ c.selOne := by
  have h := List.all_eq_true.mp cases7_oneOK c hc
  simp only [Case7.oneOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

/-- a twist at `ρ` and floor `f` where the value does not vanish, `v₂|Ш| = 2ρ` and `v₂(V_u) = f + ρ` -/
def twistAt (r : Nat) (f : Int) : Twist := { Lzero := False, v2V := f + r, v2Sha := 2 * r, rho := r }

/-- `Cited` holds at every `ρ` and floor -/
theorem cited_twistAt (r : Nat) (f : Int) : Cited (twistAt r f) f where
  burungaleFlach := fun _ => by simp only [twistAt]; omega
  cassels := fun _ => by simp only [twistAt]; omega
  burungaleTian := fun _ h => h

/-- **The hypotheses of `redei7_law` hold together**: at every case of the 160 and every floor `f` there are a
setting, a twist, `lemma3` and `Cited` -/
theorem redei7_law_consistent (c : Case7) (hc : c ∈ cases7) (f : Int) :
    ∃ (x : Lemma11Setting) (t : Twist), x.c = c ∧ x.selDim = 2 + 2 * t.rho ∧ Cited t f :=
  ⟨c.setting hc, twistAt (c.selOne - 1) f, rfl,
    by have := c.setting_one hc; simp only [Case7.setting, twistAt]; omega, cited_twistAt _ f⟩

end ThetaLaws.TwoAdic
