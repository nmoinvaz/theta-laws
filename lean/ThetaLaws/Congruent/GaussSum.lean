import ThetaLaws.Congruent.CharSum

/-!
# Gauss sums in `ℤ[i][ℤ/p]`

For a character `ψ : Ch p`, `gauss ψ = Σ_{x<p} ψ(x) X^x` in the group algebra `GA p ℤ[i]`. Writing `N = Σ_x X^x` and
`D = p - N`, this file proves, from `CharSum.jac_sum` and `CharSum.Ch.sum_zero`:

* `gauss_bar`: `g_ψ g_{ψ̄} = ψ(-1) D`;
* `gauss_sq`: `g_ψ² = J(ψ) g_{ψ²}` with `J(ψ) = Σ_t ψ(t) ψ(1 - t)`, when `Σ ψ² = 0`.

Both are identities of the coefficients at every `z`; no root of unity is needed. See the section `Classical inputs`
of `docs/lean.md`.
-/

namespace ThetaLaws.Congruent.GaussSum

open Lean.Grind ThetaLaws.Congruences ThetaLaws.Congruent.RSum ThetaLaws.Congruent.GroupAlg ThetaLaws.Congruent
  ThetaLaws.Congruent.CharSum GI

variable {p : Nat} [NeZero p]

theorem p_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)

theorem rsum_co {R : Type} [CommRing R] (F : Nat → GA p R) (n z : Nat) :
    (rsum F n).f z = rsum (fun x => (F x).f z) n := by
  induction n with
  | zero => rw [rsum_zero, rsum_zero]; exact GA.zero_co z
  | succ n ih => rw [rsum_succ, rsum_succ, GA.add_co, ih]

/-- `Σ_x ψ(x) X^x` -/
def gauss (ψ : Ch p) : GA p GI := rsum (fun x => GA.mono (ψ.f (x : Nat)) x) p

theorem gauss_co (ψ : Ch p) (z : Nat) : (gauss ψ).f z = ψ.f ((z % p : Nat) : Int) := by
  unfold gauss
  rw [rsum_co]
  rw [rsum_congr (g := fun x => if x = z % p then ψ.f (x : Nat) else 0) (fun x hx => by
    rw [GA.mono_co, Nat.mod_eq_of_lt hx]
    by_cases h : z % p = x
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)])]
  exact rsum_ite_eq (fun x => ψ.f (x : Nat)) (Nat.mod_lt z p_pos)

theorem gauss_co' (ψ : Ch p) (z : Nat) : (gauss ψ).f z = ψ.f (z : Nat) := by
  rw [gauss_co]; apply ψ.per
  simpa using Ch.nat_cong (p := p) z

theorem gauss_congr {ψ₁ ψ₂ : Ch p} (h : ∀ a, ψ₁.f a = ψ₂.f a) : gauss ψ₁ = gauss ψ₂ := by
  apply GA.ext; intro z; rw [gauss_co, gauss_co, h]

theorem mod_unique {x y z : Nat} (hx : x < p) (hy : y < p) :
    (x + y) % p = z % p ↔ y = (z + (p - x)) % p := by
  have hk : (z + (p - x)) % p < p := Nat.mod_lt _ p_pos
  have e1 : (x + (z + (p - x)) % p) % p = z % p := by
    rw [Nat.add_mod_mod, show x + (z + (p - x)) = z + p by omega, Nat.add_mod_right]
  constructor
  · intro h
    refine mod_inj_add (b := x) hy hk ?_
    rw [Nat.add_comm y x, h, ← e1, Nat.add_comm]
  · intro h
    rw [h]; exact e1

theorem gauss_mul_co (ψ₁ ψ₂ : Ch p) (z : Nat) :
    (gauss ψ₁ * gauss ψ₂).f z = rsum (fun x => ψ₁.f (x : Nat) * ψ₂.f ((z : Int) - (x : Nat))) p := by
  rw [GA.mul_co]
  apply rsum_congr; intro x hx
  have h1 : ∀ y, y < p → (if (x + y) % p = z % p then (gauss ψ₁).f x * (gauss ψ₂).f y else 0) =
      if y = (z + (p - x)) % p then (gauss ψ₁).f x * (gauss ψ₂).f y else 0 := by
    intro y hy
    by_cases h : (x + y) % p = z % p
    · rw [ite_eq_left h, ite_eq_left ((mod_unique hx hy).1 h)]
    · have : ¬ y = (z + (p - x)) % p := fun e => h ((mod_unique hx hy).2 e)
      rw [ite_eq_right h, ite_eq_right this]
  rw [rsum_congr h1, rsum_ite_eq (fun y => (gauss ψ₁).f x * (gauss ψ₂).f y) (Nat.mod_lt _ p_pos)]
  rw [gauss_co' ψ₁, gauss_co' ψ₂]
  congr 1
  apply ψ₂.per
  have := Ch.nat_cong (p := p) (z + (p - x))
  obtain ⟨k, hk⟩ := this
  have e : ((z + (p - x) : Nat) : Int) = (z : Int) + (p : Int) - (x : Int) := by omega
  rw [e] at hk
  exact ⟨k + 1, by grind⟩

theorem C_mul_co (c : GI) (a : GA p GI) (z : Nat) : (GA.C c * a).f z = c * a.f z := by
  rw [GA.mul_co]
  have h1 : ∀ x, x < p → rsum (fun y => if (x + y) % p = z % p then (GA.C c : GA p GI).f x * a.f y else 0) p =
      if x = 0 then c * a.f z else 0 := by
    intro x hx
    rw [GA.C_co, Nat.mod_eq_of_lt hx]
    by_cases h0 : x = 0
    · subst h0
      simp only [ite_true]
      rw [rsum_congr (g := fun y => if y = z % p then c * a.f y else 0) (fun y hy => by
        have hy' : y % p = y := Nat.mod_eq_of_lt hy
        by_cases h : y = z % p <;> simp [hy', h])]
      rw [rsum_ite_eq (fun y => c * a.f y) (Nat.mod_lt z p_pos)]
      rw [a.per]
    · simp only [h0, ite_false]
      rw [rsum_congr (g := fun _ => (0 : GI)) (fun y _ => by
        by_cases h : (x + y) % p = z % p <;> simp [h]; grind)]
      exact rsum_const_zero p
  rw [rsum_congr h1]
  exact rsum_single (c * a.f z) p_pos

/-- the all-ones element `Σ_x X^x` -/
def Nel : GA p GI := rsum (fun x => GA.mono 1 x) p

theorem Nel_co (z : Nat) : (Nel : GA p GI).f z = 1 := by
  unfold Nel
  rw [rsum_co]
  rw [rsum_congr (g := fun x => if x = z % p then (1 : GI) else 0) (fun x hx => by
    rw [GA.mono_co, Nat.mod_eq_of_lt hx]
    by_cases h : z % p = x
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)])]
  exact rsum_single 1 (Nat.mod_lt z p_pos)

/-- `D = p - N` -/
def Dd : GA p GI := GA.C (p : GI) - Nel

theorem Dd_co (z : Nat) : (Dd : GA p GI).f z = (if z % p = 0 then (p : GI) else 0) - 1 := by
  unfold Dd
  rw [GA.sub_co, Nel_co, GA.C_co]

omit [NeZero p] in
theorem Ch.f_zero (ψ : Ch p) : ψ.f 0 = 0 := (ψ.zero_iff 0).2 ⟨0, by simp⟩

omit [NeZero p] in
theorem Ch.neg_one (hp : IsPrime p) (ψ : Ch p) : ψ.f (-1) * ψ.f (-1) = 1 ∧ conj (ψ.f (-1)) = ψ.f (-1) := by
  have h1 := ψ.one hp
  have h2 : ψ.f (-1) * ψ.f (-1) = 1 := by rw [← ψ.mul, ← h1]; congr 1
  have hnd : ¬ (p : Int) ∣ -1 := fun h => by
    have := Int.le_of_dvd (by decide) (Int.dvd_neg.1 h); have := hp.two_le; omega
  have h3 := ψ.unit (-1) hnd
  refine ⟨h2, ?_⟩
  generalize ψ.f (-1) = a at *
  generalize conj a = c at *
  grind

omit [NeZero p] in
theorem sum_unit (hp : IsPrime p) (ψ : Ch p) :
    rsum (fun x => ψ.f (x : Nat) * conj (ψ.f (x : Nat))) p = (p : GI) - 1 := by
  have h : ∀ x, x < p → ψ.f (x : Nat) * conj (ψ.f (x : Nat)) = if x = 0 then 0 else 1 := by
    intro x hx
    by_cases h0 : x = 0
    · subst h0; rw [ite_eq_left rfl]; show ψ.f 0 * conj (ψ.f 0) = 0
      rw [Ch.f_zero]; rfl
    · rw [ite_eq_right h0]
      apply ψ.unit
      intro hd
      have := Int.le_of_dvd (by omega) hd
      omega
  rw [rsum_congr h]
  have key : ∀ n, rsum (fun x => if x = 0 then (0 : GI) else 1) (n + 1) = (n : GI) := by
    intro n
    induction n with
    | zero => simp [rsum_succ, rsum_zero]; rfl
    | succ n ih =>
      rw [rsum_succ, ih]
      apply ext' <;> simp
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  rw [hq, key]
  apply ext' <;> simp

omit [NeZero p] in
/-- `f(a)` for a unit `a` and the conjugate -/
theorem ch_unit_mul (_hp : IsPrime p) (ψ : Ch p) {a : Nat} (ha : ¬ p ∣ a) :
    ψ.f (a : Nat) * conj (ψ.f (a : Nat)) = 1 :=
  ψ.unit _ (fun h => ha (Int.natCast_dvd_natCast.1 h))

omit [NeZero p] in
theorem reindex_cong {z a x : Nat} (hz : a = z % p) :
    (p : Int) ∣ (z : Int) - (((a * x) % p : Nat) : Int) - (a : Int) * ((1 : Int) - (x : Nat)) := by
  have h1 := Ch.nat_cong (p := p) (a * x)
  have h2 := Ch.nat_cong (p := p) z
  rw [← hz] at h2
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  push_cast at hk hl
  exact ⟨-(k + l), by grind⟩

theorem gauss_bar (hp : IsPrime p) (h3 : 3 ≤ p) (ψ : Ch p) (hS : rsum (fun x => ψ.f (x : Nat)) p = 0) :
    gauss ψ * gauss ψ.bar = GA.C (ψ.f (-1)) * Dd := by
  apply GA.ext; intro z
  rw [gauss_mul_co, C_mul_co, Dd_co]
  obtain ⟨hn1, hn2⟩ := Ch.neg_one hp ψ
  by_cases hz : z % p = 0
  · simp only [hz, ite_true]
    have hpz : (p : Int) ∣ (z : Int) := Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero hz)
    have h1 : ∀ x, x < p → ψ.f (x : Nat) * ψ.bar.f ((z : Int) - (x : Nat)) =
        conj (ψ.f (-1)) * (ψ.f (x : Nat) * conj (ψ.f (x : Nat))) := by
      intro x _
      show ψ.f (x : Nat) * conj (ψ.f ((z : Int) - (x : Nat))) = _
      have : ψ.f ((z : Int) - (x : Nat)) = ψ.f (-1) * ψ.f (x : Nat) := by
        rw [← ψ.mul]; apply ψ.per
        obtain ⟨k, hk⟩ := hpz
        exact ⟨k, by grind⟩
      rw [this, conj_mul']
      grind
    rw [rsum_congr h1, rsum_mul_left, sum_unit hp, hn2]
  · simp only [hz, ite_false]
    have hap : ¬ p ∣ z % p := fun h => hz (Nat.eq_zero_of_dvd_of_lt h (Nat.mod_lt _ p_pos))
    have hperm := rsum_mul_perm hp hap (fun y => ψ.f (y : Nat) * conj (ψ.f ((z : Int) - (y : Nat))))
    have h1 : ∀ x, x < p → ψ.f ((((z % p) * x) % p : Nat) : Int) * conj (ψ.f ((z : Int) - ((((z % p) * x) % p : Nat) : Int))) =
        ψ.f (x : Nat) * conj (ψ.f ((1 : Int) - (x : Nat))) := by
      intro x _
      have e1 : ψ.f ((((z % p) * x) % p : Nat) : Int) = ψ.f ((z % p : Nat) : Int) * ψ.f (x : Nat) := by
        rw [← ψ.mul]; apply ψ.per
        have := Ch.nat_cong (p := p) ((z % p) * x)
        simpa using this
      have e2 : ψ.f ((z : Int) - ((((z % p) * x) % p : Nat) : Int)) =
          ψ.f ((z % p : Nat) : Int) * ψ.f ((1 : Int) - (x : Nat)) := by
        rw [← ψ.mul]; apply ψ.per
        exact reindex_cong rfl
      rw [e1, e2, conj_mul']
      have hu := ch_unit_mul hp ψ hap
      generalize ψ.f ((z % p : Nat) : Int) = A at *
      generalize conj A = Ac at *
      generalize ψ.f (x : Nat) = B
      generalize conj (ψ.f ((1 : Int) - (x : Nat))) = C
      grind
    rw [rsum_congr h1] at hperm
    show rsum (fun x => ψ.f (x : Nat) * conj (ψ.f ((z : Int) - (x : Nat)))) p = _
    rw [← hperm, Ch.jac_sum hp h3 ψ hS]
    grind

/-- the square of a character -/
def _root_.ThetaLaws.Congruent.CharSum.Ch.sq (ψ : Ch p) : Ch p where
  f a := ψ.f a * ψ.f a
  mul a b := by rw [ψ.mul]; grind
  per a b h := by rw [ψ.per a b h]
  zero_iff a := by
    rw [← ψ.zero_iff]
    constructor
    · intro h; rcases GI.eq_zero_of_mul h with h | h <;> exact h
    · intro h; rw [h]; grind
  unit a h := by
    have := ψ.unit a h
    rw [conj_mul']
    generalize ψ.f a = A at *
    generalize conj A = Ac at *
    grind

/-- `J(ψ) = Σ_t ψ(t) ψ(1 - t)` -/
def jacobiSum (ψ : Ch p) : GI := rsum (fun t => ψ.f (t : Nat) * ψ.f ((1 : Int) - (t : Nat))) p

theorem gauss_sq (hp : IsPrime p) (ψ : Ch p) (hS2 : rsum (fun x => ψ.f (x : Nat) * ψ.f (x : Nat)) p = 0) :
    gauss ψ * gauss ψ = GA.C (jacobiSum ψ) * gauss ψ.sq := by
  apply GA.ext; intro z
  rw [gauss_mul_co, C_mul_co, gauss_co']
  show _ = jacobiSum ψ * (ψ.f (z : Nat) * ψ.f (z : Nat))
  by_cases hz : z % p = 0
  · have hpz : (p : Int) ∣ (z : Int) := Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero hz)
    have h0 : ψ.f (z : Nat) = 0 := (ψ.zero_iff _).2 hpz
    rw [h0]
    have h1 : ∀ x, x < p → ψ.f (x : Nat) * ψ.f ((z : Int) - (x : Nat)) = ψ.f (-1) * (ψ.f (x : Nat) * ψ.f (x : Nat)) := by
      intro x _
      have : ψ.f ((z : Int) - (x : Nat)) = ψ.f (-1) * ψ.f (x : Nat) := by
        rw [← ψ.mul]; apply ψ.per
        obtain ⟨k, hk⟩ := hpz
        exact ⟨k, by grind⟩
      rw [this]; grind
    rw [rsum_congr h1, rsum_mul_left, hS2]
    grind
  · have hap : ¬ p ∣ z % p := fun h => hz (Nat.eq_zero_of_dvd_of_lt h (Nat.mod_lt _ p_pos))
    have hperm := rsum_mul_perm hp hap (fun y => ψ.f (y : Nat) * ψ.f ((z : Int) - (y : Nat)))
    have hzf : ψ.f (z : Nat) = ψ.f ((z % p : Nat) : Int) := by
      apply ψ.per
      obtain ⟨k, hk⟩ := Ch.nat_cong (p := p) z
      exact ⟨-k, by grind⟩
    have h1 : ∀ x, x < p → ψ.f ((((z % p) * x) % p : Nat) : Int) * ψ.f ((z : Int) - ((((z % p) * x) % p : Nat) : Int)) =
        (ψ.f ((z % p : Nat) : Int) * ψ.f ((z % p : Nat) : Int)) * (ψ.f (x : Nat) * ψ.f ((1 : Int) - (x : Nat))) := by
      intro x _
      have e1 : ψ.f ((((z % p) * x) % p : Nat) : Int) = ψ.f ((z % p : Nat) : Int) * ψ.f (x : Nat) := by
        rw [← ψ.mul]; apply ψ.per
        have := Ch.nat_cong (p := p) ((z % p) * x)
        simpa using this
      have e2 : ψ.f ((z : Int) - ((((z % p) * x) % p : Nat) : Int)) =
          ψ.f ((z % p : Nat) : Int) * ψ.f ((1 : Int) - (x : Nat)) := by
        rw [← ψ.mul]; apply ψ.per
        exact reindex_cong rfl
      rw [e1, e2]; grind
    rw [rsum_congr h1] at hperm
    rw [rsum_mul_left] at hperm
    show rsum (fun x => ψ.f (x : Nat) * ψ.f ((z : Int) - (x : Nat))) p = _
    rw [← hperm, hzf]
    unfold jacobiSum
    grind

end ThetaLaws.Congruent.GaussSum

#print axioms ThetaLaws.Congruent.GaussSum.p_pos
#print axioms ThetaLaws.Congruent.GaussSum.rsum_co
#print axioms ThetaLaws.Congruent.GaussSum.gauss
#print axioms ThetaLaws.Congruent.GaussSum.gauss_co
#print axioms ThetaLaws.Congruent.GaussSum.gauss_co'
#print axioms ThetaLaws.Congruent.GaussSum.gauss_congr
#print axioms ThetaLaws.Congruent.GaussSum.mod_unique
#print axioms ThetaLaws.Congruent.GaussSum.gauss_mul_co
#print axioms ThetaLaws.Congruent.GaussSum.C_mul_co
#print axioms ThetaLaws.Congruent.GaussSum.Nel
#print axioms ThetaLaws.Congruent.GaussSum.Nel_co
#print axioms ThetaLaws.Congruent.GaussSum.Dd
#print axioms ThetaLaws.Congruent.GaussSum.Dd_co
#print axioms ThetaLaws.Congruent.GaussSum.Ch.f_zero
#print axioms ThetaLaws.Congruent.GaussSum.Ch.neg_one
#print axioms ThetaLaws.Congruent.GaussSum.sum_unit
#print axioms ThetaLaws.Congruent.GaussSum.ch_unit_mul
#print axioms ThetaLaws.Congruent.GaussSum.reindex_cong
#print axioms ThetaLaws.Congruent.GaussSum.gauss_bar
#print axioms ThetaLaws.Congruent.CharSum.Ch.sq
#print axioms ThetaLaws.Congruent.GaussSum.jacobiSum
#print axioms ThetaLaws.Congruent.GaussSum.gauss_sq
