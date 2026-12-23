import ThetaLaws.Congruent.GaussSum
import ThetaLaws.Congruent.QSymModel

/-!
# The quartic Gauss sum and `J² ≡ χ(-3) (mod 3)`

For a prime `p ≡ 1 (mod 4)` and `π = c + di` of norm `p`, `chiCh S : Ch p` is the quartic symbol `α ↦ (a/π)₄` of
`QSymModel.lean` on rational integers. With `g = Σ_x χ(x) X^x` in `GA p ℤ[i]` and `J = Σ_t χ(t) χ(1 - t)`:

* `jac_norm`: `J · conj J = p`, from `g g̅ = χ(-1) D` and `g² = J g_ρ` (`GaussSum`);
* `frob3`: `g³ = χ(3) g̅ + 3 r`, as `(Σ u_x)³ ≡ Σ u_x³ (mod 3)` and `χ³ = χ̄`;
* `J_sq_mod3`: `J² - χ(3) χ(-1) ∈ 3 ℤ[i]`, from the coefficient of `X` in `g⁴ = g g³ = g² g²`.
-/

namespace ThetaLaws.Congruent.QuarticGauss

open Lean.Grind ThetaLaws.Congruences ThetaLaws.Congruent.RSum ThetaLaws.Congruent.GroupAlg ThetaLaws.Congruent
  ThetaLaws.Congruent.CharSum ThetaLaws.Congruent.GaussSum ThetaLaws.Congruent.QModel GI

theorem ofInt_mul' (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  apply ext' <;> simp [ofInt]

variable (S : QModel.Setting)

theorem chi_congr {α β : GI} (h : S.P ∣ S.phi α - S.phi β) : S.chi α = S.chi β := by
  have hP : ∀ α β : GI, S.P ∣ S.phi α - S.phi β → S.P ∣ S.phi α → S.P ∣ S.phi β := by
    intro α β h hα
    have := Int.dvd_sub hα h
    rwa [show S.phi α - (S.phi α - S.phi β) = S.phi β by omega] at this
  by_cases hα : S.P ∣ S.phi α
  · rw [chi_zero S hα, chi_zero S (hP α β h hα)]
  · have hβ : ¬ S.P ∣ S.phi β := fun hb => hα (by
      have := Int.dvd_add h hb
      rwa [show S.phi α - S.phi β + S.phi β = S.phi α by omega] at this)
    obtain ⟨n1, s1⟩ := chi_spec S hα
    obtain ⟨n2, s2⟩ := chi_spec S hβ
    apply unit_inj S n1 n2
    have t := dsp h S.m
    have := dst s1 (dst t (dss s2))
    exact this

/-- the quartic symbol as a character mod `p` -/
def chiCh : Ch S.p where
  f a := S.chi (ofInt a)
  mul a b := by rw [ofInt_mul']; exact chi_mul S _ _
  per a b h := chi_congr S (by rw [phi_ofInt, phi_ofInt]; exact h)
  zero_iff a := by
    constructor
    · intro h
      refine Classical.byContradiction fun hn => ?_
      have hn' : ¬ S.P ∣ S.phi (ofInt a) := by rw [phi_ofInt]; exact hn
      have := (chi_spec S hn').1
      rw [h] at this
      exact absurd this (by decide)
    · intro h
      have : S.P ∣ S.phi (ofInt a) := by rw [phi_ofInt]; exact h
      exact chi_zero S this
  unit a h := by
    have hn' : ¬ S.P ∣ S.phi (ofInt a) := by rw [phi_ofInt]; exact h
    have := (chi_spec S hn').1
    rw [GI.mul_conj, this]; rfl

theorem p_odd : S.p % 2 = 1 := by have := S.mod4; omega

theorem chi_sq (a : Int) : (chiCh S).f a * (chiCh S).f a = ofInt (jac a S.p) := chi_rat S a

theorem conj_sq_real (a : Int) : conj ((chiCh S).f a * (chiCh S).f a) = (chiCh S).f a * (chiCh S).f a := by
  rw [chi_sq]; exact conj_ofInt _

theorem exists_nonres : ∃ a : Nat, 1 ≤ a ∧ a < S.p ∧ (chiCh S).f (a : Nat) * (chiCh S).f (a : Nat) = ofInt (-1) := by
  obtain ⟨a, h1, h2, h3⟩ := exists_nonresidue S.prime (p_odd S)
  refine ⟨a, h1, h2, ?_⟩
  rw [chi_sq, jac_prime S.prime, h3]

theorem not_dvd_a {a : Nat} (h1 : 1 ≤ a) (h2 : a < S.p) : ¬ S.p ∣ a := fun h => by
  have := Nat.le_of_dvd (by omega) h; omega

theorem sumχ : rsum (fun x => (chiCh S).f (x : Nat)) S.p = 0 := by
  obtain ⟨a, h1, h2, h3⟩ := exists_nonres S
  apply Ch.sum_zero S.prime (chiCh S) (not_dvd_a S h1 h2)
  intro h
  rw [h] at h3
  exact absurd h3 (by decide)

theorem sumχ2 : rsum (fun x => (chiCh S).sq.f (x : Nat)) S.p = 0 := by
  obtain ⟨a, h1, h2, h3⟩ := exists_nonres S
  apply Ch.sum_zero S.prime (chiCh S).sq (not_dvd_a S h1 h2)
  intro h
  have : (chiCh S).f (a : Nat) * (chiCh S).f (a : Nat) = 1 := h
  rw [h3] at this
  exact absurd this (by decide)

theorem conj_rsum (F : Nat → GI) (n : Nat) : conj (rsum F n) = rsum (fun x => conj (F x)) n := by
  induction n with
  | zero => rw [rsum_zero, rsum_zero]; rfl
  | succ n ih => rw [rsum_succ, rsum_succ, conj_add', ih]

theorem sumχb : rsum (fun x => (chiCh S).bar.f (x : Nat)) S.p = 0 := by
  have := congrArg conj (sumχ S)
  rw [conj_rsum] at this
  exact this.trans rfl

theorem sumχb2 : rsum (fun x => (chiCh S).bar.sq.f (x : Nat) ) S.p = 0 := by
  have := congrArg conj (sumχ2 S)
  rw [conj_rsum] at this
  rw [rsum_congr (g := fun x => conj ((chiCh S).sq.f (x : Nat))) (fun x _ => by
    show conj ((chiCh S).f (x : Nat)) * conj ((chiCh S).f (x : Nat)) = conj ((chiCh S).f (x : Nat) * (chiCh S).f (x : Nat))
    rw [conj_mul'])]
  exact this.trans rfl

instance instNeZeroS (S : QModel.Setting) : NeZero S.p := ⟨by have := p_ge S; omega⟩

theorem C_mul_C {p : Nat} [NeZero p] (a b : GI) : (GA.C a : GA p GI) * GA.C b = GA.C (a * b) := by
  apply GA.ext; intro z
  rw [C_mul_co, GA.C_co, GA.C_co]
  by_cases h : z % p = 0 <;> simp [h] <;> grind

theorem C_one {p : Nat} [NeZero p] : (GA.C (1 : GI) : GA p GI) = 1 := by
  apply GA.ext; intro z
  rw [GA.C_co, GA.one_co]

theorem rsum_const_one (n : Nat) : rsum (fun _ => (1 : GI)) n = (n : GI) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rsum_succ, ih]; apply ext' <;> simp

theorem Nel_mul {p : Nat} [NeZero p] : (Nel : GA p GI) * Nel = GA.C (p : GI) * Nel := by
  apply GA.ext; intro z
  rw [C_mul_co, Nel_co, GA.mul_co]
  have h1 : ∀ x, x < p → rsum (fun y => if (x + y) % p = z % p then (Nel : GA p GI).f x * (Nel : GA p GI).f y else 0) p = 1 := by
    intro x hx
    rw [rsum_congr (g := fun y => if y = (z + (p - x)) % p then (1 : GI) else 0) (fun y hy => by
      rw [Nel_co, Nel_co]
      by_cases h : (x + y) % p = z % p
      · rw [ite_eq_left h, ite_eq_left ((mod_unique hx hy).1 h)]; grind
      · rw [ite_eq_right h, ite_eq_right (fun e => h ((mod_unique hx hy).2 e))])]
    exact rsum_single 1 (Nat.mod_lt _ p_pos)
  rw [rsum_congr h1, rsum_const_one]
  grind

theorem Dd_sq {p : Nat} [NeZero p] : (Dd : GA p GI) * Dd = GA.C (p : GI) * Dd := by
  have h := Nel_mul (p := p)
  unfold Dd
  grind

theorem sq_real_congr (a : Int) : (chiCh S).bar.sq.f a = (chiCh S).sq.f a := by
  show conj ((chiCh S).f a) * conj ((chiCh S).f a) = (chiCh S).f a * (chiCh S).f a
  rw [← conj_mul']; exact conj_sq_real S a

theorem barsq_real_congr (a : Int) : (chiCh S).sq.bar.f a = (chiCh S).sq.f a := by
  show conj ((chiCh S).f a * (chiCh S).f a) = (chiCh S).f a * (chiCh S).f a
  exact conj_sq_real S a

/-- the Jacobi sum of `χ` -/
def Jx : GI := jacobiSum (chiCh S)

theorem jacobi_bar : jacobiSum (chiCh S).bar = conj (Jx S) := by
  unfold Jx jacobiSum
  rw [conj_rsum]
  apply rsum_congr; intro t _
  show conj ((chiCh S).f (t : Nat)) * conj ((chiCh S).f ((1 : Int) - (t : Nat))) = conj _
  rw [conj_mul']

theorem R1 (h3 : 3 ≤ S.p) : gauss (chiCh S) * gauss (chiCh S).bar = GA.C ((chiCh S).f (-1)) * Dd :=
  gauss_bar S.prime h3 (chiCh S) (sumχ S)

theorem R2 : gauss (chiCh S) * gauss (chiCh S) = GA.C (Jx S) * gauss (chiCh S).sq :=
  gauss_sq S.prime (chiCh S) (sumχ2 S)

theorem R3 : gauss (chiCh S).bar * gauss (chiCh S).bar = GA.C (conj (Jx S)) * gauss (chiCh S).sq := by
  rw [gauss_sq S.prime (chiCh S).bar (sumχb2 S) |>.trans (by rw [jacobi_bar, gauss_congr (sq_real_congr S)])]

theorem R4 (h3 : 3 ≤ S.p) : gauss (chiCh S).sq * gauss (chiCh S).sq = Dd := by
  have h := gauss_bar S.prime h3 (chiCh S).sq (sumχ2 S)
  rw [gauss_congr (barsq_real_congr S)] at h
  rw [h]
  obtain ⟨h1, _⟩ := Ch.neg_one S.prime (chiCh S)
  have : (chiCh S).sq.f (-1) = 1 := h1
  rw [this, C_one]
  apply GA.ext; intro z
  grind

theorem jac_norm (h3 : 3 ≤ S.p) : Jx S * conj (Jx S) = (S.p : GI) := by
  have e1 : (gauss (chiCh S) * gauss (chiCh S).bar) * (gauss (chiCh S) * gauss (chiCh S).bar) =
      (gauss (chiCh S) * gauss (chiCh S)) * (gauss (chiCh S).bar * gauss (chiCh S).bar) := by grind
  rw [R1 S h3, R2 S, R3 S] at e1
  have e2 : (GA.C ((chiCh S).f (-1)) * (Dd : GA S.p GI)) * (GA.C ((chiCh S).f (-1)) * Dd) =
      (GA.C ((chiCh S).f (-1)) * GA.C ((chiCh S).f (-1))) * (Dd * Dd) := by grind
  have e3 : (GA.C (Jx S) * gauss (chiCh S).sq) * (GA.C (conj (Jx S)) * gauss (chiCh S).sq) =
      (GA.C (Jx S) * GA.C (conj (Jx S))) * (gauss (chiCh S).sq * gauss (chiCh S).sq) := by grind
  obtain ⟨hA, _⟩ := Ch.neg_one S.prime (chiCh S)
  rw [e2, e3, R4 S h3, Dd_sq, C_mul_C, C_mul_C, hA, C_one, Semiring.one_mul] at e1
  have h := congrArg (fun A : GA S.p GI => A.f 1) e1
  rw [C_mul_co, C_mul_co, Dd_co] at h
  rw [Nat.mod_eq_of_lt (by omega : 1 < S.p)] at h
  simp only [show (1 : Nat) ≠ 0 by decide, ite_false] at h
  grind

theorem frob3 {R : Type} [CommRing R] (F : Nat → R) (n : Nat) :
    ∃ r : R, (rsum F n) ^ 3 = rsum (fun x => F x ^ 3) n + 3 * r := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [rsum_zero, rsum_zero]
    simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r + rsum F n ^ 2 * F n + rsum F n * F n ^ 2, ?_⟩
    rw [rsum_succ, rsum_succ]
    generalize rsum F n = A at *
    generalize rsum (fun x => F x ^ 3) n = T at *
    generalize F n = f at *
    simp only [Semiring.pow_succ, Semiring.pow_zero] at hr ⊢
    grind

theorem mono_mul {p : Nat} [NeZero p] (c d : GI) (k l : Nat) :
    (GA.mono c k : GA p GI) * GA.mono d l = GA.mono (c * d) (k + l) := by
  apply GA.ext; intro z
  rw [GA.mul_co, GA.mono_co]
  have h1 : ∀ x, x < p → rsum (fun y => if (x + y) % p = z % p then (GA.mono c k : GA p GI).f x * (GA.mono d l : GA p GI).f y else 0) p =
      if x = k % p ∧ (x + l % p) % p = z % p then c * d else 0 := by
    intro x hx
    rw [rsum_congr (g := fun y => if y = l % p ∧ (x + y) % p = z % p then (GA.mono c k : GA p GI).f x * d else 0)
      (fun y hy => by
        rw [GA.mono_co d l y, Nat.mod_eq_of_lt hy]
        by_cases h1 : y = l % p <;> by_cases h2 : (x + y) % p = z % p <;> simp [h1, h2] <;> grind)]
    rw [GA.rsum_ite_collapse (fun _ => (GA.mono c k : GA p GI).f x * d) (fun y => (x + y) % p = z % p) (Nat.mod_lt _ p_pos)]
    rw [GA.mono_co, Nat.mod_eq_of_lt hx]
    by_cases h1 : x = k % p <;> by_cases h2 : (x + l % p) % p = z % p <;> simp [h1, h2] <;> grind
  rw [rsum_congr h1]
  rw [GA.rsum_ite_collapse (fun _ => c * d) (fun x => (x + l % p) % p = z % p) (Nat.mod_lt _ p_pos)]
  have : (k % p + l % p) % p = (k + l) % p := by rw [Nat.mod_add_mod, Nat.add_mod_mod]
  rw [this]
  by_cases h : (k + l) % p = z % p
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)]

theorem cube_conj (a : Int) : (chiCh S).f a * (chiCh S).f a * (chiCh S).f a = conj ((chiCh S).f a) := by
  by_cases hd : (S.p : Int) ∣ a
  · have h0 : (chiCh S).f a = 0 := ((chiCh S).zero_iff a).2 hd
    rw [h0]; rfl
  · have hu := (chiCh S).unit a hd
    have hsq := chi_sq S a
    have hs : jac a S.p = 1 ∨ jac a S.p = -1 := by
      rw [jac_prime S.prime]; exact leg_sq_cases hd
    have h4 : ((chiCh S).f a * (chiCh S).f a) * ((chiCh S).f a * (chiCh S).f a) = 1 := by
      rw [hsq]; rcases hs with h | h <;> rw [h] <;> decide
    generalize (chiCh S).f a = u at *
    generalize conj u = c at *
    grind

theorem mono_mod {p : Nat} [NeZero p] (c : GI) (k : Nat) : (GA.mono c (k % p) : GA p GI) = GA.mono c k := by
  apply GA.ext; intro z
  rw [GA.mono_co, GA.mono_co, Nat.mod_mod]

theorem mono_pow3 {p : Nat} [NeZero p] (c : GI) (k : Nat) :
    (GA.mono c k : GA p GI) ^ 3 = GA.mono (c * c * c) (k + k + k) := by
  have : (GA.mono c k : GA p GI) ^ 3 = GA.mono c k * GA.mono c k * GA.mono c k := by
    simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
  rw [this, mono_mul, mono_mul]

theorem three_not_dvd (h5 : 5 ≤ S.p) : ¬ S.p ∣ 3 := fun h => by
  have := Nat.le_of_dvd (by omega) h; omega

theorem C_mul_mono {p : Nat} [NeZero p] (c d : GI) (k : Nat) :
    (GA.C c : GA p GI) * GA.mono d k = GA.mono (c * d) k := by
  apply GA.ext; intro z
  rw [C_mul_co, GA.mono_co, GA.mono_co]
  by_cases h : z % p = k % p <;> simp [h] <;> grind

theorem g_cube (h5 : 5 ≤ S.p) : ∃ r : GA S.p GI, gauss (chiCh S) ^ 3 =
    GA.C ((chiCh S).f 3) * gauss (chiCh S).bar + 3 * r := by
  obtain ⟨r, hr⟩ := frob3 (fun x => (GA.mono ((chiCh S).f (x : Nat)) x : GA S.p GI)) S.p
  refine ⟨r, ?_⟩
  unfold gauss
  rw [hr]
  congr 1
  let G : Nat → GA S.p GI := fun y => GA.mono ((chiCh S).f 3 * conj ((chiCh S).f (y : Nat))) y
  have hperm := rsum_mul_perm S.prime (a := 3) (three_not_dvd S h5) G
  have hpoint : ∀ x, x < S.p → (GA.mono ((chiCh S).f (x : Nat)) x : GA S.p GI) ^ 3 = G ((3 * x) % S.p) := by
    intro x _
    have e1 : (chiCh S).f ((((3 * x) % S.p : Nat)) : Int) = (chiCh S).f 3 * (chiCh S).f (x : Nat) := by
      rw [← (chiCh S).mul]; apply (chiCh S).per
      have := Ch.nat_cong (p := S.p) (3 * x)
      simpa using this
    have hu := (chiCh S).unit 3 (fun h => three_not_dvd S h5 (Int.natCast_dvd_natCast.1 h))
    show _ = GA.mono ((chiCh S).f 3 * conj ((chiCh S).f (((3 * x) % S.p : Nat) : Int))) ((3 * x) % S.p)
    rw [mono_pow3, cube_conj, e1, conj_mul', mono_mod]
    have e2 : x + x + x = 3 * x := by omega
    rw [e2]
    have : (chiCh S).f 3 * (conj ((chiCh S).f 3) * conj ((chiCh S).f (x : Nat))) = conj ((chiCh S).f (x : Nat)) := by
      generalize (chiCh S).f 3 = A at *
      generalize conj A = Ac at *
      generalize conj ((chiCh S).f (x : Nat)) = B
      grind
    rw [this]
  rw [rsum_congr hpoint, hperm]
  rw [← rsum_mul_left]
  apply rsum_congr; intro y _
  exact (C_mul_mono _ _ _).symm

theorem three_mul_co {p : Nat} [NeZero p] (a : GA p GI) (z : Nat) : ((3 : GA p GI) * a).f z = 3 * a.f z := by
  have : (3 : GA p GI) = GA.C ((3 : Nat) : GI) := rfl
  rw [this, C_mul_co]; rfl

/-- **`J² ≡ χ(3) χ(-1) = χ(-3) (mod 3)`** -/
theorem J_sq_mod3 (h5 : 5 ≤ S.p) : ∃ w : GI, Jx S * Jx S - (chiCh S).f 3 * (chiCh S).f (-1) = 3 * w := by
  have h3 : 3 ≤ S.p := by omega
  obtain ⟨r, hr⟩ := g_cube S h5
  have e1 : gauss (chiCh S) * gauss (chiCh S) ^ 3 = (gauss (chiCh S) * gauss (chiCh S)) * (gauss (chiCh S) * gauss (chiCh S)) := by
    simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
  have e2 : gauss (chiCh S) * gauss (chiCh S) ^ 3 =
      GA.C ((chiCh S).f 3) * (gauss (chiCh S) * gauss (chiCh S).bar) + 3 * (gauss (chiCh S) * r) := by
    rw [hr]; grind
  rw [R1 S h3] at e2
  have e3 : (gauss (chiCh S) * gauss (chiCh S)) * (gauss (chiCh S) * gauss (chiCh S)) =
      GA.C (Jx S * Jx S) * Dd := by
    rw [R2 S]
    have : (GA.C (Jx S) * gauss (chiCh S).sq) * (GA.C (Jx S) * gauss (chiCh S).sq) =
        (GA.C (Jx S) * GA.C (Jx S)) * (gauss (chiCh S).sq * gauss (chiCh S).sq) := by grind
    rw [this, R4 S h3, C_mul_C]
  have e4 : GA.C (Jx S * Jx S) * (Dd : GA S.p GI) =
      GA.C ((chiCh S).f 3) * (GA.C ((chiCh S).f (-1)) * Dd) + 3 * (gauss (chiCh S) * r) := by
    rw [← e3, ← e1, e2]
  have h : (GA.C (Jx S * Jx S) * (Dd : GA S.p GI)).f 1 =
      (GA.C ((chiCh S).f 3) * (GA.C ((chiCh S).f (-1)) * Dd) + 3 * (gauss (chiCh S) * r)).f 1 := by rw [e4]
  have h1 : 1 % S.p = 1 := Nat.mod_eq_of_lt (by omega)
  simp only [GA.add_co, C_mul_co, three_mul_co, Dd_co, h1] at h
  simp only [show (1 : Nat) ≠ 0 by decide, ite_false] at h
  refine ⟨-((gauss (chiCh S) * r).f 1), ?_⟩
  grind

theorem frob2 {R : Type} [CommRing R] (F : Nat → R) (n : Nat) :
    ∃ r : R, (rsum F n) ^ 2 = rsum (fun x => F x ^ 2) n + 2 * r := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [rsum_zero, rsum_zero]
    simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r + rsum F n * F n, ?_⟩
    rw [rsum_succ, rsum_succ]
    generalize rsum F n = A at *
    generalize rsum (fun x => F x ^ 2) n = T at *
    generalize F n = f at *
    simp only [Semiring.pow_succ, Semiring.pow_zero] at hr ⊢
    grind

theorem mono_pow2 {p : Nat} [NeZero p] (c : GI) (k : Nat) :
    (GA.mono c k : GA p GI) ^ 2 = GA.mono (c * c) (k + k) := by
  have : (GA.mono c k : GA p GI) ^ 2 = GA.mono c k * GA.mono c k := by
    simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
  rw [this, mono_mul]

theorem two_not_dvd (h5 : 5 ≤ S.p) : ¬ S.p ∣ 2 := fun h => by
  have := Nat.le_of_dvd (by omega) h; omega

theorem rho_two_sq : (chiCh S).sq.f 2 * (chiCh S).sq.f 2 = 1 := by
  show ((chiCh S).f 2 * (chiCh S).f 2) * ((chiCh S).f 2 * (chiCh S).f 2) = 1
  rw [chi_sq]
  have hs : jac 2 S.p = 1 ∨ jac 2 S.p = -1 := by
    rw [jac_prime S.prime]
    have h5 : 5 ≤ S.p := p_ge S
    exact leg_sq_cases (fun h => two_not_dvd S h5 (Int.natCast_dvd_natCast.1 h))
  rcases hs with h | h <;> rw [h] <;> decide

theorem g_sq (h5 : 5 ≤ S.p) : ∃ r : GA S.p GI, gauss (chiCh S) ^ 2 =
    GA.C ((chiCh S).sq.f 2) * gauss (chiCh S).sq + 2 * r := by
  obtain ⟨r, hr⟩ := frob2 (fun x => (GA.mono ((chiCh S).f (x : Nat)) x : GA S.p GI)) S.p
  refine ⟨r, ?_⟩
  unfold gauss
  rw [hr]
  congr 1
  let G : Nat → GA S.p GI := fun y => GA.mono ((chiCh S).sq.f 2 * (chiCh S).sq.f (y : Nat)) y
  have hperm := rsum_mul_perm S.prime (a := 2) (two_not_dvd S h5) G
  have hpoint : ∀ x, x < S.p → (GA.mono ((chiCh S).f (x : Nat)) x : GA S.p GI) ^ 2 = G ((2 * x) % S.p) := by
    intro x _
    have e1 : (chiCh S).sq.f ((((2 * x) % S.p : Nat)) : Int) = (chiCh S).sq.f 2 * (chiCh S).sq.f (x : Nat) := by
      rw [← (chiCh S).sq.mul]; apply (chiCh S).sq.per
      have := Ch.nat_cong (p := S.p) (2 * x)
      simpa using this
    have hu := rho_two_sq S
    show _ = GA.mono ((chiCh S).sq.f 2 * (chiCh S).sq.f (((2 * x) % S.p : Nat) : Int)) ((2 * x) % S.p)
    rw [mono_pow2, e1, mono_mod]
    have e2 : x + x = 2 * x := by omega
    rw [e2]
    have : (chiCh S).sq.f 2 * ((chiCh S).sq.f 2 * (chiCh S).sq.f (x : Nat)) = (chiCh S).sq.f (x : Nat) := by
      generalize (chiCh S).sq.f 2 = A at *
      generalize (chiCh S).sq.f (x : Nat) = B
      grind
    rw [this]
    rfl
  rw [rsum_congr hpoint, hperm]
  rw [← rsum_mul_left]
  apply rsum_congr; intro y _
  exact (C_mul_mono _ _ _).symm

theorem two_mul_co {p : Nat} [NeZero p] (a : GA p GI) (z : Nat) : ((2 : GA p GI) * a).f z = 2 * a.f z := by
  have : (2 : GA p GI) = GA.C ((2 : Nat) : GI) := rfl
  rw [this, C_mul_co]; rfl

/-- **`J ≡ (2/p) (mod 2)`** -/
theorem J_mod2 (h5 : 5 ≤ S.p) : ∃ w : GI, Jx S - (chiCh S).sq.f 2 = 2 * w := by
  obtain ⟨r, hr⟩ := g_sq S h5
  have h3 : 3 ≤ S.p := by omega
  have e1 : gauss (chiCh S) ^ 2 = gauss (chiCh S) * gauss (chiCh S) := by
    simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
  rw [e1, R2 S] at hr
  have h := congrArg (fun A : GA S.p GI => A.f 1) hr
  have h1 : 1 % S.p = 1 := Nat.mod_eq_of_lt (by omega)
  simp only [GA.add_co, C_mul_co, two_mul_co, gauss_co, h1] at h
  have hone : (chiCh S).sq.f (((1 : Nat)) : Int) = 1 := by
    show (chiCh S).f (((1 : Nat)) : Int) * (chiCh S).f (((1 : Nat)) : Int) = 1
    have := Ch.one S.prime (chiCh S)
    have e : (((1 : Nat)) : Int) = 1 := rfl
    rw [e, this]; apply ext' <;> simp
  rw [hone] at h
  refine ⟨r.f 1, ?_⟩
  grind

theorem phi_rsum (F : Nat → GI) (n : Nat) : S.phi (rsum F n) = rsum (fun x => S.phi (F x)) n := by
  induction n with
  | zero => rw [rsum_zero, rsum_zero]; simp [Setting.phi]
  | succ n ih => rw [rsum_succ, rsum_succ, ← ih]; simp only [Setting.phi, GI.add_re, GI.add_im]; grind

/-- `π ∣ J` -/
theorem pi_dvd_J (h5 : 5 ≤ S.p) : ∃ γ : GI, Jx S = ⟨S.c, S.d⟩ * γ := by
  rw [← phi_dvd_iff]
  have hm : S.m + S.m + 2 ≤ S.p := by have := S.mod4; unfold Setting.m; omega
  have hb := beta_sum S.prime S.m S.m hm
  have hterm : ∀ t, t < S.p → S.P ∣ S.phi ((chiCh S).f (t : Nat) * (chiCh S).f ((1 : Int) - (t : Nat))) -
      (((t : Nat) : Int) ^ S.m * (1 - ((t : Nat) : Int)) ^ S.m) := by
    intro t _
    have h1 := phi_mul S ((chiCh S).f (t : Nat)) ((chiCh S).f ((1 : Int) - (t : Nat)))
    have h2 := chi_euler S (ofInt ((t : Nat) : Int))
    have h3 := chi_euler S (ofInt ((1 : Int) - (t : Nat)))
    rw [phi_ofInt] at h2 h3
    have h4 := dsm h2 h3
    exact dst h1 h4
  have hd : S.P ∣ rsum (fun t => S.phi ((chiCh S).f (t : Nat) * (chiCh S).f ((1 : Int) - (t : Nat))) -
      (((t : Nat) : Int) ^ S.m * (1 - ((t : Nat) : Int)) ^ S.m)) S.p := rsum_dvd (fun t ht => hterm t ht)
  rw [rsum_sub] at hd
  have := Int.dvd_add hd hb
  rw [Int.sub_add_cancel] at this
  unfold Jx jacobiSum
  rw [phi_rsum]
  exact this

/-- `J² = π²` for `π` of prime norm with `π ≡ 1 (mod 2)` -/
theorem J_sq_eq (h5 : 5 ≤ S.p) (hprim : ∃ g : GI, (⟨S.c, S.d⟩ : GI) - 1 = 2 * g) :
    Jx S * Jx S = ⟨S.c, S.d⟩ * ⟨S.c, S.d⟩ := by
  obtain ⟨γ, hγ⟩ := pi_dvd_J S h5
  have h3 : 3 ≤ S.p := by omega
  have hJ := jac_norm S h3
  have hn : (Jx S).norm = (S.p : Int) := by
    have := GI.mul_conj (Jx S)
    rw [hJ] at this
    exact (congrArg GI.re this).symm
  have hpi : (⟨S.c, S.d⟩ : GI).norm = (S.p : Int) := by unfold GI.norm; exact S.norm
  have hg : γ.norm = 1 := by
    have := GI.norm_mul (⟨S.c, S.d⟩ : GI) γ
    rw [← hγ, hn, hpi] at this
    have hp0 : (0 : Int) < S.p := by omega
    have : (S.p : Int) * 1 = (S.p : Int) * γ.norm := by rw [Int.mul_one]; exact this
    exact (Int.eq_of_mul_eq_mul_left (by omega) this).symm
  obtain ⟨w, hw⟩ := J_mod2 S h5
  obtain ⟨g, hg2⟩ := hprim
  have hρ : (chiCh S).sq.f 2 = ofInt (jac 2 S.p) := chi_sq S 2
  have hs : jac 2 S.p = 1 ∨ jac 2 S.p = -1 := by
    rw [jac_prime S.prime]
    exact leg_sq_cases (fun h => two_not_dvd S h5 (Int.natCast_dvd_natCast.1 h))
  have hev : ∃ k : Int, γ.im = 2 * k := by
    have e1 := congrArg GI.im hw
    have e2 := congrArg GI.im hg2
    have e3 := congrArg GI.im hγ
    have f2 := congrArg GI.re hg2
    rw [hρ] at e1
    simp only [GI.sub_im, GI.mul_im, ofInt, GI.one_im] at e1 e2 e3
    simp only [GI.sub_re, GI.one_re] at f2
    have t1 : (2 : GI).re = 2 := rfl
    have t2 : (2 : GI).im = 0 := rfl
    rw [t1, t2] at e1 e2
    have f2' := f2
    rw [show (2 * g).re = 2 * g.re - 0 * g.im from rfl] at f2'
    obtain ⟨a, ha⟩ : ∃ a, S.c = 1 + 2 * a := ⟨g.re, by simp only [GI.mul_re, t1, t2] at f2; omega⟩
    obtain ⟨b, hb⟩ : ∃ b, S.d = 2 * b := ⟨g.im, by omega⟩
    refine ⟨w.im - (a * γ.im + b * γ.re), ?_⟩
    rw [ha, hb] at e3
    grind
  obtain ⟨k, hk⟩ := hev
  have hu : γ.re * γ.re + γ.im * γ.im = 1 := hg
  have hk0 : k = 0 := by
    have a1 := GI.sqn' γ.re
    have a2 := GI.sqn' k
    rw [hk] at hu
    have : k * k = 0 := by
      have e : 2 * k * (2 * k) = 4 * (k * k) := by grind
      omega
    rcases Int.mul_eq_zero.1 this with h | h <;> exact h
  have hv : γ.im = 0 := by rw [hk, hk0]; rfl
  rw [hv] at hu
  have hu1 : γ.re * γ.re = 1 := by omega
  rw [hγ]
  apply GI.ext'
  · simp only [GI.mul_re, GI.mul_im, hv]; grind
  · simp only [GI.mul_re, GI.mul_im, hv]; grind

theorem chi_neg3 (h5 : 5 ≤ S.p) {s : Int} (hs : s = 1 ∨ s = -1) (hd : (S.p : Int) ∣ (-3) ^ ((S.p - 1) / 4) - s) :
    (chiCh S).f (-3) = ofInt s := by
  have hnd : ¬ S.P ∣ S.phi (ofInt (-3)) := by
    rw [phi_ofInt]
    intro h
    have h3 : (S.p : Int) ∣ 3 := Int.dvd_neg.1 h
    have := Int.le_of_dvd (by decide) h3
    omega
  obtain ⟨n1, s1⟩ := chi_spec S hnd
  have hu : (ofInt s).norm = 1 := by rcases hs with h | h <;> rw [h] <;> decide
  show S.chi (ofInt (-3)) = ofInt s
  apply unit_inj S n1 hu
  rw [phi_ofInt] at s1 ⊢
  have := chi_euler S (ofInt (-3))
  rw [phi_ofInt] at this
  have h2 := dst this (by simpa [Setting.m, Setting.P] using hd)
  exact h2

/-- **`(-3/p)₄ = ±1` is read off `π² mod 3`**: if `π ≡ 1 (mod 2)` has prime norm `p ≡ 1 (mod 12)`, `(-3)^{(p-1)/4} ≡ s`
and `π² ≡ e (mod 3)` with `e = ±1`, then `s = e` -/
theorem neg3_sign (h5 : 5 ≤ S.p) (hprim : ∃ g : GI, (⟨S.c, S.d⟩ : GI) - 1 = 2 * g) {s e : Int}
    (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1) (hd : (S.p : Int) ∣ (-3) ^ ((S.p - 1) / 4) - s)
    (hf9 : ∃ w : GI, (⟨S.c, S.d⟩ : GI) * ⟨S.c, S.d⟩ - ofInt e = ⟨-3, 0⟩ * w) : s = e := by
  obtain ⟨w1, hw1⟩ := J_sq_mod3 S h5
  have hm : (chiCh S).f 3 * (chiCh S).f (-1) = (chiCh S).f (-3) := by
    rw [← (chiCh S).mul]; congr 1
  rw [hm, chi_neg3 S h5 hs hd, J_sq_eq S h5 hprim] at hw1
  obtain ⟨w2, hw2⟩ := hf9
  have r1 := congrArg GI.re hw1
  have r2 := congrArg GI.re hw2
  simp only [GI.sub_re, GI.mul_re, ofInt] at r1 r2
  have t1 : (3 : GI).re = 3 := rfl
  have t2 : (3 : GI).im = 0 := rfl
  rw [t1, t2] at r1
  rcases hs with h | h <;> rcases he with h' | h' <;> subst h h' <;> omega

end ThetaLaws.Congruent.QuarticGauss

#print axioms ThetaLaws.Congruent.QuarticGauss.ofInt_mul'
#print axioms ThetaLaws.Congruent.QuarticGauss.chi_congr
#print axioms ThetaLaws.Congruent.QuarticGauss.chiCh
#print axioms ThetaLaws.Congruent.QuarticGauss.p_odd
#print axioms ThetaLaws.Congruent.QuarticGauss.chi_sq
#print axioms ThetaLaws.Congruent.QuarticGauss.conj_sq_real
#print axioms ThetaLaws.Congruent.QuarticGauss.exists_nonres
#print axioms ThetaLaws.Congruent.QuarticGauss.not_dvd_a
#print axioms ThetaLaws.Congruent.QuarticGauss.sumχ
#print axioms ThetaLaws.Congruent.QuarticGauss.sumχ2
#print axioms ThetaLaws.Congruent.QuarticGauss.conj_rsum
#print axioms ThetaLaws.Congruent.QuarticGauss.sumχb
#print axioms ThetaLaws.Congruent.QuarticGauss.sumχb2
#print axioms ThetaLaws.Congruent.QuarticGauss.instNeZeroS
#print axioms ThetaLaws.Congruent.QuarticGauss.C_mul_C
#print axioms ThetaLaws.Congruent.QuarticGauss.C_one
#print axioms ThetaLaws.Congruent.QuarticGauss.rsum_const_one
#print axioms ThetaLaws.Congruent.QuarticGauss.Nel_mul
#print axioms ThetaLaws.Congruent.QuarticGauss.Dd_sq
#print axioms ThetaLaws.Congruent.QuarticGauss.sq_real_congr
#print axioms ThetaLaws.Congruent.QuarticGauss.barsq_real_congr
#print axioms ThetaLaws.Congruent.QuarticGauss.Jx
#print axioms ThetaLaws.Congruent.QuarticGauss.jacobi_bar
#print axioms ThetaLaws.Congruent.QuarticGauss.R1
#print axioms ThetaLaws.Congruent.QuarticGauss.R2
#print axioms ThetaLaws.Congruent.QuarticGauss.R3
#print axioms ThetaLaws.Congruent.QuarticGauss.R4
#print axioms ThetaLaws.Congruent.QuarticGauss.jac_norm
#print axioms ThetaLaws.Congruent.QuarticGauss.frob3
#print axioms ThetaLaws.Congruent.QuarticGauss.mono_mul
#print axioms ThetaLaws.Congruent.QuarticGauss.cube_conj
#print axioms ThetaLaws.Congruent.QuarticGauss.mono_mod
#print axioms ThetaLaws.Congruent.QuarticGauss.mono_pow3
#print axioms ThetaLaws.Congruent.QuarticGauss.three_not_dvd
#print axioms ThetaLaws.Congruent.QuarticGauss.C_mul_mono
#print axioms ThetaLaws.Congruent.QuarticGauss.g_cube
#print axioms ThetaLaws.Congruent.QuarticGauss.three_mul_co
#print axioms ThetaLaws.Congruent.QuarticGauss.J_sq_mod3
#print axioms ThetaLaws.Congruent.QuarticGauss.frob2
#print axioms ThetaLaws.Congruent.QuarticGauss.mono_pow2
#print axioms ThetaLaws.Congruent.QuarticGauss.two_not_dvd
#print axioms ThetaLaws.Congruent.QuarticGauss.rho_two_sq
#print axioms ThetaLaws.Congruent.QuarticGauss.g_sq
#print axioms ThetaLaws.Congruent.QuarticGauss.two_mul_co
#print axioms ThetaLaws.Congruent.QuarticGauss.J_mod2
#print axioms ThetaLaws.Congruent.QuarticGauss.phi_rsum
#print axioms ThetaLaws.Congruent.QuarticGauss.pi_dvd_J
#print axioms ThetaLaws.Congruent.QuarticGauss.J_sq_eq
#print axioms ThetaLaws.Congruent.QuarticGauss.chi_neg3
#print axioms ThetaLaws.Congruent.QuarticGauss.neg3_sign
