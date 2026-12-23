import ThetaLaws.Congruent.CSymModel
import ThetaLaws.Congruent.GaussSumW
import ThetaLaws.Congruent.QuarticGauss

/-!
# The cubic Gauss and Jacobi sums

For `π = a + bω` of prime norm `p ≡ 1 (mod 3)`, `chiCh S : ChW p` is the cubic symbol of `CSymModel.lean` on rational
integers. With `g = Σ_x χ(x) X^x` in `GA p ℤ[ω]`, `D = p - Σ_x X^x` and `J = Σ_t χ(t) χ(1 - t)`, this file proves:

* `jac_norm`: `J · conj J = p`, from `g ḡ = D` and `g² = J ḡ` (`χ² = χ̄`);
* `g_cube`: `g³ = J D`;
* `J_mod3`: `J ≡ -1 (mod 3)`, from `g³ ≡ Σ_{x ≠ 0} X^{3x} = Σ_x X^x - 1` and the coefficient of `X`;
* `J_mod2`: `J ≡ χ(2) (mod 2)`, from `g² ≡ Σ χ(x)² X^{2x} = χ(2) ḡ`;
* `pi_dvd_J`: `π ∣ J`, by the power sums `Σ t^m (1 - t)^m ≡ 0 (mod p)`;
* `J_eq_pi`: `J = π` when `π ≡ 2 (mod 3)` is primary.

See `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruent.CubicGauss

open Lean.Grind ThetaLaws.Congruences ThetaLaws.Congruent.RSum ThetaLaws.Congruent.GroupAlg ThetaLaws.Congruent
  ThetaLaws.Congruent.CharSum ThetaLaws.Congruent.CharSumW
  ThetaLaws.Congruent.GaussSumW ThetaLaws.Congruent.CModel GW

open ThetaLaws.Congruent.GaussSum (p_pos mod_unique rsum_co)
open ThetaLaws.Congruent.QModel (dsm dsp dst dss dsa)

variable (S : CModel.Setting)

/-- the cubic symbol as a character mod `p` -/
def chiCh : ChW S.p where
  f a := S.chi (ofInt a)
  mul a b := by rw [ofInt_mul']; exact chi_mul S _ _
  per a b h := chi_congr S (by rw [phi_ofInt, phi_ofInt]; exact h)
  zero_iff a := by
    constructor
    · intro h
      refine Classical.byContradiction fun hn => ?_
      have hn' : ¬ S.P ∣ S.phi (ofInt a) := by rw [phi_ofInt]; exact hn
      have := (chi_spec S hn').1
      rw [show S.chi (ofInt a) = 0 from h] at this
      exact absurd this (by decide)
    · intro h
      have : S.P ∣ S.phi (ofInt a) := by rw [phi_ofInt]; exact h
      exact chi_zero S this
  unit a h := by
    have hn' : ¬ S.P ∣ S.phi (ofInt a) := by rw [phi_ofInt]; exact h
    exact IsCube.conj_mul (chi_spec S hn').1

theorem cube_sq_one {u : GW} (h : u.IsCube) (h2 : u * u = 1) : u = 1 := by
  rcases h with rfl | rfl | rfl <;> first | rfl | exact absurd h2 (by decide)

theorem cube_sq_conj {u : GW} (h : u.IsCube) : u * u = conj u := by
  rcases h with rfl | rfl | rfl <;> decide

theorem cube_conj {u : GW} (h : u.IsCube) : u.IsCube → conj u = u * u := fun _ => (cube_sq_conj h).symm

theorem isCube_conj {u : GW} (h : u.IsCube) : (conj u).IsCube := by
  rcases h with rfl | rfl | rfl <;> decide

theorem chi_cases (a : Int) : (chiCh S).f a = 0 ∨ ((chiCh S).f a).IsCube := by
  by_cases h : S.P ∣ S.phi (ofInt a)
  · exact Or.inl (chi_zero S h)
  · exact Or.inr (chi_spec S h).1

theorem chi_sq_conj (a : Int) : (chiCh S).f a * (chiCh S).f a = conj ((chiCh S).f a) := by
  rcases chi_cases S a with h | h
  · rw [h]; rfl
  · exact cube_sq_conj h

theorem chi_cube (a : Int) (h : ¬ S.P ∣ a) : (chiCh S).f a * (chiCh S).f a * (chiCh S).f a = 1 := by
  rcases chi_cases S a with h0 | h0
  · exfalso
    have : S.P ∣ a := ((chiCh S).zero_iff a).1 h0
    exact h this
  · exact IsCube.cube h0

theorem chi_neg_one : (chiCh S).f (-1) = 1 := by
  obtain ⟨h1, _⟩ := ChW.neg_one S.prime (chiCh S)
  rcases chi_cases S (-1) with h | h
  · rw [h] at h1; exact absurd h1 (by decide)
  · exact cube_sq_one h h1

theorem not_dvd_a {a : Nat} (h1 : 1 ≤ a) (h2 : a < S.p) : ¬ S.p ∣ a := fun h => by
  have := Nat.le_of_dvd (by omega) h; omega

theorem chi_ne_one : ∃ a : Nat, 1 ≤ a ∧ a < S.p ∧ (chiCh S).f (a : Nat) ≠ 1 := by
  obtain ⟨a, h1, h2, h3⟩ := exists_noncube S
  refine ⟨a, h1, h2, fun h => h3 ?_⟩
  have := chi_euler S (ofInt ((a : Nat) : Int))
  rw [phi_ofInt] at this
  have h' : S.chi (ofInt ((a : Nat) : Int)) = 1 := h
  rw [h'] at this
  have e : S.phi (1 : GW) = 1 := by simp [Setting.phi]
  rw [e] at this
  exact dss this

theorem sumχ : rsum (fun x => (chiCh S).f (x : Nat)) S.p = 0 := by
  obtain ⟨a, h1, h2, h3⟩ := chi_ne_one S
  exact ChW.sum_zero S.prime (chiCh S) (not_dvd_a S h1 h2) h3

theorem sumχ2 : rsum (fun x => (chiCh S).sq.f (x : Nat)) S.p = 0 := by
  obtain ⟨a, h1, h2, h3⟩ := chi_ne_one S
  apply ChW.sum_zero S.prime (chiCh S).sq (not_dvd_a S h1 h2)
  intro h
  have h' : (chiCh S).f (a : Nat) * (chiCh S).f (a : Nat) = 1 := h
  rcases chi_cases S (a : Nat) with h0 | h0
  · rw [h0] at h'; exact absurd h' (by decide)
  · exact h3 (cube_sq_one h0 h')

theorem conj_rsum (F : Nat → GW) (n : Nat) : conj (rsum F n) = rsum (fun x => conj (F x)) n := by
  induction n with
  | zero => rw [rsum_zero, rsum_zero]; rfl
  | succ n ih => rw [rsum_succ, rsum_succ, conj_add', ih]

theorem sq_eq_bar (a : Int) : (chiCh S).sq.f a = (chiCh S).bar.f a := chi_sq_conj S a

theorem bar_sq_eq (a : Int) : (chiCh S).bar.sq.f a = (chiCh S).f a := by
  show conj ((chiCh S).f a) * conj ((chiCh S).f a) = (chiCh S).f a
  rw [← conj_mul', chi_sq_conj S a, conj_conj]

theorem sumχb2 : rsum (fun x => (chiCh S).bar.sq.f (x : Nat)) S.p = 0 := by
  rw [rsum_congr (g := fun x => (chiCh S).f (x : Nat)) (fun x _ => bar_sq_eq S _)]
  exact sumχ S

instance instNeZeroS : NeZero S.p := ⟨by have := p_ge S; omega⟩

theorem C_mul_C {p : Nat} [NeZero p] (a b : GW) : (GA.C a : GA p GW) * GA.C b = GA.C (a * b) := by
  apply GA.ext; intro z
  rw [C_mul_co, GA.C_co, GA.C_co]
  by_cases h : z % p = 0 <;> simp [h] <;> grind

theorem C_one {p : Nat} [NeZero p] : (GA.C (1 : GW) : GA p GW) = 1 := by
  apply GA.ext; intro z
  rw [GA.C_co, GA.one_co]

theorem rsum_const_one (n : Nat) : rsum (fun _ => (1 : GW)) n = (n : GW) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rsum_succ, ih]; apply ext' <;> simp

theorem Nel_mul {p : Nat} [NeZero p] : (Nel : GA p GW) * Nel = GA.C (p : GW) * Nel := by
  apply GA.ext; intro z
  rw [C_mul_co, Nel_co, GA.mul_co]
  have h1 : ∀ x, x < p → rsum (fun y => if (x + y) % p = z % p then (Nel : GA p GW).f x * (Nel : GA p GW).f y else 0) p = 1 := by
    intro x hx
    rw [rsum_congr (g := fun y => if y = (z + (p - x)) % p then (1 : GW) else 0) (fun y hy => by
      rw [Nel_co, Nel_co]
      by_cases h : (x + y) % p = z % p
      · rw [ite_eq_left h, ite_eq_left ((mod_unique hx hy).1 h)]; grind
      · rw [ite_eq_right h, ite_eq_right (fun e => h ((mod_unique hx hy).2 e))])]
    exact rsum_single 1 (Nat.mod_lt _ p_pos)
  rw [rsum_congr h1, rsum_const_one]
  grind

theorem Dd_sq {p : Nat} [NeZero p] : (Dd : GA p GW) * Dd = GA.C (p : GW) * Dd := by
  have h := Nel_mul (p := p)
  unfold Dd
  grind

/-- the Jacobi sum of `χ` -/
def Jx : GW := jacobiSum (chiCh S)

theorem jacobi_bar : jacobiSum (chiCh S).bar = conj (Jx S) := by
  unfold Jx jacobiSum
  rw [conj_rsum]
  apply rsum_congr; intro t _
  show conj ((chiCh S).f (t : Nat)) * conj ((chiCh S).f ((1 : Int) - (t : Nat))) = conj _
  rw [conj_mul']

theorem R1 (h3 : 3 ≤ S.p) : gauss (chiCh S) * gauss (chiCh S).bar = Dd := by
  have h := gauss_bar S.prime h3 (chiCh S) (sumχ S)
  rw [chi_neg_one, C_one] at h
  rw [h]; apply GA.ext; intro z; grind

theorem R2 : gauss (chiCh S) * gauss (chiCh S) = GA.C (Jx S) * gauss (chiCh S).bar := by
  rw [gauss_sq S.prime (chiCh S) (sumχ2 S)]
  rw [gauss_congr (sq_eq_bar S)]
  rfl

theorem R3 : gauss (chiCh S).bar * gauss (chiCh S).bar = GA.C (conj (Jx S)) * gauss (chiCh S) := by
  rw [gauss_sq S.prime (chiCh S).bar (sumχb2 S), jacobi_bar, gauss_congr (bar_sq_eq S)]

theorem jac_norm (h3 : 3 ≤ S.p) : Jx S * conj (Jx S) = (S.p : GW) := by
  have e1 : (gauss (chiCh S) * gauss (chiCh S).bar) * (gauss (chiCh S) * gauss (chiCh S).bar) =
      (gauss (chiCh S) * gauss (chiCh S)) * (gauss (chiCh S).bar * gauss (chiCh S).bar) := by grind
  rw [R1 S h3, R2 S, R3 S] at e1
  have e3 : (GA.C (Jx S) * gauss (chiCh S).bar) * (GA.C (conj (Jx S)) * gauss (chiCh S)) =
      (GA.C (Jx S) * GA.C (conj (Jx S))) * (gauss (chiCh S) * gauss (chiCh S).bar) := by grind
  rw [e3, R1 S h3, Dd_sq, C_mul_C] at e1
  have h := congrArg (fun A : GA S.p GW => A.f 1) e1
  simp only [C_mul_co, Dd_co] at h
  rw [Nat.mod_eq_of_lt (by omega : 1 < S.p)] at h
  simp only [show (1 : Nat) ≠ 0 by decide, ite_false] at h
  grind

theorem mono_mul {p : Nat} [NeZero p] (c d : GW) (k l : Nat) :
    (GA.mono c k : GA p GW) * GA.mono d l = GA.mono (c * d) (k + l) := by
  apply GA.ext; intro z
  rw [GA.mul_co, GA.mono_co]
  have h1 : ∀ x, x < p → rsum (fun y => if (x + y) % p = z % p then (GA.mono c k : GA p GW).f x * (GA.mono d l : GA p GW).f y else 0) p =
      if x = k % p ∧ (x + l % p) % p = z % p then c * d else 0 := by
    intro x hx
    rw [rsum_congr (g := fun y => if y = l % p ∧ (x + y) % p = z % p then (GA.mono c k : GA p GW).f x * d else 0)
      (fun y hy => by
        rw [GA.mono_co d l y, Nat.mod_eq_of_lt hy]
        by_cases h1 : y = l % p <;> by_cases h2 : (x + y) % p = z % p <;> simp [h1, h2] <;> grind)]
    rw [GA.rsum_ite_collapse (fun _ => (GA.mono c k : GA p GW).f x * d) (fun y => (x + y) % p = z % p) (Nat.mod_lt _ p_pos)]
    rw [GA.mono_co, Nat.mod_eq_of_lt hx]
    by_cases h1 : x = k % p <;> by_cases h2 : (x + l % p) % p = z % p <;> simp [h1, h2] <;> grind
  rw [rsum_congr h1]
  rw [GA.rsum_ite_collapse (fun _ => c * d) (fun x => (x + l % p) % p = z % p) (Nat.mod_lt _ p_pos)]
  have : (k % p + l % p) % p = (k + l) % p := by rw [Nat.mod_add_mod, Nat.add_mod_mod]
  rw [this]
  by_cases h : (k + l) % p = z % p
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)]

theorem mono_mod {p : Nat} [NeZero p] (c : GW) (k : Nat) : (GA.mono c (k % p) : GA p GW) = GA.mono c k := by
  apply GA.ext; intro z
  rw [GA.mono_co, GA.mono_co, Nat.mod_mod]

theorem mono_pow3 {p : Nat} [NeZero p] (c : GW) (k : Nat) :
    (GA.mono c k : GA p GW) ^ 3 = GA.mono (c * c * c) (k + k + k) := by
  have : (GA.mono c k : GA p GW) ^ 3 = GA.mono c k * GA.mono c k * GA.mono c k := by
    simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
  rw [this, mono_mul, mono_mul]

theorem mono_pow2 {p : Nat} [NeZero p] (c : GW) (k : Nat) :
    (GA.mono c k : GA p GW) ^ 2 = GA.mono (c * c) (k + k) := by
  have : (GA.mono c k : GA p GW) ^ 2 = GA.mono c k * GA.mono c k := by
    simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
  rw [this, mono_mul]

theorem C_mul_mono {p : Nat} [NeZero p] (c d : GW) (k : Nat) :
    (GA.C c : GA p GW) * GA.mono d k = GA.mono (c * d) k := by
  apply GA.ext; intro z
  rw [C_mul_co, GA.mono_co, GA.mono_co]
  by_cases h : z % p = k % p <;> simp [h] <;> grind

theorem three_not_dvd : ¬ S.p ∣ 3 := fun h => by
  have := Nat.le_of_dvd (by omega) h; have := p_ge S; omega

theorem two_not_dvd : ¬ S.p ∣ 2 := fun h => by
  have := Nat.le_of_dvd (by omega) h; have := p_ge S; omega

theorem three_mul_co {p : Nat} [NeZero p] (a : GA p GW) (z : Nat) : ((3 : GA p GW) * a).f z = 3 * a.f z := by
  have : (3 : GA p GW) = GA.C ((3 : Nat) : GW) := rfl
  rw [this, C_mul_co]; rfl

theorem two_mul_co {p : Nat} [NeZero p] (a : GA p GW) (z : Nat) : ((2 : GA p GW) * a).f z = 2 * a.f z := by
  have : (2 : GA p GW) = GA.C ((2 : Nat) : GW) := rfl
  rw [this, C_mul_co]; rfl

/-- `g³ = J D` -/
theorem g_cube_eq (h3 : 3 ≤ S.p) : gauss (chiCh S) ^ 3 = GA.C (Jx S) * Dd := by
  have e : gauss (chiCh S) ^ 3 = (gauss (chiCh S) * gauss (chiCh S)) * gauss (chiCh S) := by
    simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
  rw [e, R2 S]
  have := R1 S h3
  calc GA.C (Jx S) * gauss (chiCh S).bar * gauss (chiCh S)
      = GA.C (Jx S) * (gauss (chiCh S) * gauss (chiCh S).bar) := by grind
    _ = GA.C (Jx S) * Dd := by rw [this]

/-- `g³ ≡ Σ_{x ≠ 0} X^{3x} (mod 3)`, as `g³ = Σ_{y ≠ 0} X^y + 3 r` -/
theorem g_cube_frob : ∃ r : GA S.p GW, gauss (chiCh S) ^ 3 =
    rsum (fun y => (GA.mono (if y = 0 then 0 else 1) y : GA S.p GW)) S.p + 3 * r := by
  obtain ⟨r, hr⟩ := QuarticGauss.frob3 (fun x => (GA.mono ((chiCh S).f (x : Nat)) x : GA S.p GW)) S.p
  refine ⟨r, ?_⟩
  unfold gauss
  rw [hr]
  congr 1
  let G : Nat → GA S.p GW := fun y => GA.mono (if y = 0 then 0 else 1) y
  have hperm := rsum_mul_perm S.prime (a := 3) (three_not_dvd S) G
  have hpoint : ∀ x, x < S.p → (GA.mono ((chiCh S).f (x : Nat)) x : GA S.p GW) ^ 3 = G ((3 * x) % S.p) := by
    intro x hx
    rw [mono_pow3]
    by_cases h0 : x = 0
    · subst h0
      have hz : (chiCh S).f (((0 : Nat)) : Int) = 0 := ChW.f_zero (chiCh S)
      rw [hz]
      show GA.mono ((0 : GW) * 0 * 0) (0 + 0 + 0) = GA.mono (if (3 * 0) % S.p = 0 then 0 else 1) ((3 * 0) % S.p)
      simp
      rfl
    · have hnd : ¬ S.P ∣ ((x : Nat) : Int) := fun h => by
        have := Int.le_of_dvd (by omega) h
        unfold Setting.P at this; omega
      rw [chi_cube S _ hnd]
      have hn3 : (3 * x) % S.p ≠ 0 := by
        intro h
        have hd : S.p ∣ 3 * x := Nat.dvd_of_mod_eq_zero h
        rcases S.prime.dvd_mul hd with h | h
        · exact three_not_dvd S h
        · exact not_dvd_a S (by omega) hx h
      show GA.mono 1 (x + x + x) = GA.mono (if (3 * x) % S.p = 0 then 0 else 1) ((3 * x) % S.p)
      rw [ite_eq_right hn3, mono_mod, show x + x + x = 3 * x by omega]
  rw [rsum_congr hpoint, hperm]

theorem coeff_one_rsum_G : (rsum (fun y => (GA.mono (if y = 0 then 0 else 1) y : GA S.p GW)) S.p).f 1 = 1 := by
  rw [rsum_co]
  have hp1 : 1 % S.p = 1 := Nat.mod_eq_of_lt (by have := p_ge S; omega)
  rw [rsum_congr (g := fun y => if y = 1 then (1 : GW) else 0) (fun y hy => by
    rw [GA.mono_co, hp1, Nat.mod_eq_of_lt hy]
    by_cases h : y = 1
    · subst h; simp
    · have h' : ¬ 1 = y := fun e => h e.symm
      by_cases h0 : y = 0 <;> simp [h, h', h0])]
  exact rsum_single 1 (by have := p_ge S; omega)

/-- **`J ≡ -1 (mod 3)`** -/
theorem J_mod3 : ∃ w : GW, Jx S + 1 = 3 * w := by
  have h3 : 3 ≤ S.p := by have := p_ge S; omega
  obtain ⟨r, hr⟩ := g_cube_frob S
  rw [g_cube_eq S h3] at hr
  have h := congrArg (fun A : GA S.p GW => A.f 1) hr
  have h1 : 1 % S.p = 1 := Nat.mod_eq_of_lt (by omega)
  simp only [GA.add_co, C_mul_co, three_mul_co, Dd_co, h1, coeff_one_rsum_G] at h
  simp only [show (1 : Nat) ≠ 0 by decide, ite_false] at h
  refine ⟨-(r.f 1), ?_⟩
  grind

theorem g_sq_frob : ∃ r : GA S.p GW, gauss (chiCh S) ^ 2 =
    GA.C ((chiCh S).f 2) * gauss (chiCh S).bar + 2 * r := by
  obtain ⟨r, hr⟩ := QuarticGauss.frob2 (fun x => (GA.mono ((chiCh S).f (x : Nat)) x : GA S.p GW)) S.p
  refine ⟨r, ?_⟩
  unfold gauss
  rw [hr]
  congr 1
  let G : Nat → GA S.p GW := fun y => GA.mono ((chiCh S).f 2 * conj ((chiCh S).f (y : Nat))) y
  have hperm := rsum_mul_perm S.prime (a := 2) (two_not_dvd S) G
  have hpoint : ∀ x, x < S.p → (GA.mono ((chiCh S).f (x : Nat)) x : GA S.p GW) ^ 2 = G ((2 * x) % S.p) := by
    intro x _
    have e1 : (chiCh S).f ((((2 * x) % S.p : Nat)) : Int) = (chiCh S).f 2 * (chiCh S).f (x : Nat) := by
      rw [← (chiCh S).mul]; apply (chiCh S).per
      have := Ch.nat_cong (p := S.p) (2 * x)
      simpa using this
    have hu := (chiCh S).unit 2 (fun h => two_not_dvd S (Int.natCast_dvd_natCast.1 h))
    show _ = GA.mono ((chiCh S).f 2 * conj ((chiCh S).f (((2 * x) % S.p : Nat) : Int))) ((2 * x) % S.p)
    rw [mono_pow2, e1, conj_mul', mono_mod]
    have e2 : x + x = 2 * x := by omega
    rw [e2]
    have hsq := chi_sq_conj S (x : Nat)
    have : (chiCh S).f 2 * (conj ((chiCh S).f 2) * conj ((chiCh S).f (x : Nat))) = conj ((chiCh S).f (x : Nat)) := by
      generalize (chiCh S).f 2 = A at *
      generalize conj A = Ac at *
      generalize conj ((chiCh S).f (x : Nat)) = B
      grind
    rw [this, hsq]
  rw [rsum_congr hpoint, hperm]
  rw [← rsum_mul_left]
  apply rsum_congr; intro y _
  exact (C_mul_mono _ _ _).symm

/-- **`J ≡ χ(2) (mod 2)`** -/
theorem J_mod2 : ∃ w : GW, Jx S - (chiCh S).f 2 = 2 * w := by
  obtain ⟨r, hr⟩ := g_sq_frob S
  have e1 : gauss (chiCh S) ^ 2 = gauss (chiCh S) * gauss (chiCh S) := by
    simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
  rw [e1, R2 S] at hr
  have h := congrArg (fun A : GA S.p GW => A.f 1) hr
  have h1 : 1 % S.p = 1 := Nat.mod_eq_of_lt (by have := p_ge S; omega)
  simp only [GA.add_co, C_mul_co, two_mul_co, gauss_co, h1] at h
  have hone : (chiCh S).bar.f (((1 : Nat)) : Int) = 1 := by
    show conj ((chiCh S).f (((1 : Nat)) : Int)) = 1
    have := ChW.one S.prime (chiCh S)
    have e : (((1 : Nat)) : Int) = 1 := rfl
    rw [e, this]; rfl
  rw [hone] at h
  refine ⟨r.f 1, ?_⟩
  grind

theorem phi_rsum (F : Nat → GW) (n : Nat) : S.phi (rsum F n) = rsum (fun x => S.phi (F x)) n := by
  induction n with
  | zero => rw [rsum_zero, rsum_zero]; simp [Setting.phi]
  | succ n ih => rw [rsum_succ, rsum_succ, ← ih]; simp only [Setting.phi, GW.add_a, GW.add_b]; grind

/-- `π ∣ J` -/
theorem pi_dvd_J : ∃ γ : GW, Jx S = S.pi * γ := by
  have h7 := p_ge S
  rw [← phi_dvd_iff]
  have hm : S.m + S.m + 2 ≤ S.p := by have := S.mod3; unfold Setting.m; omega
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

/-- **`J = π`** for `π ≡ 2 (mod 3)` -/
theorem J_eq_pi (hprim : S.a % 3 = 2 ∧ S.b % 3 = 0) : Jx S = S.pi := by
  obtain ⟨γ, hγ⟩ := pi_dvd_J S
  have h3 : 3 ≤ S.p := by have := p_ge S; omega
  have hJ := jac_norm S h3
  have hn : (Jx S).norm = (S.p : Int) := by
    have := GW.mul_conj (Jx S)
    rw [hJ] at this
    exact (congrArg GW.a this).symm
  have hg : γ.norm = 1 := by
    have := GW.norm_mul S.pi γ
    rw [← hγ, hn, pi_norm S] at this
    have hp0 : (0 : Int) < S.p := by omega
    have : (S.p : Int) * 1 = (S.p : Int) * γ.norm := by rw [Int.mul_one]; exact this
    exact (Int.eq_of_mul_eq_mul_left (by omega) this).symm
  obtain ⟨w, hw⟩ := J_mod3 S
  have ea := congrArg GW.a hw
  have eb := congrArg GW.b hw
  have fa := congrArg GW.a hγ
  have fb := congrArg GW.b hγ
  simp only [GW.add_a, GW.add_b, GW.mul_a, GW.mul_b, Setting.pi] at ea eb fa fb
  have t3a : (3 : GW).a = 3 := rfl
  have t3b : (3 : GW).b = 0 := rfl
  have t1a : (1 : GW).a = 1 := rfl
  have t1b : (1 : GW).b = 0 := rfl
  rw [t3a, t3b, t1a] at ea
  rw [t3a, t3b, t1b] at eb
  obtain ⟨ha, hb⟩ := hprim
  rcases GW.norm_one hg with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hγ]; apply GW.ext' <;> simp [Setting.pi]
  all_goals exfalso; simp only at fa fb; omega

end ThetaLaws.Congruent.CubicGauss

#print axioms ThetaLaws.Congruent.CubicGauss.chiCh
#print axioms ThetaLaws.Congruent.CubicGauss.cube_sq_one
#print axioms ThetaLaws.Congruent.CubicGauss.cube_sq_conj
#print axioms ThetaLaws.Congruent.CubicGauss.cube_conj
#print axioms ThetaLaws.Congruent.CubicGauss.isCube_conj
#print axioms ThetaLaws.Congruent.CubicGauss.chi_cases
#print axioms ThetaLaws.Congruent.CubicGauss.chi_sq_conj
#print axioms ThetaLaws.Congruent.CubicGauss.chi_cube
#print axioms ThetaLaws.Congruent.CubicGauss.chi_neg_one
#print axioms ThetaLaws.Congruent.CubicGauss.not_dvd_a
#print axioms ThetaLaws.Congruent.CubicGauss.chi_ne_one
#print axioms ThetaLaws.Congruent.CubicGauss.sumχ
#print axioms ThetaLaws.Congruent.CubicGauss.sumχ2
#print axioms ThetaLaws.Congruent.CubicGauss.conj_rsum
#print axioms ThetaLaws.Congruent.CubicGauss.sq_eq_bar
#print axioms ThetaLaws.Congruent.CubicGauss.bar_sq_eq
#print axioms ThetaLaws.Congruent.CubicGauss.sumχb2
#print axioms ThetaLaws.Congruent.CubicGauss.instNeZeroS
#print axioms ThetaLaws.Congruent.CubicGauss.C_mul_C
#print axioms ThetaLaws.Congruent.CubicGauss.C_one
#print axioms ThetaLaws.Congruent.CubicGauss.rsum_const_one
#print axioms ThetaLaws.Congruent.CubicGauss.Nel_mul
#print axioms ThetaLaws.Congruent.CubicGauss.Dd_sq
#print axioms ThetaLaws.Congruent.CubicGauss.Jx
#print axioms ThetaLaws.Congruent.CubicGauss.jacobi_bar
#print axioms ThetaLaws.Congruent.CubicGauss.R1
#print axioms ThetaLaws.Congruent.CubicGauss.R2
#print axioms ThetaLaws.Congruent.CubicGauss.R3
#print axioms ThetaLaws.Congruent.CubicGauss.jac_norm
#print axioms ThetaLaws.Congruent.CubicGauss.mono_mul
#print axioms ThetaLaws.Congruent.CubicGauss.mono_mod
#print axioms ThetaLaws.Congruent.CubicGauss.mono_pow3
#print axioms ThetaLaws.Congruent.CubicGauss.mono_pow2
#print axioms ThetaLaws.Congruent.CubicGauss.C_mul_mono
#print axioms ThetaLaws.Congruent.CubicGauss.three_not_dvd
#print axioms ThetaLaws.Congruent.CubicGauss.two_not_dvd
#print axioms ThetaLaws.Congruent.CubicGauss.three_mul_co
#print axioms ThetaLaws.Congruent.CubicGauss.two_mul_co
#print axioms ThetaLaws.Congruent.CubicGauss.g_cube_eq
#print axioms ThetaLaws.Congruent.CubicGauss.g_cube_frob
#print axioms ThetaLaws.Congruent.CubicGauss.coeff_one_rsum_G
#print axioms ThetaLaws.Congruent.CubicGauss.J_mod3
#print axioms ThetaLaws.Congruent.CubicGauss.g_sq_frob
#print axioms ThetaLaws.Congruent.CubicGauss.J_mod2
#print axioms ThetaLaws.Congruent.CubicGauss.phi_rsum
#print axioms ThetaLaws.Congruent.CubicGauss.pi_dvd_J
#print axioms ThetaLaws.Congruent.CubicGauss.J_eq_pi
