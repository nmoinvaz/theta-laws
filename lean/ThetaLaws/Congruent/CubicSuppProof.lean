import ThetaLaws.Congruent.CubicSupp

/-!
# The supplement at 3 of cubic reciprocity

`supp_proved` proves `Supp S m n` of `CubicSupp.lean` for every primary `π = (3m - 1) + 3nω` of prime norm
`p ≡ 1 (mod 3)`: `((1 - ω)/π)₃ = ω^{2m}` and `(3/π)₃ = ω^{2n}`.

With `λ = 1 - ω` (so `λ² = 3(-ω)`), `χ(x) = ω^{e(x)}` for `e(x) ∈ {0, 1, 2}` gives, as elements of `GA p ℤ[ω]`,
`g = E - λ H + 3 V` with `E = Σ_{x ≠ 0} X^x`, `H = Σ e(x) X^x` and `V = -ω Σ [e(x) = 2] X^x`
(`gauss_decomp`). Then `g³ = E³ - 3λ E²H - 3λ(-ω) H³ + 9T` (`expand`). The coefficient of `X³` in `g³ = π D`
is `-π`. In `E³ = (p² - 3p + 3) N - 1`, `E² = (p - 2) N + 1` and `N H = (Σ e) N` with `Σ e(x) = p - 1` (from
`Σ χ = 0`, `sum_eg`) the coefficient of `E²H` is `(p - 2)(p - 1) + e(3)`, and `H³ = Σ e(x)³ X^{3x} + 3r` has
coefficient `e(1)³ + 3r₃ = 3r₃` at `X³` (`cube_co3`). So `-π = (p² - 3p + 3) - 3λ e(3) + 9t`
(`main_cong`). The `ω`-coordinate gives `3 ∣ n + e(3)` (`n_plus_e`), that is `χ(3) = ω^{2n}` (`chi3_eq`).
Since `(1 - ω)² = -3ω` and `(p - 1)/3 ≡ m + n (mod 3)`, `χ(1 - ω)² = χ(3) ω^{(p-1)/3}` gives
`χ(1 - ω) = ω^{2m}` (`chi_lam_sq`, `cube_sq`).

See `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruent.CubicSuppProof

open Lean.Grind ThetaLaws.Congruences ThetaLaws.Congruent.RSum ThetaLaws.Congruent.GroupAlg ThetaLaws.Congruent
  ThetaLaws.Congruent.CharSum ThetaLaws.Congruent.CharSumW
  ThetaLaws.Congruent.GaussSumW ThetaLaws.Congruent.CModel ThetaLaws.Congruent.CubicGauss
  ThetaLaws.Congruent.CubicSupp GW

open ThetaLaws.Congruent.GaussSum (p_pos mod_unique rsum_co)

variable {p : Nat} [NeZero p]

/-- `Σ_x F(x) X^x` -/
def ser (F : Nat → GW) : GA p GW := rsum (fun x => GA.mono (F x) x) p

theorem ser_co (F : Nat → GW) (z : Nat) : (ser F : GA p GW).f z = F (z % p) := by
  unfold ser
  rw [rsum_co]
  rw [rsum_congr (g := fun x => if x = z % p then F x else 0) (fun x hx => by
    rw [GA.mono_co, Nat.mod_eq_of_lt hx]
    by_cases h : z % p = x
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)])]
  exact rsum_ite_eq F (Nat.mod_lt z p_pos)

theorem Nel_mul_any (A : GA p GW) :
    (Nel : GA p GW) * A = GA.C (rsum (fun y => A.f y) p) * Nel := by
  apply GA.ext; intro z
  rw [GA.mul_co, rsum_swap, C_mul_co, Nel_co]
  have h1 : ∀ y, y < p → rsum (fun x => if (x + y) % p = z % p then (Nel : GA p GW).f x * A.f y else 0) p
      = A.f y := by
    intro y hy
    rw [rsum_congr (g := fun x => if x = (z + (p - y)) % p then A.f y else 0) (fun x hx => by
      rw [Nel_co, Nat.add_comm x y]
      by_cases h : (y + x) % p = z % p
      · rw [ite_eq_left h, ite_eq_left ((mod_unique hy hx).1 h)]; grind
      · rw [ite_eq_right h, ite_eq_right (fun e => h ((mod_unique hy hx).2 e))])]
    exact rsum_single _ (Nat.mod_lt _ p_pos)
  rw [rsum_congr h1]
  grind

theorem expand {R : Type} [CommRing R] (E H V L W : R) (hL : L * L = 3 * W) :
    ∃ T : R, (E - L * H + 3 * V) ^ 3 =
      E ^ 3 - 3 * (L * (E * E * H)) - 3 * (L * W * (H * H * H)) + 9 * T := by
  refine ⟨W * E * (H * H) + (E - L * H) * (E - L * H) * V + 3 * (E - L * H) * (V * V) + 3 * (V * V * V), ?_⟩
  simp only [Semiring.pow_succ, Semiring.pow_zero]
  grind

section setting

variable (S : CModel.Setting)

/-- `1 - ω` -/
def L0 : GW := ⟨1, -1⟩

/-- `-ω` -/
def V0 : GW := ⟨0, -1⟩

/-- the index of `χ(y)`: `χ(y) = ω^e` with `e ∈ {0, 1, 2}` (and 0 at `y = 0`) -/
def ei (y : Nat) : Int :=
  if (chiCh S).f (y : Nat) = ⟨0, 1⟩ then 1 else if (chiCh S).f (y : Nat) = ⟨-1, -1⟩ then 2 else 0

def eg (y : Nat) : GW := ⟨ei S y, 0⟩

def dl (y : Nat) : GW := if (chiCh S).f (y : Nat) = ⟨-1, -1⟩ then 1 else 0

def F0 (y : Nat) : GW := if y = 0 then 0 else 1

theorem chi_decomp {y : Nat} (hy : y < S.p) :
    (chiCh S).f (y : Nat) = F0 y - L0 * eg S y + 3 * (V0 * dl S y) := by
  by_cases h0 : y = 0
  · subst h0
    have hz : (chiCh S).f (((0 : Nat)) : Int) = 0 := ChW.f_zero (chiCh S)
    simp only [eg, ei, dl, F0, hz]
    decide
  · have hnd : ¬ S.P ∣ ((y : Nat) : Int) := fun h => by
      have := Int.le_of_dvd (by omega) h
      unfold Setting.P at this; omega
    have hc : ((chiCh S).f (y : Nat)).IsCube := by
      rcases chi_cases S (y : Nat) with h | h
      · exact absurd ((chiCh S).zero_iff _ |>.1 h) hnd
      · exact h
    simp only [eg, ei, dl, F0, h0, ite_false]
    rcases hc with h | h | h <;> rw [h] <;> decide

theorem three_a : (3 : GW).a = 3 := rfl
theorem three_b : (3 : GW).b = 0 := rfl
theorem two_a : (2 : GW).a = 2 := rfl
theorem two_b : (2 : GW).b = 0 := rfl
theorem nine_a : (9 : GW).a = 9 := rfl
theorem nine_b : (9 : GW).b = 0 := rfl

theorem rsum_b_zero {F : Nat → GW} : ∀ n, (∀ x, x < n → (F x).b = 0) → (rsum F n).b = 0
  | 0, _ => rfl
  | n + 1, h => by
    rw [rsum_succ, GW.add_b, rsum_b_zero n (fun x hx => h x (by omega)), h n (by omega)]
    rfl

theorem rsum_F0 : rsum F0 S.p = (S.p : GW) - 1 := by
  have h : ∀ x, x < S.p → F0 x = 1 - (if x = 0 then 1 else 0) := by
    intro x _
    by_cases h0 : x = 0 <;> simp [F0, h0] <;> decide
  rw [rsum_congr h, rsum_sub, rsum_const_one, rsum_single 1 (p_pos (p := S.p))]

theorem eg_b (x : Nat) : (eg S x).b = 0 := rfl

theorem dl_b (x : Nat) : (dl S x).b = 0 := by
  unfold dl; split <;> rfl

theorem sum_eg : ∃ d : Int, rsum (eg S) S.p = ⟨3 * d, 0⟩ := by
  have h0 := sumχ S
  rw [rsum_congr (g := fun x => F0 x - L0 * eg S x + 3 * (V0 * dl S x))
    (fun x hx => chi_decomp S hx), rsum_add, rsum_sub, rsum_mul_left, rsum_mul_left, rsum_mul_left,
    rsum_F0] at h0
  have hb1 := rsum_b_zero (F := eg S) S.p (fun x _ => eg_b S x)
  have hb2 := rsum_b_zero (F := dl S) S.p (fun x _ => dl_b S x)
  generalize rsum (eg S) S.p = A at *
  generalize rsum (dl S) S.p = B at *
  unfold L0 V0 at h0
  have ha := congrArg GW.a h0
  have hb := congrArg GW.b h0
  simp only [GW.add_a, GW.add_b, GW.mul_a, GW.mul_b, GW.sub_a, GW.sub_b, natCast_a, natCast_b, three_a, three_b,
    one_a, one_b, zero_a, zero_b] at ha hb
  refine ⟨B.a, ?_⟩
  apply GW.ext'
  · show A.a = 3 * B.a
    grind
  · exact hb1

theorem L0_sq : L0 * L0 = 3 * V0 := by decide

theorem nine_mul_co (a : GA p GW) (z : Nat) : ((9 : GA p GW) * a).f z = 9 * a.f z := by
  have : (9 : GA p GW) = GA.C ((9 : Nat) : GW) := rfl
  rw [this, C_mul_co]; rfl

theorem Ee_eq : (ser F0 : GA S.p GW) = Nel - 1 := by
  apply GA.ext; intro z
  rw [ser_co, GA.sub_co, Nel_co, GA.one_co]
  unfold F0
  by_cases h : z % S.p = 0 <;> simp [h] <;> decide

theorem gauss_decomp :
    gauss (chiCh S) = ser F0 - GA.C L0 * ser (eg S) + 3 * (GA.C V0 * ser (dl S)) := by
  apply GA.ext; intro z
  rw [gauss_co, GA.add_co, GA.sub_co, ser_co, C_mul_co, ser_co, three_mul_co, C_mul_co, ser_co]
  exact chi_decomp S (Nat.mod_lt _ p_pos)

theorem hLL : (GA.C L0 : GA S.p GW) * GA.C L0 = 3 * GA.C V0 := by
  rw [C_mul_C]
  apply GA.ext; intro z
  rw [three_mul_co, GA.C_co, GA.C_co, L0_sq]
  by_cases h : z % S.p = 0
  · simp [h]
  · simp only [h, ite_false]; decide

theorem three_mod : 3 % S.p = 3 := Nat.mod_eq_of_lt (by have := p_ge S; omega)

theorem Ee_cube_co : ((ser F0 : GA S.p GW) ^ 3).f 3 = (S.p : GW) * S.p - 3 * S.p + 3 := by
  have hN := Nel_mul (p := S.p)
  have hCC : (GA.C (S.p : GW) : GA S.p GW) * GA.C (S.p : GW) = GA.C ((S.p : GW) * S.p) := C_mul_C _ _
  have : (ser F0 : GA S.p GW) ^ 3 =
      GA.C ((S.p : GW) * S.p) * Nel - 3 * (GA.C (S.p : GW) * Nel) + 3 * Nel - 1 := by
    rw [Ee_eq S]; simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
  rw [this]
  simp only [GA.add_co, GA.sub_co, C_mul_co, three_mul_co, Nel_co, GA.one_co, three_mod S]
  simp only [show (3 : Nat) ≠ 0 by decide, ite_false]
  grind

theorem EEH_co : ((ser F0 : GA S.p GW) * ser F0 * ser (eg S)).f 3 =
    ((S.p : GW) - 2) * rsum (eg S) S.p + eg S 3 := by
  have hN := Nel_mul (p := S.p)
  have hNH : (Nel : GA S.p GW) * ser (eg S) = GA.C (rsum (eg S) S.p) * Nel := by
    rw [Nel_mul_any]
    congr 2
    apply rsum_congr; intro y hy
    rw [ser_co, Nat.mod_eq_of_lt hy]
  have : (ser F0 : GA S.p GW) * ser F0 * ser (eg S) =
      GA.C (S.p : GW) * (GA.C (rsum (eg S) S.p) * Nel) - 2 * (GA.C (rsum (eg S) S.p) * Nel) + ser (eg S) := by
    rw [Ee_eq S]; grind
  rw [this]
  simp only [GA.add_co, GA.sub_co, C_mul_co, two_mul_co, Nel_co, ser_co, three_mod S]
  grind

theorem three_inj {x : Nat} (hx : x < S.p) (h : 3 % S.p = (x + x + x) % S.p) : x = 1 := by
  have h3 := three_mod S
  by_cases h0 : x = 0
  · subst h0; simp at h; omega
  · have h1 : (3 * x - 3) % S.p = 0 := by
      apply Nat.sub_mod_eq_zero_of_mod_eq
      rw [show 3 * x = x + x + x by omega]; exact h.symm
    have hd : S.p ∣ 3 * (x - 1) := by
      rw [show 3 * (x - 1) = 3 * x - 3 by omega]; exact Nat.dvd_of_mod_eq_zero h1
    rcases S.prime.dvd_mul hd with h2 | h2
    · exact absurd h2 (three_not_dvd S)
    · have := Nat.eq_zero_of_dvd_of_lt h2 (by omega)
      omega

theorem eg_one : eg S 1 = 0 := by
  have h1 : (chiCh S).f (((1 : Nat)) : Int) = 1 := ChW.one S.prime (chiCh S)
  simp only [eg, ei, h1]
  decide

theorem cube_co3 :
    (rsum (fun x => (GA.mono (eg S x) x : GA S.p GW) ^ 3) S.p).f 3 = 0 := by
  rw [rsum_co]
  rw [rsum_congr (g := fun _ => (0 : GW)) (fun x hx => by
    rw [mono_pow3, GA.mono_co]
    by_cases h : 3 % S.p = (x + x + x) % S.p
    · rw [ite_eq_left h, three_inj S hx h, eg_one S]; decide
    · rw [ite_eq_right h])]
  exact rsum_const_zero _

theorem main_cong (hprim : S.a % 3 = 2 ∧ S.b % 3 = 0) :
    ∃ t : GW, -S.pi = ((S.p : GW) * S.p - 3 * S.p + 3) - 3 * (L0 * eg S 3) + 9 * t := by
  obtain ⟨T, hT⟩ := expand (ser F0 : GA S.p GW) (ser (eg S)) (GA.C V0 * ser (dl S)) (GA.C L0) (GA.C V0)
    (hLL S)
  obtain ⟨r, hr⟩ := QuarticGauss.frob3 (fun x => (GA.mono (eg S x) x : GA S.p GW)) S.p
  obtain ⟨d, hd⟩ := sum_eg S
  have hg := CubicRecip.g_cube' S hprim
  rw [gauss_decomp S, hT] at hg
  have hHHH : (ser (eg S) : GA S.p GW) * ser (eg S) * ser (eg S) = ser (eg S) ^ 3 := by
    simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
  have hr' : (ser (eg S) : GA S.p GW) ^ 3 = rsum (fun x => (GA.mono (eg S x) x : GA S.p GW) ^ 3) S.p + 3 * r := hr
  rw [hHHH, hr'] at hg
  have h3 := congrArg (fun A : GA S.p GW => A.f 3) hg
  simp only [GA.add_co, GA.sub_co, three_mul_co, nine_mul_co, C_mul_C, C_mul_co, Dd_co, Ee_cube_co S,
    EEH_co S, cube_co3 S, three_mod S, hd] at h3
  simp only [show (3 : Nat) ≠ 0 by decide, ite_false] at h3
  refine ⟨T.f 3 - L0 * ((S.p : GW) - 2) * ⟨d, 0⟩ - L0 * V0 * r.f 3, ?_⟩
  have hd3 : (⟨3 * d, 0⟩ : GW) = 3 * ⟨d, 0⟩ := by
    apply GW.ext' <;> simp only [GW.mul_a, GW.mul_b, three_a, three_b] <;> omega
  rw [hd3] at h3
  clear hg hT hr hr' hHHH hd
  grind

theorem n_plus_e (hprim : S.a % 3 = 2 ∧ S.b % 3 = 0) {n : Int} (hb : S.b = 3 * n) :
    ∃ q : Int, n + ei S 3 = 3 * q := by
  obtain ⟨t, ht⟩ := main_cong S hprim
  have hb' := congrArg GW.b ht
  unfold L0 eg Setting.pi at hb'
  simp only [GW.neg_b, GW.add_b, GW.sub_b, GW.mul_b, GW.mul_a, natCast_a, natCast_b, three_a, three_b,
    nine_a, nine_b] at hb'
  exact ⟨-t.b, by omega⟩

theorem chi3_cube : (S.chi (ofInt 3)).IsCube := by
  have hnd : ¬ S.P ∣ S.phi (ofInt 3) := by
    rw [phi_ofInt]
    intro h
    have := Int.le_of_dvd (by omega) h
    unfold Setting.P at this
    have := p_ge S; omega
  exact (chi_spec S hnd).1

theorem chi3_eq {n q : Int} (h : n + ei S 3 = 3 * q) : S.chi (ofInt 3) = omPow (2 * n) := by
  have hf : (chiCh S).f (((3 : Nat)) : Int) = S.chi (ofInt 3) := rfl
  have hc := chi3_cube S
  unfold ei at h
  rw [hf] at h
  rcases hc with h1 | h1 | h1 <;> rw [h1] at h ⊢
  · simp only [show ((⟨1, 0⟩ : GW) = ⟨0, 1⟩) = False by decide,
      show ((⟨1, 0⟩ : GW) = ⟨-1, -1⟩) = False by decide, ite_false] at h
    unfold omPow
    have : (2 * n) % 3 = 0 := by omega
    simp [this]
  · simp only [ite_true] at h
    unfold omPow
    have : (2 * n) % 3 = 1 := by omega
    simp [this]
  · simp only [show ((⟨-1, -1⟩ : GW) = ⟨0, 1⟩) = False by decide, ite_false, ite_true] at h
    unfold omPow
    have : (2 * n) % 3 = 2 := by omega
    simp [this]

theorem om_pow : ∀ k : Nat, om ^ k = omPow (k : Int)
  | 0 => by decide
  | k + 1 => by
    rw [GW.pow_succ', om_pow k]
    unfold omPow
    rcases (by omega : (k : Int) % 3 = 0 ∨ (k : Int) % 3 = 1 ∨ (k : Int) % 3 = 2) with h | h | h
    · have h2 : ((k + 1 : Nat) : Int) % 3 = 1 := by omega
      simp only [h, h2]; decide
    · have h2 : ((k + 1 : Nat) : Int) % 3 = 2 := by omega
      simp only [h, h2]; decide
    · have h2 : ((k + 1 : Nat) : Int) % 3 = 0 := by omega
      simp only [h, h2]; decide

theorem cube_sq {u : GW} (hu : u.IsCube) {A B C : Int} (h : u * u = omPow A * omPow B)
    (hC : C % 3 = (2 * B - A) % 3) : u = omPow C := by
  unfold omPow at h ⊢
  rcases (by omega : A % 3 = 0 ∨ A % 3 = 1 ∨ A % 3 = 2) with hA | hA | hA <;>
  rcases (by omega : B % 3 = 0 ∨ B % 3 = 1 ∨ B % 3 = 2) with hB | hB | hB <;>
  rcases (by omega : C % 3 = 0 ∨ C % 3 = 1 ∨ C % 3 = 2) with hC' | hC' | hC' <;>
  rcases hu with rfl | rfl | rfl <;>
  first
    | (exfalso; omega)
    | (simp only [hA, hB, hC'] at h ⊢; revert h; decide)
    | (simp only [hA, hB, hC'] at h ⊢; first | rfl | (revert h; decide))

theorem chi_lam_cube : (S.chi ⟨1, -1⟩).IsCube := by
  have hnd : ¬ S.P ∣ S.phi ⟨1, -1⟩ := by
    intro h
    obtain ⟨γ, hγ⟩ := (phi_dvd_iff S _).1 h
    have hn := GW.norm_mul S.pi γ
    rw [← hγ, pi_norm S] at hn
    have h3 : (⟨1, -1⟩ : GW).norm = 3 := by decide
    rw [h3] at hn
    have : (S.p : Int) ∣ 3 := ⟨γ.norm, hn⟩
    have := Int.le_of_dvd (by omega) this
    have := p_ge S; omega
  exact (chi_spec S hnd).1

theorem chi_lam_sq : S.chi ⟨1, -1⟩ * S.chi ⟨1, -1⟩ = S.chi (ofInt 3) * omPow (S.m : Int) := by
  have e : (⟨1, -1⟩ * ⟨1, -1⟩ : GW) = ofInt (-1) * (ofInt 3 * om) := by decide
  rw [← CModel.chi_mul S, e, CModel.chi_mul S, CModel.chi_mul S, chi_omega S, om_pow]
  have h1 : S.chi (ofInt (-1)) = 1 := chi_neg_one S
  rw [h1]; grind

/-- **The supplement at 3 of cubic reciprocity.** For `π = (3m - 1) + 3nω` primary of prime norm `p ≡ 1 (mod 3)`:
`((1 - ω)/π)₃ = ω^{2m}` and `(3/π)₃ = ω^{2n}` -/
theorem supp_proved (hprim : S.a % 3 = 2 ∧ S.b % 3 = 0) {m n : Int} (ha : S.a = 3 * m - 1)
    (hb : S.b = 3 * n) : Supp S m n := by
  obtain ⟨q, hq⟩ := n_plus_e S hprim hb
  have h3 := chi3_eq S hq
  refine ⟨?_, h3⟩
  have hsq := chi_lam_sq S
  rw [h3] at hsq
  have hM : ∃ k : Int, (S.m : Int) = 3 * k - 2 * m + n := by
    refine ⟨m * m - m * n + n * n, ?_⟩
    have h1 := S.norm
    have h2 := S.mod3
    have h4 : 3 * (S.m : Int) = (S.p : Int) - 1 := by unfold Setting.m; omega
    rw [ha, hb] at h1
    grind
  obtain ⟨k, hk⟩ := hM
  exact cube_sq (chi_lam_cube S) hsq (by omega)

end setting

theorem supp7_proved : Supp T7 1 1 := supp_proved T7 (by decide) (by decide) (by decide)
theorem supp127_proved : Supp T127 (-2) 2 := supp_proved T127 (by decide) (by decide) (by decide)

end ThetaLaws.Congruent.CubicSuppProof

#print axioms ThetaLaws.Congruent.CubicSuppProof.ser_co
#print axioms ThetaLaws.Congruent.CubicSuppProof.Nel_mul_any
#print axioms ThetaLaws.Congruent.CubicSuppProof.expand
#print axioms ThetaLaws.Congruent.CubicSuppProof.chi_decomp
#print axioms ThetaLaws.Congruent.CubicSuppProof.three_a
#print axioms ThetaLaws.Congruent.CubicSuppProof.three_b
#print axioms ThetaLaws.Congruent.CubicSuppProof.two_a
#print axioms ThetaLaws.Congruent.CubicSuppProof.two_b
#print axioms ThetaLaws.Congruent.CubicSuppProof.nine_a
#print axioms ThetaLaws.Congruent.CubicSuppProof.nine_b
#print axioms ThetaLaws.Congruent.CubicSuppProof.rsum_b_zero
#print axioms ThetaLaws.Congruent.CubicSuppProof.rsum_F0
#print axioms ThetaLaws.Congruent.CubicSuppProof.eg_b
#print axioms ThetaLaws.Congruent.CubicSuppProof.dl_b
#print axioms ThetaLaws.Congruent.CubicSuppProof.sum_eg
#print axioms ThetaLaws.Congruent.CubicSuppProof.L0_sq
#print axioms ThetaLaws.Congruent.CubicSuppProof.nine_mul_co
#print axioms ThetaLaws.Congruent.CubicSuppProof.Ee_eq
#print axioms ThetaLaws.Congruent.CubicSuppProof.gauss_decomp
#print axioms ThetaLaws.Congruent.CubicSuppProof.hLL
#print axioms ThetaLaws.Congruent.CubicSuppProof.three_mod
#print axioms ThetaLaws.Congruent.CubicSuppProof.Ee_cube_co
#print axioms ThetaLaws.Congruent.CubicSuppProof.EEH_co
#print axioms ThetaLaws.Congruent.CubicSuppProof.three_inj
#print axioms ThetaLaws.Congruent.CubicSuppProof.eg_one
#print axioms ThetaLaws.Congruent.CubicSuppProof.cube_co3
#print axioms ThetaLaws.Congruent.CubicSuppProof.main_cong
#print axioms ThetaLaws.Congruent.CubicSuppProof.n_plus_e
#print axioms ThetaLaws.Congruent.CubicSuppProof.chi3_cube
#print axioms ThetaLaws.Congruent.CubicSuppProof.chi3_eq
#print axioms ThetaLaws.Congruent.CubicSuppProof.om_pow
#print axioms ThetaLaws.Congruent.CubicSuppProof.cube_sq
#print axioms ThetaLaws.Congruent.CubicSuppProof.chi_lam_cube
#print axioms ThetaLaws.Congruent.CubicSuppProof.chi_lam_sq
#print axioms ThetaLaws.Congruent.CubicSuppProof.supp_proved
#print axioms ThetaLaws.Congruent.CubicSuppProof.supp7_proved
#print axioms ThetaLaws.Congruent.CubicSuppProof.supp127_proved
