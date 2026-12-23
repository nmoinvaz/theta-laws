import ThetaLaws.Congruent.Law34
import ThetaLaws.Congruent.JacobiModel

/-!
# A model of `QSym`: the quartic residue symbol at a primary prime of prime norm

`QSym S π` of `Law34.lean` is the quartic residue symbol `(α/π)₄` of `ℤ[i]`: `α^{(p-1)/4} ≡ (α/π)₄ (mod π)`, `0` if
`π ∣ α`. This file builds it at any `π = c + di` of prime norm `p ≡ 1 (mod 4)`, at `Jacobi.model`:
`QSym.model : QSym Jacobi.model π`.

`ℤ[i]/π ≅ ℤ/p` is the map `φ(x + yi) = x + yι` with `ι = -c d^{p-2}`, so `d ι ≡ -c` and `ι² ≡ -1 (mod p)`
(`phi_pi`, `iota_sq`). The symbol is the unit `u` with `φ(u) ≡ φ(α)^{(p-1)/4} (mod p)`, which exists since
`φ(α)^{p-1} ≡ 1` (Fermat) splits as `(z - 1)(z + 1)(z - ι)(z + ι)` and is unique since `φ` is injective on
`{±1, ±i}` (`unit_inj`). Then:

* `chi_euler`: `p ∣ φ(χ(α)) - φ(α)^{(p-1)/4}` when `π ∤ α`, and `chi_zero`: `χ(α) = 0` exactly when `p ∣ φ(α)`;
* `chi_zero_iff`: `p ∣ φ(α)` exactly when `π ∣ α` in `ℤ[i]`;
* the fields of `QSym`: multiplicativity, `(i/π)₄ = i^{(p-1)/4}` and `(a/π)₄² = (a/p)` with `(a/p) = jac a p` the
  Legendre symbol, by Euler's criterion `leg_euler`;
* `QSym.model_odd`, `QSym.model_even`, `QSym.model_two_supp`: the theorems of `Law34` at the model.

`QSym.model` and these theorems use only `propext`, `Classical.choice` and `Quot.sound`. See the section `Classical
inputs` of `docs/lean.md`.
-/

namespace ThetaLaws.Congruent

open ThetaLaws.Congruences GI

namespace QModel

theorem dsm {P x y u v : Int} (h1 : P ∣ x - y) (h2 : P ∣ u - v) : P ∣ x * u - y * v := by
  obtain ⟨k, hk⟩ := h1; obtain ⟨l, hl⟩ := h2
  exact ⟨k * u + y * l, by
    have e1 : x = y + P * k := by omega
    have e2 : u = v + P * l := by omega
    rw [e1, e2]; grind⟩

theorem dsp {P x y : Int} (h : P ∣ x - y) : ∀ k : Nat, P ∣ x ^ k - y ^ k
  | 0 => by simp
  | k + 1 => by rw [Int.pow_succ, Int.pow_succ]; exact dsm (dsp h k) h

theorem dst {P x y z : Int} (h1 : P ∣ x - y) (h2 : P ∣ y - z) : P ∣ x - z := by
  have := Int.dvd_add h1 h2; rwa [show x - y + (y - z) = x - z by omega] at this

theorem dss {P x y : Int} (h : P ∣ x - y) : P ∣ y - x := by
  have := Int.dvd_neg.2 h; rwa [show -(x - y) = y - x by omega] at this

theorem dsa {P x y u v : Int} (h1 : P ∣ x - y) (h2 : P ∣ u - v) : P ∣ (x + u) - (y + v) := by
  have := Int.dvd_add h1 h2; rwa [show x - y + (u - v) = (x + u) - (y + v) by omega] at this

/-- the data: `π = c + di` of prime norm `p ≡ 1 (mod 4)` -/
structure Setting where
  c : Int
  d : Int
  p : Nat
  prime : IsPrime p
  norm : c * c + d * d = p
  mod4 : p % 4 = 1

variable (S : Setting)

/-- `p` as an integer -/
def Setting.P : Int := (S.p : Int)

/-- the image of `i` in `ℤ/p` -/
def Setting.iota : Int := -S.c * S.d ^ (S.p - 2)

/-- the reduction `ℤ[i] → ℤ/π ≅ ℤ/p` -/
def Setting.phi (α : GI) : Int := α.re + α.im * S.iota

theorem p_ge : 5 ≤ S.p := by
  have h2 := S.prime.two_le; have h4 := S.mod4
  omega

theorem sqn (x : Int) : 0 ≤ x * x := by rw [← sq_natAbs]; exact Int.natCast_nonneg _

theorem prime_sq_sum {p : Nat} (hp5 : 5 ≤ p) {c d : Int} (hn : c * c + d * d = p) (hc : (p : Int) ∣ c)
    (hd : (p : Int) ∣ d) : False := by
  obtain ⟨k, hk⟩ := hc
  obtain ⟨l, hl⟩ := hd
  have h0 : (0 : Int) < p := by omega
  have e : (p : Int) * 1 = (p : Int) * ((p : Int) * (k * k + l * l)) := by
    rw [Int.mul_one]; conv => lhs; rw [← hn, hk, hl]
    grind
  have h1 := Int.eq_of_mul_eq_mul_left (by omega) e
  have hs : 0 ≤ k * k + l * l := by have := sqn k; have := sqn l; omega
  rcases Int.lt_or_eq_of_le hs with h | h
  · have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ k * k + l * l by omega) (Int.le_of_lt h0)
    have : (p : Int) * 1 ≤ (p : Int) * (k * k + l * l) := this
    omega
  · rw [← h] at h1; simp at h1

theorem not_dvd_d : ¬ S.P ∣ S.d := by
  intro h
  have hP : S.P ∣ S.c * S.c := by
    have : S.c * S.c = S.P - S.d * S.d := by have := S.norm; unfold Setting.P; omega
    rw [this]
    exact Int.dvd_sub (Int.dvd_refl _) (Int.dvd_mul_of_dvd_left h)
  have hc : (S.p : Int) ∣ S.c := (S.prime.int_dvd_mul hP).elim id id
  exact prime_sq_sum (p_ge S) S.norm hc h

theorem iota_mul : S.P ∣ S.d * S.iota + S.c := by
  have hnd : ¬ S.P ∣ S.d := not_dvd_d S
  have hf := fermat_int_unit S.prime hnd
  unfold Setting.P at hf ⊢
  have e : S.d * S.iota + S.c = -S.c * (S.d ^ (S.p - 1) - 1) := by
    unfold Setting.iota
    have : S.d ^ (S.p - 1) = S.d * S.d ^ (S.p - 2) := by
      rw [← Int.pow_succ']; congr 1; have := p_ge S; omega
    rw [this]; grind
  rw [e]
  exact Int.dvd_mul_of_dvd_right hf

theorem iota_sq : S.P ∣ S.iota * S.iota + 1 := by
  have hm := iota_mul S
  have hnd : ¬ S.P ∣ S.d := not_dvd_d S
  have h1 : S.P ∣ S.d * S.d * (S.iota * S.iota + 1) := by
    obtain ⟨k, hk⟩ := hm
    have hn := S.norm
    unfold Setting.P at hk ⊢
    have e : S.d * S.d * (S.iota * S.iota + 1) = (S.d * S.iota + S.c) * (S.d * S.iota - S.c) + S.p := by
      rw [← hn]; grind
    rw [e, hk]
    exact ⟨k * (S.d * S.iota - S.c) + 1, by grind⟩
  rcases S.prime.int_dvd_mul h1 with h | h
  · exact absurd (by rcases S.prime.int_dvd_mul h with h | h <;> exact h) hnd
  · exact h

theorem phi_mul (α β : GI) : S.P ∣ S.phi (α * β) - S.phi α * S.phi β := by
  have h := iota_sq S
  obtain ⟨k, hk⟩ := h
  refine ⟨-(α.im * β.im) * k, ?_⟩
  unfold Setting.phi
  simp only [GI.mul_re, GI.mul_im]
  have : S.iota * S.iota = S.P * k - 1 := by omega
  grind

theorem phi_pi : S.P ∣ S.phi ⟨S.c, S.d⟩ := by
  have := iota_mul S
  unfold Setting.phi
  simp only
  have e : S.c + S.d * S.iota = S.d * S.iota + S.c := by omega
  rw [e]; exact this

theorem phi_ofInt (a : Int) : S.phi (ofInt a) = a := by simp [Setting.phi, ofInt]

theorem phi_pow (α : GI) : ∀ k : Nat, S.P ∣ S.phi (α ^ k) - (S.phi α) ^ k
  | 0 => by
    have : S.phi (α ^ 0) = 1 := by
      show S.phi (ofInt 1) = 1
      exact phi_ofInt S 1
    rw [this]; simp
  | k + 1 => by
    rw [GI.pow_succ, Int.pow_succ]
    have h1 := phi_mul S (α ^ k) α
    have h2 := dsm (phi_pow α k) (show S.P ∣ S.phi α - S.phi α by simp)
    exact dst h1 h2

theorem unit_diff {A B : Int} (h : S.P ∣ A + B * S.iota) : S.P ∣ A * A + B * B := by
  have h2 := iota_sq S
  have h1 : S.P ∣ (A + B * S.iota) * (A - B * S.iota) := Int.dvd_mul_of_dvd_left h
  have e : A * A + B * B = (A + B * S.iota) * (A - B * S.iota) + B * B * (S.iota * S.iota + 1) := by grind
  rw [e]
  exact Int.dvd_add h1 (Int.dvd_mul_of_dvd_right h2)

/-- `φ` is injective on the units `±1, ±i` -/
theorem unit_inj {u w : GI} (hu : u.norm = 1) (hw : w.norm = 1) (h : S.P ∣ S.phi u - S.phi w) : u = w := by
  have h5 := p_ge S
  have key : S.P ∣ (u.re - w.re) * (u.re - w.re) + (u.im - w.im) * (u.im - w.im) := by
    apply unit_diff
    have e : S.phi u - S.phi w = (u.re - w.re) + (u.im - w.im) * S.iota := by unfold Setting.phi; grind
    rwa [e] at h
  have hP : (5 : Int) ≤ S.P := by unfold Setting.P; omega
  rcases GI.norm_one hu with rfl | rfl | rfl | rfl <;> rcases GI.norm_one hw with rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso; dsimp only at key
       have := Int.le_of_dvd (by decide) key
       omega)

theorem four_roots {z : Int} (h : S.P ∣ z ^ 4 - 1) :
    S.P ∣ z - 1 ∨ S.P ∣ z + 1 ∨ S.P ∣ z - S.iota ∨ S.P ∣ z + S.iota := by
  have h2 := iota_sq S
  have h1 : S.P ∣ (z - 1) * ((z + 1) * ((z - S.iota) * (z + S.iota))) := by
    have e : (z - 1) * ((z + 1) * ((z - S.iota) * (z + S.iota))) =
        (z ^ 4 - 1) + (S.iota * S.iota + 1) * (1 - z * z) := by
      simp only [Int.pow_succ, Int.pow_zero]; grind
    rw [e]
    exact Int.dvd_add h (Int.dvd_mul_of_dvd_left h2)
  rcases S.prime.int_dvd_mul h1 with h | h
  · exact Or.inl h
  rcases S.prime.int_dvd_mul h with h | h
  · exact Or.inr (Or.inl h)
  rcases S.prime.int_dvd_mul h with h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))


/-- `(p-1)/4` -/
def Setting.m : Nat := (S.p - 1) / 4

/-- the symbol: the unit `u` with `φ(u) ≡ φ(α)^m (mod p)`, and `0` when `p ∣ φ(α)` -/
def Setting.chi (α : GI) : GI :=
  if S.P ∣ S.phi α then ⟨0, 0⟩
  else if S.P ∣ S.phi α ^ S.m - 1 then ⟨1, 0⟩
  else if S.P ∣ S.phi α ^ S.m - S.iota then ⟨0, 1⟩
  else if S.P ∣ S.phi α ^ S.m + 1 then ⟨-1, 0⟩
  else ⟨0, -1⟩

theorem chi_zero {α : GI} (h : S.P ∣ S.phi α) : S.chi α = ⟨0, 0⟩ := by
  unfold Setting.chi; simp only [h, ↓reduceIte]

theorem z_four (α : GI) (h : ¬ S.P ∣ S.phi α) : S.P ∣ (S.phi α ^ S.m) ^ 4 - 1 := by
  have hf := fermat_int_unit S.prime h
  have e : (S.phi α ^ S.m) ^ 4 = S.phi α ^ (S.p - 1) := by
    rw [← Int.pow_mul]; congr 1; have := S.mod4; have := p_ge S; unfold Setting.m; omega
  rw [e]; exact hf

/-- the symbol is a unit congruent to `φ(α)^m` -/
theorem chi_spec {α : GI} (h : ¬ S.P ∣ S.phi α) :
    (S.chi α).norm = 1 ∧ S.P ∣ S.phi (S.chi α) - S.phi α ^ S.m := by
  have h4 := z_four S α h
  have hr := four_roots S h4
  unfold Setting.chi
  simp only [h, ↓reduceIte]
  by_cases h1 : S.P ∣ S.phi α ^ S.m - 1
  · simp only [h1, ↓reduceIte]
    refine ⟨by decide, ?_⟩
    have : S.phi ⟨1, 0⟩ = 1 := by simp [Setting.phi]
    rw [this]; exact dss h1
  by_cases h2 : S.P ∣ S.phi α ^ S.m - S.iota
  · simp only [h1, h2, ↓reduceIte]
    refine ⟨by decide, ?_⟩
    have : S.phi ⟨0, 1⟩ = S.iota := by simp [Setting.phi]
    rw [this]; exact dss h2
  by_cases h3 : S.P ∣ S.phi α ^ S.m + 1
  · simp only [h1, h2, h3, ↓reduceIte]
    refine ⟨by decide, ?_⟩
    have : S.phi ⟨-1, 0⟩ = -1 := by simp [Setting.phi]
    rw [this]
    have := Int.dvd_neg.2 h3
    rwa [show -(S.phi α ^ S.m + 1) = -1 - S.phi α ^ S.m by omega] at this
  · simp only [h1, h2, h3, ↓reduceIte]
    have h5 : S.P ∣ S.phi α ^ S.m + S.iota := by
      rcases hr with h | h | h | h
      · exact absurd h h1
      · exact absurd h h3
      · exact absurd h h2
      · exact h
    refine ⟨by decide, ?_⟩
    have : S.phi ⟨0, -1⟩ = -S.iota := by simp [Setting.phi]
    rw [this]
    have := Int.dvd_neg.2 h5
    rwa [show -(S.phi α ^ S.m + S.iota) = -S.iota - S.phi α ^ S.m by omega] at this

theorem dvd_phi_mul {α β : GI} (h : S.P ∣ S.phi α) : S.P ∣ S.phi (α * β) := by
  have h1 := phi_mul S α β
  have h2 : S.P ∣ S.phi α * S.phi β := Int.dvd_mul_of_dvd_left h
  have := Int.dvd_add h1 h2
  rwa [show S.phi (α * β) - S.phi α * S.phi β + S.phi α * S.phi β = S.phi (α * β) by omega] at this

theorem zero_mul' (x : GI) : (⟨0, 0⟩ : GI) * x = ⟨0, 0⟩ := by apply GI.ext' <;> simp
theorem mul_zero' (x : GI) : x * (⟨0, 0⟩ : GI) = ⟨0, 0⟩ := by apply GI.ext' <;> simp

theorem chi_mul (α β : GI) : S.chi (α * β) = S.chi α * S.chi β := by
  by_cases ha : S.P ∣ S.phi α
  · rw [chi_zero S ha, zero_mul', chi_zero S (dvd_phi_mul S ha)]
  by_cases hb : S.P ∣ S.phi β
  · have : S.P ∣ S.phi (α * β) := by
      have e : α * β = β * α := by apply GI.ext' <;> simp only [GI.mul_re, GI.mul_im] <;> grind
      rw [e]; exact dvd_phi_mul S hb
    rw [chi_zero S hb, mul_zero', chi_zero S this]
  have hab : ¬ S.P ∣ S.phi (α * β) := by
    intro h
    have h1 := phi_mul S α β
    have h2 : S.P ∣ S.phi α * S.phi β := by
      have := Int.dvd_sub h h1
      rwa [show S.phi (α * β) - (S.phi (α * β) - S.phi α * S.phi β) = S.phi α * S.phi β by omega] at this
    exact (S.prime.int_dvd_mul h2).elim ha hb
  obtain ⟨n1, s1⟩ := chi_spec S ha
  obtain ⟨n2, s2⟩ := chi_spec S hb
  obtain ⟨n3, s3⟩ := chi_spec S hab
  apply unit_inj S n3 (by rw [GI.norm_mul, n1, n2]; rfl)
  have t2 := dsp (phi_mul S α β) S.m
  have t3 : (S.phi α * S.phi β) ^ S.m = S.phi α ^ S.m * S.phi β ^ S.m := Int.mul_pow
  have t4 := dsm (dss s1) (dss s2)
  have t5 := dss (phi_mul S (S.chi α) (S.chi β))
  rw [t3] at t2
  exact dst s3 (dst t2 (dst t4 t5))

theorem norm_I_pow (k : Nat) : (I ^ k).norm = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [GI.pow_succ, GI.norm_mul, ih]; decide

theorem phi_I : S.phi I = S.iota := by simp [Setting.phi, I]

theorem not_dvd_iota : ¬ S.P ∣ S.iota := by
  intro h
  have h2 := iota_sq S
  have h3 : S.P ∣ S.iota * S.iota := Int.dvd_mul_of_dvd_left h
  have := Int.dvd_sub h2 h3
  rw [show S.iota * S.iota + 1 - S.iota * S.iota = 1 by omega] at this
  have := Int.le_of_dvd (by omega) this
  have := p_ge S
  unfold Setting.P at *
  omega

theorem chi_I : S.chi I = I ^ S.m := by
  have hn : ¬ S.P ∣ S.phi I := by rw [phi_I]; exact not_dvd_iota S
  obtain ⟨n1, s1⟩ := chi_spec S hn
  apply unit_inj S n1 (norm_I_pow S.m)
  rw [phi_I] at s1
  have t := dss (phi_pow S I S.m)
  rw [phi_I] at t
  exact dst s1 t

theorem chi_rat (a : Int) :
    S.chi (ofInt a) * S.chi (ofInt a) = ofInt (jac a S.p) := by
  have hodd : S.p % 2 = 1 := by have := S.mod4; omega
  by_cases h : S.P ∣ S.phi (ofInt a)
  · rw [phi_ofInt] at h
    rw [chi_zero S (by rw [phi_ofInt]; exact h), zero_mul', jac_prime S.prime]
    have : leg a S.p = 0 := (leg_zero_iff a S.p).2 (Int.emod_eq_zero_of_dvd h)
    rw [this]; rfl
  · have h' : ¬ S.P ∣ a := by rwa [phi_ofInt] at h
    obtain ⟨n1, s1⟩ := chi_spec S h
    rw [phi_ofInt] at s1
    rw [jac_prime S.prime]
    have hl := leg_sq_cases (a := a) (p := S.p) h'
    have hEu := leg_euler S.prime hodd a
    have hε : (ofInt (leg a S.p)).norm = 1 := by
      rcases hl with hl | hl <;> rw [hl] <;> decide
    apply unit_inj S (by rw [GI.norm_mul, n1]; rfl) hε
    rw [phi_ofInt]
    have t1 := phi_mul S (S.chi (ofInt a)) (S.chi (ofInt a))
    have t2 := dsm s1 s1
    have e : a ^ S.m * a ^ S.m = a ^ ((S.p - 1) / 2) := by
      rw [← Int.pow_add]; congr 1; have := S.mod4; have := p_ge S; unfold Setting.m; omega
    rw [e] at t2
    exact dst t1 (dst t2 hEu)

theorem pi_dvd_phi (γ : GI) : S.P ∣ S.phi (⟨S.c, S.d⟩ * γ) := dvd_phi_mul S (phi_pi S)

/-- `p ∣ φ(α)` exactly when `π ∣ α` in `ℤ[i]` -/
theorem phi_dvd_iff (α : GI) : S.P ∣ S.phi α ↔ ∃ γ : GI, α = ⟨S.c, S.d⟩ * γ := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    obtain ⟨r, hr⟩ := iota_mul S
    have hnd := not_dvd_d S
    have hdc : S.P ∣ S.d - S.iota * S.c := by
      have h1 : S.P ∣ S.d * (S.d - S.iota * S.c) := by
        have hn := S.norm
        unfold Setting.P at hr ⊢
        refine ⟨1 - r * S.c, ?_⟩
        have e : S.d * (S.d - S.iota * S.c) = (S.c * S.c + S.d * S.d) - S.c * (S.d * S.iota + S.c) := by grind
        rw [e, hn, hr]; grind
      exact (S.prime.int_dvd_mul h1).resolve_left hnd
    obtain ⟨u, hu⟩ := hdc
    have hA : S.P ∣ α.re * S.c + α.im * S.d := by
      refine ⟨k * S.c + α.im * u, ?_⟩
      unfold Setting.phi at hk
      have : α.re = S.P * k - α.im * S.iota := by omega
      rw [this]; grind
    have hB : S.P ∣ α.im * S.c - α.re * S.d := by
      refine ⟨α.im * r - k * S.d, ?_⟩
      unfold Setting.phi at hk
      have : α.re = S.P * k - α.im * S.iota := by omega
      rw [this]; grind
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    refine ⟨⟨a, b⟩, ?_⟩
    have hn := S.norm
    unfold Setting.P at ha hb
    have hne : (S.p : Int) ≠ 0 := by have := p_ge S; omega
    apply GI.ext'
    · simp only [GI.mul_re]
      have k1 : α.re * (S.p : Int) = (S.p : Int) * (S.c * a - S.d * b) := by
        have : α.re * (S.p : Int) = S.c * (α.re * S.c + α.im * S.d) - S.d * (α.im * S.c - α.re * S.d) := by
          rw [← hn]; grind
        rw [this, ha, hb]; grind
      exact Int.eq_of_mul_eq_mul_left hne (by rw [Int.mul_comm]; exact k1)
    · simp only [GI.mul_im]
      have k1 : α.im * (S.p : Int) = (S.p : Int) * (S.c * b + S.d * a) := by
        have : α.im * (S.p : Int) = S.c * (α.im * S.c - α.re * S.d) + S.d * (α.re * S.c + α.im * S.d) := by
          rw [← hn]; grind
        rw [this, ha, hb]; grind
      exact Int.eq_of_mul_eq_mul_left hne (by rw [Int.mul_comm]; exact k1)
  · rintro ⟨γ, rfl⟩
    exact pi_dvd_phi S γ

theorem chi_zero_iff (α : GI) : S.chi α = ⟨0, 0⟩ ↔ ∃ γ : GI, α = ⟨S.c, S.d⟩ * γ := by
  rw [← phi_dvd_iff]
  constructor
  · intro h
    refine Classical.byContradiction fun hn => ?_
    have := (chi_spec S hn).1
    rw [h] at this
    exact absurd this (by decide)
  · exact chi_zero S

/-- Euler's criterion for the quartic symbol: `χ(α) ≡ α^{(p-1)/4} (mod π)` -/
theorem chi_euler (α : GI) : S.P ∣ S.phi (S.chi α) - S.phi α ^ S.m := by
  by_cases h : S.P ∣ S.phi α
  · rw [chi_zero S h]
    have : S.phi ⟨0, 0⟩ = 0 := by simp [Setting.phi]
    rw [this]
    have hm : 0 < S.m := by have := S.mod4; have := p_ge S; unfold Setting.m; omega
    obtain ⟨k, hk⟩ : ∃ k, S.m = k + 1 := ⟨S.m - 1, by omega⟩
    rw [hk, Int.pow_succ]
    have : S.P ∣ S.phi α ^ k * S.phi α := Int.dvd_mul_of_dvd_right h
    simpa using this
  · exact (chi_spec S h).2

end QModel

open QModel in
/-- **A model of the quartic symbol**: at `π` of prime norm `p ≡ 1 (mod 4)`, `(α/π)₄` is the unit `≡ α^{(p-1)/4}
(mod π)`, and `0` when `π ∣ α` -/
def QSym.model {π : GI} {p : Nat} (hp : IsPrime p) (hn : π.norm = p) (h4 : p % 4 = 1) :
    QSym Jacobi.model π :=
  let S : Setting := ⟨π.re, π.im, p, hp, by have := hn; unfold GI.norm at this; exact this, h4⟩
  have hna : π.norm.natAbs = p := by rw [hn]; rfl
  { χ := S.chi
    norm4 := by rw [hn]; omega
    mul := chi_mul S
    unit_i := by rw [hna]; exact chi_I S
    rat_sq := fun a => by rw [hna]; exact chi_rat S a }

/-! ## The theorems of `Law34` at the model, and values -/

section atModel

variable {π : GI} {p : Nat} (hp : IsPrime p) (hn : π.norm = p) (h4 : p % 4 = 1)

include hp hn h4

theorem QSym.model_two_supp :
    Jacobi.model.J 2 π.norm.natAbs = if (π.norm.natAbs - 1) / 4 % 2 = 0 then 1 else -1 :=
  (QSym.model hp hn h4).two_supp

theorem QSym.model_one_sub_i_four :
    (QSym.model hp hn h4).χ ⟨1, -1⟩ * (QSym.model hp hn h4).χ ⟨1, -1⟩ *
        ((QSym.model hp hn h4).χ ⟨1, -1⟩ * (QSym.model hp hn h4).χ ⟨1, -1⟩) =
      (QSym.model hp hn h4).χ I * (QSym.model hp hn h4).χ I * ofInt (Jacobi.model.J 2 π.norm.natAbs) :=
  (QSym.model hp hn h4).one_sub_i_four

theorem QSym.model_two_i :
    (QSym.model hp hn h4).χ ⟨0, 2⟩ * (QSym.model hp hn h4).χ ⟨0, 2⟩ =
      ofInt (Jacobi.model.J 2 π.norm.natAbs) * ((QSym.model hp hn h4).χ I * (QSym.model hp hn h4).χ I) :=
  (QSym.model hp hn h4).two_i

theorem QSym.model_odd :
    (QSym.model hp hn h4).χ I = (QSym.model hp hn h4).χ ⟨0, 2⟩ * I ^ ((π.norm.natAbs - 1) / 4) *
      ((QSym.model hp hn h4).χ ⟨1, -1⟩ * (QSym.model hp hn h4).χ ⟨1, -1⟩) * ofInt (Jacobi.model.J 2 π.norm.natAbs) :=
  (QSym.model hp hn h4).odd

theorem QSym.model_even :
    (QSym.model hp hn h4).χ (ofInt (-2)) = (QSym.model hp hn h4).χ ⟨0, 2⟩ * (QSym.model hp hn h4).χ ⟨0, 2⟩ *
      I ^ ((π.norm.natAbs - 1) / 4) * ((QSym.model hp hn h4).χ ⟨1, -1⟩ * (QSym.model hp hn h4).χ ⟨1, -1⟩) *
      ofInt (Jacobi.model.J 2 π.norm.natAbs) :=
  (QSym.model hp hn h4).even

end atModel

namespace QModel

theorem prime_of_bdd {p : Nat} (h2 : 2 ≤ p) (h : ∀ g, g < p + 1 → g ∣ p → g = 1 ∨ g = p) : IsPrime p :=
  ⟨h2, fun g hg => h g (by have := Nat.le_of_dvd (by omega) hg; omega) hg⟩

/-- `π = 1 + 2i`, `p = 5` -/
def S5 : Setting := ⟨1, 2, 5, prime_of_bdd (by decide) (by decide), by decide, by decide⟩

/-- `π = 3 + 2i`, `p = 13` -/
def S13 : Setting := ⟨3, 2, 13, prime_of_bdd (by decide) (by decide), by decide, by decide⟩

/-- `(i/π)₄ = i`, `(2/π)₄ = i` and `(1+i/π)₄ = -i` at `1 + 2i`; `(2/π)₄ = -i` at `3 + 2i` -/
theorem chi_values :
    S5.chi I = ⟨0, 1⟩ ∧ S5.chi ⟨2, 0⟩ = ⟨0, 1⟩ ∧ S5.chi ⟨1, 1⟩ = ⟨0, -1⟩ ∧ S5.chi ⟨1, 2⟩ = ⟨0, 0⟩ ∧
    S13.chi ⟨2, 0⟩ = ⟨0, -1⟩ ∧ S13.chi ⟨-1, 0⟩ = ⟨-1, 0⟩ ∧ S13.chi ⟨3, 2⟩ = ⟨0, 0⟩ := by decide

end QModel

end ThetaLaws.Congruent

#print axioms ThetaLaws.Congruent.QModel.dsm
#print axioms ThetaLaws.Congruent.QModel.dsp
#print axioms ThetaLaws.Congruent.QModel.dst
#print axioms ThetaLaws.Congruent.QModel.dss
#print axioms ThetaLaws.Congruent.QModel.dsa
#print axioms ThetaLaws.Congruent.QModel.Setting.P
#print axioms ThetaLaws.Congruent.QModel.Setting.iota
#print axioms ThetaLaws.Congruent.QModel.Setting.phi
#print axioms ThetaLaws.Congruent.QModel.p_ge
#print axioms ThetaLaws.Congruent.QModel.sqn
#print axioms ThetaLaws.Congruent.QModel.prime_sq_sum
#print axioms ThetaLaws.Congruent.QModel.not_dvd_d
#print axioms ThetaLaws.Congruent.QModel.iota_mul
#print axioms ThetaLaws.Congruent.QModel.iota_sq
#print axioms ThetaLaws.Congruent.QModel.phi_mul
#print axioms ThetaLaws.Congruent.QModel.phi_pi
#print axioms ThetaLaws.Congruent.QModel.phi_ofInt
#print axioms ThetaLaws.Congruent.QModel.phi_pow
#print axioms ThetaLaws.Congruent.QModel.unit_diff
#print axioms ThetaLaws.Congruent.QModel.unit_inj
#print axioms ThetaLaws.Congruent.QModel.four_roots
#print axioms ThetaLaws.Congruent.QModel.Setting.m
#print axioms ThetaLaws.Congruent.QModel.Setting.chi
#print axioms ThetaLaws.Congruent.QModel.chi_zero
#print axioms ThetaLaws.Congruent.QModel.z_four
#print axioms ThetaLaws.Congruent.QModel.chi_spec
#print axioms ThetaLaws.Congruent.QModel.dvd_phi_mul
#print axioms ThetaLaws.Congruent.QModel.zero_mul'
#print axioms ThetaLaws.Congruent.QModel.mul_zero'
#print axioms ThetaLaws.Congruent.QModel.chi_mul
#print axioms ThetaLaws.Congruent.QModel.norm_I_pow
#print axioms ThetaLaws.Congruent.QModel.phi_I
#print axioms ThetaLaws.Congruent.QModel.not_dvd_iota
#print axioms ThetaLaws.Congruent.QModel.chi_I
#print axioms ThetaLaws.Congruent.QModel.chi_rat
#print axioms ThetaLaws.Congruent.QModel.pi_dvd_phi
#print axioms ThetaLaws.Congruent.QModel.phi_dvd_iff
#print axioms ThetaLaws.Congruent.QModel.chi_zero_iff
#print axioms ThetaLaws.Congruent.QModel.chi_euler
#print axioms ThetaLaws.Congruent.QSym.model
#print axioms ThetaLaws.Congruent.QSym.model_two_supp
#print axioms ThetaLaws.Congruent.QSym.model_one_sub_i_four
#print axioms ThetaLaws.Congruent.QSym.model_two_i
#print axioms ThetaLaws.Congruent.QSym.model_odd
#print axioms ThetaLaws.Congruent.QSym.model_even
#print axioms ThetaLaws.Congruent.QModel.prime_of_bdd
#print axioms ThetaLaws.Congruent.QModel.S5
#print axioms ThetaLaws.Congruent.QModel.S13
#print axioms ThetaLaws.Congruent.QModel.chi_values
