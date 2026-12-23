import ThetaLaws.Ternary.InertBaseSum

/-!
# Law (254): Ш of the imaginary twists where 2 is inert, Steps 5 and 6 of `inert-254.md`

`d ∈ {11, 19, 43}`, `-m` a fundamental discriminant with `d ∤ m`, `m = 2^a n` with `a ∈ {0, 2, 3}` and `n` odd with the
odd primes `ps`. `I(m)` is the number of inert primes of `ps` plus `[8 ∣ m]` and `s(m)` the number of split primes of
`ps` with `a_p(E)` even. Each deep input is a named field of `Hyp`, in the page's form:

* `hBSD`, Step 1, Burungale–Flach, Corollary 2: `L(E', 1)/Ω(E') · #E'(ℚ)² = #Ш ∏_p c_p`, written with `lw = L(E', 1)/Ω(E')`,
  the product over `2`, `d` and the odd primes of `m`;
* `hT`, Step 2: `#E'(ℚ) = 1`;
* `hcp`, Step 3: `c_p = 2` at inert `p`, 4 at split `p` with `a_p` even, 1 at split `p` with `a_p` odd;
* `hc2`, `hcd`, `hRv`, Step 4: `c_2 = 1`, `c_d = 2`, `R(m) = 2` if `8 ∣ m` and 1 otherwise, with `hR`:
  `√(dm) L(E', 1)/Ω = R(m) L(E', 1)/Ω(E')`;
* `h190`: `√(dm) L(E', 1)/Ω = c_± g_±(m)²`, with `c_+` where `(-m/d) = 1` and `c_-` otherwise, and `hpos`: `L(E', 1) ≠ 0`;
* the symbol `(·/d)` is `leg : ℤ → Bool` (`true` is `-1`), multiplicative on integers prime to `d`, `(1/d) = 1`,
  `(-1/d) = (2/d) = -1` (`d ≡ 3 mod 8`), and `(p/d) = -1` exactly where `p` is inert (`hrec`, from reciprocity).

Proved:

* `prodc_eq`: `∏_{p ∣ m odd} c_p = 2^{#inert} 4^{s}`.
* `lam_eq`: `√(dm) L(E', 1)/Ω = 2^{1 + I + 2s} #Ш`, the first display of the page.
* `parity`, Step 5: `(-m/d) = 1` exactly when `I(m)` is odd, at `m` odd, `4n` and `8n'`.
* `law254`: `2^{1 + I + 2s} #Ш = c_± g_±(m)²`.
* `law254_sq`: with `c_+ = 4` and `c_- = 2` (`d = 11, 19`), `g_±(m) = 2^{⌊I/2⌋ + s} h` and `#Ш = h²`, that is
  `#Ш = (g_±(m)/2^{⌊I/2⌋ + s})²`.
* `model3_ok`, `model7896_ok`: a model of every hypothesis at `d = 11`: `m = 3` (`I = s = 0`, `#Ш = 1`) and
  `m = 7896 = 8·3·7·47` (7 inert, 47 split with `a_47 = -12` even, 3 split with `a_3 = -1` odd; `I = 2`, `s = 1`, `g = 4`,
  `#Ш = 1`), with `leg` the table of residues mod 11. The parities of `a_p` are from point counts of `E`; `g_±` and `#Ш` are the values the hypotheses need, not the values
  of `E'` (those are in `results/inert_sha.txt`).
* the `mutant_*` theorems change one hypothesis of a model and a conclusion fails: `c_d`, `c_2`, `R`, `c_p` at inert,
  split-even and split-odd `p`, `#E'(ℚ)`, `c_-`, and `(2/d) = 1`.

Not proved: Burungale–Flach's formula, Tate's algorithm, the torsion, PARI's local terms, (190) and the reciprocity
`(p/d)` versus the splitting of `p`.
-/

namespace ThetaLaws.Ternary.Inert254

open ThetaLaws.Ternary.InertBaseSum (ssum ssum_cons ssum_nil ssum_congr ssum_eq_parity)

def cnt (ps : List Nat) (f : Nat → Bool) : Nat := (ps.filter f).length

def prodc (ps : List Nat) (c : Nat → Nat) : Nat := (ps.map c).foldr (· * ·) 1

def prodI (ps : List Nat) : Int := (ps.map (fun p : Nat => (p : Int))).foldr (· * ·) 1

/-- `∏_{p ∈ ps} c_p = 2^{#inert} 4^{s}` -/
theorem prodc_eq (ps : List Nat) (inert aEven : Nat → Bool) (cp : Nat → Nat)
    (h : ∀ p ∈ ps, cp p = if inert p then 2 else if aEven p then 4 else 1) :
    prodc ps cp = 2 ^ cnt ps inert * 4 ^ cnt ps (fun p => !inert p && aEven p) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h' : ∀ q ∈ ps, cp q = if inert q then 2 else if aEven q then 4 else 1 :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    have e := ih h'
    have hp := h p List.mem_cons_self
    unfold prodc at e ⊢
    simp only [List.map_cons, List.foldr_cons]
    rw [e, hp]
    unfold cnt
    cases hi : inert p <;> cases ha : aEven p <;> simp [hi, ha, Nat.pow_succ] <;> grind

/-! ## The symbol `(·/d)` and Step 5 -/

structure LegHyp (leg : Int → Bool) (d : Int) : Prop where
  mul : ∀ a b : Int, a % d ≠ 0 → b % d ≠ 0 → leg (a * b) = xor (leg a) (leg b)
  prime : ∀ a b : Int, a % d ≠ 0 → b % d ≠ 0 → (a * b) % d ≠ 0
  one : leg 1 = false
  mone : leg (-1) = true
  two : leg 2 = true
  nz_one : (1 : Int) % d ≠ 0
  nz_mone : (-1 : Int) % d ≠ 0
  nz_two : (2 : Int) % d ≠ 0

theorem leg_prod {leg : Int → Bool} {d : Int} (h : LegHyp leg d) (ps : List Nat)
    (hps : ∀ p ∈ ps, (p : Int) % d ≠ 0) :
    prodI ps % d ≠ 0 ∧ leg (prodI ps) = ssum ps (fun p => leg (p : Int)) := by
  induction ps with
  | nil => exact ⟨h.nz_one, h.one⟩
  | cons p ps ih =>
    obtain ⟨h1, h2⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    have hp := hps p List.mem_cons_self
    refine ⟨h.prime _ _ hp h1, ?_⟩
    show leg ((p : Int) * prodI ps) = _
    rw [h.mul _ _ hp h1, ssum_cons, h2]

theorem leg_pow2 {leg : Int → Bool} {d : Int} (h : LegHyp leg d) (a : Nat) (ha : a = 0 ∨ a = 2 ∨ a = 3) :
    ((2 : Int) ^ a) % d ≠ 0 ∧ leg ((2 : Int) ^ a) = decide (a = 3) := by
  have h22 : ((2 : Int) * 2) % d ≠ 0 := h.prime _ _ h.nz_two h.nz_two
  have h222 : ((2 : Int) * 2 * 2) % d ≠ 0 := h.prime _ _ h22 h.nz_two
  rcases ha with rfl | rfl | rfl
  · exact ⟨h.nz_one, h.one⟩
  · have e : (2 : Int) ^ 2 = 2 * 2 := by decide
    rw [e, h.mul _ _ h.nz_two h.nz_two, h.two]
    exact ⟨h22, rfl⟩
  · have e : (2 : Int) ^ 3 = 2 * 2 * 2 := by decide
    rw [e, h.mul _ _ h22 h.nz_two, h.mul _ _ h.nz_two h.nz_two, h.two]
    exact ⟨h222, rfl⟩

/-! ## The data and hypotheses -/

structure Hyp where
  d : Int
  leg : Int → Bool
  a : Nat
  ps : List Nat
  inert : Nat → Bool
  aEven : Nat → Bool
  cp : Nat → Nat
  c2 : Nat
  cd : Nat
  R : Nat
  T : Nat
  Sha : Nat
  Lam : Nat
  lw : Nat
  gpm : Nat
  cplus : Nat
  cminus : Nat

namespace Hyp

/-- `I(m)`: the inert odd primes of `m`, plus 1 if `8 ∣ m` -/
def I (H : Hyp) : Nat := cnt H.ps H.inert + (if H.a = 3 then 1 else 0)

/-- `s(m)`: the split primes of `m` with `a_p(E)` even -/
def s (H : Hyp) : Nat := cnt H.ps (fun p => !H.inert p && H.aEven p)

/-- `(-m/d) = 1` -/
def plus (H : Hyp) : Bool := !(H.leg ((-1) * ((2 : Int) ^ H.a * prodI H.ps)))

def c (H : Hyp) : Nat := if H.plus then H.cplus else H.cminus

structure Ok (H : Hyp) : Prop where
  leg : LegHyp H.leg H.d
  ha : H.a = 0 ∨ H.a = 2 ∨ H.a = 3
  hps : ∀ p ∈ H.ps, (p : Int) % H.d ≠ 0
  hrec : ∀ p ∈ H.ps, H.leg (p : Int) = H.inert p
  hBSD : H.lw * H.T ^ 2 = H.Sha * (H.c2 * H.cd * prodc H.ps H.cp)
  hT : H.T = 1
  hcp : ∀ p ∈ H.ps, H.cp p = if H.inert p then 2 else if H.aEven p then 4 else 1
  hc2 : H.c2 = 1
  hcd : H.cd = 2
  hRv : H.R = if H.a = 3 then 2 else 1
  hR : H.Lam = H.R * H.lw
  h190 : H.Lam = H.c * H.gpm ^ 2
  hpos : 0 < H.Lam

end Hyp

open Hyp

/-- `√(dm) L(E', 1)/Ω = 2^{1 + I + 2s} #Ш`, Step 6 -/
theorem lam_eq {H : Hyp} (h : Ok H) : H.Lam = 2 ^ (1 + H.I + 2 * H.s) * H.Sha := by
  have hp := prodc_eq H.ps H.inert H.aEven H.cp h.hcp
  have h1 := h.hBSD
  rw [h.hT, h.hc2, h.hcd, hp] at h1
  rw [h.hR, h.hRv]
  have h4 : (4 : Nat) ^ cnt H.ps (fun p => !H.inert p && H.aEven p) =
      2 ^ (2 * cnt H.ps (fun p => !H.inert p && H.aEven p)) := by
    rw [Nat.pow_mul]
  rw [h4] at h1
  unfold Hyp.I Hyp.s
  by_cases h3 : H.a = 3
  · simp only [h3, ite_true]
    have : H.lw = H.Sha * (1 * 2 * (2 ^ cnt H.ps H.inert * 2 ^ (2 * cnt H.ps (fun p => !H.inert p && H.aEven p)))) := by
      simpa using h1
    rw [this]
    simp only [Nat.pow_add, Nat.pow_succ, Nat.pow_zero]
    grind
  · simp only [h3, ite_false]
    have : H.lw = H.Sha * (1 * 2 * (2 ^ cnt H.ps H.inert * 2 ^ (2 * cnt H.ps (fun p => !H.inert p && H.aEven p)))) := by
      simpa using h1
    rw [this]
    simp only [Nat.pow_add, Nat.pow_succ, Nat.pow_zero]
    grind

/-- **Step 5**: `(-m/d) = 1` exactly when `I(m)` is odd -/
theorem parity {H : Hyp} (h : Ok H) : H.plus = true ↔ H.I % 2 = 1 := by
  obtain ⟨hn1, hn2⟩ := leg_prod h.leg H.ps h.hps
  obtain ⟨hp1, hp2⟩ := leg_pow2 h.leg H.a h.ha
  have h5 : H.leg ((2 : Int) ^ H.a * prodI H.ps) =
      xor (decide (H.a = 3)) (ssum H.ps (fun p => H.leg (p : Int))) := by
    rw [h.leg.mul _ _ hp1 hn1, hp2, hn2]
  have hnz := h.leg.prime _ _ hp1 hn1
  have h6 : H.leg ((-1) * ((2 : Int) ^ H.a * prodI H.ps)) =
      xor true (H.leg ((2 : Int) ^ H.a * prodI H.ps)) := by
    rw [h.leg.mul _ _ h.leg.nz_mone hnz, h.leg.mone]
  have h7 : ssum H.ps (fun p => H.leg (p : Int)) = decide (cnt H.ps H.inert % 2 = 1) := by
    rw [ssum_congr (fun p hp => h.hrec p hp), ssum_eq_parity]
    rfl
  unfold Hyp.plus Hyp.I
  rw [h6, h5, h7]
  by_cases h3 : H.a = 3
  · by_cases hq : cnt H.ps H.inert % 2 = 1
    · have : (cnt H.ps H.inert + 1) % 2 ≠ 1 := by omega
      simp [h3, hq, this]
    · have : (cnt H.ps H.inert + 1) % 2 = 1 := by omega
      simp [h3, hq, this]
  · by_cases hq : cnt H.ps H.inert % 2 = 1
    · simp [h3, hq]
    · simp [h3, hq]

/-- `2^{1 + I + 2s} #Ш = c_± g_±(m)²` -/
theorem law254 {H : Hyp} (h : Ok H) : H.Sha * 2 ^ (1 + H.I + 2 * H.s) = H.c * H.gpm ^ 2 := by
  rw [Nat.mul_comm, ← lam_eq h, h.h190]

theorem two_pow_two_mul (n : Nat) : (2 : Nat) ^ (2 * n) = (2 ^ n) ^ 2 := by
  rw [Nat.mul_comm, Nat.pow_mul]

/-- at `d = 11, 19` (`c_+ = 4`, `c_- = 2`): `#Ш = (g_±(m)/2^{⌊I/2⌋ + s})²` -/
theorem law254_sq {H : Hyp} (h : Ok H) (hc : H.cplus = 4 ∧ H.cminus = 2) :
    ∃ k, H.gpm = 2 ^ (H.I / 2 + H.s) * k ∧ H.Sha = k ^ 2 := by
  have hl := law254 h
  have hpar := parity h
  have hsq : H.Sha * (2 ^ (H.I / 2 + H.s)) ^ 2 = H.gpm ^ 2 := by
    unfold Hyp.c at hl
    by_cases hp : H.plus = true
    · have hI : H.I % 2 = 1 := hpar.mp hp
      have e : 1 + H.I + 2 * H.s = 2 + 2 * (H.I / 2 + H.s) := by omega
      simp only [hp, ↓reduceIte] at hl
      rw [hc.1, e, Nat.pow_add, two_pow_two_mul] at hl
      have : (4 : Nat) * (H.Sha * (2 ^ (H.I / 2 + H.s)) ^ 2) = 4 * H.gpm ^ 2 := by
        rw [← hl]
        exact (Nat.mul_left_comm _ _ _).symm
      exact Nat.eq_of_mul_eq_mul_left (by decide) this
    · have hI : H.I % 2 = 0 := by
        have := mt hpar.mpr hp
        omega
      have e : 1 + H.I + 2 * H.s = 1 + 2 * (H.I / 2 + H.s) := by omega
      have hp' : H.plus = false := by simpa using hp
      simp only [hp', Bool.false_eq_true, ↓reduceIte] at hl
      rw [hc.2, e, Nat.pow_add, two_pow_two_mul] at hl
      have : (2 : Nat) * (H.Sha * (2 ^ (H.I / 2 + H.s)) ^ 2) = 2 * H.gpm ^ 2 := by
        rw [← hl]
        exact (Nat.mul_left_comm _ _ _).symm
      exact Nat.eq_of_mul_eq_mul_left (by decide) this
  have hdvd : (2 ^ (H.I / 2 + H.s)) ^ 2 ∣ H.gpm ^ 2 := ⟨H.Sha, by rw [← hsq, Nat.mul_comm]⟩
  obtain ⟨k, hk⟩ := (Nat.pow_dvd_pow_iff (by decide)).mp hdvd
  refine ⟨k, hk, ?_⟩
  rw [hk, Nat.mul_pow] at hsq
  have hpos : 0 < (2 ^ (H.I / 2 + H.s)) ^ 2 := Nat.pow_pos (Nat.pow_pos (by decide))
  exact Nat.eq_of_mul_eq_mul_left hpos (by rw [Nat.mul_comm] at hsq; exact hsq)

/-! ## Models at `d = 11` -/

section Models

/-- the non-residues mod 11 are 2, 6, 7, 8, 10 -/
def legTab11 (r : Int) : Bool := decide (r = 2 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 10)

def leg11 (a : Int) : Bool := legTab11 (a % 11)

theorem tab11 : ∀ x : Nat, x < 11 → ∀ y : Nat, y < 11 → x ≠ 0 → y ≠ 0 →
    ((x : Int) * y) % 11 ≠ 0 ∧ legTab11 (((x : Int) * y) % 11) = xor (legTab11 x) (legTab11 y) := by decide

theorem leg11_hyp : LegHyp leg11 11 where
  mul := by
    intro a b ha hb
    have hx : (a % 11).toNat < 11 := by omega
    have hy : (b % 11).toNat < 11 := by omega
    have hx0 : (a % 11).toNat ≠ 0 := by omega
    have hy0 : (b % 11).toNat ≠ 0 := by omega
    have ex : ((a % 11).toNat : Int) = a % 11 := Int.toNat_of_nonneg (by omega)
    have ey : ((b % 11).toNat : Int) = b % 11 := Int.toNat_of_nonneg (by omega)
    have := (tab11 _ hx _ hy hx0 hy0).2
    rw [ex, ey] at this
    unfold leg11
    rw [Int.mul_emod, this]
  prime := by
    intro a b ha hb
    have hx : (a % 11).toNat < 11 := by omega
    have hy : (b % 11).toNat < 11 := by omega
    have hx0 : (a % 11).toNat ≠ 0 := by omega
    have hy0 : (b % 11).toNat ≠ 0 := by omega
    have ex : ((a % 11).toNat : Int) = a % 11 := Int.toNat_of_nonneg (by omega)
    have ey : ((b % 11).toNat : Int) = b % 11 := Int.toNat_of_nonneg (by omega)
    have := (tab11 _ hx _ hy hx0 hy0).1
    rw [ex, ey] at this
    rwa [Int.mul_emod]
  one := by decide
  mone := by decide
  two := by decide
  nz_one := by decide
  nz_mone := by decide
  nz_two := by decide

/-- the model: `E = [0, -1, 1, -7, 10]` at `d = 11`; 7 is inert, 47 is split with `a_47 = -12` even, and 3, 5 are split
with `a_3 = -1`, `a_5 = -3` odd; `c_±` are 4 and 2; `g` and `#Ш` are the values the hypotheses need -/
def model (a : Nat) (ps : List Nat) (g Sha : Nat) : Hyp where
  d := 11
  leg := leg11
  a := a
  ps := ps
  inert := fun p => decide (p = 7)
  aEven := fun p => decide (p = 47)
  cp := fun p => if p = 7 then 2 else if p = 47 then 4 else 1
  c2 := 1
  cd := 2
  R := if a = 3 then 2 else 1
  T := 1
  Sha := Sha
  lw := Sha * (1 * 2 * prodc ps (fun p => if p = 7 then 2 else if p = 47 then 4 else 1))
  Lam := (if a = 3 then 2 else 1) * (Sha * (1 * 2 * prodc ps (fun p => if p = 7 then 2 else if p = 47 then 4 else 1)))
  gpm := g
  cplus := 4
  cminus := 2

/-- `m = 3`: `I = s = 0`, `(-3/11) = -1`, `√(11·3) L/Ω = 2 = 2 g²` with `g = 1` -/
def model3 : Hyp := model 0 [3] 1 1

/-- `m = 8 · 3 · 7 · 47 = 7896`: `I = 2`, `s = 1`, `(-m/11) = -1`, `2^5 #Ш = 2 g²` with `g = 4` -/
def model7896 : Hyp := model 3 [3, 7, 47] 4 1

theorem model3_ok : Ok model3 where
  leg := leg11_hyp
  ha := by decide
  hps := by decide
  hrec := by decide
  hBSD := by decide
  hT := rfl
  hcp := by decide
  hc2 := rfl
  hcd := rfl
  hRv := rfl
  hR := rfl
  h190 := by decide
  hpos := by decide

theorem model7896_ok : Ok model7896 where
  leg := leg11_hyp
  ha := by decide
  hps := by decide
  hrec := by decide
  hBSD := by decide
  hT := rfl
  hcp := by decide
  hc2 := rfl
  hcd := rfl
  hRv := rfl
  hR := rfl
  h190 := by decide
  hpos := by decide

/-- the conclusions on the models: `I = 0, s = 0, #Ш = 1` and `I = 2, s = 1, #Ш = 1`, `(-m/11) = -1` -/
theorem model3_values : model3.I = 0 ∧ model3.s = 0 ∧ model3.plus = false ∧ model3.Lam = 2 := by decide

theorem model7896_values : model7896.I = 2 ∧ model7896.s = 1 ∧ model7896.plus = false ∧ model7896.Lam = 32 := by decide

theorem model3_law : model3.Lam = 2 ^ (1 + model3.I + 2 * model3.s) * model3.Sha := lam_eq model3_ok

theorem model7896_law : model7896.Lam = 2 ^ (1 + model7896.I + 2 * model7896.s) * model7896.Sha :=
  lam_eq model7896_ok

theorem model7896_sq : ∃ k, model7896.gpm = 2 ^ (model7896.I / 2 + model7896.s) * k ∧ model7896.Sha = k ^ 2 :=
  law254_sq model7896_ok ⟨rfl, rfl⟩

/-! mutants: one local term changed on `model7896` (`a = 3`, `ps = [3, 7, 47]`, `#Ш = 1`), the BSD formula and
`hR` recomputing `√(dm) L/Ω`; the conclusion `√(dm) L/Ω = 2^{1 + I + 2s} #Ш = 32` fails -/

def lamOf (c2 cd R T Sha : Nat) (cpf : Nat → Nat) (ps : List Nat) : Nat := R * (Sha * (c2 * cd * prodc ps cpf) / T ^ 2)

def cpM (p : Nat) : Nat := if p = 7 then 2 else if p = 47 then 4 else 1

theorem lamOf_model : lamOf 1 2 2 1 1 cpM [3, 7, 47] = 32 := by decide

theorem mutant_cd : lamOf 1 1 2 1 1 cpM [3, 7, 47] ≠ 32 := by decide
theorem mutant_c2 : lamOf 2 2 2 1 1 cpM [3, 7, 47] ≠ 32 := by decide
theorem mutant_R : lamOf 1 2 1 1 1 cpM [3, 7, 47] ≠ 32 := by decide
theorem mutant_T : lamOf 1 2 2 2 1 cpM [3, 7, 47] ≠ 32 := by decide
theorem mutant_cp_inert : lamOf 1 2 2 1 1 (fun p => if p = 47 then 4 else 1) [3, 7, 47] ≠ 32 := by decide
theorem mutant_cp_even : lamOf 1 2 2 1 1 (fun p => if p = 7 then 2 else 1) [3, 7, 47] ≠ 32 := by decide
theorem mutant_cp_odd : lamOf 1 2 2 1 1 (fun p => if p = 7 then 2 else if p = 47 then 4 else 2) [3, 7, 47] ≠ 32 := by
  decide

/-- without the `[8 ∣ m]` in `I`, or without `s`, the exponent is wrong -/
theorem mutant_I : 2 ^ (1 + cnt [3, 7, 47] (fun p => decide (p = 7)) + 2 * model7896.s) ≠ 32 := by decide

theorem mutant_s : 2 ^ (1 + model7896.I + 2 * cnt [3, 7, 47] (fun p => !decide (p = 7) && false)) ≠ 32 := by decide

/-- `c_- = 8` in place of 2 (as at `d = 43`): `(190)` holds with `g = 2`, and `g` is not `2^{⌊I/2⌋ + s} k` -/
theorem mutant_cminus : (8 : Nat) * 2 ^ 2 = 32 ∧ ¬ ∃ k : Nat, 2 = 2 ^ (model7896.I / 2 + model7896.s) * k := by
  refine ⟨by decide, ?_⟩
  intro ⟨k, hk⟩
  have : model7896.I / 2 + model7896.s = 2 := by decide
  rw [this] at hk
  omega

/-- `(2/d) = 1` (`d = 7`, `m = 8`, `I = 1`): `(-8/7) = -1` while `I` is odd -/
def legTab7 (r : Int) : Bool := decide (r = 3 ∨ r = 5 ∨ r = 6)

theorem mutant_two : legTab7 ((-1 * ((2 : Int) ^ 3 * 1)) % 7) = true ∧ (1 : Nat) % 2 = 1 ∧ legTab7 2 = false := by decide

/-- no reciprocity: `7` marked split (`inert 7 = false`) though `(7/11) = -1`, `m = 7`: `I = 0` and `(-7/11) = 1` -/
theorem mutant_recip : leg11 7 = true ∧ cnt [7] (fun _ => false) % 2 = 0 ∧
    leg11 ((-1) * ((2 : Int) ^ 0 * prodI [7])) = false := by decide

end Models

end ThetaLaws.Ternary.Inert254

#print axioms ThetaLaws.Ternary.Inert254.prodc_eq
#print axioms ThetaLaws.Ternary.Inert254.lam_eq
#print axioms ThetaLaws.Ternary.Inert254.parity
#print axioms ThetaLaws.Ternary.Inert254.law254
#print axioms ThetaLaws.Ternary.Inert254.law254_sq
#print axioms ThetaLaws.Ternary.Inert254.leg11_hyp
#print axioms ThetaLaws.Ternary.Inert254.model3_ok
#print axioms ThetaLaws.Ternary.Inert254.model7896_ok
#print axioms ThetaLaws.Ternary.Inert254.model7896_sq
#print axioms ThetaLaws.Ternary.Inert254.mutant_cd
#print axioms ThetaLaws.Ternary.Inert254.mutant_cminus
#print axioms ThetaLaws.Ternary.Inert254.mutant_two
#print axioms ThetaLaws.Ternary.Inert254.mutant_recip
