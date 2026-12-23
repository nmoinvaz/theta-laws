import ThetaLaws.Ternary.Inert257
import ThetaLaws.Ternary.InertBaseSum

/-!
# Law (258): Steps 2 to 5

`proofs/inert-258.md`, Steps 2 to 5. As in `Inert257.lean`, the ambient space is `H = H¹(G_S, V) = 𝔽₂ⁿ` and a Selmer
group is the set of classes whose local classes lie in the lines (`selOf`). The classes at `q₁`, `q₂` are
`locT : H → 𝔽₂⁴`, coordinates `(u₁, r₁, u₂, r₂)` in a basis `(e_u, e_r)` of each `H¹(ℚ_q, V)`, `e_u` spanning
`H¹_ur` and `e_r` the line `ℓ_q` (the page: `H¹(ℚ_q, V) = ℓ_q ⊕ H¹_ur`, Step 4). So `urT = {r₁ = r₂ = 0}` is
`H¹_f(ℚ_T, E₀)` and `ellT = {u₁ = u₂ = 0}` is `ℓ_{q₁} ⊕ ℓ_{q₂}`, both of dimension 2 and meeting in 0.

* `one_prime` (the first half of Step 4): for one prime `q` with `φ_q = 0` on `A⁻`, from Lemma 3.2 and Kramer's parity
  (the comparison of `Inert257.comparison` with `t = 1`, `v_q = 0`): `dim S^{(q)} = a + 1`, `Sel₂(E^{(qn)}) = S^{(q)}`, so
  every class of `S^{(q)}` has its component at `q` in `ℓ_q`; every class of `S^{(q)} ∖ A⁻` has component `e_r` at `q`; and
  there is one.
* `Data258`, `Hyp258`: the data and named hypotheses. The finite data are `W` of size 4 (3 nonzero classes),
  `dim A⁻ = a` with `a = 2` at `d = 43, 163` and `a = 0` at `d = 11, 19, 67`, and the lines at 2 and `d` (`c2d0` for `E₀`,
  `c2dD` for `E^{(D)}`, equal by Lemma 2.10). The cited inputs are Lemma 3.2 (`lemma32T`, `lemma32_1`, `lemma32_2`)
  and Kramer's theorem (`kramerT`, `kramer_1`, `kramer_2`), with `Σ δ_v = 2` at `T = {q₁, q₂}` and `1` at one prime.
* `step3` (Step 3): `v = dim loc_T Sel₂(E₀)`, which is the rank of `(φ_{q₁}, φ_{q₂})` on `A⁻` (`v_eq`), satisfies
  `v ≤ a`, and with `d' = dim loc_T Sel₂(E^{(D)})`: `d₂(E^{(D)}) + v = a + d'` (that is `d₂ = a - v + d'`),
  `v + d' ≤ 2`, `v + d' ≡ 0`; so `v = 2` gives `d₂ = 0`, `v = 1` gives `d₂ = 2` (`a = 2`), and `a = 0` gives `v = 0`.
* `case_v0` (Step 4, `v = 0`): for classes `x₁ ∈ S^{(q₁)} ∖ A⁻`, `x₂ ∈ S^{(q₂)} ∖ A⁻`, with `c = [x₁ nonsquare at q₂]`,
  `c' = [x₂ nonsquare at q₁]`: `R = loc_T S^T` is the four classes `0, loc x₁, loc x₂, loc x₁ + loc x₂`, `c = c'`
  (`c_symm_parity`: the parity of Kramer's theorem), and `d₂ = a + 2` if `c = 0` and `d₂ = a` if `c = 1`. `c_indep`:
  `c` does not depend on the choice of `x₁`.
* `reciprocity` (Step 5): from the local pairing on each `H¹(ℚ_q, V)` (symmetric, bilinear, nondegenerate, `H¹_ur`
  isotropic) and `Σ_v ⟨x₁, x₂⟩_v = 0` with the terms at `v ∉ {q₁, q₂}` zero, `c = c'`.
* `table_258`: the table of the Theorem, row by row.

`mdl_*` are six models that meet every hypothesis, one per row of the table (`a = 0` with `c = 0, 1`; `a = 2` with
`v = 2`, `v = 1`, and `v = 0` with `c = 0, 1`); `pr0_pairing` is a local pairing that meets the axioms of `Pairing`. The
`mutant_*` theorems give the mixed case `c ≠ c'` (Kramer's parity fails; its terms do not add to 0), `c` ignored, `v`
computed on `W`, `a` wrong and a degenerate pairing, each failing.

Not proved: the hypotheses themselves (MR Lemmas 2.10, 2.11, 3.2 and Theorem 2.7, the script's `a` and `W`, and the
local pairing), Steps 1 and 2 of the page beyond the table of lines, and `c(q₁, q₂)` as a Frobenius condition.
-/

namespace ThetaLaws.Ternary.Inert258

open ThetaLaws.Ternary.F2Sum
open ThetaLaws.Ternary.Inert261Gen
open ThetaLaws.Ternary.Inert261Rank
open ThetaLaws.Ternary.Inert257Dim
open ThetaLaws.Ternary.Inert257

section Lines

def ur : Vec 2 → Bool := fun z => !z 1
def ell : Vec 2 → Bool := fun z => !z 0
def urT : Vec 4 → Bool := fun z => !z 1 && !z 3
def ellT : Vec 4 → Bool := fun z => !z 0 && !z 2

theorem ur_closed : Closed 2 ur := closed_of_B (by decide)
theorem ell_closed : Closed 2 ell := closed_of_B (by decide)
theorem urT_closed : Closed 4 urT := closed_of_B (by decide)
theorem ellT_closed : Closed 4 ellT := closed_of_B (by decide)

theorem ur_ell : ∀ z, ur z = true → ell z = true → z = zero 2 := fa2 (by decide)
theorem urT_ellT : ∀ z, urT z = true → ellT z = true → z = zero 4 := fa2 (by decide)

theorem dim_ur : dim 2 ur = 1 := by decide
theorem dim_ell : dim 2 ell = 1 := by decide
theorem dim_urT : dim 4 urT = 2 := by decide
theorem dim_ellT : dim 4 ellT = 2 := by decide

end Lines

section OnePrime
variable {n : Nat}

theorem dim_zero_of_img {p : Vec n → Bool} (hp : Closed n p) (h : ∀ x, p x = true → x = zero n) : dim n p = 0 := by
  have := cnt_zero_only hp h
  unfold dim
  rw [this]
  rfl

/-- the first half of Step 4: one prime `q`, `φ_q = 0` on `A⁻` -/
theorem one_prime {ssq : Vec n → Bool} {loc : Vec n → Vec 2} {A : Vec n → Bool}
    (hss : Closed n ssq) (hloc : ∀ x y, loc (vadd x y) = vadd (loc x) (loc y))
    (hA : ∀ x, selOf ssq loc ur x = A x) (hφ : ∀ x, A x = true → loc x = zero 2)
    (l32 : dim n ssq = dim n (kerOf ssq loc) + 1)
    (kr : (dim n (selOf ssq loc ell) + dim n (selOf ssq loc ur) + 1) % 2 = 0) :
    dim n ssq = dim n A + 1 ∧
    (∀ x, ssq x = true → ell (loc x) = true) ∧
    (∀ x, ssq x = true → A x = false → loc x 0 = false ∧ loc x 1 = true) ∧
    (∃ x, ssq x = true ∧ A x = false) := by
  obtain ⟨h1, h2, h3, h4⟩ := comparison (t := 1) hss hloc ur_closed ell_closed ur_ell l32 kr
  have hV : dim 2 (locImg ssq loc ur) = 0 := by
    apply dim_zero_of_img (closed_img (closed_sel hss hloc ur_closed) hloc)
    intro z hz
    obtain ⟨x, hx, rfl⟩ := (imgOf_iff _ _ z).mp hz
    exact hφ x (by rw [← hA x]; exact hx)
  have d0 := dim_sel hss hloc ur_closed
  have d1 := dim_sel hss hloc ell_closed
  have hsel : dim n (selOf ssq loc ell) = dim n ssq := by omega
  have hall : ∀ x, ssq x = true → selOf ssq loc ell x = true := by
    apply eq_of_cnt (p := selOf ssq loc ell) (q := ssq)
    · intro x hx
      unfold selOf at hx
      simp only [Bool.and_eq_true] at hx
      exact hx.1
    · rw [cnt_pow2 (closed_sel hss hloc ell_closed), cnt_pow2 hss, hsel]
  have hAeq : A = selOf ssq loc ur := funext fun x => (hA x).symm
  have hdimA : dim n ssq = dim n A + 1 := by
    rw [hAeq]
    omega
  refine ⟨hdimA, ?_, ?_, ?_⟩
  · intro x hx
    have := hall x hx
    unfold selOf at this
    simp only [Bool.and_eq_true] at this
    exact this.2
  · intro x hx hA'
    have hell : ell (loc x) = true := by
      have := hall x hx
      unfold selOf at this
      simp only [Bool.and_eq_true] at this
      exact this.2
    have h0 : loc x 0 = false := by
      unfold ell at hell
      simpa using hell
    refine ⟨h0, ?_⟩
    cases h1' : loc x 1
    · exfalso
      have hz : loc x = zero 2 := by
        funext i
        match i with
        | ⟨0, _⟩ => exact h0
        | ⟨1, _⟩ => exact h1'
      have : selOf ssq loc ur x = true := by
        unfold selOf
        rw [hx, hz]
        simp only [Bool.true_and]
        exact ur_closed.1
      rw [hA x] at this
      rw [this] at hA'
      exact absurd hA' (by simp)
    · rfl
  · refine Classical.byContradiction fun hcon => ?_
    have hc : ∀ x, ssq x = true → A x = true := by
      intro x hx
      refine Classical.byContradiction fun hf => ?_
      exact hcon ⟨x, hx, by simpa using hf⟩
    have hle : cnt n ssq ≤ cnt n (selOf ssq loc ur) := by
      apply cnt_mono
      intro x hx
      have hax := hc x hx
      rw [← hA x] at hax
      exact hax
    rw [cnt_pow2 hss, cnt_pow2 (closed_sel hss hloc ur_closed)] at hle
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
    omega

end OnePrime


/-! ## Step 3 and the case `v = 0` -/

section Data

def loc1 {n : Nat} (L : Vec n → Vec 4) (x : Vec n) : Vec 2 := fun i => if i = 0 then L x 0 else L x 1
def loc2 {n : Nat} (L : Vec n → Vec 4) (x : Vec n) : Vec 2 := fun i => if i = 0 then L x 2 else L x 3

theorem loc1_add {n : Nat} {L : Vec n → Vec 4} (hL : ∀ x y, L (vadd x y) = vadd (L x) (L y)) (x y : Vec n) :
    loc1 L (vadd x y) = vadd (loc1 L x) (loc1 L y) := by
  funext i
  show (if i = 0 then L (vadd x y) 0 else L (vadd x y) 1) = _
  rw [hL x y]
  simp only [loc1, vadd]
  split <;> rfl

theorem loc2_add {n : Nat} {L : Vec n → Vec 4} (hL : ∀ x y, L (vadd x y) = vadd (L x) (L y)) (x y : Vec n) :
    loc2 L (vadd x y) = vadd (loc2 L x) (loc2 L y) := by
  funext i
  show (if i = 0 then L (vadd x y) 2 else L (vadd x y) 3) = _
  rw [hL x y]
  simp only [loc2, vadd]
  split <;> rfl

theorem closed_notcoord {n m : Nat} {L : Vec n → Vec m} (hL : ∀ x y, L (vadd x y) = vadd (L x) (L y)) (k : Fin m) :
    Closed n (fun x => !(L x k)) := by
  constructor
  · simp [lin_zero hL, zero]
  · intro x y hx hy
    simp only [Bool.not_eq_true'] at hx hy ⊢
    rw [hL x y]
    simp only [vadd, hx, hy]
    rfl

/-- the data: the classes at `q₁, q₂` by a matrix, and the conditions at 2 and `d` for `E₀` and `E^{(D)}` -/
structure Data258 (n : Nat) where
  M : Mat 4 n
  c2d0 : Vec n → Bool
  c2dD : Vec n → Bool
  d : Nat

variable {n : Nat}

def Data258.locT (D : Data258 n) (x : Vec n) : Vec 4 := mulv D.M x

theorem Data258.locT_add (D : Data258 n) (x y : Vec n) : D.locT (vadd x y) = vadd (D.locT x) (D.locT y) :=
  mulv_vadd _ _ _

/-- `Sel₂(E₀) = A⁻` -/
def Data258.sel0 (D : Data258 n) (x : Vec n) : Bool := D.c2d0 x && urT (D.locT x)

/-- `Sel₂(E^{(D)})` -/
def Data258.selD (D : Data258 n) (x : Vec n) : Bool := D.c2dD x && ellT (D.locT x)

/-- the classes unramified at `q₁, q₂`: `W = H¹(G_{{2,d}}, V)` -/
def Data258.W (D : Data258 n) (x : Vec n) : Bool := urT (D.locT x)

/-- `S^{(q₁)}`: the conditions at 2 and `d`, unramified at `q₂`, none at `q₁` -/
def Data258.ssq1 (D : Data258 n) (x : Vec n) : Bool := D.c2d0 x && !(D.locT x 3)

def Data258.ssq2 (D : Data258 n) (x : Vec n) : Bool := D.c2d0 x && !(D.locT x 1)

structure Hyp258 (D : Data258 n) : Prop where
  c2d0_closed : Closed n D.c2d0
  /-- Lemma 2.10 at 2 and `d`: `H¹_f` is the same for `E₀` and `E^{(D)}` -/
  c2d_eq : ∀ x, D.c2dD x = D.c2d0 x
  hd : D.d = 11 ∨ D.d = 19 ∨ D.d = 43 ∨ D.d = 67 ∨ D.d = 163
  /-- `W` has 3 nonzero classes -/
  W_card : cnt n D.W = 4
  /-- the script: `dim A⁻ = a` -/
  a_data : (D.d = 43 ∨ D.d = 163 → dim n D.sel0 = 2) ∧ (D.d = 11 ∨ D.d = 19 ∨ D.d = 67 → dim n D.sel0 = 0)
  /-- MR Lemma 3.2 at `T = {q₁, q₂}` -/
  lemma32T : dim n D.c2d0 = dim n (kerOf D.c2d0 D.locT) + 2
  /-- MR Theorem 2.7 at `T = {q₁, q₂}`, `Σ δ_v = 2` -/
  kramerT : (dim n D.selD + dim n D.sel0 + 2) % 2 = 0
  /-- Lemma 3.2 and Theorem 2.7 for `E₀'` at `T = {q₁}` where `φ_{q₁} = 0` -/
  lemma32_1 : (∀ x, D.sel0 x = true → D.locT x 0 = false) →
    dim n D.ssq1 = dim n (kerOf D.ssq1 (loc1 D.locT)) + 1
  kramer_1 : (∀ x, D.sel0 x = true → D.locT x 0 = false) →
    (dim n (selOf D.ssq1 (loc1 D.locT) ell) + dim n (selOf D.ssq1 (loc1 D.locT) ur) + 1) % 2 = 0
  lemma32_2 : (∀ x, D.sel0 x = true → D.locT x 2 = false) →
    dim n D.ssq2 = dim n (kerOf D.ssq2 (loc2 D.locT)) + 1
  kramer_2 : (∀ x, D.sel0 x = true → D.locT x 2 = false) →
    (dim n (selOf D.ssq2 (loc2 D.locT) ell) + dim n (selOf D.ssq2 (loc2 D.locT) ur) + 1) % 2 = 0

variable {D : Data258 n}

theorem Hyp258.sel0_closed (H : Hyp258 D) : Closed n D.sel0 :=
  closed_sel (ss := D.c2d0) (loc := D.locT) (l := urT) H.c2d0_closed D.locT_add urT_closed

theorem Hyp258.selD_eq (H : Hyp258 D) : D.selD = selOf D.c2d0 D.locT ellT := by
  funext x
  unfold Data258.selD selOf
  rw [H.c2d_eq]

/-- `v`, the dimension of `loc_T Sel₂(E₀)` -/
def vOf (D : Data258 n) : Nat := dim 4 (locImg D.c2d0 D.locT urT)

/-- `d'`, the dimension of `loc_T Sel₂(E^{(D)})` -/
def dOf (D : Data258 n) : Nat := dim 4 (locImg D.c2d0 D.locT ellT)

/-- Step 3 -/
theorem step3 (H : Hyp258 D) :
    vOf D ≤ dim n D.sel0 ∧ dim n D.sel0 ≤ 2 ∧ vOf D + dOf D ≤ 2 ∧
    dim n D.selD + vOf D = dim n D.sel0 + dOf D ∧ (vOf D + dOf D) % 2 = 0 := by
  have hk := H.kramerT
  rw [H.selD_eq] at hk
  obtain ⟨_, h2, h3, h4⟩ := comparison (t := 2) H.c2d0_closed D.locT_add urT_closed ellT_closed urT_ellT
    H.lemma32T hk
  have d0 := dim_sel H.c2d0_closed D.locT_add urT_closed
  have hle : dim n D.sel0 ≤ 2 := by
    have : cnt n D.sel0 ≤ cnt n D.W := by
      apply cnt_mono
      intro x hx
      unfold Data258.sel0 at hx
      simp only [Bool.and_eq_true] at hx
      exact hx.2
    rw [H.W_card] at this
    have h4' : (4 : Nat) = 2 ^ 2 := rfl
    rw [h4', show cnt n D.sel0 = 2 ^ dim n D.sel0 from cnt_pow2 H.sel0_closed] at this
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp this
  rw [H.selD_eq]
  refine ⟨?_, hle, h2, h3, ?_⟩
  · unfold vOf
    have : dim n D.sel0 = dim n (kerOf D.c2d0 D.locT) + dim 4 (locImg D.c2d0 D.locT urT) := d0
    omega
  · unfold vOf dOf
    omega

end Data


section CaseV0

def vec4 (a b c d : Bool) : Vec 4 := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

theorem vec4_eq {z : Vec 4} {a b c d : Bool} (h0 : z 0 = a) (h1 : z 1 = b) (h2 : z 2 = c) (h3 : z 3 = d) :
    z = vec4 a b c d := by
  funext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

/-- the four classes `0, ℓx₁, ℓx₂, ℓx₁ + ℓx₂` with `ℓx₁ = (0, 1, c, 0)` and `ℓx₂ = (c', 0, 0, 1)` -/
def T4 (c12 c21 : Bool) (z : Vec 4) : Bool :=
  isZ 4 z || isZ 4 (vadd z (vec4 false true c12 false)) || isZ 4 (vadd z (vec4 c21 false false true)) ||
    isZ 4 (vadd z (vadd (vec4 false true c12 false) (vec4 c21 false false true)))

theorem cnt_T4 (c12 c21 : Bool) : cnt 4 (T4 c12 c21) = 4 := by cases c12 <;> cases c21 <;> decide

theorem cnt_VF_ff : cnt 4 (fun z => T4 false false z && ellT z) = 4 := by decide
theorem cnt_VF_tt : cnt 4 (fun z => T4 true true z && ellT z) = 1 := by decide
theorem cnt_VF_ft : cnt 4 (fun z => T4 false true z && ellT z) = 2 := by decide
theorem cnt_VF_tf : cnt 4 (fun z => T4 true false z && ellT z) = 2 := by decide

variable {n : Nat} {D : Data258 n}

theorem eq_zero_of_dim_zero {p : Vec n → Bool} (hp : Closed n p) (h : dim n p = 0) (z : Vec n)
    (hz : p z = true) : z = zero n := by
  refine Classical.byContradiction fun hne => ?_
  have h1 : cnt n (isZ n) = 1 := cnt_zero_only (closed_zero n) (fun x hx => (isZ_iff _ _).mp hx)
  have h2 : cnt n (isZ n) + 1 ≤ cnt n p := by
    apply cnt_succ_le (p := isZ n) (q := p) _ z hz
    · cases hzz : isZ n z
      · rfl
      · exact absurd ((isZ_iff _ _).mp hzz) hne
    · intro x hx
      rw [(isZ_iff _ _).mp hx]
      exact hp.1
  have h3 := cnt_pow2 hp
  rw [h] at h3
  simp at h3
  omega

theorem locImg_eq {ss : Vec n → Bool} {L : Vec n → Vec 4} (l : Vec 4 → Bool) (z : Vec 4) :
    locImg ss L l z = (imgOf ss L z && l z) := by
  rw [Bool.eq_iff_iff]
  unfold locImg
  rw [imgOf_iff, Bool.and_eq_true, imgOf_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    unfold selOf at hx
    simp only [Bool.and_eq_true] at hx
    exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩
  · rintro ⟨⟨x, hx, rfl⟩, hl⟩
    refine ⟨x, ?_, rfl⟩
    unfold selOf
    simp [hx, hl]

/-- `R = loc_T S^T` is the four classes of `x₁, x₂` -/
theorem R_eq {ss : Vec n → Bool} {L : Vec n → Vec 4} (hss : Closed n ss)
    (hL : ∀ x y, L (vadd x y) = vadd (L x) (L y)) (l32 : dim n ss = dim n (kerOf ss L) + 2)
    {x1 x2 : Vec n} (hx1 : ss x1 = true) (hx2 : ss x2 = true) {c12 c21 : Bool}
    (e1 : L x1 = vec4 false true c12 false) (e2 : L x2 = vec4 c21 false false true) :
    ∀ z, imgOf ss L z = T4 c12 c21 z := by
  have dR : dim n ss = dim n (kerOf ss L) + dim 4 (imgOf ss L) := dim_nullity hss hL
  have hR := closed_img hss hL
  have hcR : cnt 4 (imgOf ss L) = 4 := by
    rw [cnt_pow2 hR]
    have : dim 4 (imgOf ss L) = 2 := by omega
    rw [this]
  have sub : ∀ z, T4 c12 c21 z = true → imgOf ss L z = true := by
    intro z hz
    unfold T4 at hz
    simp only [Bool.or_eq_true, isZ_iff] at hz
    rcases hz with ((h | h) | h) | h
    · rw [h]; exact hR.1
    · rw [vadd_eq_zero h]
      exact (imgOf_iff _ _ _).mpr ⟨x1, hx1, e1⟩
    · rw [vadd_eq_zero h]
      exact (imgOf_iff _ _ _).mpr ⟨x2, hx2, e2⟩
    · rw [vadd_eq_zero h]
      exact (imgOf_iff _ _ _).mpr ⟨vadd x1 x2, hss.2 _ _ hx1 hx2, by rw [hL, e1, e2]⟩
  intro z
  cases hz : imgOf ss L z
  · cases ht : T4 c12 c21 z
    · rfl
    · have := sub z ht
      rw [hz] at this
      exact absurd this (by simp)
  · exact (eq_of_cnt sub (by rw [cnt_T4, hcR]) z hz).symm

theorem Hyp258.v0_zero (H : Hyp258 D) (hv : vOf D = 0) : ∀ x, D.sel0 x = true → D.locT x = zero 4 := by
  intro x hx
  have hc : Closed 4 (locImg D.c2d0 D.locT urT) :=
    closed_img (closed_sel H.c2d0_closed D.locT_add urT_closed) D.locT_add
  exact eq_zero_of_dim_zero hc hv (D.locT x) ((imgOf_iff _ _ _).mpr ⟨x, hx, rfl⟩)

theorem Hyp258.prime1 (H : Hyp258 D) (hv : vOf D = 0) :
    (∀ x, D.ssq1 x = true → D.sel0 x = false → D.locT x 0 = false ∧ D.locT x 1 = true) ∧
    (∃ x, D.ssq1 x = true ∧ D.sel0 x = false) := by
  have hz := H.v0_zero hv
  have hss : Closed n D.ssq1 := closed_and H.c2d0_closed (closed_notcoord D.locT_add 3)
  have hA : ∀ x, selOf D.ssq1 (loc1 D.locT) ur x = D.sel0 x := by
    intro x
    unfold selOf Data258.ssq1 Data258.sel0 ur urT loc1
    simp only [show ((1 : Fin 2) = 0) = False by decide, ite_false]
    generalize D.c2d0 x = a
    generalize D.locT x 1 = b
    generalize D.locT x 3 = c
    cases a <;> cases b <;> cases c <;> rfl
  have hφ : ∀ x, D.sel0 x = true → loc1 D.locT x = zero 2 := by
    intro x hx
    funext i
    simp only [loc1, hz x hx]
    split <;> rfl
  have h0 : ∀ x, D.sel0 x = true → D.locT x 0 = false := fun x hx => by rw [hz x hx]; rfl
  obtain ⟨_, _, h2, h3⟩ := one_prime hss (loc1_add D.locT_add) hA hφ (H.lemma32_1 h0) (H.kramer_1 h0)
  refine ⟨fun x hx hs => ?_, h3⟩
  have := h2 x hx hs
  simpa [loc1] using this

theorem Hyp258.prime2 (H : Hyp258 D) (hv : vOf D = 0) :
    (∀ x, D.ssq2 x = true → D.sel0 x = false → D.locT x 2 = false ∧ D.locT x 3 = true) ∧
    (∃ x, D.ssq2 x = true ∧ D.sel0 x = false) := by
  have hz := H.v0_zero hv
  have hss : Closed n D.ssq2 := closed_and H.c2d0_closed (closed_notcoord D.locT_add 1)
  have hA : ∀ x, selOf D.ssq2 (loc2 D.locT) ur x = D.sel0 x := by
    intro x
    unfold selOf Data258.ssq2 Data258.sel0 ur urT loc2
    simp only [show ((1 : Fin 2) = 0) = False by decide, ite_false]
    generalize D.c2d0 x = a
    generalize D.locT x 1 = b
    generalize D.locT x 3 = c
    cases a <;> cases b <;> cases c <;> rfl
  have hφ : ∀ x, D.sel0 x = true → loc2 D.locT x = zero 2 := by
    intro x hx
    funext i
    simp only [loc2, hz x hx]
    split <;> rfl
  have h0 : ∀ x, D.sel0 x = true → D.locT x 2 = false := fun x hx => by rw [hz x hx]; rfl
  obtain ⟨_, _, h2, h3⟩ := one_prime hss (loc2_add D.locT_add) hA hφ (H.lemma32_2 h0) (H.kramer_2 h0)
  refine ⟨fun x hx hs => ?_, h3⟩
  have := h2 x hx hs
  simpa [loc2] using this

/-- Step 4, `v = 0`: `c` does not depend on the choice of `x₁` -/
theorem c_indep (H : Hyp258 D) (hv : vOf D = 0) {x x' : Vec n} (hx : D.ssq1 x = true) (hx' : D.ssq1 x' = true)
    (h : D.sel0 x = false) (h' : D.sel0 x' = false) : D.locT x 2 = D.locT x' 2 := by
  have hz := H.v0_zero hv
  have hss : Closed n D.ssq1 := closed_and H.c2d0_closed (closed_notcoord D.locT_add 3)
  have p1 := (H.prime1 hv).1 x hx h
  have p2 := (H.prime1 hv).1 x' hx' h'
  have hs := hss.2 x x' hx hx'
  have hsel : D.sel0 (vadd x x') = true := by
    unfold Data258.sel0
    have e : D.locT (vadd x x') = vadd (D.locT x) (D.locT x') := D.locT_add x x'
    have c0 : D.c2d0 (vadd x x') = true := by
      unfold Data258.ssq1 at hs
      simp only [Bool.and_eq_true] at hs
      exact hs.1
    have a1 : D.locT (vadd x x') 1 = false := by rw [e]; simp only [vadd, p1.2, p2.2]; rfl
    have a3 : D.locT (vadd x x') 3 = false := by
      unfold Data258.ssq1 at hs
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
      exact hs.2
    simp [c0, urT, a1, a3]
  have := hz _ hsel
  have e : D.locT (vadd x x') = vadd (D.locT x) (D.locT x') := D.locT_add x x'
  have h2 : D.locT (vadd x x') 2 = false := by rw [this]; rfl
  rw [e] at h2
  simp only [vadd] at h2
  cases hx2 : D.locT x 2 <;> cases hx3 : D.locT x' 2 <;> simp_all

/-- Step 4, `v = 0`: the table -/
theorem case_v0 (H : Hyp258 D) (hv : vOf D = 0) :
    ∀ x1 x2, D.ssq1 x1 = true → D.sel0 x1 = false → D.ssq2 x2 = true → D.sel0 x2 = false →
      D.locT x1 2 = D.locT x2 0 ∧
      (D.locT x1 2 = false → dim n D.selD = dim n D.sel0 + 2) ∧
      (D.locT x1 2 = true → dim n D.selD = dim n D.sel0) := by
  intro x1 x2 h1 s1 h2 s2
  obtain ⟨_, st2, st3, st4, st5⟩ := step3 H
  have p1 := (H.prime1 hv).1 x1 h1 s1
  have p2 := (H.prime2 hv).1 x2 h2 s2
  have h1' := h1
  have h2' := h2
  unfold Data258.ssq1 at h1'
  unfold Data258.ssq2 at h2'
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1' h2'
  have e1 : D.locT x1 = vec4 false true (D.locT x1 2) false := vec4_eq p1.1 p1.2 rfl h1'.2
  have e2 : D.locT x2 = vec4 (D.locT x2 0) false false true := vec4_eq rfl h2'.2 p2.1 p2.2
  have hR := R_eq H.c2d0_closed D.locT_add H.lemma32T h1'.1 h2'.1 e1 e2
  have hVF : dOf D = dim 4 (fun z => T4 (D.locT x1 2) (D.locT x2 0) z && ellT z) := by
    unfold dOf
    have : locImg D.c2d0 D.locT ellT = fun z => T4 (D.locT x1 2) (D.locT x2 0) z && ellT z :=
      funext fun z => by rw [locImg_eq, hR]
    rw [this]
  rw [hv] at st4 st5
  generalize D.locT x1 2 = c12 at *
  generalize D.locT x2 0 = c21 at *
  cases c12 <;> cases c21
  · refine ⟨rfl, fun _ => ?_, fun h => absurd h (by simp)⟩
    have : dOf D = 2 := by rw [hVF]; unfold dim; rw [cnt_VF_ff]; rfl
    omega
  · exfalso
    have : dOf D = 1 := by rw [hVF]; unfold dim; rw [cnt_VF_ft]; rfl
    omega
  · exfalso
    have : dOf D = 1 := by rw [hVF]; unfold dim; rw [cnt_VF_tf]; rfl
    omega
  · refine ⟨rfl, fun h => absurd h (by simp), fun _ => ?_⟩
    have : dOf D = 0 := by rw [hVF]; unfold dim; rw [cnt_VF_tt]; rfl
    omega

end CaseV0


section Step5

open ThetaLaws.Ternary.InertBaseSum

def eu : Vec 2 := fun i => decide (i = 0)
def er : Vec 2 := fun i => decide (i = 1)

/-- a local pairing on `H¹(ℚ_q, V) = ⟨e_u, e_r⟩`: the cup product with the Weil pairing, symmetric and nondegenerate,
with `H¹_ur` isotropic since `H²_ur(ℚ_q, μ₂) = 0` -/
structure Pairing (pr : Vec 2 → Vec 2 → Bool) : Prop where
  add_left : ∀ z z' w, pr (vadd z z') w = xor (pr z w) (pr z' w)
  add_right : ∀ z w w', pr z (vadd w w') = xor (pr z w) (pr z w')
  symm : ∀ z w, pr z w = pr w z
  ur_iso : ∀ z w, ur z = true → ur w = true → pr z w = false
  nondeg : ∀ z, z ≠ zero 2 → ∃ w, pr z w = true

theorem Pairing.zero_right {pr : Vec 2 → Vec 2 → Bool} (P : Pairing pr) (z : Vec 2) : pr z (zero 2) = false := by
  have h := P.add_right z (zero 2) (zero 2)
  rw [vadd_self] at h
  generalize pr z (zero 2) = a at h
  revert a h; decide

theorem Pairing.zero_left {pr : Vec 2 → Vec 2 → Bool} (P : Pairing pr) (w : Vec 2) : pr (zero 2) w = false := by
  rw [P.symm]; exact P.zero_right w

theorem vec2_ext {z z' : Vec 2} (h0 : z 0 = z' 0) (h1 : z 1 = z' 1) : z = z' := by
  funext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

theorem vec2_cases (w : Vec 2) : w = zero 2 ∨ w = eu ∨ w = er ∨ w = vadd eu er := by
  cases h0 : w 0 <;> cases h1 : w 1
  · exact Or.inl (vec2_ext (by rw [h0]; rfl) (by rw [h1]; rfl))
  · exact Or.inr (Or.inr (Or.inl (vec2_ext (by rw [h0]; rfl) (by rw [h1]; rfl))))
  · exact Or.inr (Or.inl (vec2_ext (by rw [h0]; rfl) (by rw [h1]; rfl)))
  · exact Or.inr (Or.inr (Or.inr (vec2_ext (by rw [h0]; rfl) (by rw [h1]; rfl))))

theorem Pairing.eu_er {pr : Vec 2 → Vec 2 → Bool} (P : Pairing pr) : pr eu er = true := by
  have hne : eu ≠ zero 2 := fun h => absurd (congrFun h 0) (by decide)
  obtain ⟨w, hw⟩ := P.nondeg eu hne
  rcases vec2_cases w with h | h | h | h
  · rw [h, P.zero_right] at hw; exact absurd hw (by simp)
  · rw [h, P.ur_iso eu eu (by decide) (by decide)] at hw; exact absurd hw (by simp)
  · rw [h] at hw; exact hw
  · rw [h, P.add_right, P.ur_iso eu eu (by decide) (by decide)] at hw
    simpa using hw

theorem Pairing.er_eu {pr : Vec 2 → Vec 2 → Bool} (P : Pairing pr) : pr er eu = true := by
  rw [P.symm]; exact P.eu_er

theorem ssum_two (U : List Pl) (hU : U.Nodup) (hq1 : Pl.q 0 ∈ U) (hq2 : Pl.q 1 ∈ U) (tm : Pl → Bool)
    (others : ∀ v ∈ U, v ≠ Pl.q 0 → v ≠ Pl.q 1 → tm v = false) :
    ssum U tm = xor (tm (Pl.q 0)) (tm (Pl.q 1)) := by
  have step : ssum U tm = xor (ssum U (fun v => decide (v = Pl.q 0) && tm v))
      (ssum U (fun v => decide (v = Pl.q 1) && tm v)) := by
    rw [← ssum_xor]
    apply ssum_congr
    intro v hv
    by_cases h0 : v = Pl.q 0
    · subst h0
      simp
    · by_cases h1 : v = Pl.q 1
      · subst h1
        simp [h0]
      · rw [others v hv h0 h1]
        simp [h0, h1]
  rw [step, ssum_point U hU _ hq1, ssum_point U hU _ hq2]

/-- Step 5: `c(q₁, q₂) = c(q₂, q₁)` from reciprocity, with `x₁` at `(e_r, c e_u)` and `x₂` at `(c' e_u, e_r)` -/
theorem reciprocity {pr1 pr2 : Vec 2 → Vec 2 → Bool} (P1 : Pairing pr1) (P2 : Pairing pr2)
    {U : List Pl} (hU : U.Nodup) (hq1 : Pl.q 0 ∈ U) (hq2 : Pl.q 1 ∈ U) (tm : Pl → Bool)
    (recip : ssum U tm = false) (others : ∀ v ∈ U, v ≠ Pl.q 0 → v ≠ Pl.q 1 → tm v = false)
    (c12 c21 : Bool)
    (t1 : tm (Pl.q 0) = pr1 er (if c21 = true then eu else zero 2))
    (t2 : tm (Pl.q 1) = pr2 (if c12 = true then eu else zero 2) er) : c12 = c21 := by
  rw [ssum_two U hU hq1 hq2 tm others, t1, t2] at recip
  cases c12 <;> cases c21
  · rfl
  · simp [P1.er_eu, P2.zero_left] at recip
  · simp [P1.zero_right, P2.eu_er] at recip
  · rfl

end Step5


section Table
variable {n : Nat} {D : Data258 n}

/-- `x ↦ (φ_{q₁}(x), φ_{q₂}(x))`: the classes of `x` in `H¹_ur(ℚ_{q_i}, V) ≅ 𝔽₂` -/
def phiOf (D : Data258 n) (x : Vec n) : Vec 2 := fun i => if i = 0 then D.locT x 0 else D.locT x 2

theorem phiOf_add (D : Data258 n) (x y : Vec n) : phiOf D (vadd x y) = vadd (phiOf D x) (phiOf D y) := by
  funext i
  show (if i = 0 then D.locT (vadd x y) 0 else D.locT (vadd x y) 2) = _
  rw [D.locT_add x y]
  simp only [phiOf, vadd]
  split <;> rfl

theorem isZ4 (z : Vec 4) : isZ 4 z = (!z 0 && (!z 1 && (!z 2 && (!z 3 && true)))) := rfl
theorem isZ2 (z : Vec 2) : isZ 2 z = (!z 0 && (!z 1 && true)) := rfl

/-- `v` is the dimension of the image of `A⁻` under `(φ_{q₁}, φ_{q₂})` -/
theorem v_eq (H : Hyp258 D) : vOf D = dim 2 (imgOf D.sel0 (phiOf D)) := by
  have h1 : dim n D.sel0 = dim n (kerOf D.sel0 D.locT) + dim 4 (imgOf D.sel0 D.locT) :=
    dim_nullity H.sel0_closed D.locT_add
  have h2 : dim n D.sel0 = dim n (kerOf D.sel0 (phiOf D)) + dim 2 (imgOf D.sel0 (phiOf D)) :=
    dim_nullity H.sel0_closed (phiOf_add D)
  have hk : kerOf D.sel0 D.locT = kerOf D.sel0 (phiOf D) := by
    funext x
    unfold kerOf
    cases hx : D.sel0 x
    · rfl
    · have hu : urT (D.locT x) = true := by
        unfold Data258.sel0 at hx
        simp only [Bool.and_eq_true] at hx
        exact hx.2
      unfold urT at hu
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu
      simp only [Bool.true_and, isZ4, isZ2, phiOf, hu.1, hu.2]
      simp
  rw [hk] at h1
  unfold vOf
  show dim 4 (imgOf D.sel0 D.locT) = _
  omega

theorem Hyp258.v0_exist (H : Hyp258 D) (hv : vOf D = 0) :
    (∃ x, D.ssq1 x = true ∧ D.sel0 x = false) ∧ (∃ x, D.ssq2 x = true ∧ D.sel0 x = false) :=
  ⟨(H.prime1 hv).2, (H.prime2 hv).2⟩

/-- the Theorem of `inert-258.md`, row by row -/
theorem table_258 (H : Hyp258 D) :
    ((D.d = 11 ∨ D.d = 19 ∨ D.d = 67) → dim n D.sel0 = 0 ∧ vOf D = 0 ∧
      (∃ x, D.ssq1 x = true ∧ D.sel0 x = false) ∧ (∃ x, D.ssq2 x = true ∧ D.sel0 x = false) ∧
      ∀ x1 x2, D.ssq1 x1 = true → D.sel0 x1 = false → D.ssq2 x2 = true → D.sel0 x2 = false →
        (D.locT x1 2 = D.locT x2 0) ∧ (D.locT x1 2 = false → dim n D.selD = 2) ∧
        (D.locT x1 2 = true → dim n D.selD = 0)) ∧
    ((D.d = 43 ∨ D.d = 163) → dim n D.sel0 = 2 ∧
      (vOf D = 2 → dim n D.selD = 0) ∧ (vOf D = 1 → dim n D.selD = 2) ∧
      (vOf D = 0 → (∃ x, D.ssq1 x = true ∧ D.sel0 x = false) ∧ (∃ x, D.ssq2 x = true ∧ D.sel0 x = false) ∧
        ∀ x1 x2, D.ssq1 x1 = true → D.sel0 x1 = false → D.ssq2 x2 = true → D.sel0 x2 = false →
          (D.locT x1 2 = D.locT x2 0) ∧ (D.locT x1 2 = false → dim n D.selD = 4) ∧
          (D.locT x1 2 = true → dim n D.selD = 2))) := by
  obtain ⟨st1, st2, st3, st4, st5⟩ := step3 H
  constructor
  · intro hd
    have ha : dim n D.sel0 = 0 := H.a_data.2 hd
    have hv : vOf D = 0 := by omega
    refine ⟨ha, hv, (H.v0_exist hv).1, (H.v0_exist hv).2, fun x1 x2 a b c d => ?_⟩
    obtain ⟨e1, e2, e3⟩ := case_v0 H hv x1 x2 a b c d
    refine ⟨e1, fun h => ?_, fun h => ?_⟩
    · have := e2 h; omega
    · have := e3 h; omega
  · intro hd
    have ha : dim n D.sel0 = 2 := H.a_data.1 hd
    refine ⟨ha, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · omega
    · omega
    · refine ⟨(H.v0_exist h).1, (H.v0_exist h).2, fun x1 x2 a b c d => ?_⟩
      obtain ⟨e1, e2, e3⟩ := case_v0 H h x1 x2 a b c d
      refine ⟨e1, fun h => ?_, fun h => ?_⟩
      · have := e2 h; omega
      · have := e3 h; omega

/-- the parity of Kramer's theorem already gives `c = c'`: the mixed case has `d₂ = a + 1` -/
theorem c_symm_parity (H : Hyp258 D) (hv : vOf D = 0) {x1 x2 : Vec n} (h1 : D.ssq1 x1 = true)
    (s1 : D.sel0 x1 = false) (h2 : D.ssq2 x2 = true) (s2 : D.sel0 x2 = false) :
    D.locT x1 2 = D.locT x2 0 := (case_v0 H hv x1 x2 h1 s1 h2 s2).1

end Table


/-! ## Models and mutants -/

section Models

open ThetaLaws.Ternary.InertBaseSum (Pl ssum)

/-- the matrix with a 1 at each `(row, column)` of the list -/
def entries (n : Nat) (l : List (Nat × Nat)) : Mat 4 n := fun i j => l.any fun p => p.1 == i.val && p.2 == j.val

/-- coordinates `(w₁, w₂, y₁, y₂)`: `w` the classes of `W`, `y_i` ramified at `q_i`; `c = c(q₁, q₂) = c(q₂, q₁)`.
At `d = 11` (`a = 0`) the conditions at 2 and `d` kill `w`, whose classes have nonzero `φ` -/
def mdl_a0 (c : Bool) : Data258 4 :=
  ⟨entries 4 ([(0, 0), (2, 1), (1, 2), (3, 3)] ++ (if c then [(0, 3), (2, 2)] else [])),
   fun x => !x 0 && !x 1, fun x => !x 0 && !x 1, 11⟩

/-- at `d = 43` (`a = 2`) with `φ = 0` on `A⁻ = W` (`v = 0`) -/
def mdl_a2 (c : Bool) : Data258 4 :=
  ⟨entries 4 ([(1, 2), (3, 3)] ++ (if c then [(0, 3), (2, 2)] else [])), fun _ => true, fun _ => true, 43⟩

/-- `a = 2`, `v = 1`: coordinates `(w₁, w₂, y)`, `w₁` has `φ_{q₁} = 1`, `y` is ramified at `q₂` -/
def mdl_v1 : Data258 3 := ⟨entries 3 [(0, 0), (3, 2)], fun _ => true, fun _ => true, 43⟩

/-- `a = 2`, `v = 2`: `φ(w₁) = (1, 0)`, `φ(w₂) = (0, 1)` -/
def mdl_v2 : Data258 2 := ⟨entries 2 [(0, 0), (2, 1)], fun _ => true, fun _ => true, 43⟩

theorem mdl_a0_hyp (c : Bool) : Hyp258 (mdl_a0 c) := by
  cases c <;>
  exact { c2d0_closed := closed_of_B (p := fun x : Vec 4 => !x 0 && !x 1) (by decide), c2d_eq := fun _ => rfl,
          hd := by decide, W_card := by decide, a_data := by decide, lemma32T := by decide,
          kramerT := by decide, lemma32_1 := fun _ => by decide, kramer_1 := fun _ => by decide,
          lemma32_2 := fun _ => by decide, kramer_2 := fun _ => by decide }

theorem mdl_a2_hyp (c : Bool) : Hyp258 (mdl_a2 c) := by
  cases c <;>
  exact { c2d0_closed := closed_of_B (p := fun _ : Vec 4 => true) (by decide), c2d_eq := fun _ => rfl,
          hd := by decide, W_card := by decide, a_data := by decide, lemma32T := by decide,
          kramerT := by decide, lemma32_1 := fun _ => by decide, kramer_1 := fun _ => by decide,
          lemma32_2 := fun _ => by decide, kramer_2 := fun _ => by decide }

theorem mdl_v1_hyp : Hyp258 mdl_v1 where
  c2d0_closed := closed_of_B (p := fun _ : Vec 3 => true) (by decide)
  c2d_eq := fun _ => rfl
  hd := by decide
  W_card := by decide
  a_data := by decide
  lemma32T := by decide
  kramerT := by decide
  lemma32_1 := fun h => absurd (h (fun i => decide (i = 0)) (by decide)) (by decide)
  kramer_1 := fun h => absurd (h (fun i => decide (i = 0)) (by decide)) (by decide)
  lemma32_2 := fun _ => by decide
  kramer_2 := fun _ => by decide

theorem mdl_v2_hyp : Hyp258 mdl_v2 where
  c2d0_closed := closed_of_B (p := fun _ : Vec 2 => true) (by decide)
  c2d_eq := fun _ => rfl
  hd := by decide
  W_card := by decide
  a_data := by decide
  lemma32T := by decide
  kramerT := by decide
  lemma32_1 := fun h => absurd (h (fun i => decide (i = 0)) (by decide)) (by decide)
  kramer_1 := fun h => absurd (h (fun i => decide (i = 0)) (by decide)) (by decide)
  lemma32_2 := fun h => absurd (h (fun i => decide (i = 1)) (by decide)) (by decide)
  kramer_2 := fun h => absurd (h (fun i => decide (i = 1)) (by decide)) (by decide)

/-- the rows of the table on the models -/
theorem row_a0_c0 : dim 4 (mdl_a0 false).selD = 2 :=
  (((table_258 (mdl_a0_hyp false)).1 (Or.inl rfl)).2.2.2.2 (fun i => decide (i = 2)) (fun i => decide (i = 3))
    (by decide) (by decide) (by decide) (by decide)).2.1 (by decide)

theorem row_a0_c1 : dim 4 (mdl_a0 true).selD = 0 :=
  (((table_258 (mdl_a0_hyp true)).1 (Or.inl rfl)).2.2.2.2 (fun i => decide (i = 2)) (fun i => decide (i = 3))
    (by decide) (by decide) (by decide) (by decide)).2.2 (by decide)

theorem row_v2 : dim 2 mdl_v2.selD = 0 :=
  ((table_258 mdl_v2_hyp).2 (Or.inl rfl)).2.1 (by decide)

theorem row_v1 : dim 3 mdl_v1.selD = 2 :=
  ((table_258 mdl_v1_hyp).2 (Or.inl rfl)).2.2.1 (by decide)

theorem row_a2_c0 : dim 4 (mdl_a2 false).selD = 4 :=
  (((table_258 (mdl_a2_hyp false)).2 (Or.inl rfl)).2.2.2 (by decide)).2.2 (fun i => decide (i = 2))
    (fun i => decide (i = 3)) (by decide) (by decide) (by decide) (by decide) |>.2.1 (by decide)

theorem row_a2_c1 : dim 4 (mdl_a2 true).selD = 2 :=
  (((table_258 (mdl_a2_hyp true)).2 (Or.inl rfl)).2.2.2 (by decide)).2.2 (fun i => decide (i = 2))
    (fun i => decide (i = 3)) (by decide) (by decide) (by decide) (by decide) |>.2.2 (by decide)

/-- `v` is the rank of `(φ_{q₁}, φ_{q₂})` on `A⁻`: 0, 0, 1, 2 -/
theorem v_values : vOf (mdl_a0 false) = 0 ∧ vOf (mdl_a2 true) = 0 ∧ vOf mdl_v1 = 1 ∧ vOf mdl_v2 = 2 := by decide

/-- `d₂ = a - v + d'` on the models: `a, v, d', d₂` -/
theorem values : (dim 4 (mdl_a2 false).sel0, vOf (mdl_a2 false), dOf (mdl_a2 false), dim 4 (mdl_a2 false).selD) =
      (2, 0, 2, 4) ∧
    (dim 3 mdl_v1.sel0, vOf mdl_v1, dOf mdl_v1, dim 3 mdl_v1.selD) = (2, 1, 1, 2) ∧
    (dim 2 mdl_v2.sel0, vOf mdl_v2, dOf mdl_v2, dim 2 mdl_v2.selD) = (2, 2, 0, 0) := by decide

/-- the mixed case `c ≠ c'` (`c = 0`, `c' = 1`): `d₂ = a + 1`, so Kramer's parity fails, and so does reciprocity -/
def mdl_mixed : Data258 4 := ⟨entries 4 [(1, 2), (3, 3), (0, 3)], fun _ => true, fun _ => true, 43⟩

theorem mutant_mixed :
    dim 4 mdl_mixed.c2d0 = dim 4 (kerOf mdl_mixed.c2d0 mdl_mixed.locT) + 2 ∧
    dim 4 mdl_mixed.selD = dim 4 mdl_mixed.sel0 + 1 ∧
    ¬ ((dim 4 mdl_mixed.selD + dim 4 mdl_mixed.sel0 + 2) % 2 = 0) ∧
    mdl_mixed.locT (fun i => decide (i = 2)) 2 ≠ mdl_mixed.locT (fun i => decide (i = 3)) 0 := by decide

/-- `c` ignored (rank `a + 2` at `v = 0`) fails where `c = 1` -/
theorem mutant_c_ignored : dim 4 (mdl_a2 true).selD ≠ dim 4 (mdl_a2 true).sel0 + 2 := by decide

/-- `v` computed on `W` in place of `A⁻` (`d = 11`): it is 2, which would give `d₂ = 0`, and `d₂ = 2` -/
theorem mutant_v_on_W : dim 2 (imgOf (mdl_a0 false).W (phiOf (mdl_a0 false))) = 2 ∧ dim 4 (mdl_a0 false).sel0 = 0 ∧
    dim 4 (mdl_a0 false).selD = 2 := by decide

/-- `a` wrong: `d = 43` with `A⁻ = 0` -/
def mutant_a_data : Data258 4 := { mdl_a0 false with d := 43 }

theorem mutant_a : ¬ (mutant_a_data.d = 43 ∨ mutant_a_data.d = 163 → dim 4 mutant_a_data.sel0 = 2) := by decide

/-- the pairing `⟨z, w⟩ = z_u w_r + z_r w_u` meets the axioms of `Pairing` -/
def pr0 (z w : Vec 2) : Bool := xor (z 0 && w 1) (z 1 && w 0)

theorem pr0_pairing : Pairing pr0 where
  add_left := by
    intro z z' w
    simp only [pr0, vadd]
    generalize z 0 = a; generalize z 1 = b; generalize z' 0 = c; generalize z' 1 = d
    generalize w 0 = e; generalize w 1 = f
    revert a b c d e f; decide
  add_right := by
    intro z w w'
    simp only [pr0, vadd]
    generalize z 0 = a; generalize z 1 = b; generalize w 0 = c; generalize w 1 = d
    generalize w' 0 = e; generalize w' 1 = f
    revert a b c d e f; decide
  symm := by
    intro z w
    simp only [pr0]
    generalize z 0 = a; generalize z 1 = b; generalize w 0 = c; generalize w 1 = d
    revert a b c d; decide
  ur_iso := by
    intro z w hz hw
    simp only [ur, Bool.not_eq_true'] at hz hw
    simp [pr0, hz, hw]
  nondeg := by
    intro z hz
    cases h0 : z 0 <;> cases h1 : z 1
    · exact absurd (vec2_ext (by rw [h0]; rfl) (by rw [h1]; rfl)) hz
    · exact ⟨eu, by simp [pr0, h1, eu]⟩
    · exact ⟨er, by simp [pr0, h0, er]⟩
    · exact ⟨eu, by simp [pr0, h1, eu]⟩

/-- the zero pairing is degenerate -/
theorem mutant_pairing : ¬ Pairing (fun _ _ => false) := by
  intro h
  obtain ⟨w, hw⟩ := h.nondeg eu (fun e => absurd (congrFun e 0) (by decide))
  exact absurd hw (by simp)

/-- reciprocity on a model: `U = {q₁, q₂, 2, ∞}`, `c = c' = 1` -/
def Ureq : List Pl := [Pl.q 0, Pl.q 1, Pl.two, Pl.inf]

def tmReq : Pl → Bool
  | Pl.q _ => true
  | _ => false

theorem reciprocity_model : (true : Bool) = true :=
  reciprocity pr0_pairing pr0_pairing (U := Ureq) (by decide) (by decide) (by decide) tmReq (by decide)
    (by decide) true true (by decide) (by decide)

/-- the mixed case fails reciprocity: `c = 0`, `c' = 1` gives `tm q₁ = 1`, `tm q₂ = 0` and the sum is 1 -/
theorem mutant_reciprocity : ssum Ureq (fun v => match v with | Pl.q 0 => true | _ => false) ≠ false := by decide

end Models

end ThetaLaws.Ternary.Inert258

#print axioms ThetaLaws.Ternary.Inert258.one_prime
#print axioms ThetaLaws.Ternary.Inert258.step3
#print axioms ThetaLaws.Ternary.Inert258.v_eq
#print axioms ThetaLaws.Ternary.Inert258.c_indep
#print axioms ThetaLaws.Ternary.Inert258.case_v0
#print axioms ThetaLaws.Ternary.Inert258.reciprocity
#print axioms ThetaLaws.Ternary.Inert258.table_258
#print axioms ThetaLaws.Ternary.Inert258.mdl_a0_hyp
#print axioms ThetaLaws.Ternary.Inert258.mdl_a2_hyp
#print axioms ThetaLaws.Ternary.Inert258.mdl_v1_hyp
#print axioms ThetaLaws.Ternary.Inert258.mdl_v2_hyp
#print axioms ThetaLaws.Ternary.Inert258.row_a0_c0
#print axioms ThetaLaws.Ternary.Inert258.row_a0_c1
#print axioms ThetaLaws.Ternary.Inert258.row_v2
#print axioms ThetaLaws.Ternary.Inert258.row_v1
#print axioms ThetaLaws.Ternary.Inert258.row_a2_c0
#print axioms ThetaLaws.Ternary.Inert258.row_a2_c1
#print axioms ThetaLaws.Ternary.Inert258.mutant_mixed
#print axioms ThetaLaws.Ternary.Inert258.mutant_c_ignored
#print axioms ThetaLaws.Ternary.Inert258.mutant_v_on_W
#print axioms ThetaLaws.Ternary.Inert258.mutant_a
#print axioms ThetaLaws.Ternary.Inert258.pr0_pairing
#print axioms ThetaLaws.Ternary.Inert258.mutant_pairing
#print axioms ThetaLaws.Ternary.Inert258.reciprocity_model
#print axioms ThetaLaws.Ternary.Inert258.mutant_reciprocity
