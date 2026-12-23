import ThetaLaws.Ternary.Inert257Dim

/-!
# Law (257): the comparison of Step 4 and the table

`proofs/inert-257.md`, Steps 1 to 4. The ambient space is `H = H¹(G_S, V) = 𝔽₂ⁿ` (`Vec n`), with the primes of `n`, the
places outside `S` and `∞` already removed (Step 1). A local condition is a linear map `loc_v : H → Vec m_v` and a
subspace (a line) of the local classes, and a Selmer group is the set of `x ∈ H` whose local classes lie in the
lines (`selOf`). Sizes are those of `Inert257Dim.lean`: `dim = log₂ #`.

`comparison` is Step 4 for any number `t` of primes (`t = 1` here, `t = 2` in `Inert258.lean`): for the relaxed group
`ss = S^T` and the strict group `S_T = ker loc`, the two lines `l0 = H¹_f(E₀)` and `l1 = H¹_f(E₀^F)` at `T`, from

* Lemma 2.11 locally: `l0 ∩ l1 = 0` at `T`,
* Lemma 3.2 of MR: `dim S^T = dim S_T + t`,
* Kramer's parity (MR Theorem 2.7): `d₂(E₀^F) + d₂(E₀) + t` is even,

it proves `Sel(E₀) ∩ Sel(E₀^F) = S_T` (transversality, from the local one), `dim 𝒱 + dim 𝒱^F ≤ t`,
`d₂(E₀^F) + dim 𝒱 = d₂(E₀) + dim 𝒱^F` (that is `d₂(E₀^F) = d₂(E₀) + dim 𝒱^F - dim 𝒱`) and `dim 𝒱 + dim 𝒱^F ≡ t`.
`𝒱 = loc Sel(E₀)` and `𝒱^F = loc Sel(E₀^F)`.

`Data` and `Hyp` are the data and the named hypotheses of Steps 1 to 4 at one prime `q`:

* the lines at 2 for the four classes `c` of `D` (`lam2`), all equal to that of `E` (Step 2), the line at `d` (`D` is a
  square there, Step 1), the line `ℓ_q(D)` for the two ramified classes of `D` at `q` (`ellD`), equal to one line `ℓ_q`
  (Step 3(c)), `ℓ_q ≠ H¹_ur` and both of dimension 1 (Step 3(a), (b); MR Lemma 2.2);
* the base group (Step 2): `Sel(E₀) = {x : x_2 ∈ λ₂, x_d ∈ λ_d, x_q ∈ H¹_ur} = ⟨ξ_E⟩` for each of the four classes at 2,
  with `ξ_E ≠ 0`, and `W = {x : x_q ∈ H¹_ur}` the classes of `L({2, d}, 2)` with square norm, of size 4 (3 nonzero classes);
* Step 3(d): `ξ_E` is 0 at `q` exactly where `P_E ∈ 2E(𝔽_q)` (`P2`);
* Lemma 3.2 and Kramer's theorem for `E₀ = E^{(D₀)}` and `E₀^F ≅ E^{(D)}`, with the norm indices `δ_v` as `dim - dim ∩`.

`conclusion` is the table: `dim Sel(E^{(D)}) = 0` where `P_E ∉ 2E(𝔽_q)` and 2 where `P_E ∈ 2E(𝔽_q)`, for each of the
eight classes of `D` (`one_group`: they give one group). `line_at_q`: where the rank is 2 the image of `G_q` at `q` is a
line (dimension 1), its kernel is `⟨ξ_E⟩`, and every class of `G_q` outside `⟨ξ_E⟩` is nonzero at `q`.

`modelA` (`P_E ∈ 2E(𝔽_q)`, rank 2) and `modelB` (`P_E ∉ 2E(𝔽_q)`, rank 0) satisfy every hypothesis, with nonzero
lines at 2, `d` and `q`. The `mutant_*` theorems drop Kramer's parity, drop the transversality (at `t = 2`), make `ℓ_q`
the unramified line, or flip `P2`, and each conclusion fails.

Not proved: the hypotheses themselves (the local images and the base group, which the script computes, MR Lemmas 2.2, 2.10,
2.11, 3.2 and Theorem 2.7). Step 5 is in `Inert257Frob.lean`.
-/

namespace ThetaLaws.Ternary.Inert257

open ThetaLaws.Ternary.F2Sum
open ThetaLaws.Ternary.Inert261Gen
open ThetaLaws.Ternary.Inert261Dim
open ThetaLaws.Ternary.Inert261Rank
open ThetaLaws.Ternary.Inert257Dim

section Comparison
variable {n m : Nat}

/-- the classes of the relaxed group `ss` whose local class lies in the line `l` -/
def selOf (ss : Vec n → Bool) (loc : Vec n → Vec m) (l : Vec m → Bool) (x : Vec n) : Bool := ss x && l (loc x)

/-- the local classes of a Selmer group -/
def locImg (ss : Vec n → Bool) (loc : Vec n → Vec m) (l : Vec m → Bool) : Vec m → Bool :=
  imgOf (selOf ss loc l) loc

theorem closed_sel {ss : Vec n → Bool} {loc : Vec n → Vec m} {l : Vec m → Bool} (hss : Closed n ss)
    (hloc : ∀ x y, loc (vadd x y) = vadd (loc x) (loc y)) (hl : Closed m l) : Closed n (selOf ss loc l) :=
  closed_and hss (closed_comp hl hloc)

/-- the strict group is the kernel of `loc` on the Selmer group -/
theorem ker_sel {ss : Vec n → Bool} {loc : Vec n → Vec m} {l : Vec m → Bool} (hl : Closed m l)
    (x : Vec n) :
    kerOf (selOf ss loc l) loc x = kerOf ss loc x := by
  unfold kerOf selOf
  cases hz : isZ m (loc x)
  · simp
  · have : loc x = zero m := (isZ_iff _ _).mp hz
    simp [this, hl.1]

theorem dim_sel {ss : Vec n → Bool} {loc : Vec n → Vec m} {l : Vec m → Bool} (hss : Closed n ss)
    (hloc : ∀ x y, loc (vadd x y) = vadd (loc x) (loc y)) (hl : Closed m l) :
    dim n (selOf ss loc l) = dim n (kerOf ss loc) + dim m (locImg ss loc l) := by
  have h := dim_nullity (closed_sel hss hloc hl) hloc
  have e : kerOf (selOf ss loc l) loc = kerOf ss loc := funext (ker_sel hl)
  rw [e] at h
  exact h

/-- Step 4 for `t` primes: the comparison of `E₀` and `E₀^F` -/
theorem comparison {t : Nat} {ss : Vec n → Bool} {loc : Vec n → Vec m} {l0 l1 : Vec m → Bool}
    (hss : Closed n ss) (hloc : ∀ x y, loc (vadd x y) = vadd (loc x) (loc y))
    (h0 : Closed m l0) (h1 : Closed m l1)
    (loc_trans : ∀ z, l0 z = true → l1 z = true → z = zero m)
    (lemma32 : dim n ss = dim n (kerOf ss loc) + t)
    (kramer : (dim n (selOf ss loc l1) + dim n (selOf ss loc l0) + t) % 2 = 0) :
    (∀ x, (selOf ss loc l0 x && selOf ss loc l1 x) = kerOf ss loc x) ∧
    dim m (locImg ss loc l0) + dim m (locImg ss loc l1) ≤ t ∧
    dim n (selOf ss loc l1) + dim m (locImg ss loc l0) =
      dim n (selOf ss loc l0) + dim m (locImg ss loc l1) ∧
    (dim m (locImg ss loc l0) + dim m (locImg ss loc l1) + t) % 2 = 0 := by
  have hs0 := closed_sel hss hloc h0
  have hs1 := closed_sel hss hloc h1
  have d0 := dim_sel hss hloc h0
  have d1 := dim_sel hss hloc h1
  have trans : ∀ x, (selOf ss loc l0 x && selOf ss loc l1 x) = kerOf ss loc x := by
    intro x
    unfold selOf kerOf
    cases hs : ss x
    · simp
    · cases hz : isZ m (loc x)
      · have hne : loc x ≠ zero m := fun h => by rw [(isZ_iff _ _).mpr h] at hz; exact absurd hz (by simp)
        cases ha : l0 (loc x)
        · simp
        · cases hb : l1 (loc x)
          · simp
          · exact absurd (loc_trans _ ha hb) hne
      · have : loc x = zero m := (isZ_iff _ _).mp hz
        simp [this, h0.1, h1.1]
  refine ⟨trans, ?_, ?_, ?_⟩
  · have hR : Closed m (imgOf ss loc) := closed_img hss hloc
    have dR : dim n ss = dim n (kerOf ss loc) + dim m (imgOf ss loc) := dim_nullity hss hloc
    have hRt : dim m (imgOf ss loc) = t := by omega
    rw [← hRt]
    refine dim_add_le (closed_img hs0 hloc) (closed_img hs1 hloc) hR ?_ ?_ ?_
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := (imgOf_iff _ _ z).mp hz
      exact (imgOf_iff _ _ _).mpr ⟨x, by unfold selOf at hx; simp only [Bool.and_eq_true] at hx; exact hx.1, rfl⟩
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := (imgOf_iff _ _ z).mp hz
      exact (imgOf_iff _ _ _).mpr ⟨x, by unfold selOf at hx; simp only [Bool.and_eq_true] at hx; exact hx.1, rfl⟩
    · intro z hz0 hz1
      obtain ⟨x, hx, rfl⟩ := (imgOf_iff _ _ z).mp hz0
      obtain ⟨y, hy, hyz⟩ := (imgOf_iff _ _ _).mp hz1
      have hu1 : selOf ss loc l1 (vadd x y) = true := by
        have hxs : ss x = true := by unfold selOf at hx; simp only [Bool.and_eq_true] at hx; exact hx.1
        have hys : ss y = true := by unfold selOf at hy; simp only [Bool.and_eq_true] at hy; exact hy.1
        unfold selOf
        simp only [Bool.and_eq_true]
        refine ⟨hss.2 x y hxs hys, ?_⟩
        rw [hloc, hyz]
        rw [vadd_self]
        exact h1.1
      have hx1 : selOf ss loc l1 x = true := by
        have := hs1.2 y (vadd x y) hy hu1
        have e : vadd y (vadd x y) = x := vadd_cancel_right y x
        rwa [e] at this
      have := trans x
      rw [hx, hx1] at this
      have hk : kerOf ss loc x = true := by rw [← this]; rfl
      rw [kerOf_iff] at hk
      exact hk.2
  · omega
  · omega

end Comparison

/-! ## The data and the hypotheses of Steps 1 to 4 at one prime `q` -/

section Hyp257

/-- the norm index `δ = dim A - dim (A ∩ B)` of two lines -/
def delta {m : Nat} (A B : Vec m → Bool) : Nat := dim m A - dim m (fun z => A z && B z)

/-- the local data: the ambient `H = 𝔽₂ⁿ`, the restrictions to `ℚ₂`, `ℚ_d` and `ℚ_q`, and the lines -/
structure Data (n m2 md mq : Nat) where
  loc2 : Vec n → Vec m2
  locd : Vec n → Vec md
  locq : Vec n → Vec mq
  lam2 : Fin 4 → Vec m2 → Bool
  lamE : Vec m2 → Bool
  lamd : Vec md → Bool
  lamdD : Vec md → Bool
  ellur : Vec mq → Bool
  ell : Vec mq → Bool
  ellD : Bool → Vec mq → Bool
  xiE : Vec n
  P2 : Bool

variable {n m2 md mq : Nat}

/-- the relaxed group `S^T` of `E₀` with class `c` at 2: the conditions at 2 and `d` -/
def Data.ss (D : Data n m2 md mq) (c : Fin 4) (x : Vec n) : Bool := D.lam2 c (D.loc2 x) && D.lamd (D.locd x)

/-- `Sel₂(E₀)`: `ss` and the unramified line at `q` -/
def Data.sel0 (D : Data n m2 md mq) (c : Fin 4) (x : Vec n) : Bool := D.ss c x && D.ellur (D.locq x)

/-- `Sel₂(E^{(D)})` for the class `c` of `D` at 2 and the class `e` at `q`, by its three conditions -/
def Data.G (D : Data n m2 md mq) (c : Fin 4) (e : Bool) (x : Vec n) : Bool :=
  D.lam2 c (D.loc2 x) && D.lamdD (D.locd x) && D.ellD e (D.locq x)

/-- the classes of `H` unramified at `q`: those of `L({2, d}, 2)` with square norm -/
def Data.W (D : Data n m2 md mq) (x : Vec n) : Bool := D.ellur (D.locq x)

/-- the named hypotheses -/
structure Hyp (D : Data n m2 md mq) : Prop where
  loc2_add : ∀ x y, D.loc2 (vadd x y) = vadd (D.loc2 x) (D.loc2 y)
  locd_add : ∀ x y, D.locd (vadd x y) = vadd (D.locd x) (D.locd y)
  locq_add : ∀ x y, D.locq (vadd x y) = vadd (D.locq x) (D.locq y)
  lam2_closed : ∀ c, Closed m2 (D.lam2 c)
  lamd_closed : Closed md D.lamd
  lamdD_closed : Closed md D.lamdD
  ellur_closed : Closed mq D.ellur
  ell_closed : Closed mq D.ell
  ellD_closed : ∀ e, Closed mq (D.ellD e)
  /-- Step 2: `λ₂(c) = λ₂(E)` for the four classes of `D` at 2 -/
  lam2_eq : ∀ c z, D.lam2 c z = D.lamE z
  /-- Step 1: `D` is a square at `d`, so `λ_d(D) = λ_d(E)` -/
  lamd_eq : ∀ z, D.lamdD z = D.lamd z
  /-- Step 3(c): `ℓ_q(D)` is one line for the two ramified classes of `D` at `q` -/
  ellD_eq : ∀ e z, D.ellD e z = D.ell z
  /-- Step 3(b): `ℓ_q` has dimension 1 (MR Lemma 2.2) -/
  ell_dim : dim mq D.ell = 1
  /-- Step 3(a): `H¹_f(ℚ_q, E₀) = H¹_ur` has dimension 1 -/
  ellur_dim : dim mq D.ellur = 1
  /-- Step 3(b) and MR Lemma 2.11: `ℓ_q` is not the unramified line, `H¹_f(E₀) ∩ H¹_f(E₀^F) = 0` -/
  ell_ne_ur : ∀ z, D.ellur z = true → D.ell z = true → z = zero mq
  /-- Step 2: `W` has 3 nonzero classes -/
  W_card : cnt n D.W = 4
  /-- Step 2: `Sel₂(E₀) = A_c = ⟨ξ_E⟩` for each of the four classes at 2 -/
  A_eq : ∀ c x, D.sel0 c x = (isZ n x || isZ n (vadd x D.xiE))
  xiE_ne : D.xiE ≠ zero n
  /-- Step 3(d): `ξ_E|_{G_q} = 0` if and only if `P_E ∈ 2E(𝔽_q)` -/
  xiE_q : isZ mq (D.locq D.xiE) = D.P2
  /-- MR Lemma 3.2: `dim S^T - dim S_T = dim H¹_f(ℚ_q, E₀)` -/
  lemma32 : ∀ c, dim n (D.ss c) = dim n (kerOf (D.ss c) D.locq) + dim mq D.ellur
  /-- MR Theorem 2.7 (Kramer): `d₂(E₀^F) ≡ d₂(E₀) + Σ δ_v` -/
  kramer : ∀ c e, (dim n (D.G c e) + dim n (D.sel0 c) +
    (delta (D.lam2 c) (D.lam2 c) + delta D.lamd D.lamdD + delta D.ellur (D.ellD e))) % 2 = 0

variable {D : Data n m2 md mq}

theorem Hyp.ss_closed (H : Hyp D) (c : Fin 4) : Closed n (D.ss c) :=
  closed_and (closed_comp (H.lam2_closed c) H.loc2_add) (closed_comp H.lamd_closed H.locd_add)

theorem Hyp.ss_eq (H : Hyp D) (c c' : Fin 4) (x : Vec n) : D.ss c x = D.ss c' x := by
  unfold Data.ss
  rw [H.lam2_eq c, H.lam2_eq c']

theorem Hyp.G_eq (H : Hyp D) (c : Fin 4) (e : Bool) (x : Vec n) :
    D.G c e x = selOf (D.ss c) D.locq D.ell x := by
  unfold Data.G selOf Data.ss
  rw [H.lamd_eq, H.ellD_eq]

/-- `Sel₂(E^{(D)})` is one group for the eight classes of `D`: `G_q` depends on `(d, q)` only -/
theorem one_group (H : Hyp D) (c : Fin 4) (e : Bool) (x : Vec n) : D.G c e x = D.G 0 false x := by
  rw [H.G_eq, H.G_eq]
  unfold selOf
  rw [H.ss_eq c 0]

theorem sel0_eq (c : Fin 4) : D.sel0 c = selOf (D.ss c) D.locq D.ellur := rfl

theorem Hyp.sel0_iff (H : Hyp D) (c : Fin 4) (x : Vec n) : D.sel0 c x = true ↔ x = zero n ∨ x = D.xiE := by
  rw [H.A_eq, Bool.or_eq_true, isZ_iff, isZ_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (vadd_eq_zero h)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by rw [h]; exact vadd_self _)

theorem cnt_two {x0 : Vec n} (h : x0 ≠ zero n) : cnt n (fun x => isZ n x || isZ n (vadd x x0)) = 2 := by
  have key : ∀ x, b2n (isZ n x || isZ n (vadd x x0)) =
      b2n (isZ n (vadd x (zero n))) + b2n (isZ n (vadd x x0)) := by
    intro x
    rw [vadd_zero]
    cases ha : isZ n x <;> cases hb : isZ n (vadd x x0)
    · simp [b2n]
    · simp [b2n]
    · simp [b2n]
    · exfalso
      have h1 : x = zero n := (isZ_iff _ _).mp ha
      have h2 : x = x0 := (isZ_vadd_iff x x0).mp hb
      exact h (h2 ▸ h1.symm ▸ rfl)
  unfold cnt
  rw [csum_congr n key, csum_add, csum_point, csum_point]

theorem dim_of_cnt_two {p : Vec n → Bool} (hp : Closed n p) (h : cnt n p = 2) : dim n p = 1 := by
  have := cnt_pow2 hp
  rw [h] at this
  have e : (2 : Nat) ^ 1 = 2 ^ dim n p := by rw [← this]
  exact ((Nat.pow_right_inj (by decide : 1 < 2)).mp e).symm

theorem Hyp.sel0_closed (H : Hyp D) (c : Fin 4) : Closed n (D.sel0 c) :=
  closed_sel (H.ss_closed c) H.locq_add H.ellur_closed

theorem Hyp.dim_sel0 (H : Hyp D) (c : Fin 4) : dim n (D.sel0 c) = 1 := by
  apply dim_of_cnt_two (H.sel0_closed c)
  have : D.sel0 c = fun x => isZ n x || isZ n (vadd x D.xiE) := funext (H.A_eq c)
  rw [this]
  exact cnt_two H.xiE_ne

theorem Hyp.kramer1 (H : Hyp D) (c : Fin 4) (e : Bool) :
    (dim n (selOf (D.ss c) D.locq D.ell) + dim n (selOf (D.ss c) D.locq D.ellur) + 1) % 2 = 0 := by
  have hk := H.kramer c e
  have h1 : delta (D.lam2 c) (D.lam2 c) = 0 := by
    unfold delta
    have : (fun z => D.lam2 c z && D.lam2 c z) = D.lam2 c := funext fun z => by simp
    rw [this]; omega
  have h2 : delta D.lamd D.lamdD = 0 := by
    unfold delta
    have e1 : D.lamdD = D.lamd := funext H.lamd_eq
    rw [e1]
    have : (fun z => D.lamd z && D.lamd z) = D.lamd := funext fun z => by simp
    rw [this]; omega
  have h3 : delta D.ellur (D.ellD e) = 1 := by
    unfold delta
    have e1 : D.ellD e = D.ell := funext (H.ellD_eq e)
    rw [e1]
    have hc : Closed mq (fun z => D.ellur z && D.ell z) := closed_and H.ellur_closed H.ell_closed
    have h0 : cnt mq (fun z => D.ellur z && D.ell z) = 1 :=
      cnt_zero_only hc (fun z hz => by
        simp only [Bool.and_eq_true] at hz
        exact H.ell_ne_ur z hz.1 hz.2)
    have : dim mq (fun z => D.ellur z && D.ell z) = 0 := by
      unfold dim; rw [h0]; rfl
    rw [this, H.ellur_dim]
  rw [h1, h2, h3] at hk
  have hG : D.G c e = selOf (D.ss c) D.locq D.ell := funext (H.G_eq c e)
  rw [hG] at hk
  exact hk

/-- Step 4 of `inert-257.md` -/
theorem comparison_257 (H : Hyp D) (c : Fin 4) (e : Bool) :
    (∀ x, (D.sel0 c x && D.G c e x) = kerOf (D.ss c) D.locq x) ∧
    dim mq (locImg (D.ss c) D.locq D.ellur) + dim mq (locImg (D.ss c) D.locq D.ell) ≤ 1 ∧
    dim n (D.G c e) + dim mq (locImg (D.ss c) D.locq D.ellur) =
      dim n (D.sel0 c) + dim mq (locImg (D.ss c) D.locq D.ell) ∧
    ((dim mq (locImg (D.ss c) D.locq D.ellur) = 1 ∧ dim mq (locImg (D.ss c) D.locq D.ell) = 0) ∨
     (dim mq (locImg (D.ss c) D.locq D.ellur) = 0 ∧ dim mq (locImg (D.ss c) D.locq D.ell) = 1)) := by
  have hG : D.G c e = selOf (D.ss c) D.locq D.ell := funext (H.G_eq c e)
  have hk := H.kramer1 c e
  have l32 := H.lemma32 c
  rw [H.ellur_dim] at l32
  obtain ⟨h1, h2, h3, h4⟩ := comparison (t := 1) (H.ss_closed c) H.locq_add H.ellur_closed H.ell_closed
    H.ell_ne_ur l32 hk
  rw [hG]
  refine ⟨h1, h2, h3, ?_⟩
  omega

end Hyp257

section Conclusion

variable {n m2 md mq : Nat} {D : Data n m2 md mq}

theorem Hyp.dim_nullity0 (H : Hyp D) (c : Fin 4) :
    dim n (D.sel0 c) = dim n (kerOf (D.sel0 c) D.locq) + dim mq (locImg (D.ss c) D.locq D.ellur) :=
  dim_nullity (H.sel0_closed c) H.locq_add

theorem Hyp.ker_sel0 (H : Hyp D) (hP : D.P2 = true) (c : Fin 4) (x : Vec n) :
    kerOf (D.sel0 c) D.locq x = D.sel0 c x := by
  have hxi : D.locq D.xiE = zero mq := (isZ_iff _ _).mp (by rw [H.xiE_q]; exact hP)
  unfold kerOf
  cases hx : D.sel0 c x
  · simp
  · have : D.locq x = zero mq := by
      rcases (H.sel0_iff c x).mp hx with h | h
      · rw [h]; exact lin_zero H.locq_add
      · rw [h]; exact hxi
    simp [(isZ_iff _ _).mpr this]

/-- where `P_E ∈ 2E(𝔽_q)`, `𝒱 = 0` -/
theorem Hyp.V_zero (H : Hyp D) (hP : D.P2 = true) (c : Fin 4) :
    dim mq (locImg (D.ss c) D.locq D.ellur) = 0 := by
  have hker : kerOf (D.sel0 c) D.locq = D.sel0 c := funext (H.ker_sel0 hP c)
  have h1 := H.dim_nullity0 c
  rw [hker] at h1
  have h2 := H.dim_sel0 c
  omega

/-- where `P_E ∉ 2E(𝔽_q)`, `dim 𝒱 = 1` -/
theorem Hyp.V_one (H : Hyp D) (hP : D.P2 = false) (c : Fin 4) :
    dim mq (locImg (D.ss c) D.locq D.ellur) = 1 := by
  have hker : cnt n (kerOf (D.sel0 c) D.locq) = 1 := by
    apply cnt_zero_only (closed_ker (H.sel0_closed c) H.locq_add)
    intro x hx
    rw [kerOf_iff] at hx
    rcases (H.sel0_iff c x).mp hx.1 with h | h
    · exact h
    · exfalso
      have h2 : D.locq D.xiE = zero mq := by rw [← h]; exact hx.2
      have h3 : isZ mq (D.locq D.xiE) = true := (isZ_iff _ _).mpr h2
      rw [H.xiE_q, hP] at h3
      exact absurd h3 (by simp)
  have hdim : dim n (kerOf (D.sel0 c) D.locq) = 0 := by unfold dim; rw [hker]; rfl
  have h1 := H.dim_nullity0 c
  have h2 := H.dim_sel0 c
  omega

/-- the conclusion table of Step 4: rank 0 where `P_E ∉ 2E(𝔽_q)`, rank 2 where `P_E ∈ 2E(𝔽_q)`, for each of the
eight classes of `D` -/
theorem conclusion (H : Hyp D) (c : Fin 4) (e : Bool) :
    (D.P2 = false → dim n (D.G c e) = 0) ∧ (D.P2 = true → dim n (D.G c e) = 2) := by
  obtain ⟨_, _, h3, h4⟩ := comparison_257 H c e
  have d0 := H.dim_sel0 c
  constructor
  · intro hP
    have := H.V_one hP c
    omega
  · intro hP
    have := H.V_zero hP c
    omega

/-- where the rank is 2: the image of `G_q` at `q` is a line, its kernel is `⟨ξ_E⟩`, and every class of `G_q` outside
`⟨ξ_E⟩` is nonzero at `q` -/
theorem line_at_q (H : Hyp D) (hP : D.P2 = true) (c : Fin 4) (e : Bool) :
    dim mq (imgOf (D.G c e) D.locq) = 1 ∧
    (∀ x, kerOf (D.G c e) D.locq x = (isZ n x || isZ n (vadd x D.xiE))) ∧
    (∀ x, D.G c e x = true → x ≠ zero n → x ≠ D.xiE → D.locq x ≠ zero mq) := by
  have hG : D.G c e = selOf (D.ss c) D.locq D.ell := funext (H.G_eq c e)
  obtain ⟨_, _, h3, h4⟩ := comparison_257 H c e
  have hV := H.V_zero hP c
  have hker : ∀ x, kerOf (D.G c e) D.locq x = (isZ n x || isZ n (vadd x D.xiE)) := by
    intro x
    rw [hG, ker_sel H.ell_closed]
    have h1 : kerOf (D.ss c) D.locq x = kerOf (D.sel0 c) D.locq x :=
      (ker_sel (ss := D.ss c) (loc := D.locq) (l := D.ellur) H.ellur_closed x).symm
    rw [h1, H.ker_sel0 hP c x, H.A_eq c x]
  refine ⟨?_, hker, ?_⟩
  · rw [hG]
    exact (by omega : dim mq (locImg (D.ss c) D.locq D.ell) = 1)
  · intro x hx hx0 hxi hq
    have hk : kerOf (D.G c e) D.locq x = true := by
      unfold kerOf; rw [hx, hq]; simp [(isZ_iff _ _).mpr rfl]
    rw [hker, Bool.or_eq_true, isZ_iff, isZ_iff] at hk
    rcases hk with h | h
    · exact hx0 h
    · exact hxi (vadd_eq_zero h)

end Conclusion



/-! ## Models and mutants -/

section Models

/-- the map `x ↦ x_j e_k` -/
def emb {n m : Nat} (j : Fin n) (k : Fin m) (x : Vec n) : Vec m := fun i => decide (i = k) && x j

theorem emb_add {n m : Nat} (j : Fin n) (k : Fin m) (x y : Vec n) :
    emb j k (vadd x y) = vadd (emb j k x) (emb j k y) := by
  funext i
  simp only [emb, vadd]
  generalize decide (i = k) = a
  generalize x j = b
  generalize y j = c
  revert a b c
  decide

def closedB (n : Nat) (p : Vec n → Bool) : Bool :=
  p (zero n) && allV n (fun x => allV n (fun y => !p x || !p y || p (vadd x y)))

theorem closed_of_B {n : Nat} {p : Vec n → Bool} (h : closedB n p = true) : Closed n p := by
  unfold closedB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, fun x y hx hy => ?_⟩
  have := (allV_iff n _).mp ((allV_iff n _).mp h.2 x) y
  simpa [hx, hy] using this

theorem fa {n : Nat} {f g : Vec n → Bool} (h : allV n (fun x => f x == g x) = true) : ∀ x, f x = g x := by
  intro x
  have := (allV_iff n _).mp h x
  simpa using this

theorem fa2 {n : Nat} {p q : Vec n → Bool} (h : allV n (fun z => !p z || !q z || isZ n z) = true) :
    ∀ z, p z = true → q z = true → z = zero n := by
  intro z hp hq
  have := (allV_iff n _).mp h z
  simp [hp, hq] at this
  exact (isZ_iff _ _).mp this

/-- `P_E ∈ 2E(𝔽_q)`: `H = 𝔽₂³` with `ξ_E = e₁`, a class `e₂` ramified at `q` and a class `e₃` killed at 2 and `d` -/
def modelA : Data 3 2 2 2 where
  loc2 := emb 2 1
  locd := emb 2 0
  locq := emb 1 1
  lam2 := fun _ z => !z 1
  lamE := fun z => !z 1
  lamd := fun z => !z 0
  lamdD := fun z => !z 0
  ellur := fun z => !z 1
  ell := fun z => !z 0
  ellD := fun _ z => !z 0
  xiE := fun i => decide (i = 0)
  P2 := true

/-- `P_E ∉ 2E(𝔽_q)`: `H = 𝔽₂²` with `ξ_E = e₁` nonzero and unramified at `q`, and `e₂` killed at 2 and `d` -/
def modelB : Data 2 2 2 2 where
  loc2 := emb 1 1
  locd := emb 1 0
  locq := emb 0 0
  lam2 := fun _ z => !z 1
  lamE := fun z => !z 1
  lamd := fun z => !z 0
  lamdD := fun z => !z 0
  ellur := fun z => !z 1
  ell := fun z => !z 0
  ellD := fun _ z => !z 0
  xiE := fun i => decide (i = 0)
  P2 := false

theorem modelA_hyp : Hyp modelA where
  loc2_add := emb_add 2 1
  locd_add := emb_add 2 0
  locq_add := emb_add 1 1
  lam2_closed := fun _ => closed_of_B (p := fun z : Vec 2 => !z 1) (by decide)
  lamd_closed := closed_of_B (by decide)
  lamdD_closed := closed_of_B (by decide)
  ellur_closed := closed_of_B (by decide)
  ell_closed := closed_of_B (by decide)
  ellD_closed := fun _ => closed_of_B (p := fun z : Vec 2 => !z 0) (by decide)
  lam2_eq := fun _ _ => rfl
  lamd_eq := fun _ => rfl
  ellD_eq := fun _ _ => rfl
  ell_dim := by decide
  ellur_dim := by decide
  ell_ne_ur := fa2 (by decide)
  W_card := by decide
  A_eq := by
    have key : ∀ c : Fin 4, allV 3 (fun x => modelA.sel0 c x == (isZ 3 x || isZ 3 (vadd x modelA.xiE))) = true := by
      decide
    exact fun c => fa (key c)
  xiE_ne := fun h => absurd (congrFun h 0) (by decide)
  xiE_q := by decide
  lemma32 := by decide
  kramer := by decide

theorem modelB_hyp : Hyp modelB where
  loc2_add := emb_add 1 1
  locd_add := emb_add 1 0
  locq_add := emb_add 0 0
  lam2_closed := fun _ => closed_of_B (p := fun z : Vec 2 => !z 1) (by decide)
  lamd_closed := closed_of_B (by decide)
  lamdD_closed := closed_of_B (by decide)
  ellur_closed := closed_of_B (by decide)
  ell_closed := closed_of_B (by decide)
  ellD_closed := fun _ => closed_of_B (p := fun z : Vec 2 => !z 0) (by decide)
  lam2_eq := fun _ _ => rfl
  lamd_eq := fun _ => rfl
  ellD_eq := fun _ _ => rfl
  ell_dim := by decide
  ellur_dim := by decide
  ell_ne_ur := fa2 (by decide)
  W_card := by decide
  A_eq := by
    have key : ∀ c : Fin 4, allV 2 (fun x => modelB.sel0 c x == (isZ 2 x || isZ 2 (vadd x modelB.xiE))) = true := by
      decide
    exact fun c => fa (key c)
  xiE_ne := fun h => absurd (congrFun h 0) (by decide)
  xiE_q := by decide
  lemma32 := by decide
  kramer := by decide

/-- the table on the two models: rank 2 and rank 0, with `V = 0` and `V ≠ 0` -/
theorem modelA_table : dim 3 (modelA.G 0 false) = 2 ∧ dim 2 (locImg (modelA.ss 0) modelA.locq modelA.ellur) = 0 :=
  ⟨(conclusion modelA_hyp 0 false).2 rfl, modelA_hyp.V_zero rfl 0⟩

theorem modelB_table : dim 2 (modelB.G 0 false) = 0 ∧ dim 2 (locImg (modelB.ss 0) modelB.locq modelB.ellur) = 1 :=
  ⟨(conclusion modelB_hyp 0 false).1 rfl, modelB_hyp.V_one rfl 0⟩

/-- the lines on `modelA` are not trivial: the classes of `G_q` are `0, ξ_E`, a class ramified at `q`, and their sum -/
theorem modelA_values : cnt 3 (modelA.G 0 false) = 4 ∧ cnt 3 (modelA.sel0 0) = 2 ∧ cnt 3 modelA.W = 4 ∧
    cnt 3 (kerOf (modelA.G 0 false) modelA.locq) = 2 := by decide

theorem modelB_values : cnt 2 (modelB.G 0 false) = 1 ∧ cnt 2 (modelB.sel0 0) = 2 ∧ cnt 2 modelB.W = 4 ∧
    cnt 2 (kerOf (modelB.sel0 0) modelB.locq) = 1 := by decide

/-- `modelA` with `ℓ_q` the unramified line (Step 3(b) dropped): the hypothesis fails and the table fails -/
def mutantUr : Data 3 2 2 2 := { modelA with ell := fun z => !z 1, ellD := fun _ z => !z 1 }

theorem mutant_ell_unramified :
    ¬ (∀ z : Vec 2, mutantUr.ellur z = true → mutantUr.ell z = true → z = zero 2) ∧
    dim 3 (mutantUr.G 0 false) ≠ 2 := by
  refine ⟨fun h => ?_, by decide⟩
  have := h (fun i => decide (i = 0)) (by decide) (by decide)
  have h0 := congrFun this 0
  revert h0
  decide

/-- `modelA` with `P2` flipped (Step 3(d) dropped): the hypothesis fails and the table fails -/
def mutantP2 : Data 3 2 2 2 := { modelA with P2 := false }

theorem mutant_P2 : isZ 2 (mutantP2.locq mutantP2.xiE) ≠ mutantP2.P2 ∧ dim 3 (mutantP2.G 0 false) ≠ 0 := by
  constructor <;> decide

/-- Kramer's parity dropped, `t = 1`: `dim 𝒱 = dim 𝒱^F = 0`, and the parity fails -/
theorem mutant_no_kramer :
    ¬ ((dim 1 (selOf (n := 1) (fun _ => true) id (isZ 1)) + dim 1 (selOf (n := 1) (fun _ => true) id (isZ 1)) + 1) % 2 = 0) ∧
    ¬ ((dim 1 (locImg (n := 1) (fun _ => true) id (isZ 1)) = 1 ∧ dim 1 (locImg (n := 1) (fun _ => true) id (isZ 1)) = 0) ∨
       (dim 1 (locImg (n := 1) (fun _ => true) id (isZ 1)) = 0 ∧ dim 1 (locImg (n := 1) (fun _ => true) id (isZ 1)) = 1)) := by
  constructor <;> decide

/-- the local transversality dropped, `t = 2`: `l0 = l1 = H¹`, Lemma 3.2 and Kramer hold, `dim 𝒱 + dim 𝒱^F = 4 > 2` -/
theorem mutant_no_transversal :
    dim 2 (fun _ : Vec 2 => true) = dim 2 (kerOf (fun _ : Vec 2 => true) (id : Vec 2 → Vec 2)) + 2 ∧
    (dim 2 (selOf (n := 2) (fun _ => true) id (fun _ => true)) +
      dim 2 (selOf (n := 2) (fun _ => true) id (fun _ => true)) + 2) % 2 = 0 ∧
    ¬ (dim 2 (locImg (n := 2) (fun _ => true) id (fun _ => true)) +
      dim 2 (locImg (n := 2) (fun _ => true) id (fun _ => true)) ≤ 2) := by
  refine ⟨by decide, by decide, by decide⟩

end Models

end ThetaLaws.Ternary.Inert257

#print axioms ThetaLaws.Ternary.Inert257.comparison
#print axioms ThetaLaws.Ternary.Inert257.comparison_257
#print axioms ThetaLaws.Ternary.Inert257.one_group
#print axioms ThetaLaws.Ternary.Inert257.conclusion
#print axioms ThetaLaws.Ternary.Inert257.line_at_q
#print axioms ThetaLaws.Ternary.Inert257.modelA_hyp
#print axioms ThetaLaws.Ternary.Inert257.modelB_hyp
#print axioms ThetaLaws.Ternary.Inert257.modelA_table
#print axioms ThetaLaws.Ternary.Inert257.modelB_table
#print axioms ThetaLaws.Ternary.Inert257.mutant_ell_unramified
#print axioms ThetaLaws.Ternary.Inert257.mutant_P2
#print axioms ThetaLaws.Ternary.Inert257.mutant_no_kramer
#print axioms ThetaLaws.Ternary.Inert257.mutant_no_transversal
