import ThetaLaws.TwoAdic.Field2

/-!
# Bordered matrices with a formal core, and the moves of Lemmas 11 and 12

`Form` is `Form` of `redei7.py` and `redei3.py`: a matrix on `k` primes and `p` border columns, with `k + q` rows,

```text
        x (k)          y (p)
  k   [ A            | vecOf Φ_c ]
  q   [ vecOf Ψ_r    | C         ]
```

where `A` is a core known only through its sums, and the border is given by coefficient vectors `Φ_c`, `Ψ_r` over
`d` basis vectors (`a, b, a', b'` in Lemma 11, `m, ℓ, ℓ'` in Lemma 12) and a constant corner `C`. A realization
`Real` fixes `k`, the basis vectors and `A`; it is `Valid` for the form when `A·1 = vecOf s`, `1·A = vecOf σ` and the
basis vectors sum to `S`. `kerN F ρ` counts the kernel of the realized matrix in `K^(k + p)`.

Each move is sound for every realization (`Move.sound`): the two row and column transformations, with an inverse
checked, keep the count; deleting a zero row, or a pivot whose row is 0 on the `x` or whose column is 0 on the
primes, keeps it; deleting a zero column divides it by `|K|` and adds 1 to `zero`. So `kerN · |K|^zero` is invariant.
-/

namespace ThetaLaws.TwoAdic

/-- a bordered matrix with formal core -/
structure Form (K : Type) where
  d : Nat
  s : List K
  sigma : List K
  S : List K
  Phi : List (List K)
  Psi : List (List K)
  C : List (List K)
  zero : Nat
  deriving Repr

/-- a realization: `k` primes, basis vector `j` with entry `e j i` at prime `i`, and the core `A` -/
structure Real (K : Type) where
  k : Nat
  e : Nat → Nat → K
  A : Nat → Nat → K

section
variable {K : Type} [DecidableEq K] [Fld2 K]

namespace Form

/-- the number of border columns -/
def p (F : Form K) : Nat := F.Phi.length
/-- the number of border rows -/
def q (F : Form K) : Nat := F.Psi.length
def phi (F : Form K) (c : Nat) : List K := F.Phi.getD c []
def psi (F : Form K) (r : Nat) : List K := F.Psi.getD r []
def ent (F : Form K) (r c : Nat) : K := getM F.C r c
/-- the sum of the prime rows on border column `c` -/
def vrow (F : Form K) (c : Nat) : K := dotK F.d (F.phi c) F.S
/-- the sum of the `x`-columns on border row `r` -/
def vcol (F : Form K) (r : Nat) : K := dotK F.d (F.psi r) F.S

end Form

/-- the vector on the primes with coefficients `f` -/
def vecOf (d : Nat) (ρ : Real K) (f : List K) (i : Nat) : K := sumN d fun j => getK f j * ρ.e j i

/-- `ρ` realizes the sums of `F`: `A·1 = s`, `1·A = σ`, and basis vector `j` sums to `S_j` -/
structure Valid (F : Form K) (ρ : Real K) : Prop where
  rows : ∀ i, i < ρ.k → sumN ρ.k (ρ.A i) = vecOf F.d ρ F.s i
  cols : ∀ l, l < ρ.k → sumN ρ.k (fun i => ρ.A i l) = vecOf F.d ρ F.sigma l
  sums : ∀ j, j < F.d → sumN ρ.k (ρ.e j) = getK F.S j

/-- the value at `z = (x, y)` of a row with `vecOf psi` on the `x` and `crow` on the `y` -/
def rowEv (d p : Nat) (ρ : Real K) (psi : List K) (crow : Nat → K) (z : List K) : K :=
  sumN ρ.k (fun l => vecOf d ρ psi l * getK z l) + sumN p (fun c => crow c * getK z (ρ.k + c))

/-- the value at `z` of prime row `i` -/
def primeEv (d p : Nat) (ρ : Real K) (phi : Nat → List K) (i : Nat) (z : List K) : K :=
  sumN ρ.k (fun l => ρ.A i l * getK z l) + sumN p (fun c => vecOf d ρ (phi c) i * getK z (ρ.k + c))

/-- `z` lies in the kernel of the realized matrix -/
def kerB (F : Form K) (ρ : Real K) (z : List K) : Bool :=
  (List.range ρ.k).all (fun i => primeEv F.d F.p ρ F.phi i z == 0) &&
    (List.range F.q).all (fun r => rowEv F.d F.p ρ (F.psi r) (F.ent r) z == 0)

/-- the size of the kernel of the realized matrix -/
def kerN (F : Form K) (ρ : Real K) : Nat := (allVecs (ρ.k + F.p)).countP (kerB F ρ)

theorem kerB_iff (F : Form K) (ρ : Real K) (z : List K) : kerB F ρ z = true ↔
    (∀ i, i < ρ.k → primeEv F.d F.p ρ F.phi i z = 0) ∧ (∀ r, r < F.q → rowEv F.d F.p ρ (F.psi r) (F.ent r) z = 0) := by
  simp [kerB, List.all_eq_true, List.mem_range]

/-! ## Linearity -/

theorem vecOf_congr {d : Nat} {ρ : Real K} {f g : List K} (h : ∀ j, j < d → getK f j = getK g j) (i : Nat) :
    vecOf d ρ f i = vecOf d ρ g i := sumN_congr fun j hj => by rw [h j hj]

theorem vecOf_zero {d : Nat} {ρ : Real K} {f : List K} (h : ∀ j, j < d → getK f j = 0) (i : Nat) :
    vecOf d ρ f i = 0 := sumN_zero d fun j hj => by rw [h j hj, Fld2.zero_mul]

theorem vecOf_addV (d : Nat) (ρ : Real K) (f g : List K) (i : Nat) :
    vecOf d ρ (addV f g) i = vecOf d ρ f i + vecOf d ρ g i := by
  simp only [vecOf, getK_addV, add_mul', sumN_add]

theorem vecOf_smulV (d : Nat) (ρ : Real K) (c : K) (f : List K) (i : Nat) :
    vecOf d ρ (smulV c f) i = c * vecOf d ρ f i := by
  simp only [vecOf, getK_smulV, mul_sumN, Fld2.mul_assoc]

theorem vecOf_sumV (d : Nat) (ρ : Real K) (n : Nat) (P : Nat → List K) (i : Nat) :
    vecOf d ρ (sumV n P) i = sumN n (fun r => vecOf d ρ (P r) i) := by
  simp only [vecOf, getK_sumV, sumN_mul]
  exact sumN_comm _ _ _

theorem rowEv_congr {d p : Nat} {ρ : Real K} {a b : List K} {f g : Nat → K} (ha : ∀ j, j < d → getK a j = getK b j)
    (hf : ∀ c, c < p → f c = g c) (z : List K) : rowEv d p ρ a f z = rowEv d p ρ b g z := by
  simp only [rowEv]
  congr 1
  · exact sumN_congr fun l _ => by rw [vecOf_congr ha l]
  · exact sumN_congr fun c hc => by rw [hf c hc]

theorem rowEv_add (d p : Nat) (ρ : Real K) (a b : List K) (f g : Nat → K) (z : List K) :
    rowEv d p ρ (addV a b) (fun c => f c + g c) z = rowEv d p ρ a f z + rowEv d p ρ b g z := by
  simp only [rowEv, vecOf_addV, add_mul', sumN_add]
  ac_rfl

theorem rowEv_smul (d p : Nat) (ρ : Real K) (x : K) (a : List K) (f : Nat → K) (z : List K) :
    rowEv d p ρ (smulV x a) (fun c => x * f c) z = x * rowEv d p ρ a f z := by
  simp only [rowEv, vecOf_smulV, Fld2.mul_add, mul_sumN, Fld2.mul_assoc]

theorem rowEv_sumV (d p : Nat) (ρ : Real K) (n : Nat) (P : Nat → List K) (Q : Nat → Nat → K) (z : List K) :
    rowEv d p ρ (sumV n P) (fun c => sumN n (fun r => Q r c)) z = sumN n (fun r => rowEv d p ρ (P r) (Q r) z) := by
  simp only [rowEv, vecOf_sumV, sumN_mul, sumN_add]
  rw [sumN_comm ρ.k n, sumN_comm p n]

/-- the basis vectors sum to `S`, so the entries of `vecOf f` sum to `f·S` -/
theorem sum_vecOf {F : Form K} {ρ : Real K} (hv : Valid F ρ) (f : List K) :
    sumN ρ.k (fun i => vecOf F.d ρ f i) = dotK F.d f F.S := by
  simp only [vecOf, dotK]
  rw [sumN_comm]
  exact sumN_congr fun j hj => by rw [← mul_sumN, hv.sums j hj]

/-- **The prime rows sum to the row `(σ, vrow)`**, by `1·A = σ` and the sums `S` -/
theorem sum_primeEv {F : Form K} {ρ : Real K} (hv : Valid F ρ) (z : List K) :
    sumN ρ.k (fun i => primeEv F.d F.p ρ F.phi i z) = rowEv F.d F.p ρ F.sigma F.vrow z := by
  simp only [primeEv, rowEv, sumN_add]
  rw [sumN_comm ρ.k ρ.k, sumN_comm ρ.k F.p]
  congr 1
  · exact sumN_congr fun l hl => by rw [← sumN_mul, hv.cols l hl]
  · exact sumN_congr fun c _ => by rw [← sumN_mul, sum_vecOf hv]; rfl

/-- the `x`-columns sum, on border row `r`, to `vcol r` -/
theorem sum_rowx {F : Form K} {ρ : Real K} (hv : Valid F ρ) (f : List K) :
    sumN ρ.k (fun l => vecOf F.d ρ f l) = dotK F.d f F.S := sum_vecOf hv f

/-! ## Row transformations -/

/-- `δ_rr'` -/
def delta (r r' : Nat) : K := if r = r' then 1 else 0

/-- `Hinv · H = I` on `n × n` -/
def leftInv (n : Nat) (Hinv H : List (List K)) : Bool :=
  (List.range n).all fun r => (List.range n).all fun r' =>
    sumN n (fun r2 => getM Hinv r r2 * getM H r2 r') == delta r r'

theorem leftInv_spec {n : Nat} {Hinv H : List (List K)} (h : leftInv n Hinv H = true) :
    ∀ r r', r < n → r' < n → sumN n (fun r2 => getM Hinv r r2 * getM H r2 r') = delta r r' := by
  intro r r' hr hr'
  simp only [leftInv, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h r hr r' hr'

/-- `Σ_r' δ_rr' f r' = f r` -/
theorem sumN_delta {n r : Nat} (hr : r < n) (f : Nat → K) : sumN n (fun r' => delta r r' * f r') = f r := by
  rw [sumN_single hr]
  · simp [delta, Fld2.one_mul]
  · intro i _ hne; simp [delta, Ne.symm hne, Fld2.zero_mul]

/-- border row `r2` becomes `Σ_r H_(r2, r) row_r + η_r2 (σ, vrow)`, the last the sum of the prime rows -/
def rowT (H : List (List K)) (eta : List K) (F : Form K) : Form K :=
  { F with
    Psi := tab F.q fun r2 => addV (sumV F.q fun r => smulV (getM H r2 r) (F.psi r)) (smulV (getK eta r2) F.sigma)
    C := tab F.q fun r2 => tab F.p fun c => sumN F.q (fun r => getM H r2 r * F.ent r c) + getK eta r2 * F.vrow c }

theorem rowT_border {F : Form K} {ρ : Real K} (H : List (List K)) (eta : List K) {r2 : Nat} (hr2 : r2 < F.q)
    (z : List K) :
    rowEv F.d F.p ρ ((rowT H eta F).psi r2) ((rowT H eta F).ent r2) z =
      sumN F.q (fun r => getM H r2 r * rowEv F.d F.p ρ (F.psi r) (F.ent r) z) +
        getK eta r2 * rowEv F.d F.p ρ F.sigma F.vrow z := by
  have h1 : (rowT H eta F).psi r2 =
      addV (sumV F.q fun r => smulV (getM H r2 r) (F.psi r)) (smulV (getK eta r2) F.sigma) := by
    simp only [Form.psi, rowT, getD_tab, hr2, ↓reduceIte]
  rw [h1, rowEv_congr (b := addV (sumV F.q fun r => smulV (getM H r2 r) (F.psi r)) (smulV (getK eta r2) F.sigma))
    (g := fun c => sumN F.q (fun r => getM H r2 r * F.ent r c) + getK eta r2 * F.vrow c) (fun _ _ => rfl)
    (fun c hc => by simp only [Form.ent, getM, rowT, getD_tab, hr2, ↓reduceIte, getK_tab, Form.p] at hc ⊢
                    simp [hc])]
  rw [rowEv_add, rowEv_smul]
  congr 1
  rw [show (fun c => sumN F.q (fun r => getM H r2 r * F.ent r c)) =
    (fun c => sumN F.q (fun r => (fun r c => getM H r2 r * F.ent r c) r c)) from rfl, rowEv_sumV]
  exact sumN_congr fun r _ => rowEv_smul _ _ _ _ _ _ _

/-- **A row transformation with a left inverse keeps the kernel** -/
theorem rowT_kerB {F : Form K} {ρ : Real K} (hv : Valid F ρ) {H Hinv : List (List K)} {eta : List K}
    (hinv : leftInv F.q Hinv H = true) (z : List K) : kerB (rowT H eta F) ρ z = kerB F ρ z := by
  have hq : (rowT H eta F).q = F.q := by simp [Form.q, rowT, length_tab]
  have hp : (rowT H eta F).p = F.p := rfl
  have hphi : (rowT H eta F).phi = F.phi := rfl
  have hd : (rowT H eta F).d = F.d := rfl
  apply Bool.eq_iff_iff.mpr
  rw [kerB_iff, kerB_iff, hq, hp, hphi, hd]
  constructor
  · intro ⟨hP, hB⟩
    have hg : rowEv F.d F.p ρ F.sigma F.vrow z = 0 := by
      rw [← sum_primeEv hv]; exact sumN_zero _ hP
    refine ⟨hP, fun r hr => ?_⟩
    have hw : ∀ r2, r2 < F.q →
        sumN F.q (fun r' => getM H r2 r' * rowEv F.d F.p ρ (F.psi r') (F.ent r') z) = 0 := by
      intro r2 hr2
      have := hB r2 hr2
      rwa [rowT_border H eta hr2, hg, mul_zero', add_zero'] at this
    have key : rowEv F.d F.p ρ (F.psi r) (F.ent r) z =
        sumN F.q (fun r2 => getM Hinv r r2 *
          sumN F.q (fun r' => getM H r2 r' * rowEv F.d F.p ρ (F.psi r') (F.ent r') z)) := by
      simp only [mul_sumN, ← Fld2.mul_assoc]
      rw [sumN_comm]
      simp only [← sumN_mul]
      rw [← sumN_delta hr (fun r' => rowEv F.d F.p ρ (F.psi r') (F.ent r') z)]
      exact sumN_congr fun r' hr' => by rw [leftInv_spec hinv r r' hr hr']
    rw [key]
    exact sumN_zero _ fun r2 hr2 => by rw [hw r2 hr2, mul_zero']
  · intro ⟨hP, hB⟩
    have hg : rowEv F.d F.p ρ F.sigma F.vrow z = 0 := by
      rw [← sum_primeEv hv]; exact sumN_zero _ hP
    refine ⟨hP, fun r2 hr2 => ?_⟩
    rw [rowT_border H eta hr2, hg, mul_zero', add_zero']
    exact sumN_zero _ fun r hr => by rw [hB r hr, mul_zero']

/-! ## Column transformations -/

/-- border column `c2` becomes `Σ_c G_(c2, c) col_c + κ_c2 (s, vcol)`, the last the sum of the `x`-columns -/
def colT (G : List (List K)) (kap : List K) (F : Form K) : Form K :=
  { F with
    Phi := tab F.p fun c2 => addV (sumV F.p fun c => smulV (getM G c2 c) (F.phi c)) (smulV (getK kap c2) F.s)
    C := tab F.q fun r => tab F.p fun c2 => sumN F.p (fun c => getM G c2 c * F.ent r c) + getK kap c2 * F.vcol r }

/-- the change of variables of `colT`: `x ↦ x + (κ·y) 1`, `y ↦ Gᵀ y` -/
def colMap (k p : Nat) (G : List (List K)) (kap : List K) (z : List K) : List K :=
  tab (k + p) fun l => if l < k then getK z l + sumN p (fun c2 => getK kap c2 * getK z (k + c2))
    else sumN p (fun c2 => getM G c2 (l - k) * getK z (k + c2))

theorem colMap_x {k p l : Nat} (G : List (List K)) (kap z : List K) (hl : l < k) :
    getK (colMap k p G kap z) l = getK z l + sumN p (fun c2 => getK kap c2 * getK z (k + c2)) := by
  simp only [colMap, getK_tab, show l < k + p by omega, hl, ↓reduceIte]

theorem colMap_y {k p c : Nat} (G : List (List K)) (kap z : List K) (hc : c < p) :
    getK (colMap k p G kap z) (k + c) = sumN p (fun c2 => getM G c2 c * getK z (k + c2)) := by
  simp only [colMap, getK_tab, show k + c < k + p by omega, show ¬ (k + c < k) by omega, ↓reduceIte,
    Nat.add_sub_cancel_left]

/-- the `x` part of a row at `T z` -/
theorem sumx_colMap {k p : Nat} (G : List (List K)) (kap z : List K) (f : Nat → K) :
    sumN k (fun l => f l * getK (colMap k p G kap z) l) =
      sumN k (fun l => f l * getK z l) + sumN p (fun c2 => getK kap c2 * sumN k f * getK z (k + c2)) := by
  rw [sumN_congr (g := fun l => f l * getK z l + f l * sumN p (fun c2 => getK kap c2 * getK z (k + c2)))
    (fun l hl => by rw [colMap_x G kap z hl, Fld2.mul_add])]
  rw [sumN_add]
  congr 1
  rw [← sumN_mul, mul_sumN]
  exact sumN_congr fun c2 _ => by ac_rfl

/-- the `y` part of a row at `T z` -/
theorem sumy_colMap {k p : Nat} (G : List (List K)) (kap z : List K) (f : Nat → K) :
    sumN p (fun c => f c * getK (colMap k p G kap z) (k + c)) =
      sumN p (fun c2 => sumN p (fun c => getM G c2 c * f c) * getK z (k + c2)) := by
  rw [sumN_congr (g := fun c => sumN p (fun c2 => f c * (getM G c2 c * getK z (k + c2))))
    (fun c hc => by rw [colMap_y G kap z hc, mul_sumN])]
  rw [sumN_comm]
  exact sumN_congr fun c2 _ => by rw [sumN_mul]; exact sumN_congr fun c _ => by ac_rfl

/-- `T z` against a row: the `x` part picks up `(κ·y) (Σ vecOf psi)`, the `y` part `Σ G` -/
theorem rowEv_colMap {d p : Nat} {ρ : Real K} (G : List (List K)) (kap : List K) (psi : List K) (crow : Nat → K)
    (z : List K) :
    rowEv d p ρ psi crow (colMap ρ.k p G kap z) =
      rowEv d p ρ psi (fun c2 => sumN p (fun c => getM G c2 c * crow c) +
          getK kap c2 * sumN ρ.k (fun l => vecOf d ρ psi l)) z := by
  simp only [rowEv]
  rw [sumx_colMap, sumy_colMap]
  simp only [add_mul', sumN_add]
  ac_rfl

/-- `T z` against a prime row -/
theorem primeEv_colMap {F : Form K} {ρ : Real K} (hv : Valid F ρ) (G : List (List K)) (kap : List K) {i : Nat}
    (hi : i < ρ.k) (z : List K) :
    primeEv F.d F.p ρ F.phi i (colMap ρ.k F.p G kap z) =
      primeEv F.d F.p ρ (fun c2 => addV (sumV F.p fun c => smulV (getM G c2 c) (F.phi c))
        (smulV (getK kap c2) F.s)) i z := by
  simp only [primeEv]
  rw [sumx_colMap, sumy_colMap, hv.rows i hi]
  simp only [vecOf_addV, vecOf_smulV, vecOf_sumV, add_mul', sumN_add]
  ac_rfl

theorem sumN_delta' {n r : Nat} (hr : r < n) (f : Nat → K) : sumN n (fun r' => delta r' r * f r') = f r := by
  rw [← sumN_delta hr f]
  exact sumN_congr fun r' _ => by simp only [delta]; by_cases h : r' = r <;> simp [h, Ne.symm]

theorem colT_q (G : List (List K)) (kap : List K) (F : Form K) : (colT G kap F).q = F.q := rfl
theorem colT_p (G : List (List K)) (kap : List K) (F : Form K) : (colT G kap F).p = F.p := by
  simp [Form.p, colT, length_tab]

/-- `colT` at `z` is `F` at `T z` -/
theorem colT_kerB {F : Form K} {ρ : Real K} (hv : Valid F ρ) (G : List (List K)) (kap : List K) (z : List K) :
    kerB (colT G kap F) ρ z = kerB F ρ (colMap ρ.k F.p G kap z) := by
  apply Bool.eq_iff_iff.mpr
  rw [kerB_iff, kerB_iff, colT_p, colT_q]
  have hP : ∀ i, i < ρ.k → primeEv (colT G kap F).d F.p ρ (colT G kap F).phi i z =
      primeEv F.d F.p ρ F.phi i (colMap ρ.k F.p G kap z) := by
    intro i hi
    rw [primeEv_colMap hv G kap hi]
    simp only [primeEv]
    congr 1
    apply sumN_congr
    intro c hc
    simp only [Form.phi, colT, getD_tab, hc, ↓reduceIte]
  have hB : ∀ r, r < F.q → rowEv (colT G kap F).d F.p ρ ((colT G kap F).psi r) ((colT G kap F).ent r) z =
      rowEv F.d F.p ρ (F.psi r) (F.ent r) (colMap ρ.k F.p G kap z) := by
    intro r hr
    rw [rowEv_colMap]
    apply rowEv_congr (fun _ _ => rfl)
    intro c2 hc2
    simp only [Form.ent, getM, colT, getD_tab, hr, ↓reduceIte, getK_tab, hc2, Form.vcol]
    rw [sum_vecOf hv]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨fun i hi => by rw [← hP i hi]; exact h1 i hi, fun r hr => by rw [← hB r hr]; exact h2 r hr⟩
  · intro ⟨h1, h2⟩
    exact ⟨fun i hi => by rw [hP i hi]; exact h1 i hi, fun r hr => by rw [hB r hr]; exact h2 r hr⟩

theorem length_colMap (k p : Nat) (G : List (List K)) (kap z : List K) : (colMap k p G kap z).length = k + p :=
  length_tab _ _

/-- the `κ` of the inverse change of variables -/
def kapInv (p : Nat) (Ginv : List (List K)) (kap : List K) : List K :=
  tab p fun c => sumN p (fun c2 => getM Ginv c c2 * getK kap c2)

theorem colMap_colMap {k p : Nat} {G Ginv : List (List K)} {kap : List K} (h1 : leftInv p Ginv G = true)
    (z : List K) (hz : z.length = k + p) :
    colMap k p G kap (colMap k p Ginv (kapInv p Ginv kap) z) = z := by
  apply eq_of_getK (length_colMap _ _ _ _ _) hz
  intro l hl
  by_cases hx : l < k
  · have hB : sumN p (fun c2 => getK kap c2 * getK (colMap k p Ginv (kapInv p Ginv kap) z) (k + c2)) =
        sumN p (fun c => getK (kapInv p Ginv kap) c * getK z (k + c)) := by
      rw [sumN_congr (g := fun c2 => sumN p (fun c => getK kap c2 * getM Ginv c c2 * getK z (k + c)))
        (fun c2 hc2 => by rw [colMap_y _ _ _ hc2, mul_sumN]; exact sumN_congr fun c _ => by ac_rfl)]
      rw [sumN_comm]
      apply sumN_congr
      intro c hc
      simp only [kapInv, getK_tab, hc, ↓reduceIte, sumN_mul]
      exact sumN_congr fun c2 _ => by ac_rfl
    rw [colMap_x _ _ _ hx, hB, colMap_x _ _ _ hx, Fld2.add_assoc, Fld2.add_self, add_zero']
  · obtain ⟨c, rfl⟩ : ∃ c, l = k + c := ⟨l - k, by omega⟩
    have hc : c < p := by omega
    rw [colMap_y _ _ _ hc]
    rw [sumN_congr (g := fun c2 => sumN p (fun c' => getM G c2 c * getM Ginv c' c2 * getK z (k + c')))
      (fun c2 hc2 => by rw [colMap_y _ _ _ hc2, mul_sumN]; exact sumN_congr fun c' _ => by ac_rfl)]
    rw [sumN_comm]
    rw [← sumN_delta' hc (fun c' => getK z (k + c'))]
    apply sumN_congr
    intro c' hc'
    rw [← leftInv_spec h1 c' c hc' hc, sumN_mul]
    exact sumN_congr fun c2 _ => by ac_rfl

theorem colMap_colMap' {k p : Nat} {G Ginv : List (List K)} {kap : List K} (h2 : leftInv p G Ginv = true)
    (z : List K) (hz : z.length = k + p) :
    colMap k p Ginv (kapInv p Ginv kap) (colMap k p G kap z) = z := by
  apply eq_of_getK (length_colMap _ _ _ _ _) hz
  intro l hl
  by_cases hx : l < k
  · have hB : sumN p (fun c => getK (kapInv p Ginv kap) c * getK (colMap k p G kap z) (k + c)) =
        sumN p (fun c2 => getK kap c2 * getK z (k + c2)) := by
      rw [sumN_congr (g := fun c => sumN p (fun c2 => getK (kapInv p Ginv kap) c * getM G c2 c * getK z (k + c2)))
        (fun c hc => by rw [colMap_y _ _ _ hc, mul_sumN]; exact sumN_congr fun c2 _ => by ac_rfl)]
      rw [sumN_comm]
      apply sumN_congr
      intro c2 hc2
      rw [show (fun c => getK (kapInv p Ginv kap) c * getM G c2 c * getK z (k + c2)) =
        (fun c => (getK (kapInv p Ginv kap) c * getM G c2 c) * getK z (k + c2)) from rfl, ← sumN_mul]
      congr 1
      rw [sumN_congr (g := fun c => sumN p (fun c3 => getM G c2 c * getM Ginv c c3 * getK kap c3))
        (fun c hc => by simp only [kapInv, getK_tab, hc, ↓reduceIte, sumN_mul]
                        exact sumN_congr fun c3 _ => by ac_rfl)]
      rw [sumN_comm, ← sumN_delta hc2 (getK kap)]
      exact sumN_congr fun c3 hc3 => by rw [← leftInv_spec h2 c2 c3 hc2 hc3, sumN_mul]
    rw [colMap_x _ _ _ hx, hB, colMap_x _ _ _ hx, Fld2.add_assoc, Fld2.add_self, add_zero']
  · obtain ⟨c2, rfl⟩ : ∃ c, l = k + c := ⟨l - k, by omega⟩
    have hc2 : c2 < p := by omega
    rw [colMap_y _ _ _ hc2]
    rw [sumN_congr (g := fun c => sumN p (fun c' => getM Ginv c c2 * getM G c' c * getK z (k + c')))
      (fun c hc => by rw [colMap_y _ _ _ hc, mul_sumN]; exact sumN_congr fun c' _ => by ac_rfl)]
    rw [sumN_comm]
    rw [← sumN_delta' hc2 (fun c' => getK z (k + c'))]
    apply sumN_congr
    intro c' hc'
    rw [← leftInv_spec h2 c' c2 hc' hc2, sumN_mul]
    exact sumN_congr fun c _ => by ac_rfl

/-- **A column transformation with a two-sided inverse keeps the count** -/
theorem colT_kerN {F : Form K} {ρ : Real K} (hv : Valid F ρ) {G Ginv : List (List K)} (kap : List K)
    (h1 : leftInv F.p Ginv G = true) (h2 : leftInv F.p G Ginv = true) : kerN (colT G kap F) ρ = kerN F ρ := by
  unfold kerN
  rw [colT_p]
  rw [countP_congr fun z _ => colT_kerB hv G kap z]
  exact countP_bij (colMap ρ.k F.p G kap) (colMap ρ.k F.p Ginv (kapInv F.p Ginv kap))
    (fun _ _ => length_colMap _ _ _ _ _) (fun _ _ => length_colMap _ _ _ _ _)
    (fun z hz => colMap_colMap' h2 z hz) (fun z hz => colMap_colMap h1 z hz) (kerB F ρ)

/-- **A row transformation with a left inverse keeps the count** -/
theorem rowT_kerN {F : Form K} {ρ : Real K} (hv : Valid F ρ) {H Hinv : List (List K)} (eta : List K)
    (hinv : leftInv F.q Hinv H = true) : kerN (rowT H eta F) ρ = kerN F ρ := by
  unfold kerN
  exact countP_congr fun z _ => rowT_kerB hv hinv z

/-! ## Deletions -/

/-- delete border row `r` -/
def delRow (r : Nat) (F : Form K) : Form K := { F with Psi := F.Psi.eraseIdx r, C := F.C.eraseIdx r }

/-- delete border column `c` -/
def delCol (c : Nat) (F : Form K) : Form K := { F with Phi := F.Phi.eraseIdx c, C := F.C.map (·.eraseIdx c) }

omit [DecidableEq K] [Fld2 K] in
theorem delRow_q {r : Nat} {F : Form K} (hr : r < F.q) : (delRow r F).q + 1 = F.q := by
  simp only [Form.q, delRow, List.length_eraseIdx]; simp only [Form.q] at hr; simp [hr]; omega

omit [DecidableEq K] [Fld2 K] in
theorem delCol_p {c : Nat} {F : Form K} (hc : c < F.p) : (delCol c F).p + 1 = F.p := by
  simp only [Form.p, delCol, List.length_eraseIdx]; simp only [Form.p] at hc; simp [hc]; omega

omit [DecidableEq K] [Fld2 K] in
theorem delRow_psi (r r' : Nat) (F : Form K) : (delRow r F).psi r' = F.psi (skip r r') := getD_eraseIdx _ _ _ _

theorem delRow_ent (r r' c : Nat) (F : Form K) : (delRow r F).ent r' c = F.ent (skip r r') c := by
  simp only [Form.ent, getM, delRow, getD_eraseIdx]

omit [DecidableEq K] [Fld2 K] in
theorem delCol_phi (c c' : Nat) (F : Form K) : (delCol c F).phi c' = F.phi (skip c c') := getD_eraseIdx _ _ _ _

theorem delCol_ent (c r c' : Nat) (F : Form K) : (delCol c F).ent r c' = F.ent r (skip c c') := by
  simp only [Form.ent, getM, delCol]
  have : (F.C.map (·.eraseIdx c)).getD r [] = (F.C.getD r []).eraseIdx c := by
    have h := getD_map' F.C (·.eraseIdx c) r []
    simpa using h
  rw [this]
  exact getD_eraseIdx _ _ _ _

/-- the `x` part at `v` with a `y`-coordinate inserted -/
theorem sumx_insert {k c : Nat} (a : K) {v : List K} (hv : k + c ≤ v.length) (f : Nat → K) :
    sumN k (fun l => f l * getK (insertAt (k + c) a v) l) = sumN k (fun l => f l * getK v l) := by
  apply sumN_congr
  intro l hl
  have : skip (k + c) l = l := by simp [skip]; omega
  rw [← getK_insertAt_skip a hv l, this]

/-- the `y` part at `v` with coordinate `c` inserted -/
theorem sumy_insert {k p c : Nat} (hc : c ≤ p) (a : K) {v : List K} (hv : v.length = k + p) (g : Nat → K) :
    sumN (p + 1) (fun c' => g c' * getK (insertAt (k + c) a v) (k + c')) =
      sumN p (fun c' => g (skip c c') * getK v (k + c')) + g c * a := by
  rw [sumN_skip hc, getK_insertAt_self a (by omega), Fld2.add_comm]
  congr 1
  apply sumN_congr
  intro c' _
  have : k + skip c c' = skip (k + c) (k + c') := by simp only [skip]; split <;> split <;> omega
  rw [this, getK_insertAt_skip a (by omega)]

theorem rowEv_insert {d p c : Nat} (hc : c ≤ p) {ρ : Real K} (psi : List K) (crow : Nat → K) (a : K) {v : List K}
    (hv : v.length = ρ.k + p) :
    rowEv d (p + 1) ρ psi crow (insertAt (ρ.k + c) a v) = rowEv d p ρ psi (fun c' => crow (skip c c')) v + crow c * a := by
  simp only [rowEv]
  rw [sumx_insert a (by omega), sumy_insert hc a hv, Fld2.add_assoc]

theorem primeEv_insert {d p c : Nat} (hc : c ≤ p) {ρ : Real K} (phi : Nat → List K) (i : Nat) (a : K) {v : List K}
    (hv : v.length = ρ.k + p) :
    primeEv d (p + 1) ρ phi i (insertAt (ρ.k + c) a v) =
      primeEv d p ρ (fun c' => phi (skip c c')) i v + vecOf d ρ (phi c) i * a := by
  simp only [primeEv]
  rw [sumx_insert a (by omega), sumy_insert hc a hv, Fld2.add_assoc]

theorem rowEv_zero {d p : Nat} {ρ : Real K} {psi : List K} {crow : Nat → K} (hpsi : ∀ j, j < d → getK psi j = 0)
    (hc : ∀ c, c < p → crow c = 0) (z : List K) : rowEv d p ρ psi crow z = 0 := by
  simp only [rowEv]
  rw [sumN_zero _ fun l _ => by rw [vecOf_zero hpsi, Fld2.zero_mul], sumN_zero _ fun c hc' => by rw [hc c hc',
    Fld2.zero_mul], add_zero']

/-- a prime row at `v` with `y`-coordinate `c` inserted -/
theorem prime_ins {F : Form K} {ρ : Real K} {c : Nat} (hc : c < F.p) {v : List K}
    (hv : v.length = ρ.k + (delCol c F).p) (a : K) (i : Nat) :
    primeEv F.d F.p ρ F.phi i (insertAt (ρ.k + c) a v) =
      primeEv F.d (delCol c F).p ρ (delCol c F).phi i v + vecOf F.d ρ (F.phi c) i * a := by
  have hp := delCol_p hc
  rw [← hp, primeEv_insert (by omega) _ _ _ hv]
  have : (delCol c F).phi = fun c' => F.phi (skip c c') := funext fun c' => delCol_phi c c' F
  rw [this]

/-- a border row at `v` with `y`-coordinate `c` inserted -/
theorem border_ins {G : Form K} {ρ : Real K} {c : Nat} (hc : c < G.p) {v : List K}
    (hv : v.length = ρ.k + (delCol c G).p) (a : K) (r : Nat) :
    rowEv G.d G.p ρ (G.psi r) (G.ent r) (insertAt (ρ.k + c) a v) =
      rowEv G.d (delCol c G).p ρ ((delCol c G).psi r) ((delCol c G).ent r) v + G.ent r c * a := by
  have hp := delCol_p hc
  rw [← hp, rowEv_insert (by omega) _ _ _ hv]
  have : (delCol c G).ent r = fun c' => G.ent r (skip c c') := funext fun c' => delCol_ent c r c' G
  rw [this]
  rfl

theorem kerN_insert {F F' : Form K} {ρ : Real K} {c : Nat} (hc : c ≤ F'.p) (hp : F'.p + 1 = F.p) :
    kerN F ρ = sumL (Fld2.elems : List K) (fun a =>
      (allVecs (ρ.k + F'.p)).countP fun v => kerB F ρ (insertAt (ρ.k + c) a v)) := by
  unfold kerN
  rw [← hp, show ρ.k + (F'.p + 1) = (ρ.k + F'.p) + 1 by omega, countP_insert (c := ρ.k + c) (by omega)]

/-- **Deleting a zero column divides the count by `|K|`** -/
theorem zeroCol_kerN {F : Form K} {ρ : Real K} {c : Nat} (hc : c < F.p) (hphi : ∀ j, j < F.d → getK (F.phi c) j = 0)
    (hent : ∀ r, r < F.q → F.ent r c = 0) :
    kerN F ρ = (Fld2.elems : List K).length * kerN (delCol c F) ρ := by
  have hp := delCol_p hc
  rw [kerN_insert (F' := delCol c F) (c := c) (by omega) hp, kerN, ← sumL_const]
  apply sumL_congr
  intro a _
  apply countP_congr
  intro v hv
  have hv := length_of_mem_allVecs hv
  apply Bool.eq_iff_iff.mpr
  rw [kerB_iff, kerB_iff]
  have e1 : ∀ i, primeEv F.d F.p ρ F.phi i (insertAt (ρ.k + c) a v) =
      primeEv (delCol c F).d (delCol c F).p ρ (delCol c F).phi i v := by
    intro i; rw [prime_ins hc hv, vecOf_zero hphi, Fld2.zero_mul, add_zero']; rfl
  have e2 : ∀ r, r < F.q → rowEv F.d F.p ρ (F.psi r) (F.ent r) (insertAt (ρ.k + c) a v) =
      rowEv (delCol c F).d (delCol c F).p ρ ((delCol c F).psi r) ((delCol c F).ent r) v := by
    intro r hr; rw [border_ins hc hv, hent r hr, Fld2.zero_mul, add_zero']; rfl
  have hq : (delCol c F).q = F.q := rfl
  rw [hq]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨fun i hi => by rw [← e1]; exact h1 i hi, fun r hr => by rw [← e2 r hr]; exact h2 r hr⟩
  · intro ⟨h1, h2⟩
    exact ⟨fun i hi => by rw [e1]; exact h1 i hi, fun r hr => by rw [e2 r hr]; exact h2 r hr⟩

/-- **Deleting a zero row keeps the count** -/
theorem zeroRow_kerN {F : Form K} {ρ : Real K} {r : Nat} (hr : r < F.q) (hpsi : ∀ j, j < F.d → getK (F.psi r) j = 0)
    (hent : ∀ c, c < F.p → F.ent r c = 0) : kerN (delRow r F) ρ = kerN F ρ := by
  unfold kerN
  apply countP_congr
  intro z _
  apply Bool.eq_iff_iff.mpr
  rw [kerB_iff, kerB_iff]
  have hq := delRow_q hr
  have h0 : rowEv F.d F.p ρ (F.psi r) (F.ent r) z = 0 := rowEv_zero hpsi hent z
  have hB : ∀ r', rowEv (delRow r F).d (delRow r F).p ρ ((delRow r F).psi r') ((delRow r F).ent r') z =
      rowEv F.d F.p ρ (F.psi (skip r r')) (F.ent (skip r r')) z := by
    intro r'; rw [delRow_psi, show (delRow r F).ent r' = F.ent (skip r r') from funext fun c => delRow_ent r r' c F]
    rfl
  have hrow : (∀ r', r' < F.q → rowEv F.d F.p ρ (F.psi r') (F.ent r') z = 0) ↔
      ∀ r', r' < (delRow r F).q → rowEv F.d F.p ρ (F.psi (skip r r')) (F.ent (skip r r')) z = 0 := by
    rw [← hq, forall_skip (n := (delRow r F).q) (c := r) (by omega)
      (fun r' => rowEv F.d F.p ρ (F.psi r') (F.ent r') z = 0)]
    exact ⟨fun h => h.2, fun h => ⟨h0, h⟩⟩
  simp only [hB]
  rw [hrow]
  rfl

/-- **Deleting a pivot whose row is 0 on the `x` keeps the count**: row `r` is the unit vector at `y_c` -/
theorem unitRow_kerN {F : Form K} {ρ : Real K} {r c : Nat} (hr : r < F.q) (hc : c < F.p)
    (hpsi : ∀ j, j < F.d → getK (F.psi r) j = 0) (hent : ∀ c', c' < F.p → F.ent r c' = delta c' c) :
    kerN (delCol c (delRow r F)) ρ = kerN F ρ := by
  have hpG : (delRow r F).p = F.p := rfl
  have hp := delCol_p (F := delRow r F) (c := c) (by rw [hpG]; exact hc)
  rw [kerN_insert (F := F) (F' := delCol c (delRow r F)) (c := c) (by omega) (by rw [hp]; rfl)]
  rw [← sumL_elems_ite (0 : K) (kerN (delCol c (delRow r F)) ρ)]
  apply sumL_congr
  intro a _
  rw [kerN]
  by_cases ha : a = 0
  · simp only [ha, ↓reduceIte]
    apply countP_congr
    intro v hv
    have hv := length_of_mem_allVecs hv
    apply Bool.eq_iff_iff.mpr
    rw [kerB_iff, kerB_iff]
    have hq := delRow_q hr
    have e1 : ∀ i, primeEv F.d F.p ρ F.phi i (insertAt (ρ.k + c) 0 v) =
        primeEv (delCol c (delRow r F)).d (delCol c (delRow r F)).p ρ (delCol c (delRow r F)).phi i v := by
      intro i; rw [prime_ins (F := F) hc hv, mul_zero', add_zero']; rfl
    have e2 : ∀ r', rowEv F.d F.p ρ (F.psi (skip r r')) (F.ent (skip r r')) (insertAt (ρ.k + c) 0 v) =
        rowEv (delCol c (delRow r F)).d (delCol c (delRow r F)).p ρ ((delCol c (delRow r F)).psi r')
          ((delCol c (delRow r F)).ent r') v := by
      intro r'
      have := border_ins (G := delRow r F) (by rw [hpG]; exact hc) hv 0 r'
      rw [mul_zero', add_zero', delRow_psi,
        show (delRow r F).ent r' = F.ent (skip r r') from funext fun c => delRow_ent r r' c F] at this
      exact this
    have e0 : rowEv F.d F.p ρ (F.psi r) (F.ent r) (insertAt (ρ.k + c) 0 v) = 0 := by
      have hpF := delCol_p (F := F) hc
      rw [border_ins (G := F) hc hv, mul_zero', add_zero']
      apply rowEv_zero hpsi
      intro c' hc'
      rw [delCol_ent, hent _ (by have := skip_lt (c := c) hc'; omega)]
      simp [delta, skip_ne]
    have hrow : (∀ r', r' < F.q → rowEv F.d F.p ρ (F.psi r') (F.ent r') (insertAt (ρ.k + c) 0 v) = 0) ↔
        ∀ r', r' < (delRow r F).q →
          rowEv F.d F.p ρ (F.psi (skip r r')) (F.ent (skip r r')) (insertAt (ρ.k + c) 0 v) = 0 := by
      rw [← hq, forall_skip (n := (delRow r F).q) (c := r) (by omega)
        (fun r' => rowEv F.d F.p ρ (F.psi r') (F.ent r') (insertAt (ρ.k + c) 0 v) = 0)]
      exact ⟨fun h => h.2, fun h => ⟨e0, h⟩⟩
    rw [hrow]
    simp only [e1, e2]
    rfl
  · simp only [ha, ↓reduceIte]
    rw [eq_comm, List.countP_eq_zero]
    intro v hv
    have hv := length_of_mem_allVecs hv
    intro h
    rw [kerB_iff] at h
    have := h.2 r hr
    rw [border_ins (G := F) hc hv, hent c hc] at this
    simp only [delta, ↓reduceIte, Fld2.one_mul] at this
    have hpF := delCol_p (F := F) hc
    have hz : rowEv F.d (delCol c F).p ρ ((delCol c F).psi r) ((delCol c F).ent r) v = 0 :=
      rowEv_zero hpsi (fun c' hc' => by
        rw [delCol_ent, hent _ (by have := skip_lt (c := c) hc'; omega)]; simp [delta, skip_ne]) v
    rw [hz, Fld2.zero_add] at this
    exact ha this

/-- **Deleting a pivot whose column is 0 on the primes keeps the count**: column `c` is the unit vector at row `r` -/
theorem unitCol_kerN {F : Form K} {ρ : Real K} {r c : Nat} (hr : r < F.q) (hc : c < F.p)
    (hphi : ∀ j, j < F.d → getK (F.phi c) j = 0) (hent : ∀ r', r' < F.q → F.ent r' c = delta r' r) :
    kerN (delCol c (delRow r F)) ρ = kerN F ρ := by
  have hpG : (delRow r F).p = F.p := rfl
  have hp := delCol_p (F := delRow r F) (c := c) (by rw [hpG]; exact hc)
  rw [kerN_insert (F := F) (F' := delCol c (delRow r F)) (c := c) (by omega) (by rw [hp]; rfl)]
  rw [kerN, countP_eq_sumL]
  simp only [countP_eq_sumL]
  rw [sumL_comm]
  apply sumL_congr
  intro v hv
  have hv := length_of_mem_allVecs hv
  let β := rowEv (delCol c F).d (delCol c F).p ρ ((delCol c F).psi r) ((delCol c F).ent r) v
  rw [← sumL_elems_ite β (if kerB (delCol c (delRow r F)) ρ v then 1 else 0)]
  apply sumL_congr
  intro a _
  have hq := delRow_q hr
  have e1 : ∀ i, primeEv F.d F.p ρ F.phi i (insertAt (ρ.k + c) a v) =
      primeEv (delCol c (delRow r F)).d (delCol c (delRow r F)).p ρ (delCol c (delRow r F)).phi i v := by
    intro i; rw [prime_ins (F := F) hc hv, vecOf_zero hphi, Fld2.zero_mul, add_zero']; rfl
  have e2 : ∀ r', r' < (delRow r F).q → rowEv F.d F.p ρ (F.psi (skip r r')) (F.ent (skip r r'))
      (insertAt (ρ.k + c) a v) = rowEv (delCol c (delRow r F)).d (delCol c (delRow r F)).p ρ
        ((delCol c (delRow r F)).psi r') ((delCol c (delRow r F)).ent r') v := by
    intro r' hr'
    have := border_ins (G := delRow r F) (by rw [hpG]; exact hc) hv a r'
    rw [delRow_ent, hent _ (by have := skip_lt (c := r) hr'; omega)] at this
    simp only [delta, skip_ne, ↓reduceIte, Fld2.zero_mul, add_zero'] at this
    rw [delRow_psi, show (delRow r F).ent r' = F.ent (skip r r') from funext fun c => delRow_ent r r' c F] at this
    exact this
  have e0 : rowEv F.d F.p ρ (F.psi r) (F.ent r) (insertAt (ρ.k + c) a v) = β + a := by
    rw [border_ins (G := F) hc hv, hent r hr]
    simp only [delta, ↓reduceIte, Fld2.one_mul]
    rfl
  have hk : kerB F ρ (insertAt (ρ.k + c) a v) = (decide (a = β) && kerB (delCol c (delRow r F)) ρ v) := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true, kerB_iff, kerB_iff, decide_eq_true_iff]
    have hrow : (∀ r', r' < F.q → rowEv F.d F.p ρ (F.psi r') (F.ent r') (insertAt (ρ.k + c) a v) = 0) ↔
        (β + a = 0) ∧ ∀ r', r' < (delRow r F).q →
          rowEv F.d F.p ρ (F.psi (skip r r')) (F.ent (skip r r')) (insertAt (ρ.k + c) a v) = 0 := by
      rw [← hq, forall_skip (n := (delRow r F).q) (c := r) (by omega)
        (fun r' => rowEv F.d F.p ρ (F.psi r') (F.ent r') (insertAt (ρ.k + c) a v) = 0), e0]
    rw [hrow, add_eq_zero_iff]
    constructor
    · intro ⟨h1, h2, h3⟩
      exact ⟨h2.symm, fun i hi => by rw [← e1]; exact h1 i hi, fun r' hr' => by rw [← e2 r' hr']; exact h3 r' hr'⟩
    · intro ⟨h1, h2, h3⟩
      exact ⟨fun i hi => by rw [e1]; exact h2 i hi, h1.symm, fun r' hr' => by rw [e2 r' hr']; exact h3 r' hr'⟩
  rw [hk]
  by_cases h : a = β <;> simp [h]

/-! ## Moves -/

/-- a move of the reduction, with what makes it sound -/
inductive Move (K : Type) where
  | rowOp (H : List (List K)) (eta : List K) (Hinv : List (List K))
  | colOp (G : List (List K)) (kap : List K) (Ginv : List (List K))
  | zeroRow (r : Nat)
  | zeroCol (c : Nat)
  | unitRow (r c : Nat)
  | unitCol (r c : Nat)
  deriving Repr

/-- the move applies -/
def Move.ok : Move K → Form K → Bool
  | .rowOp H _ Hinv, F => leftInv F.q Hinv H
  | .colOp G _ Ginv, F => leftInv F.p Ginv G && leftInv F.p G Ginv
  | .zeroRow r, F => decide (r < F.q) && isZeroV F.d (F.psi r) && (List.range F.p).all fun c => F.ent r c == 0
  | .zeroCol c, F => decide (c < F.p) && isZeroV F.d (F.phi c) && (List.range F.q).all fun r => F.ent r c == 0
  | .unitRow r c, F => decide (r < F.q) && decide (c < F.p) && isZeroV F.d (F.psi r) &&
      (List.range F.p).all fun c' => F.ent r c' == delta c' c
  | .unitCol r c, F => decide (r < F.q) && decide (c < F.p) && isZeroV F.d (F.phi c) &&
      (List.range F.q).all fun r' => F.ent r' c == delta r' r

/-- the form after the move -/
def Move.apply : Move K → Form K → Form K
  | .rowOp H eta _, F => rowT H eta F
  | .colOp G kap _, F => colT G kap F
  | .zeroRow r, F => delRow r F
  | .zeroCol c, F => { delCol c F with zero := F.zero + 1 }
  | .unitRow r c, F => delCol c (delRow r F)
  | .unitCol r c, F => delCol c (delRow r F)

/-- `|K|` -/
abbrev card (K : Type) [DecidableEq K] [Fld2 K] : Nat := (Fld2.elems : List K).length

theorem all_range {n : Nat} {f : Nat → Bool} (h : (List.range n).all f = true) : ∀ i, i < n → f i = true := by
  intro i hi; simp only [List.all_eq_true, List.mem_range] at h; exact h i hi

/-- **Every move is sound**: it keeps `Valid` and `kerN · |K|^zero` -/
theorem Move.sound (m : Move K) (F : Form K) (ρ : Real K) (hv : Valid F ρ) (h : m.ok F = true) :
    Valid (m.apply F) ρ ∧ kerN F ρ * card K ^ F.zero = kerN (m.apply F) ρ * card K ^ (m.apply F).zero := by
  have hv' : ∀ G : Form K, G.d = F.d → G.s = F.s → G.sigma = F.sigma → G.S = F.S → Valid G ρ := by
    intro G h1 h2 h3 h4
    exact ⟨fun i hi => by rw [h1, h2]; exact hv.rows i hi, fun l hl => by rw [h1, h3]; exact hv.cols l hl,
      fun j hj => by rw [h4]; exact hv.sums j (by rw [← h1]; exact hj)⟩
  cases m with
  | rowOp H eta Hinv =>
    refine ⟨hv' _ rfl rfl rfl rfl, ?_⟩
    simp only [Move.apply]
    rw [rowT_kerN hv eta h]; rfl
  | colOp G kap Ginv =>
    refine ⟨hv' _ rfl rfl rfl rfl, ?_⟩
    simp only [Move.ok, Bool.and_eq_true] at h
    simp only [Move.apply]
    rw [colT_kerN hv kap h.1 h.2]; rfl
  | zeroRow r =>
    refine ⟨hv' _ rfl rfl rfl rfl, ?_⟩
    simp only [Move.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hr, hz⟩, he⟩ := h
    simp only [Move.apply]
    rw [zeroRow_kerN hr (isZeroV_spec hz) (fun c hc => by simpa using all_range he c hc)]; rfl
  | zeroCol c =>
    refine ⟨hv' _ rfl rfl rfl rfl, ?_⟩
    simp only [Move.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hc, hz⟩, he⟩ := h
    simp only [Move.apply]
    rw [zeroCol_kerN hc (isZeroV_spec hz) (fun r hr => by simpa using all_range he r hr), Nat.pow_succ]
    have : kerN { delCol c F with zero := F.zero + 1 } ρ = kerN (delCol c F) ρ := rfl
    rw [this, Nat.mul_comm (card K) _, Nat.mul_assoc, Nat.mul_comm (card K) (card K ^ F.zero)]
  | unitRow r c =>
    refine ⟨hv' _ rfl rfl rfl rfl, ?_⟩
    simp only [Move.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hr, hc⟩, hz⟩, he⟩ := h
    simp only [Move.apply]
    rw [unitRow_kerN hr hc (isZeroV_spec hz) (fun c' hc' => by simpa using all_range he c' hc')]; rfl
  | unitCol r c =>
    refine ⟨hv' _ rfl rfl rfl rfl, ?_⟩
    simp only [Move.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hr, hc⟩, hz⟩, he⟩ := h
    simp only [Move.apply]
    rw [unitCol_kerN hr hc (isZeroV_spec hz) (fun r' hr' => by simpa using all_range he r' hr')]; rfl

/-- apply moves in turn, each checked -/
def runMoves : List (Move K) → Form K → Option (Form K)
  | [], F => some F
  | m :: ms, F => if m.ok F then runMoves ms (m.apply F) else none

theorem runMoves_sound (ms : List (Move K)) (F F' : Form K) (ρ : Real K) (hv : Valid F ρ)
    (h : runMoves ms F = some F') :
    Valid F' ρ ∧ kerN F ρ * card K ^ F.zero = kerN F' ρ * card K ^ F'.zero := by
  induction ms generalizing F with
  | nil => simp only [runMoves, Option.some.injEq] at h; subst h; exact ⟨hv, rfl⟩
  | cons m ms ih =>
    simp only [runMoves] at h
    split at h
    · rename_i hok
      obtain ⟨hv1, he1⟩ := m.sound F ρ hv hok
      obtain ⟨hv2, he2⟩ := ih (m.apply F) hv1 h
      exact ⟨hv2, he1.trans he2⟩
    · contradiction

/-- two forms with the same entries -/
def sameForm (F G : Form K) : Bool :=
  F.d == G.d && F.q == G.q && F.p == G.p && F.zero == G.zero &&
  (List.range F.d).all (fun j => getK F.s j == getK G.s j && getK F.sigma j == getK G.sigma j &&
    getK F.S j == getK G.S j) &&
  (List.range F.q).all (fun r => (List.range F.d).all fun j => getK (F.psi r) j == getK (G.psi r) j) &&
  (List.range F.p).all (fun c => (List.range F.d).all fun j => getK (F.phi c) j == getK (G.phi c) j) &&
  (List.range F.q).all (fun r => (List.range F.p).all fun c => F.ent r c == G.ent r c)

theorem sameForm_sound {F G : Form K} (h : sameForm F G = true) (ρ : Real K) :
    (Valid F ρ → Valid G ρ) ∧ kerN F ρ = kerN G ρ ∧ F.zero = G.zero := by
  simp only [sameForm, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, hq⟩, hp⟩, hz⟩, hs⟩, hpsi⟩, hphi⟩, hent⟩ := h
  have hs' := fun j hj => all_range hs j hj
  simp only [Bool.and_eq_true, beq_iff_eq] at hs'
  have hpsi' : ∀ r, r < F.q → ∀ j, j < F.d → getK (F.psi r) j = getK (G.psi r) j := fun r hr j hj => by
    simpa using all_range (all_range hpsi r hr) j hj
  have hphi' : ∀ c, c < F.p → ∀ j, j < F.d → getK (F.phi c) j = getK (G.phi c) j := fun c hc j hj => by
    simpa using all_range (all_range hphi c hc) j hj
  have hent' : ∀ r, r < F.q → ∀ c, c < F.p → F.ent r c = G.ent r c := fun r hr c hc => by
    simpa using all_range (all_range hent r hr) c hc
  refine ⟨fun hv => ⟨fun i hi => ?_, fun l hl => ?_, fun j hj => ?_⟩, ?_, hz⟩
  · rw [hv.rows i hi, ← hd]; exact vecOf_congr (fun j hj => (hs' j hj).1.1) i
  · rw [hv.cols l hl, ← hd]; exact vecOf_congr (fun j hj => (hs' j hj).1.2) l
  · rw [← hd] at hj; rw [hv.sums j hj]; exact (hs' j hj).2
  · unfold kerN
    rw [← hp]
    apply countP_congr
    intro z _
    apply Bool.eq_iff_iff.mpr
    rw [kerB_iff, kerB_iff, ← hd, ← hp, ← hq]
    have e1 : ∀ i, primeEv F.d F.p ρ F.phi i z = primeEv F.d F.p ρ G.phi i z := fun i => by
      simp only [primeEv]; congr 1
      exact sumN_congr fun c hc => by rw [vecOf_congr (hphi' c hc) i]
    have e2 : ∀ r, r < F.q → rowEv F.d F.p ρ (F.psi r) (F.ent r) z = rowEv F.d F.p ρ (G.psi r) (G.ent r) z :=
      fun r hr => rowEv_congr (hpsi' r hr) (hent' r hr) z
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨fun i hi => by rw [← e1]; exact h1 i hi, fun r hr => by rw [← e2 r hr]; exact h2 r hr⟩
    · intro ⟨h1, h2⟩
      exact ⟨fun i hi => by rw [e1]; exact h1 i hi, fun r hr => by rw [e2 r hr]; exact h2 r hr⟩

end

end ThetaLaws.TwoAdic
