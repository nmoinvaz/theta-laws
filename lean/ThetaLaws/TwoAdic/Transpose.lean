import ThetaLaws.TwoAdic.Form

/-!
# A square matrix and its transpose have kernels of one size

`matKer m n M` counts the `z ∈ Kⁿ` with `M z = 0` on the first `m` rows. `matKer_transpose`: for `n × n`,
`|ker M| = |ker Mᵀ|`, by counting the pairs `(x, y)` with `yᵀ M x = 0` both ways. For fixed `x` there are `|K|ⁿ`
such `y` where `M x = 0`, and `|K|ⁿ⁻¹` elsewhere (`dot_count_zero`, `dot_count_ne`). `matF` is the realized matrix of
a form, with `kerN F ρ = matKer` of it (`kerN_eq_matKer`), and `kerN_transpose` compares a form with one whose
realized matrix is its transpose.
-/

namespace ThetaLaws.TwoAdic

section
variable {K : Type} [DecidableEq K] [Fld2 K]

theorem sumN_append (a b : Nat) (f : Nat → K) : sumN (a + b) f = sumN a f + sumN b (fun c => f (a + c)) := by
  induction b with
  | zero => simp [sumN, add_zero']
  | succ b ih => rw [← Nat.add_assoc]; simp only [sumN]; rw [ih, Fld2.add_assoc]

/-- row `r` of `M z` -/
def mulRow (n : Nat) (M : Nat → Nat → K) (z : List K) (r : Nat) : K := sumN n fun c => M r c * getK z c

/-- `M z = 0` on the first `m` rows -/
def matKerB (m n : Nat) (M : Nat → Nat → K) (z : List K) : Bool := (List.range m).all fun r => mulRow n M z r == 0

/-- the size of the kernel of the `m × n` matrix `M` -/
def matKer (m n : Nat) (M : Nat → Nat → K) : Nat := (allVecs n).countP (matKerB m n M)

theorem matKerB_iff (m n : Nat) (M : Nat → Nat → K) (z : List K) :
    matKerB m n M z = true ↔ ∀ r, r < m → mulRow n M z r = 0 := by
  simp [matKerB, List.all_eq_true, List.mem_range]

theorem matKer_congr {m n : Nat} {M N : Nat → Nat → K} (h : ∀ r c, r < m → c < n → M r c = N r c) :
    matKer m n M = matKer m n N := by
  unfold matKer
  apply countP_congr
  intro z _
  apply Bool.eq_iff_iff.mpr
  rw [matKerB_iff, matKerB_iff]
  have e : ∀ r, r < m → mulRow n M z r = mulRow n N z r := fun r hr =>
    sumN_congr fun c hc => by rw [h r c hr hc]
  exact ⟨fun hz r hr => (e r hr) ▸ hz r hr, fun hz r hr => (e r hr).symm ▸ hz r hr⟩

/-- the `y` with `y·v = 0`, at `v = 0` -/
theorem dot_count_zero (n : Nat) (v : Nat → K) (hv : ∀ j, j < n → v j = 0) :
    (allVecs n).countP (fun y => sumN n (fun j => getK y j * v j) == 0) = card K ^ n := by
  rw [List.countP_eq_length.mpr, length_allVecs]
  intro y _
  simp only [beq_iff_eq]
  exact sumN_zero n fun j hj => by rw [hv j hj, mul_zero']

theorem mul_inv' {a : K} (ha : a ≠ 0) : a * Fld2.inv a = 1 := by rw [Fld2.mul_comm, Fld2.inv_mul a ha]

/-- the `y` with `y·v = 0`, at `v ≠ 0`: one in `|K|` -/
theorem dot_count_ne (n : Nat) (v : Nat → K) {c : Nat} (hc : c < n) (hvc : v c ≠ 0) :
    (allVecs n).countP (fun y => sumN n (fun j => getK y j * v j) == 0) * card K = card K ^ n := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hc' : c ≤ n' := by omega
  rw [countP_insert hc']
  have hD : ∀ (a : K) (y : List K), y ∈ allVecs n' →
      (sumN (n' + 1) (fun j => getK (insertAt c a y) j * v j) == 0) =
        (a == sumN n' (fun i => getK y i * v (skip c i)) * Fld2.inv (v c)) := by
    intro a y hy
    have hl := length_of_mem_allVecs hy
    rw [sumN_skip hc', getK_insertAt_self a (by omega)]
    have : sumN n' (fun i => getK (insertAt c a y) (skip c i) * v (skip c i)) =
        sumN n' (fun i => getK y i * v (skip c i)) :=
      sumN_congr fun i _ => by rw [getK_insertAt_skip a (by omega)]
    rw [this]
    generalize sumN n' (fun i => getK y i * v (skip c i)) = D
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    rw [add_eq_zero_iff]
    constructor
    · intro h; rw [← h, Fld2.mul_assoc, mul_inv' hvc, mul_one']
    · intro h; rw [h, Fld2.mul_assoc, Fld2.inv_mul _ hvc, mul_one']
  have e : ∀ a : K, (allVecs n').countP (fun y => sumN (n' + 1) (fun j => getK (insertAt c a y) j * v j) == 0) =
      sumL (allVecs n') (fun y => if a = sumN n' (fun i => getK y i * v (skip c i)) * Fld2.inv (v c) then 1 else 0) := by
    intro a
    rw [countP_congr fun y hy => hD a y hy, countP_eq_sumL]
    exact sumL_congr fun y _ => by simp only [beq_iff_eq]
  rw [sumL_congr fun a _ => e a, sumL_comm, sumL_congr fun y _ => sumL_elems_eq _, sumL_const, length_allVecs,
    Nat.mul_one, Nat.pow_succ]

theorem sumL_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) : sumL l f * c = sumL l (fun a => f a * c) := by
  induction l with
  | nil => simp [sumL]
  | cons a l ih => simp only [sumL_cons, Nat.add_mul, ih]

/-- the `y` with `yᵀ M x = 0`, for one `x` -/
def pairCount (n : Nat) (M : Nat → Nat → K) (x : List K) : Nat :=
  (allVecs n).countP fun y => sumN n (fun j => getK y j * mulRow n M x j) == 0

theorem pairCount_mul (n : Nat) (M : Nat → Nat → K) (x : List K) :
    pairCount n M x * card K = card K ^ n + (if matKerB n n M x then 1 else 0) * (card K ^ n * (card K - 1)) := by
  have hq : 1 ≤ card K := by
    have := Fld2.count_elems (0 : K)
    have : 0 < (Fld2.elems : List K).count 0 := by omega
    exact Nat.lt_of_lt_of_le this (List.count_le_length)
  by_cases h : matKerB n n M x = true
  · rw [pairCount, dot_count_zero n _ ((matKerB_iff n n M x).mp h)]
    simp only [h, ↓reduceIte, Nat.one_mul]
    obtain ⟨r, hr⟩ : ∃ r, card K = r + 1 := ⟨card K - 1, by omega⟩
    rw [hr, Nat.add_sub_cancel, Nat.mul_succ, Nat.add_comm]
  · have : ∃ r, r < n ∧ mulRow n M x r ≠ 0 := by
      rw [matKerB_iff] at h
      exact Classical.byContradiction fun hn => h fun r hr => Classical.byContradiction fun h0 => hn ⟨r, hr, h0⟩
    obtain ⟨r, hr, h0⟩ := this
    rw [pairCount, dot_count_ne n _ hr h0]
    simp [h]

theorem pairCount_sum (n : Nat) (M : Nat → Nat → K) :
    sumL (allVecs n) (fun x => pairCount n M x * card K) = card K ^ n * card K ^ n + matKer n n M * (card K ^ n * (card K - 1)) := by
  rw [sumL_congr fun x _ => pairCount_mul n M x, sumL_add, sumL_const, length_allVecs, ← sumL_mul_right]
  congr 2
  rw [matKer, countP_eq_sumL]

/-- `yᵀ M x = xᵀ Mᵀ y` -/
theorem bilin_swap (n : Nat) (M : Nat → Nat → K) (x y : List K) :
    sumN n (fun j => getK y j * mulRow n M x j) = sumN n (fun j => getK x j * mulRow n (fun r c => M c r) y j) := by
  simp only [mulRow, mul_sumN]
  rw [sumN_comm]
  apply sumN_congr; intro j _; apply sumN_congr; intro c _
  ac_rfl

/-- **`|ker M| = |ker Mᵀ|`** for a square matrix -/
theorem matKer_transpose (n : Nat) (M : Nat → Nat → K) (hq : 2 ≤ card K) :
    matKer n n M = matKer n n (fun r c => M c r) := by
  have pair : sumL (allVecs n) (pairCount n M) = sumL (allVecs n) (pairCount n (fun r c => M c r)) := by
    unfold pairCount
    simp only [countP_eq_sumL]
    rw [sumL_comm]
    exact sumL_congr fun y _ => sumL_congr fun x _ => by rw [bilin_swap]
  have e1 := pairCount_sum n M
  have e2 := pairCount_sum n (fun r c => M c r)
  rw [← sumL_mul_right, pair, sumL_mul_right, e2] at e1
  have hpos : 0 < card K ^ n * (card K - 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  exact (Nat.eq_of_mul_eq_mul_right hpos (Nat.add_left_cancel e1)).symm

/-! ## The realized matrix of a form -/

/-- the realized `(k + q) × (k + p)` matrix: `A` and the border columns on the primes, the border rows and `C` -/
def matF (F : Form K) (ρ : Real K) (r c : Nat) : K :=
  if r < ρ.k then (if c < ρ.k then ρ.A r c else vecOf F.d ρ (F.phi (c - ρ.k)) r)
  else (if c < ρ.k then vecOf F.d ρ (F.psi (r - ρ.k)) c else F.ent (r - ρ.k) (c - ρ.k))

theorem mulRow_matF_prime (F : Form K) (ρ : Real K) (z : List K) {i : Nat} (hi : i < ρ.k) :
    mulRow (ρ.k + F.p) (matF F ρ) z i = primeEv F.d F.p ρ F.phi i z := by
  unfold mulRow primeEv
  rw [sumN_append]
  congr 1
  · exact sumN_congr fun l hl => by simp [matF, hi, hl]
  · exact sumN_congr fun c _ => by simp [matF, hi, show ¬ (ρ.k + c < ρ.k) by omega]

theorem mulRow_matF_border (F : Form K) (ρ : Real K) (z : List K) (r : Nat) :
    mulRow (ρ.k + F.p) (matF F ρ) z (ρ.k + r) = rowEv F.d F.p ρ (F.psi r) (F.ent r) z := by
  unfold mulRow rowEv
  rw [sumN_append]
  congr 1
  · exact sumN_congr fun l hl => by simp [matF, hl, show ¬ (ρ.k + r < ρ.k) by omega]
  · exact sumN_congr fun c _ => by simp [matF, show ¬ (ρ.k + r < ρ.k) by omega, show ¬ (ρ.k + c < ρ.k) by omega]

theorem kerN_eq_matKer (F : Form K) (ρ : Real K) : kerN F ρ = matKer (ρ.k + F.q) (ρ.k + F.p) (matF F ρ) := by
  unfold kerN matKer
  apply countP_congr
  intro z _
  apply Bool.eq_iff_iff.mpr
  rw [kerB_iff, matKerB_iff]
  constructor
  · intro ⟨h1, h2⟩ r hr
    by_cases h : r < ρ.k
    · rw [mulRow_matF_prime F ρ z h]; exact h1 r h
    · obtain ⟨r', rfl⟩ : ∃ r', r = ρ.k + r' := ⟨r - ρ.k, by omega⟩
      rw [mulRow_matF_border]; exact h2 r' (by omega)
  · intro h
    refine ⟨fun i hi => ?_, fun r hr => ?_⟩
    · rw [← mulRow_matF_prime F ρ z hi]; exact h i (by omega)
    · rw [← mulRow_matF_border]; exact h _ (by omega)

/-- **A form whose realized matrix is the transpose** of a square one has the same count: `G` has `F`'s border
rows as columns and its columns as rows, the transposed corner, and a core transposed from `F`'s -/
theorem kerN_transpose {F G : Form K} {ρ ρ' : Real K} (hk : ρ'.k = ρ.k) (he : ρ'.e = ρ.e) (hd : G.d = F.d)
    (hPhi : G.Phi = F.Psi) (hPsi : G.Psi = F.Phi) (hC : ∀ r c, r < F.p → c < F.q → G.ent r c = F.ent c r)
    (hA : ∀ i j, i < ρ.k → j < ρ.k → ρ'.A i j = ρ.A j i) (hsq : F.p = F.q) (hq : 2 ≤ card K) :
    kerN G ρ' = kerN F ρ := by
  have hGp : G.p = F.q := by simp [Form.p, Form.q, hPhi]
  have hGq : G.q = F.p := by simp [Form.p, Form.q, hPsi]
  have hv : ∀ f i, vecOf G.d ρ' f i = vecOf F.d ρ f i := by intro f i; simp only [vecOf, hd, he]
  rw [kerN_eq_matKer, kerN_eq_matKer, hk, hGp, hGq, hsq, matKer_transpose _ (matF F ρ) hq]
  apply matKer_congr
  intro r c hr hc
  simp only [matF, hk]
  by_cases h1 : r < ρ.k <;> by_cases h2 : c < ρ.k <;> simp only [h1, h2, ↓reduceIte]
  · exact hA r c h1 h2
  · simp only [Form.phi, Form.psi, hPhi, hv]
  · simp only [Form.phi, Form.psi, hPsi, hv]
  · exact hC _ _ (by omega) (by omega)

end

end ThetaLaws.TwoAdic
