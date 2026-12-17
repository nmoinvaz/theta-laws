import ThetaLaws.TwoAdic.Redei2
import ThetaLaws.TwoAdic.RankBridge
import ThetaLaws.TwoAdic.Core
import ThetaLaws.TwoAdic.Floor

/-!
# Lemma 13 at every `k`: (77)–(80)

`proofs/two-adic.md`, Lemma 13. Over `K = ℚ(√−2)` take `𝔫 = 𝔭_1 ⋯ 𝔭_k`, numbered here with the `k₃` primes
`≡ 3 (mod 8)` first and the `k₁` primes `≡ 1` after them. The `√−2`-Selmer group of `E_D` is the set of
`d = (−1)^a √−2^b ∏ λ_j^{x_j}` with `d ∈ W_v` at every place, and `W_v = W_v^⊥` turns each condition into
`(d, w_v)_v = 0` for the generators `w_v` of `W_v`. `Data13.selM` is that matrix over `𝔽₂`:

* at `𝔭_i`, the tame symbol against `w_i = 2` (`p_i ≡ 3`) or `w_i = D(−2 + √2)` (`p_i ≡ 1`), from the Legendre
  symbols of the generators, with `D = ux ∏ λ_j`;
* at `√−2`, the Hilbert symbols of `Redei2.lean` against `−1` and `w = wantK D`.

`lemma13_eta` and `lemma13_border` count its kernel at `w = η` and at `w = √−2 η^{z + c}`: twice that of `R_s` and of
`R̂_z`, by deleting the zero column of `−1` and the unit rows of the primes `≡ 3` (and of `w = η`). With the rank of
`F2Rank.lean`, `dim Sel_√−2 = 1 + corank` (`lemma13`), and with `Cited` and the descent step
`dim Sel_√−2 = 1 ⟺ ρ = 0`, the value is at the floor exactly where the matrix is invertible: (77)–(80).
-/

namespace ThetaLaws.TwoAdic

open Q2

/-! ## Kernels over `𝔽₂`: a zero column, a unit row, the same rows -/

theorem mulRow_cons (n : Nat) (M : Nat → Nat → Bool) (a : Bool) (v : List Bool) (r : Nat) :
    mulRow (n + 1) M (a :: v) r = M r 0 * a + mulRow n (fun r j => M r (j + 1)) v r := by
  unfold mulRow
  rw [sumN_skip (Nat.zero_le n)]
  rfl

theorem matKerB_cons (m n : Nat) (M : Nat → Nat → Bool) (a : Bool) (v : List Bool) :
    matKerB m (n + 1) M (a :: v) =
      (List.range m).all fun r => (M r 0 * a + mulRow n (fun r j => M r (j + 1)) v r) == 0 := by
  simp only [matKerB, mulRow_cons]

/-- **A zero column** doubles the kernel -/
theorem matKer_zeroCol {m n : Nat} {M : Nat → Nat → Bool} (h : ∀ r, r < m → M r 0 = false) :
    matKer m (n + 1) M = 2 * matKer m n (fun r j => M r (j + 1)) := by
  unfold matKer
  rw [countP_allVecs_succ]
  have e : ∀ a : Bool, (allVecs n).countP (fun v => matKerB m (n + 1) M (a :: v)) =
      (allVecs n).countP (matKerB m n (fun r j => M r (j + 1))) := by
    intro a
    apply countP_congr
    intro v _
    rw [matKerB_cons]
    unfold matKerB
    apply all_congr'
    intro r hr
    rw [h r (List.mem_range.mp hr)]
    simp [bool_add, bool_mul]
  simp only [e, sumL_const]
  rfl

/-- **A unit row** `e_0` forces the first coordinate to 0 -/
theorem matKer_unitRow {m n r0 : Nat} {M : Nat → Nat → Bool} (hr0 : r0 < m) (h1 : M r0 0 = true)
    (h2 : ∀ j, j < n → M r0 (j + 1) = false) :
    matKer m (n + 1) M = matKer m n (fun r j => M r (j + 1)) := by
  unfold matKer
  rw [countP_allVecs_succ]
  have e : ∀ a : Bool, (allVecs n).countP (fun v => matKerB m (n + 1) M (a :: v)) =
      if a = false then (allVecs n).countP (matKerB m n (fun r j => M r (j + 1))) else 0 := by
    intro a
    cases a with
    | false =>
      simp only [↓reduceIte]
      apply countP_congr
      intro v _
      rw [matKerB_cons]
      unfold matKerB
      apply all_congr'
      intro r _
      simp [bool_add, bool_mul]
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      rw [List.countP_eq_zero]
      intro v _ hall
      rw [matKerB_cons] at hall
      have hz : mulRow n (fun r j => M r (j + 1)) v r0 = false :=
        sumN_zero n fun j hj => by simp [h2 j hj, bool_mul]; rfl
      have := List.all_eq_true.mp hall r0 (List.mem_range.mpr hr0)
      rw [h1, hz] at this
      exact absurd this (by decide)
  simp only [e]
  exact sumL_elems_ite false _

/-- **Unit rows** `e_0, …, e_{t−1}` force the first `t` coordinates to 0 -/
theorem matKer_peel {m : Nat} : ∀ (t n : Nat) (M : Nat → Nat → Bool) (row : Nat → Nat),
    (∀ i, i < t → row i < m ∧ M (row i) i = true ∧ ∀ j, j < t + n → j ≠ i → M (row i) j = false) →
    matKer m (t + n) M = matKer m n (fun r j => M r (j + t))
  | 0, n, M, _, _ => by simp only [Nat.zero_add, Nat.add_zero]
  | t + 1, n, M, row, h => by
    have h0 := h 0 (by omega)
    rw [show t + 1 + n = (t + n) + 1 by omega,
      matKer_unitRow h0.1 h0.2.1 (fun j hj => h0.2.2 (j + 1) (by omega) (by omega)),
      matKer_peel t n (fun r j => M r (j + 1)) (fun i => row (i + 1)) ?_]
    · simp only [Nat.add_assoc]
    · intro i hi
      obtain ⟨a, b, c⟩ := h (i + 1) (by omega)
      exact ⟨a, b, fun j hj hji => c (j + 1) (by omega) (by omega)⟩

theorem mulRow_congr {n : Nat} {M N : Nat → Nat → Bool} {r r' : Nat} (h : ∀ c, c < n → M r c = N r' c)
    (z : List Bool) : mulRow n M z r = mulRow n N z r' :=
  sumN_congr fun c hc => by rw [h c hc]

theorem mulRow_zero {n : Nat} {M : Nat → Nat → Bool} {r : Nat} (h : ∀ c, c < n → M r c = false)
    (z : List Bool) : mulRow n M z r = 0 :=
  sumN_zero n fun c hc => by rw [h c hc]; rfl

/-- **The same rows**, up to zero rows, give the same kernel -/
theorem matKer_rows {m m' n : Nat} {M N : Nat → Nat → Bool}
    (h1 : ∀ r, r < m → (∀ c, c < n → M r c = false) ∨ ∃ r', r' < m' ∧ ∀ c, c < n → M r c = N r' c)
    (h2 : ∀ r', r' < m' → ∃ r, r < m ∧ ∀ c, c < n → M r c = N r' c) :
    matKer m n M = matKer m' n N := by
  unfold matKer
  apply countP_congr
  intro z _
  apply Bool.eq_iff_iff.mpr
  rw [matKerB_iff, matKerB_iff]
  constructor
  · intro hz r' hr'
    obtain ⟨r, hr, e⟩ := h2 r' hr'
    rw [← mulRow_congr e]
    exact hz r hr
  · intro hz r hr
    rcases h1 r hr with e | ⟨r', hr', e⟩
    · exact mulRow_zero e z
    · rw [mulRow_congr e]
      exact hz r' hr'

/-! ## The facts at `√−2` -/

/-- units of norm `≡ 1 (mod 8)` are `±η^c` at `√−2` (`facts_sqrt2`) -/
theorem norm1_classes :
    cells.all (fun u => normK u % 8 != 1 || [0, negK, etaK, negK ^^^ etaK].contains (classOf u)) = true := by
  decide +kernel

/-- the symbols at `√−2` of `±η^c`: trivial against `−1` and `η`, and the same against `√−2 η` as against `√−2` -/
theorem unit1_symbols : [0, negK, etaK, negK ^^^ etaK].all (fun c =>
    hilK c negK == 0 && hilK c etaK == 0 && hilK c (rtK ^^^ etaK) == hilK c rtK) = true := by
  decide +kernel

/-- the symbols at `√−2` of `−1` and `√−2` against `−1`, `η`, `√−2` and `√−2 η` (`rows_sqrt2`) -/
theorem gen_symbols : hilK negK negK = 0 ∧ hilK rtK negK = 0 ∧ hilK negK etaK = 0 ∧ hilK rtK etaK = 1 ∧
    hilK negK rtK = 0 ∧ hilK negK (rtK ^^^ etaK) = 0 ∧ hilK rtK rtK = 0 ∧ hilK rtK (rtK ^^^ etaK) = 1 := by
  decide +kernel

theorem wantK_other {d : Nat} (hd : d ∉ [0, negK, etaK, negK ^^^ etaK]) : wantK d = etaK := by
  unfold wantK
  split
  · rename_i h
    exfalso
    apply hd
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((h | h) | h) | h <;> simp [h]
  · rfl

theorem wantK_unit (z c : Bool) :
    wantK ((if z then negK else 0) ^^^ (if c then etaK else 0)) = if (z ^^ c) then rtK ^^^ etaK else rtK := by
  cases z <;> cases c <;> decide

theorem wantK_cases (d : Nat) : wantK d = etaK ∨ wantK d = rtK ∨ wantK d = rtK ^^^ etaK := by
  by_cases hd : d ∈ [0, negK, etaK, negK ^^^ etaK]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h | h | h <;> subst h <;> decide
  · exact Or.inl (wantK_other hd)

theorem hilK_neg_wantK (d : Nat) : hilK negK (wantK d) = 0 := by
  rcases wantK_cases d with h | h | h <;> rw [h] <;> decide

/-! ## The setting -/

/-- the tame symbol `(x, y)_𝔭` at an odd `𝔭` of norm `p`, as a bit, for `x` and `y` given by the parities of their
valuations and the bits of the Legendre symbols of their unit parts, for one uniformizer:
`v_x v_y ε + v_y u_x + v_x u_y`, with `ε = [p ≡ 3 (mod 4)]` -/
def tame (ε : Bool) (x y : Bool × Bool) : Bool := (x.1 && y.1 && ε) ^^ (y.1 && x.2) ^^ (x.1 && y.2)

/-- the local data of a product: valuations and unit symbols add -/
def mulLoc (x y : Bool × Bool) : Bool × Bool := (x.1 ^^ y.1, x.2 ^^ y.2)

/-- the local data of `∏_{j < n} f j` -/
def prodLoc (n : Nat) (f : Nat → Bool × Bool) : Bool × Bool := (sumN n fun j => (f j).1, sumN n fun j => (f j).2)

/-- the generators of the `S`-units mod squares: `−1`, `√−2` and the `λ_j` -/
inductive Gen13 where
  | neg
  | rt
  | lam (j : Nat)

/-- One `𝔫` over `ℚ(√−2)` with its line: the `k₃` primes `≡ 3 (mod 8)` are `0, …, k₃ − 1`, the `k₁` primes `≡ 1`
are `k₃, …, k₃ + k₁ − 1`. -/
structure Data13 where
  k3 : Nat
  k1 : Nat
  /-- `c i j = [(λ_j/𝔭_i) = −1]` -/
  c : Nat → Nat → Bool
  /-- `α_i = [(2/p_i)₄ = −1]` at `p_i ≡ 1 (mod 8)` -/
  α : Nat → Bool
  /-- `β_i = [(−4/p_i)₈ = −1]` at `p_i ≡ 1 (mod 8)` -/
  β : Nat → Bool
  /-- `e_i = [χ₋₈(a_i) χ₋₄(b_i) = −1]` at `p_i ≡ 3 (mod 8)` -/
  e : Nat → Bool
  /-- `[(√−2/𝔭_i) = −1]` -/
  sq : Nat → Bool
  /-- `[((−2 + √2)/p_i) = −1]` at `p_i ≡ 1 (mod 8)` -/
  γ : Nat → Bool
  /-- `ux = (−1)^ua √−2^t` up to squares: the line's unit `u` times Lemma 1's `x` -/
  ua : Bool
  t : Bool
  /-- `λ_j` mod `4√−2`, a cell of `Redei2.lean`, whose `classOf` is the class of `λ_j` at `√−2` -/
  cell : Nat → Int × Int
  /-- the class of `D` at `√−2` -/
  dcls : Nat

namespace Data13

variable (x : Data13)

def k : Nat := x.k3 + x.k1

/-- `c = Σ_j e_j`, with `e_j = α_j` at `p_j ≡ 1 (mod 8)` -/
def cE : Bool := sumN x.k3 x.e + sumN x.k1 fun j => x.α (x.k3 + j)

/-- the generator of column `c`: `−1`, the `λ_j` at the primes `≡ 3`, `√−2`, the `λ_j` at the primes `≡ 1` -/
def gen (c : Nat) : Gen13 :=
  if c = 0 then .neg else if c ≤ x.k3 then .lam (c - 1) else if c = x.k3 + 1 then .rt else .lam (c - 2)

/-- `(v, u)` of a generator at `𝔭_i`, with `λ_i` as uniformizer. `−1` is a nonresidue exactly at
`p_i ≡ 3 (mod 4)` (Euler), that is at `p_i ≡ 3 (mod 8)`. -/
def loc (i : Nat) : Gen13 → Bool × Bool
  | .neg => (false, decide (i < x.k3))
  | .rt => (false, x.sq i)
  | .lam j => if j = i then (true, false) else (false, x.c i j)

/-- `(v, u)` of `ux` at `𝔭_i` -/
def uxLoc (i : Nat) : Bool × Bool := (false, (x.ua && decide (i < x.k3)) ^^ (x.t && x.sq i))

/-- `(v, u)` of `D = ux ∏ λ_j` at `𝔭_i` -/
def dLoc (i : Nat) : Bool × Bool := mulLoc (x.uxLoc i) (prodLoc x.k fun j => x.loc i (.lam j))

/-- `(v, u)` of the generator of the image at `𝔭_i`: `2D² ≡ 2` at `p_i ≡ 3 (mod 8)`, where 2 is a nonresidue, and
`D(−2 + √2)` at `p_i ≡ 1` -/
def wLoc (i : Nat) : Bool × Bool := if i < x.k3 then (false, true) else mulLoc (x.dLoc i) (false, x.γ i)

/-- the class at `√−2` of a generator -/
def cls2 : Gen13 → Nat
  | .neg => negK
  | .rt => rtK
  | .lam j => classOf (x.cell j)

/-- **The Selmer matrix**: rows `𝔭_0, …, 𝔭_{k−1}`, then `(·, −1)` and `(·, w)` at `√−2`, with `W_{√−2} = ⟨−1, w⟩`
and `w = wantK D` (`images_sqrt2`); columns the generators, in the order of `gen` -/
def selM (r c : Nat) : Bool :=
  if r < x.k then tame (decide (r < x.k3)) (x.loc r (x.gen c)) (x.wLoc r)
  else if r = x.k then hilK (x.cls2 (x.gen c)) negK == 1
  else hilK (x.cls2 (x.gen c)) (wantK x.dcls) == 1

/-- `Σ_{j ≠ i} c_ij`, over all `k` primes -/
def offSum (i : Nat) : Bool := sumN x.k fun j => if j = i then false else x.c i j

/-- `R_s` on the primes `≡ 1 (mod 8)`: `(R_s)_ii = s_i + Σ_{j ≠ i} c_ij`, the sum over all `k` primes, and
`(R_s)_ij = c_ij` -/
def R (s : Nat → Bool) (i j : Nat) : Bool :=
  if i = j then s (x.k3 + i) ^^ x.offSum (x.k3 + i) else x.c (x.k3 + i) (x.k3 + j)

/-- `s_i = α_i + β_i + (ux/𝔭_i)`, the diagonal bits of the lines at `w = η` -/
def sR (l : Nat) : Bool := x.α l ^^ x.β l ^^ (x.t && x.α l)

/-- `R̂_z`: `R_{α+β}` bordered, first, by the row and column for 2, with entries `α_i` and corner `z + Σ_j e_j` -/
def Rhat (z : Bool) : Nat → Nat → Bool
  | 0, 0 => z ^^ x.cE
  | 0, j + 1 => x.α (x.k3 + j)
  | i + 1, 0 => x.α (x.k3 + i)
  | i + 1, j + 1 => x.R (fun l => x.α l ^^ x.β l) i j

end Data13

/-- The symbol facts the proof of Lemma 13 uses, at the primes `≡ 1 (mod 8)`. -/
structure Symbols13 (x : Data13) : Prop where
  /-- `(√−2/𝔭) = (−2/p)₄ = (2/p)₄` at `p ≡ 1 (mod 8)`: with `r² ≡ −2`, `(r/p) = (−2)^{(p−1)/4}` -/
  quartic : ∀ i, x.k3 ≤ i → i < x.k → x.sq i = x.α i
  /-- `((−2 + √2)/p) = (−1)^{(p−1)/8} = (2/p)₄ (−4/p)₈` at `p ≡ 1 (mod 8)`: with `√2 = ζ + ζ⁻¹` for `ζ` of order
  8, `−2 + √2 = ζ⁻¹(1 − ζ)²` -/
  octic : ∀ i, x.k3 ≤ i → i < x.k → x.γ i = (x.α i ^^ x.β i)
  /-- `λ_j` has norm `p_j ≡ 1 (mod 8)` -/
  cells1 : ∀ j, x.k3 ≤ j → j < x.k → x.cell j ∈ cells ∧ normK (x.cell j) % 8 = 1
  /-- **Hilbert reciprocity**: `(λ_j, √−2)` is trivial away from `√−2` and `𝔭_j`, where it is `(√−2/𝔭_j)` -/
  recip : ∀ j, x.k3 ≤ j → j < x.k → hilK (classOf (x.cell j)) rtK = (x.sq j).toNat

namespace Data13

variable {x : Data13}

/-! ## Reading the matrix -/

theorem k_eq : x.k = x.k3 + x.k1 := rfl

theorem gen_zero : x.gen 0 = .neg := by simp [gen]

theorem gen_three {j : Nat} (hj : j < x.k3) : x.gen (j + 1) = .lam j := by
  unfold gen
  split
  · omega
  · split
    · simp
    · omega

theorem gen_rt : x.gen (x.k3 + 1) = .rt := by
  unfold gen
  split
  · omega
  · split
    · omega
    · simp

theorem gen_one (j : Nat) : x.gen (j + 1 + x.k3 + 1) = .lam (x.k3 + j) := by
  unfold gen
  split
  · omega
  · split
    · omega
    · split
      · omega
      · congr 1
        omega

theorem selM_prime {r : Nat} (hr : r < x.k) (c : Nat) :
    x.selM r c = tame (decide (r < x.k3)) (x.loc r (x.gen c)) (x.wLoc r) := by
  simp only [selM, hr, ↓reduceIte]

theorem selM_neg (c : Nat) : x.selM x.k c = (hilK (x.cls2 (x.gen c)) negK == 1) := by
  simp [selM]

theorem selM_w (c : Nat) : x.selM (x.k + 1) c = (hilK (x.cls2 (x.gen c)) (wantK x.dcls) == 1) := by
  simp only [selM, show ¬ x.k + 1 < x.k by omega, show x.k + 1 ≠ x.k by omega, ↓reduceIte]

theorem wLoc_three {i : Nat} (hi : i < x.k3) : x.wLoc i = (false, true) := by
  simp [wLoc, hi]

/-- at `p_i ≡ 1 (mod 8)`, `w_i` has valuation 1 and symbol `(ux/𝔭_i) + Σ_{j ≠ i} c_ij + ((−2 + √2)/p_i)` -/
theorem wLoc_one {i : Nat} (h1 : x.k3 ≤ i) (h2 : i < x.k) :
    x.wLoc i = (true, (x.t && x.sq i) ^^ x.offSum i ^^ x.γ i) := by
  have hv : (sumN x.k fun j => (x.loc i (.lam j)).1) = true := by
    rw [sumN_single h2]
    · simp [loc]
    · intro j _ hj
      simp [loc, hj]
      rfl
  have hu : (sumN x.k fun j => (x.loc i (.lam j)).2) = x.offSum i := by
    apply sumN_congr
    intro j _
    simp only [loc]
    split <;> rfl
  have h3 : ¬ i < x.k3 := by omega
  simp only [wLoc, dLoc, uxLoc, mulLoc, prodLoc, hv, hu, h3, ↓reduceIte, decide_false, Bool.and_false,
    Bool.false_xor, Bool.xor_false]

/-- the column of `−1` is zero -/
theorem selM_col_neg {r : Nat} (hr : r < x.k + 2) : x.selM r 0 = false := by
  by_cases hp : r < x.k
  · rw [selM_prime hp, gen_zero]
    by_cases h3 : r < x.k3
    · simp [loc, tame, wLoc_three h3]
    · simp [loc, tame, h3]
  · by_cases hk : r = x.k
    · subst hk
      rw [selM_neg, gen_zero]
      simp [cls2, gen_symbols.1]
    · have : r = x.k + 1 := by omega
      subst this
      rw [selM_w, gen_zero]
      simp [cls2, hilK_neg_wantK]

/-- the rows of the primes `≡ 3 (mod 8)` are `x_i = 0` -/
theorem selM_three {i : Nat} (hi : i < x.k3) (j : Nat) (hj : j < x.k3 + (x.k1 + 1)) :
    x.selM i (j + 1) = decide (j = i) := by
  rw [selM_prime (by rw [k_eq]; omega), wLoc_three hi]
  simp only [tame, hi, decide_true, Bool.and_true, Bool.and_false, Bool.false_xor]
  by_cases h3 : j < x.k3
  · rw [gen_three h3]
    simp only [loc]
    split <;> simp_all
  · by_cases hrt : j = x.k3
    · subst hrt
      rw [gen_rt]
      simp [loc]
      omega
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 + x.k3 := ⟨j - 1 - x.k3, by omega⟩
      rw [gen_one]
      simp only [loc]
      split
      · omega
      · have : ¬ j' + 1 + x.k3 = i := by omega
        simp [this]

theorem selM_peel (x : Data13) :
    matKer (x.k + 2) (x.k + 2) x.selM = 2 * matKer (x.k + 2) (x.k1 + 1) fun r j => x.selM r (j + x.k3 + 1) := by
  have e1 : matKer (x.k + 2) (x.k + 2) x.selM = 2 * matKer (x.k + 2) (x.k + 1) fun r j => x.selM r (j + 1) :=
    matKer_zeroCol (fun r hr => selM_col_neg hr)
  have e2 : matKer (x.k + 2) (x.k3 + (x.k1 + 1)) (fun r j => x.selM r (j + 1)) =
      matKer (x.k + 2) (x.k1 + 1) (fun r j => x.selM r (j + x.k3 + 1)) := by
    apply matKer_peel x.k3 (x.k1 + 1) _ id
    intro i hi
    refine ⟨by show i < x.k + 2; rw [k_eq]; omega, ?_, fun j hj hji => ?_⟩
    · show x.selM i (i + 1) = true
      rw [selM_three hi i (by omega)]
      simp
    · show x.selM i (j + 1) = false
      rw [selM_three hi j hj]
      simp [hji]
  rw [show x.k + 1 = x.k3 + (x.k1 + 1) by rw [k_eq]; omega] at e1
  rw [e1, e2]

/-- the row of `𝔭_{k₃ + i}` on the primes `≡ 1 (mod 8)` is that of `R_s`, `s_i = α_i + β_i + (ux/𝔭_i)` -/
theorem selM_one (hs : Symbols13 x) {i : Nat} (hi : i < x.k1) {j : Nat} :
    x.selM (x.k3 + i) (j + 1 + x.k3 + 1) = x.R x.sR i j := by
  have h1 : x.k3 ≤ x.k3 + i := by omega
  have h2 : x.k3 + i < x.k := by rw [k_eq]; omega
  rw [selM_prime h2, gen_one, wLoc_one h1 h2, hs.quartic _ h1 h2, hs.octic _ h1 h2]
  simp only [tame, loc, R, sR, show ¬ x.k3 + i < x.k3 by omega, decide_false]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    generalize x.t = t
    generalize x.α (x.k3 + i) = a
    generalize x.β (x.k3 + i) = b
    generalize x.offSum (x.k3 + i) = o
    revert t a b o
    decide
  · have : ¬ x.k3 + j = x.k3 + i := by omega
    simp only [this, hij, ↓reduceIte]
    cases x.c (x.k3 + i) (x.k3 + j) <;> rfl

/-- the column of `√−2` at `𝔭_{k₃ + i}` is `α_i` -/
theorem selM_one_rt (hs : Symbols13 x) {i : Nat} (hi : i < x.k1) :
    x.selM (x.k3 + i) (0 + x.k3 + 1) = x.α (x.k3 + i) := by
  have h1 : x.k3 ≤ x.k3 + i := by omega
  have h2 : x.k3 + i < x.k := by rw [k_eq]; omega
  rw [Nat.zero_add, selM_prime h2, gen_rt, wLoc_one h1 h2]
  simp [tame, loc, hs.quartic _ h1 h2]

/-- the rows of the primes `≡ 3 (mod 8)` vanish on `√−2` and the primes `≡ 1` -/
theorem selM_three_rest {i : Nat} (hi : i < x.k3) {j : Nat} (hj : j < x.k1 + 1) :
    x.selM i (j + x.k3 + 1) = false := by
  rw [show j + x.k3 + 1 = (j + x.k3) + 1 by omega, selM_three hi (j + x.k3) (by omega)]
  simp
  omega

/-- the class at `√−2` of `λ_{k₃ + j}` is `±η^{α}` -/
theorem cls_one (hs : Symbols13 x) {j : Nat} (hj : j < x.k1) :
    hilK (classOf (x.cell (x.k3 + j))) negK = 0 ∧ hilK (classOf (x.cell (x.k3 + j))) etaK = 0 ∧
      hilK (classOf (x.cell (x.k3 + j))) (rtK ^^^ etaK) = (x.α (x.k3 + j)).toNat ∧
      hilK (classOf (x.cell (x.k3 + j))) rtK = (x.α (x.k3 + j)).toNat := by
  have h1 : x.k3 ≤ x.k3 + j := by omega
  have h2 : x.k3 + j < x.k := by rw [k_eq]; omega
  obtain ⟨hc, hn⟩ := hs.cells1 _ h1 h2
  have hm := List.all_eq_true.mp norm1_classes _ hc
  rw [hn] at hm
  simp only [bne_self_eq_false, Bool.false_or] at hm
  have hu := List.all_eq_true.mp unit1_symbols _ (List.elem_iff.mp hm)
  simp only [Bool.and_eq_true, beq_iff_eq] at hu
  have hr := hs.recip _ h1 h2
  rw [hs.quartic _ h1 h2] at hr
  exact ⟨hu.1.1, hu.1.2, hu.2.trans hr, hr⟩

theorem toNat_beq_one (b : Bool) : (b.toNat == 1) = b := by cases b <;> rfl

/-! ## Lemma 13 -/

/-- **Lemma 13 at `w = η`**, (77)–(79): the kernel is twice that of `R_s`, `s_i = α_i + β_i + (ux/𝔭_i)` -/
theorem lemma13_eta (hs : Symbols13 x) (hD : x.dcls ∉ [0, negK, etaK, negK ^^^ etaK]) :
    matKer (x.k + 2) (x.k + 2) x.selM = 2 * matKer x.k1 x.k1 (x.R x.sR) := by
  have hw := wantK_other hD
  rw [selM_peel, matKer_unitRow (r0 := x.k + 1) (by omega)]
  · congr 1
    apply matKer_rows
    · intro r hr
      by_cases h3 : r < x.k3
      · exact Or.inl fun j hj => by rw [show j + 1 + x.k3 + 1 = (j + 1) + x.k3 + 1 by omega]; exact selM_three_rest h3 (by omega)
      · by_cases hp : r < x.k
        · obtain ⟨i, rfl⟩ : ∃ i, r = x.k3 + i := ⟨r - x.k3, by omega⟩
          exact Or.inr ⟨i, by rw [k_eq] at hp; omega, fun j _ => selM_one hs (by rw [k_eq] at hp; omega)⟩
        · left
          intro j hj
          have hc := cls_one hs hj
          by_cases hk : r = x.k
          · subst hk
            show x.selM x.k (j + 1 + x.k3 + 1) = false
            rw [selM_neg, gen_one]
            simp [cls2, hc.1]
          · have : r = x.k + 1 := by omega
            subst this
            show x.selM (x.k + 1) (j + 1 + x.k3 + 1) = false
            rw [selM_w, gen_one, hw]
            simp [cls2, hc.2.1]
    · intro i hi
      exact ⟨x.k3 + i, by rw [k_eq]; omega, fun j _ => selM_one hs hi⟩
  · show x.selM (x.k + 1) (0 + x.k3 + 1) = true
    rw [Nat.zero_add, selM_w, gen_rt, hw]
    simp [cls2, gen_symbols.2.2.2.1]
  · intro j hj
    show x.selM (x.k + 1) (j + 1 + x.k3 + 1) = false
    rw [selM_w, gen_one, hw]
    simp [cls2, (cls_one hs hj).2.1]

/-- **Lemma 13 at `w = √−2 η^{z + c}`**, (80): where `D ≡ (−1)^z η^c` and `√−2 ∤ ux`, the kernel is twice that
of `R̂_z` -/
theorem lemma13_border (hs : Symbols13 x) (z : Bool)
    (hD : x.dcls = (if z then negK else 0) ^^^ (if x.cE then etaK else 0)) (ht : x.t = false) :
    matKer (x.k + 2) (x.k + 2) x.selM = 2 * matKer (x.k1 + 1) (x.k1 + 1) (x.Rhat z) := by
  have hw := wantK_unit z x.cE
  rw [← hD] at hw
  have hs' : x.sR = fun l => x.α l ^^ x.β l := by
    funext l
    simp [sR, ht]
  have hR : ∀ i j, x.R x.sR i j = x.R (fun l => x.α l ^^ x.β l) i j := by
    intro i j
    rw [hs']
  rw [selM_peel]
  congr 1
  apply matKer_rows
  · intro r hr
    by_cases h3 : r < x.k3
    · exact Or.inl fun j hj => selM_three_rest h3 hj
    · by_cases hp : r < x.k
      · obtain ⟨i, rfl⟩ : ∃ i, r = x.k3 + i := ⟨r - x.k3, by omega⟩
        have hi : i < x.k1 := by rw [k_eq] at hp; omega
        refine Or.inr ⟨i + 1, by omega, fun j _ => ?_⟩
        cases j with
        | zero => exact selM_one_rt hs hi
        | succ j => rw [selM_one hs hi, hR]; rfl
      · by_cases hk : r = x.k
        · subst hk
          left
          intro j _
          cases j with
          | zero =>
            show x.selM x.k (0 + x.k3 + 1) = false
            rw [Nat.zero_add, selM_neg, gen_rt]
            simp [cls2, gen_symbols.2.1]
          | succ j =>
            show x.selM x.k (j + 1 + x.k3 + 1) = false
            rw [selM_neg, gen_one]
            simp [cls2, (cls_one hs (j := j) (by omega)).1]
        · have : r = x.k + 1 := by omega
          subst this
          refine Or.inr ⟨0, by omega, fun j _ => ?_⟩
          cases j with
          | zero =>
            show x.selM (x.k + 1) (0 + x.k3 + 1) = x.Rhat z 0 0
            rw [Nat.zero_add, selM_w, gen_rt, hw]
            cases hzc : (z ^^ x.cE) <;> simp [cls2, Rhat, hzc, gen_symbols.2.2.2.2.2.2.1, gen_symbols.2.2.2.2.2.2.2]
          | succ j =>
            show x.selM (x.k + 1) (j + 1 + x.k3 + 1) = x.Rhat z 0 (j + 1)
            have hc := cls_one hs (j := j) (by omega)
            rw [selM_w, gen_one, hw]
            cases (z ^^ x.cE) <;> simp [cls2, Rhat, hc.2.2.1, hc.2.2.2, toNat_beq_one]
  · intro r' hr'
    cases r' with
    | zero =>
      refine ⟨x.k + 1, by omega, fun j hj => ?_⟩
      cases j with
      | zero =>
        show x.selM (x.k + 1) (0 + x.k3 + 1) = x.Rhat z 0 0
        rw [Nat.zero_add, selM_w, gen_rt, hw]
        cases hzc : (z ^^ x.cE) <;> simp [cls2, Rhat, hzc, gen_symbols.2.2.2.2.2.2.1, gen_symbols.2.2.2.2.2.2.2]
      | succ j =>
        show x.selM (x.k + 1) (j + 1 + x.k3 + 1) = x.Rhat z 0 (j + 1)
        have hc := cls_one hs (j := j) (by omega)
        rw [selM_w, gen_one, hw]
        cases (z ^^ x.cE) <;> simp [cls2, Rhat, hc.2.2.1, hc.2.2.2, toNat_beq_one]
    | succ i =>
      have hi : i < x.k1 := by omega
      refine ⟨x.k3 + i, by rw [k_eq]; omega, fun j _ => ?_⟩
      cases j with
      | zero => exact selM_one_rt hs hi
      | succ j => rw [selM_one hs hi, hR]; rfl

end Data13

/-! ## The laws -/

/-- One `𝔫` of Lemma 13: the data with its symbol facts, and `dim Sel_√−2(E_D/K)`. -/
structure Lemma13Setting where
  x : Data13
  hs : Symbols13 x
  /-- `dim Sel_√−2(E_D/K)` -/
  sel : Nat
  /-- **Schaefer and the local images**: the proof of Lemma 13, that `Sel_√−2(E_D/K)` is the kernel of `selM`.
  It stands for `E_D(K_v)/√−2 ≅ W_v` by `P ↦ x(P)`, with `|W_v| = 2` at odd `v` and 4 at `√−2`, and `W_v = W_v^⊥`
  (Schaefer, [arXiv:1507.08324](https://arxiv.org/abs/1507.08324), Lemma 3.8); the images `⟨2⟩` at `p_i ≡ 3`,
  `⟨D(−2 + √2)⟩` at `p_i ≡ 1` and `⟨−1, wantK D⟩` at `√−2` (`images_sqrt2`); unramified images elsewhere, and class
  number 1, so that `−1`, `√−2` and the `λ_j` span the candidates. -/
  schaefer : 2 ^ sel = matKer (x.k + 2) (x.k + 2) x.selM

/-- **Lemma 13 at `w = η`**: `dim Sel_√−2 = 1 + corank R_s` -/
theorem lemma13_eta_dim (s : Lemma13Setting) (hD : s.x.dcls ∉ [0, negK, etaK, negK ^^^ etaK]) :
    s.sel = 1 + (s.x.k1 - rank (bitRows s.x.k1 s.x.k1 (s.x.R s.x.sR))) ∧
      rank (bitRows s.x.k1 s.x.k1 (s.x.R s.x.sR)) ≤ s.x.k1 := by
  obtain ⟨hk, hr⟩ := matKer_rank s.x.k1 s.x.k1 (s.x.R s.x.sR)
  have e := s.schaefer
  rw [Data13.lemma13_eta s.hs hD, hk, ← Nat.pow_succ'] at e
  exact ⟨by have := pow_inj e; omega, hr⟩

/-- **Lemma 13 at `w = √−2 η^{z + c}`**: `dim Sel_√−2 = 1 + corank R̂_z` -/
theorem lemma13_border_dim (s : Lemma13Setting) (z : Bool)
    (hD : s.x.dcls = (if z then negK else 0) ^^^ (if s.x.cE then etaK else 0)) (ht : s.x.t = false) :
    s.sel = 1 + (s.x.k1 + 1 - rank (bitRows (s.x.k1 + 1) (s.x.k1 + 1) (s.x.Rhat z))) ∧
      rank (bitRows (s.x.k1 + 1) (s.x.k1 + 1) (s.x.Rhat z)) ≤ s.x.k1 + 1 := by
  obtain ⟨hk, hr⟩ := matKer_rank (s.x.k1 + 1) (s.x.k1 + 1) (s.x.Rhat z)
  have e := s.schaefer
  rw [Data13.lemma13_border s.hs z hD ht, hk, ← Nat.pow_succ'] at e
  exact ⟨by have := pow_inj e; omega, hr⟩

/-- **(77)–(79)**: with the cited theorems at the floor `f` of the line, and `dim Sel_√−2 = 1 ⟺ ρ = 0` (Lemma 13,
from `2 = −√−2²`), the value is at the floor exactly where `R_s` is invertible. The lines have `D ≢ ±η^c`. -/
theorem law77_79 (s : Lemma13Setting) (hD : s.x.dcls ∉ [0, negK, etaK, negK ^^^ etaK]) (t : Twist) {f : Int}
    (descent : s.sel = 1 ↔ t.rho = 0) (h : Cited t f) :
    (¬ t.Lzero ∧ t.v2V = f) ↔ rank (bitRows s.x.k1 s.x.k1 (s.x.R s.x.sR)) = s.x.k1 := by
  obtain ⟨e, hr⟩ := lemma13_eta_dim s hD
  rw [(at_floor_iff h).1, ← descent, e]
  omega

/-- **(77) and (78)**: `√−2 ∣ ux` (`u = ±√−2` at `k₃` even, `u = ±1` at `k₃` odd, where Lemma 1's `x` is
`±√−2`), so `s = β` -/
theorem law77_78 (s : Lemma13Setting) (hD : s.x.dcls ∉ [0, negK, etaK, negK ^^^ etaK]) (ht : s.x.t = true)
    (t : Twist) {f : Int} (descent : s.sel = 1 ↔ t.rho = 0) (h : Cited t f) :
    (¬ t.Lzero ∧ t.v2V = f) ↔ rank (bitRows s.x.k1 s.x.k1 (s.x.R s.x.β)) = s.x.k1 := by
  have e : s.x.sR = s.x.β := by
    funext l
    simp only [Data13.sR, ht]
    cases s.x.α l <;> cases s.x.β l <;> rfl
  rw [← e]
  exact law77_79 s hD t descent h

/-- **(79)**: `√−2 ∤ ux` (`u = ±√−2` at `k₃` odd), so `s = α + β` -/
theorem law79 (s : Lemma13Setting) (hD : s.x.dcls ∉ [0, negK, etaK, negK ^^^ etaK]) (ht : s.x.t = false)
    (t : Twist) {f : Int} (descent : s.sel = 1 ↔ t.rho = 0) (h : Cited t f) :
    (¬ t.Lzero ∧ t.v2V = f) ↔ rank (bitRows s.x.k1 s.x.k1 (s.x.R fun l => s.x.α l ^^ s.x.β l)) = s.x.k1 := by
  have e : s.x.sR = fun l => s.x.α l ^^ s.x.β l := by
    funext l
    simp [Data13.sR, ht]
  rw [← e]
  exact law77_79 s hD t descent h

/-- **(80)**: `u = ±1` at `k₃` even, so `D ≡ (−1)^z η^c` with `z = [u = −1]` and `√−2 ∤ ux`; the value is at the
floor exactly where `R̂_z` is invertible -/
theorem law80 (s : Lemma13Setting) (z : Bool)
    (hD : s.x.dcls = (if z then negK else 0) ^^^ (if s.x.cE then etaK else 0)) (ht : s.x.t = false) (t : Twist)
    {f : Int} (descent : s.sel = 1 ↔ t.rho = 0) (h : Cited t f) :
    (¬ t.Lzero ∧ t.v2V = f) ↔ rank (bitRows (s.x.k1 + 1) (s.x.k1 + 1) (s.x.Rhat z)) = s.x.k1 + 1 := by
  obtain ⟨e, hr⟩ := lemma13_border_dim s z hD ht
  rw [(at_floor_iff h).1, ← descent, e]
  omega

end ThetaLaws.TwoAdic
