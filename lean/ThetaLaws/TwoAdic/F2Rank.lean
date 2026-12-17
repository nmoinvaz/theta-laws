import ThetaLaws.TwoAdic.F2

/-!
# `rank` gives the dimension

The Gaussian elimination `rank` of `F2.lean` works on rows as `Nat` bit vectors. This module proves that it computes the
dimension: for rows below `2ⁿ`, the number of `x ∈ 𝔽₂ⁿ` with `r·x = 0` for every row is `2^(n − rank)`
(`rank_spec`). Vectors of `𝔽₂ⁿ` are lists of `n` bits, counted over `bitVecs n`; a row `r` acts through its first `n`
bits, `toBits n r`.

The proof follows the elimination. Each new row is reduced by the basis, which keeps its value on the common kernel;
each nonzero basis vector has a pivot bit, zero in every newer vector, so flipping that bit of `x` pairs the kernel
vectors where the vector vanishes with those where it does not, and halves the count.
-/

namespace ThetaLaws.TwoAdic

/-! ## Counting vectors of `𝔽₂ⁿ` -/

/-- `Σ aᵢ bᵢ` over `𝔽₂`, on the common length -/
def dotV : List Bool → List Bool → Bool
  | a :: r, b :: x => (a && b) ^^ dotV r x
  | _, _ => false

/-- all `2ⁿ` vectors of `𝔽₂ⁿ` -/
def bitVecs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bitVecs n).flatMap fun v => [false :: v, true :: v]

theorem sum_ite_count (l : List (List Bool)) (w : List Bool) :
    (l.map fun x => if (x == w) = true then 1 else 0).sum = l.count w := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, ih]
    omega

theorem count_bitVecs (n : Nat) (v : List Bool) : (bitVecs n).count v = if v.length = n then 1 else 0 := by
  induction n generalizing v with
  | zero => cases v <;> simp [bitVecs]
  | succ n ih =>
    simp only [bitVecs, List.count, List.countP_flatMap]
    cases v with
    | nil =>
      have : ∀ x : List Bool, List.countP (fun y => y == []) [false :: x, true :: x] = 0 := by intro x; rfl
      simp only [Function.comp_def, this]
      induction bitVecs n <;> simp_all
    | cons b w =>
      have : ∀ x : List Bool, List.countP (fun y => y == b :: w) [false :: x, true :: x] =
          if (x == w) = true then 1 else 0 := by
        intro x; cases b <;> by_cases h : x = w <;> simp [h]
      simp only [Function.comp_def, this, sum_ite_count]
      rw [ih]
      simp

theorem length_of_mem_bitVecs {n : Nat} {v : List Bool} (h : v ∈ bitVecs n) : v.length = n := by
  have := count_bitVecs n v
  have hc : 0 < (bitVecs n).count v := List.count_pos_iff.mpr h
  split at this <;> omega

theorem mem_bitVecs {n : Nat} {v : List Bool} (h : v.length = n) : v ∈ bitVecs n := by
  have := count_bitVecs n v
  simp only [h, ↓reduceIte] at this
  exact List.count_pos_iff.mp (by omega)

theorem all_congr' {l : List Nat} {f g : Nat → Bool} (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.all_cons, h x (List.mem_cons_self ..), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem countP_congr' {l : List (List Bool)} {p q : List Bool → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.countP_cons, h x (List.mem_cons_self ..), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- **Counting is invariant under a bijection of `𝔽₂ⁿ`** -/
theorem countP_bij_bits {n : Nat} (f g : List Bool → List Bool) (hf : ∀ v, v.length = n → (f v).length = n)
    (hg : ∀ v, v.length = n → (g v).length = n) (hgf : ∀ v, v.length = n → g (f v) = v)
    (hfg : ∀ v, v.length = n → f (g v) = v) (P : List Bool → Bool) :
    (bitVecs n).countP (fun v => P (f v)) = (bitVecs n).countP P := by
  have hp : ((bitVecs n).map f).Perm (bitVecs n) := by
    rw [List.perm_iff_count]
    intro a
    have h1 : List.count a ((bitVecs n).map f) = (bitVecs n).countP ((fun x => x == a) ∘ f) := by
      simp only [List.count, List.countP_map]
    rw [h1, count_bitVecs]
    by_cases ha : a.length = n
    · simp only [ha, ↓reduceIte]
      have : (bitVecs n).countP ((fun x => x == a) ∘ f) = (bitVecs n).countP (· == g a) := by
        apply countP_congr'
        intro v hv
        have hv := length_of_mem_bitVecs hv
        simp only [Function.comp_def]
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        constructor
        · intro e; rw [← e, hgf v hv]
        · intro e; rw [e, hfg a ha]
      rw [this, ← List.count, count_bitVecs]
      simp [hg a ha]
    · simp only [ha, ↓reduceIte]
      rw [List.countP_eq_zero]
      intro v hv
      have := hf v (length_of_mem_bitVecs hv)
      simp only [Function.comp_def, beq_iff_eq]
      intro e; rw [e] at this; exact ha this
  rw [← hp.countP_eq P, List.countP_map]
  rfl

/-- a count splits by a second test -/
theorem countP_split (l : List (List Bool)) (P Q : List Bool → Bool) :
    l.countP P = l.countP (fun x => P x && Q x) + l.countP (fun x => P x && !Q x) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.countP_cons, ih]
    cases P x <;> cases Q x <;> simp <;> omega

/-! ## Rows as bit vectors -/

/-- bits `i, …, i + n − 1` of `r` -/
def bitsFrom (i : Nat) : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, r => r.testBit i :: bitsFrom (i + 1) n r

/-- the first `n` bits of `r`, a vector of `𝔽₂ⁿ` -/
def toBits (n r : Nat) : List Bool := bitsFrom 0 n r

theorem dot_bitsFrom_xor (i n a b : Nat) (x : List Bool) :
    dotV (bitsFrom i n (a ^^^ b)) x = (dotV (bitsFrom i n a) x ^^ dotV (bitsFrom i n b) x) := by
  induction n generalizing i x with
  | zero => simp [bitsFrom, dotV]
  | succ n ih =>
    cases x with
    | nil => simp [bitsFrom, dotV]
    | cons c x =>
      simp only [bitsFrom, dotV, Nat.testBit_xor, ih]
      cases a.testBit i <;> cases b.testBit i <;> cases c <;> simp

theorem dot_bitsFrom_zero (i n : Nat) (x : List Bool) : dotV (bitsFrom i n 0) x = false := by
  induction n generalizing i x with
  | zero => simp [bitsFrom, dotV]
  | succ n ih => cases x <;> simp [bitsFrom, dotV, ih]

/-- flip coordinate `q` -/
def flipAt : Nat → List Bool → List Bool
  | _, [] => []
  | 0, b :: x => (!b) :: x
  | q + 1, b :: x => b :: flipAt q x

theorem length_flipAt (q : Nat) (x : List Bool) : (flipAt q x).length = x.length := by
  induction x generalizing q with
  | nil => cases q <;> rfl
  | cons b x ih => cases q <;> simp [flipAt, ih]

theorem flipAt_flipAt (q : Nat) (x : List Bool) : flipAt q (flipAt q x) = x := by
  induction x generalizing q with
  | nil => cases q <;> rfl
  | cons b x ih => cases q <;> simp [flipAt, ih]

/-- flipping coordinate `q` changes `r·x` by bit `i + q` of `r` -/
theorem dot_flipAt (i n r q : Nat) (x : List Bool) (hq : q < n) (hx : x.length = n) :
    dotV (bitsFrom i n r) (flipAt q x) = (dotV (bitsFrom i n r) x ^^ r.testBit (i + q)) := by
  induction n generalizing i q x with
  | zero => omega
  | succ n ih =>
    cases x with
    | nil => simp at hx
    | cons c x =>
      cases q with
      | zero => simp only [bitsFrom, flipAt, dotV, Nat.add_zero]; cases r.testBit i <;> cases c <;> simp
      | succ q =>
        simp only [bitsFrom, flipAt, dotV]
        rw [ih (i + 1) q x (by omega) (by simpa using hx)]
        rw [show i + 1 + q = i + (q + 1) by omega]
        cases r.testBit i <;> cases c <;> cases dotV (bitsFrom (i + 1) n r) x <;> simp

/-- the kernel test of a list of rows -/
def kerTest (n : Nat) (rows : List Nat) (x : List Bool) : Bool := rows.all fun r => !dotV (toBits n r) x

/-- the number of `x ∈ 𝔽₂ⁿ` with `r·x = 0` for every row -/
def kerCount (n : Nat) (rows : List Nat) : Nat := (bitVecs n).countP (kerTest n rows)

/-- **Halving**: a row with bit `q` set, where the other rows have bit `q` clear, halves the kernel. Flipping
coordinate `q` keeps the other rows' values and changes this one's. -/
theorem kerCount_halve {n q b : Nat} {vs : List Nat} (hq : q < n) (hb : b.testBit q = true)
    (hvs : ∀ v ∈ vs, v.testBit q = false) : 2 * kerCount n (b :: vs) = kerCount n vs := by
  unfold kerCount
  rw [countP_split _ (kerTest n vs) (fun x => !dotV (toBits n b) x)]
  have e1 : (bitVecs n).countP (kerTest n (b :: vs)) =
      (bitVecs n).countP (fun x => kerTest n vs x && !dotV (toBits n b) x) := by
    apply countP_congr'; intro x _; simp [kerTest, Bool.and_comm]
  have e2 : (bitVecs n).countP (fun x => kerTest n vs x && !!dotV (toBits n b) x) =
      (bitVecs n).countP (fun x => (fun y => kerTest n vs y && !dotV (toBits n b) y) (flipAt q x)) := by
    apply countP_congr'
    intro x hx
    have hx := length_of_mem_bitVecs hx
    have hk : kerTest n vs (flipAt q x) = kerTest n vs x := by
      simp only [kerTest, toBits]
      apply all_congr'
      intro v hv
      rw [dot_flipAt 0 n v q x hq hx, Nat.zero_add, hvs v hv]
      simp
    have hd : dotV (toBits n b) (flipAt q x) = !dotV (toBits n b) x := by
      simp only [toBits]
      rw [dot_flipAt 0 n b q x hq hx, Nat.zero_add, hb]
      simp
    simp only [hk, hd]
  have e3 := countP_bij_bits (n := n) (flipAt q) (flipAt q) (fun v hv => by rw [length_flipAt, hv])
    (fun v hv => by rw [length_flipAt, hv]) (fun v _ => flipAt_flipAt q v) (fun v _ => flipAt_flipAt q v)
    (fun y => kerTest n vs y && !dotV (toBits n b) y)
  rw [e1, e2, e3]
  omega

theorem kerCount_nil (n : Nat) : kerCount n [] = 2 ^ n := by
  have : ∀ m, (bitVecs m).length = 2 ^ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [bitVecs, List.length_flatMap, List.length_cons, List.length_nil]
      have : ∀ l : List (List Bool), (l.map fun _ => 0 + 1 + 1).sum = 2 * l.length := by
        intro l; induction l <;> simp_all <;> omega
      simp only [this, ih, Nat.pow_succ]
      omega
  have h : (bitVecs n).countP (kerTest n []) = (bitVecs n).length := by
    rw [List.countP_eq_length]; intro x _; rfl
  rw [kerCount, h, this]

theorem kerTest_zero (n : Nat) (vs : List Nat) (x : List Bool) : kerTest n (0 :: vs) x = kerTest n vs x := by
  simp [kerTest, toBits, dot_bitsFrom_zero]

/-! ## The elimination -/

theorem testBit_two_pow_self (q : Nat) : (2 ^ q).testBit q = true := by simp

theorem pow_inj {q q' : Nat} (h : 2 ^ q = 2 ^ q') : q = q' := by
  have := testBit_two_pow_self q'
  rw [← h, Nat.testBit_two_pow] at this
  simpa using this

theorem two_pow_ne_zero' (q : Nat) : 2 ^ q ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos q)

theorem lowBit_zero : lowBit 0 = 0 := by decide

/-- the lowest set bit -/
theorem lowBit_spec (r : Nat) (h : r ≠ 0) : ∃ q, lowBit r = 2 ^ q ∧ r.testBit q = true := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases hodd : r % 2 = 1
    · refine ⟨0, ?_, by simp [hodd]⟩
      have hx : r ^^^ (r - 1) = 1 := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero => simp; omega
        | succ i =>
          rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show (r - 1) / 2 = r / 2 by omega]
          simp
      simp only [lowBit, hx, Nat.and_one_is_mod, hodd, Nat.pow_zero]
    · have hm : r / 2 ≠ 0 := by omega
      obtain ⟨q, hq, hb⟩ := ih (r / 2) (by omega) hm
      refine ⟨q + 1, ?_, ?_⟩
      · have h2 : lowBit r / 2 = lowBit (r / 2) := by
          simp only [lowBit, Nat.and_div_two, Nat.xor_div_two, show (r - 1) / 2 = r / 2 - 1 by omega]
        have h0 : lowBit r % 2 = 0 := by
          simp only [lowBit]
          have : ¬ ((r &&& (r ^^^ (r - 1))) % 2 = 1) := by rw [Nat.and_mod_two_eq_one]; omega
          omega
        have := Nat.div_add_mod (lowBit r) 2
        rw [h2, hq, h0] at this
        rw [← this, Nat.pow_succ]
        omega
      · rw [Nat.testBit_succ]; exact hb

theorem and_two_pow (r q : Nat) : r &&& 2 ^ q = if r.testBit q then 2 ^ q else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases h : q = i
  · subst h; split <;> simp_all
  · split <;> simp [h]

theorem bitAt_two_pow (r q : Nat) : bitAt r (2 ^ q) = if r.testBit q then 1 else 0 := by
  simp only [bitAt, and_two_pow]
  split
  · exact Nat.div_self (Nat.two_pow_pos q)
  · simp

/-- a basis entry: `(0, 0)`, or `(2^q, b)` with bit `q` of `b` set -/
def PivOK (e : Nat × Nat) : Prop := (e.1 = 0 ∧ e.2 = 0) ∨ ∃ q, e.1 = 2 ^ q ∧ e.2.testBit q = true

/-- `newer` is zero at the pivot of `older` -/
def Clear (newer older : Nat × Nat) : Prop := ∀ q, older.1 = 2 ^ q → newer.2.testBit q = false

/-- the invariant of a triangular basis, newest first -/
structure TriInv (n : Nat) (B : Basis) : Prop where
  piv : ∀ e ∈ B, PivOK e
  lt : ∀ e ∈ B, e.2 < 2 ^ n
  pw : B.Pairwise Clear

/-- the kernel test of a basis -/
def kerBasis (n : Nat) (B : Basis) (x : List Bool) : Bool := B.all fun e => !dotV (toBits n e.2) x

theorem dot_xor (n a b : Nat) (x : List Bool) :
    dotV (toBits n (a ^^^ b)) x = (dotV (toBits n a) x ^^ dotV (toBits n b) x) := dot_bitsFrom_xor 0 n a b x

/-- **Reduction**: the result stays below `2ⁿ`, is zero at every pivot of the basis, and has the row's value on the
basis's kernel -/
theorem reduce_spec {n : Nat} {B : Basis} (hB : TriInv n B) {r : Nat} (hr : r < 2 ^ n) :
    reduce B r < 2 ^ n ∧ (∀ e ∈ B, Clear (0, reduce B r) e) ∧
      ∀ x, kerBasis n B x = true → dotV (toBits n (reduce B r)) x = dotV (toBits n r) x := by
  induction B with
  | nil => exact ⟨hr, by simp, fun _ _ => rfl⟩
  | cons e bs ih =>
    obtain ⟨p, b⟩ := e
    have hbs : TriInv n bs := ⟨fun e he => hB.piv e (List.mem_cons_of_mem _ he),
      fun e he => hB.lt e (List.mem_cons_of_mem _ he), (List.pairwise_cons.mp hB.pw).2⟩
    have hcl : ∀ e ∈ bs, Clear (p, b) e := (List.pairwise_cons.mp hB.pw).1
    have hblt : b < 2 ^ n := hB.lt (p, b) (List.mem_cons_self ..)
    obtain ⟨ia, ib, ic⟩ := ih hbs
    simp only [reduce]
    generalize reduce bs r = r'' at ia ib ic
    rcases hB.piv (p, b) (List.mem_cons_self ..) with ⟨hp, hb0⟩ | ⟨q, hp, hbq⟩
    · simp only at hp hb0
      subst hp hb0
      simp only [Nat.zero_mul, Nat.xor_zero]
      refine ⟨ia, ?_, fun x hx => ic x (by simp [kerBasis] at hx ⊢; exact hx.2)⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · intro q hq; exact absurd hq.symm (two_pow_ne_zero' q)
      · exact ib e he
    · simp only at hp hbq
      subst hp
      rw [bitAt_two_pow]
      by_cases ht : r''.testBit q = true
      · simp only [ht, ↓reduceIte, Nat.mul_one]
        refine ⟨Nat.xor_lt_two_pow ia hblt, ?_, ?_⟩
        · intro e he q' hq'
          rcases List.mem_cons.mp he with rfl | he
          · have := pow_inj hq'; subst this
            simp [Nat.testBit_xor, ht, hbq]
          · have h1 := ib e he q' hq'
            have h2 := hcl e he q' hq'
            simp only at h1 h2
            simp [h1, h2]
        · intro x hx
          simp only [kerBasis, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hx
          rw [dot_xor, ic x (by simpa [kerBasis] using hx.2), hx.1]
          simp
      · simp only [Bool.not_eq_true] at ht
        simp only [ht, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.xor_zero]
        refine ⟨ia, ?_, fun x hx => ic x (by simp [kerBasis] at hx ⊢; exact hx.2)⟩
        intro e he q' hq'
        rcases List.mem_cons.mp he with rfl | he
        · have := pow_inj hq'; subst this; simpa using ht
        · exact ib e he q' hq'

theorem pivOK_new (r : Nat) : PivOK (lowBit r, r) := by
  by_cases h : r = 0
  · left; subst h; exact ⟨lowBit_zero, rfl⟩
  · right; obtain ⟨q, hq, hb⟩ := lowBit_spec r h; exact ⟨q, hq, hb⟩

theorem addRow_spec {n : Nat} {B : Basis} (hB : TriInv n B) {r : Nat} (hr : r < 2 ^ n) :
    TriInv n (addRow B r) ∧ ∀ x, kerBasis n (addRow B r) x = (kerBasis n B x && !dotV (toBits n r) x) := by
  obtain ⟨ia, ib, ic⟩ := reduce_spec hB hr
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact pivOK_new _
    · exact hB.piv e he
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ia
    · exact hB.lt e he
  · exact List.pairwise_cons.mpr ⟨fun e he q hq => ib e he q hq, hB.pw⟩
  · intro x
    simp only [addRow, kerBasis, List.all_cons]
    cases hk : B.all fun e => !dotV (toBits n e.2) x
    · simp
    · rw [ic x (by simpa [kerBasis] using hk)]; simp

theorem addRows_spec {n : Nat} (rows : List Nat) (hr : ∀ r ∈ rows, r < 2 ^ n) {B : Basis} (hB : TriInv n B) :
    TriInv n (addRows B rows) ∧ ∀ x, kerBasis n (addRows B rows) x = (kerBasis n B x && kerTest n rows x) := by
  induction rows generalizing B with
  | nil => exact ⟨hB, fun x => by simp [addRows, kerTest]⟩
  | cons r rs ih =>
    obtain ⟨h1, h2⟩ := addRow_spec hB (hr r (List.mem_cons_self ..))
    obtain ⟨h3, h4⟩ := ih (fun r' h => hr r' (List.mem_cons_of_mem _ h)) h1
    refine ⟨h3, fun x => ?_⟩
    simp only [addRows, List.foldl_cons] at h3 h4 ⊢
    rw [h4 x, h2 x]
    simp only [kerTest, List.all_cons]
    cases kerBasis n B x <;> cases dotV (toBits n r) x <;> simp

/-- the number of nonzero entries -/
def nzc (L : Basis) : Nat := L.countP fun e => e.1 != 0

theorem basisRank_eq (B : Basis) : basisRank B = nzc B := by
  have : ∀ acc, B.foldl (fun n e => n + (1 - 1 / (e.1 + 1))) acc = acc + nzc B := by
    induction B with
    | nil => intro acc; simp [nzc]
    | cons e bs ih =>
      intro acc
      simp only [List.foldl_cons, ih, nzc, List.countP_cons]
      by_cases h : e.1 = 0
      · simp [h]
      · have : 1 / (e.1 + 1) = 0 := Nat.div_eq_of_lt (by omega)
        simp [h, this]; omega
  simpa [basisRank] using this 0

/-- the count over a basis listed oldest first, each vector clearing the pivots of the older ones -/
theorem kerCount_tri {n : Nat} (L : Basis) (hp : ∀ e ∈ L, PivOK e ∧ e.2 < 2 ^ n)
    (hw : L.Pairwise fun older newer => Clear newer older) :
    kerCount n (L.map (·.2)) * 2 ^ nzc L = 2 ^ n := by
  induction L with
  | nil => simp [kerCount_nil, nzc]
  | cons o rest ih =>
    have ih := ih (fun e he => hp e (List.mem_cons_of_mem _ he)) (List.pairwise_cons.mp hw).2
    have hcl := (List.pairwise_cons.mp hw).1
    obtain ⟨hpo, hlt⟩ := hp o (List.mem_cons_self ..)
    rcases hpo with ⟨h1, h2⟩ | ⟨q, h1, h2⟩
    · have hk : kerCount n ((o :: rest).map (·.2)) = kerCount n (rest.map (·.2)) := by
        simp only [List.map_cons, h2, kerCount]
        exact countP_congr' fun x _ => kerTest_zero n _ x
      have hz : nzc (o :: rest) = nzc rest := by simp [nzc, h1]
      rw [hk, hz, ih]
    · have hq : q < n := by
        by_cases h : q < n
        · exact h
        · have : o.2 < 2 ^ q := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
          rw [Nat.testBit_lt_two_pow this] at h2; exact absurd h2 (by decide)
      have hv : ∀ v ∈ rest.map (·.2), v.testBit q = false := by
        intro v hv
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
        exact hcl e he q h1
      have hh := kerCount_halve hq h2 hv
      have hz : nzc (o :: rest) = nzc rest + 1 := by
        simp [nzc, h1]
      simp only [List.map_cons] at hh ⊢
      rw [hz, Nat.pow_succ, ← ih, ← hh]
      rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm (2 ^ nzc rest)]

theorem kerTest_reverse (n : Nat) (vs : List Nat) (x : List Bool) : kerTest n vs.reverse x = kerTest n vs x := by
  simp [kerTest, List.all_reverse]

/-- **`rank` gives the dimension**: for rows below `2ⁿ`, the kernel in `𝔽₂ⁿ` has `2^(n − rank)` vectors, and
`rank ≤ n`. So `rank` is the dimension of the row space, and `n − rank` that of the kernel. -/
theorem rank_spec (n : Nat) (rows : List Nat) (hr : ∀ r ∈ rows, r < 2 ^ n) :
    kerCount n rows = 2 ^ (n - rank rows) ∧ rank rows ≤ n := by
  have hE : TriInv n [] := ⟨by simp, by simp, List.Pairwise.nil⟩
  obtain ⟨hT, hK⟩ := addRows_spec rows hr hE
  let E := echelon rows
  have h1 : kerCount n rows = kerCount n (E.reverse.map (·.2)) := by
    unfold kerCount
    apply countP_congr'
    intro x _
    have := hK x
    simp only [kerBasis, List.all_nil, Bool.true_and] at this
    rw [← this, List.map_reverse, kerTest_reverse]
    simp only [kerTest, E, echelon, List.all_map]
    rfl
  have hp : ∀ e ∈ E.reverse, PivOK e ∧ e.2 < 2 ^ n := fun e he =>
    ⟨hT.piv e (List.mem_reverse.mp he), hT.lt e (List.mem_reverse.mp he)⟩
  have hw : E.reverse.Pairwise fun older newer => Clear newer older := List.pairwise_reverse.mpr hT.pw
  have hc := kerCount_tri E.reverse hp hw
  have hn : nzc E.reverse = rank rows := by
    simp [nzc, rank, basisRank_eq, E, List.countP_reverse]
  rw [hn, ← h1] at hc
  have hpos : 0 < kerCount n rows := by
    rcases Nat.eq_zero_or_pos (kerCount n rows) with h | h
    · rw [h, Nat.zero_mul] at hc; exact absurd hc.symm (two_pow_ne_zero' n)
    · exact h
  have hle : rank rows ≤ n := by
    have : 2 ^ rank rows ≤ 2 ^ n := by
      rw [← hc]; exact Nat.le_mul_of_pos_left _ hpos
    exact (Nat.pow_le_pow_iff_right (by decide)).mp this
  refine ⟨?_, hle⟩
  have : 2 ^ n = 2 ^ (n - rank rows) * 2 ^ rank rows := by rw [← Nat.pow_add]; congr 1; omega
  rw [this] at hc
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hc

end ThetaLaws.TwoAdic
