import ThetaLaws.Ternary.Theta31
import ThetaLaws.Ternary.Reading31

/-!
# `count` is the number of representations

The list `count a b c N` of `Theta31.lean` multiplies truncated theta series by shifted additions. Here its entry at
`n ≤ N` is shown to be `Tri a b c n`, the number of `(x, y, z) ∈ ℤ³` with `a x² + b y² + c z² = n`. So the checks
`step1_left_400` and `step1_right_400` are checks of counts.
-/

namespace ThetaLaws.Ternary

/-! ## Lengths and entries of the list operations -/

theorem length_zeros (N : Nat) : (zeros N).length = N + 1 := by simp [zeros]

theorem length_oneL (N : Nat) : (oneL N).length = N + 1 := by simp [oneL]

theorem length_addL {A B : List Int} (hA : A.length = N + 1) (hB : B.length = N + 1) :
    (addL A B).length = N + 1 := by simp [addL, hA, hB]

theorem length_smulL (c : Int) (A : List Int) : (smulL c A).length = A.length := by simp [smulL]

theorem length_shiftL {A : List Int} (k : Nat) (hA : A.length = N + 1) : (shiftL k N A).length = N + 1 := by
  simp [shiftL, hA]

theorem length_mulS {A : List Int} (S : Sparse) (hA : A.length = N + 1) : (mulS N A S).length = N + 1 := by
  unfold mulS
  suffices ∀ acc : List Int, acc.length = N + 1 →
      (S.foldl (fun acc kc => addL acc (smulL kc.2 (shiftL kc.1 N A))) acc).length = N + 1 from
    this _ (length_zeros N)
  induction S with
  | nil => intro acc h; exact h
  | cons kc S ih =>
    intro acc h
    exact ih _ (length_addL h (by rw [length_smulL]; exact length_shiftL _ hA))

theorem getD_of_lt {A : List Int} {n : Nat} (h : n < A.length) : A.getD n 0 = A[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem getD_addL {A B : List Int} {n : Nat} (hA : n < A.length) (hB : n < B.length) :
    (addL A B).getD n 0 = A.getD n 0 + B.getD n 0 := by
  rw [List.getD_eq_getElem?_getD, addL, List.getElem?_zipWith, List.getElem?_eq_getElem hA,
    List.getElem?_eq_getElem hB, getD_of_lt hA, getD_of_lt hB]; rfl

theorem getD_smulL (c : Int) (A : List Int) (n : Nat) : (smulL c A).getD n 0 = c * A.getD n 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, smulL, List.getElem?_map]
  cases A[n]? <;> simp

theorem getD_shiftL (k N : Nat) (A : List Int) {n : Nat} (hn : n ≤ N) :
    (shiftL k N A).getD n 0 = if k ≤ n then A.getD (n - k) 0 else 0 := by
  rw [List.getD_eq_getElem?_getD, shiftL, List.getElem?_take]
  simp only [show n < N + 1 by omega, ↓reduceIte]
  rw [List.getElem?_append, List.length_replicate, List.getD_eq_getElem?_getD]
  by_cases h : n < k
  · simp only [h, ↓reduceIte, List.getElem?_replicate, show ¬ k ≤ n by omega]; rfl
  · simp only [h, ↓reduceIte, show k ≤ n by omega]

theorem getD_oneL {N n : Nat} (hn : n ≤ N) : (oneL N).getD n 0 = if n = 0 then 1 else 0 := by
  rw [List.getD_eq_getElem?_getD, oneL]
  cases n with
  | zero => rfl
  | succ n =>
    rw [List.getElem?_cons_succ, List.getElem?_replicate]
    simp only [show n < N by omega, ↓reduceIte]; rfl

/-- the entry of `A · S` at `n ≤ N`: `Σ_{(k, c) ∈ S} c [k ≤ n] A_{n-k}` -/
theorem getD_mulS {A : List Int} (S : Sparse) (hA : A.length = N + 1) {n : Nat} (hn : n ≤ N) :
    (mulS N A S).getD n 0 = (S.map fun kc => kc.2 * (if kc.1 ≤ n then A.getD (n - kc.1) 0 else 0)).sum := by
  unfold mulS
  suffices ∀ acc : List Int, acc.length = N + 1 →
      (S.foldl (fun acc kc => addL acc (smulL kc.2 (shiftL kc.1 N A))) acc).getD n 0 =
        acc.getD n 0 + (S.map fun kc => kc.2 * (if kc.1 ≤ n then A.getD (n - kc.1) 0 else 0)).sum by
    rw [this _ (length_zeros N)]
    have : (zeros N).getD n 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, zeros, List.getElem?_replicate]; split <;> rfl
    rw [this, Int.zero_add]
  induction S with
  | nil => intro acc _; simp
  | cons kc S ih =>
    intro acc h
    rw [List.foldl_cons, ih _ (length_addL h (by rw [length_smulL]; exact length_shiftL _ hA)),
      getD_addL (by omega) (by rw [length_smulL, length_shiftL _ hA]; omega), getD_smulL, getD_shiftL _ _ _ hn]
    simp only [List.map_cons, List.sum_cons]
    omega

/-! ## A theta series as a sum over `x ∈ [-N, N]` -/

theorem filter_sum (t M : Nat) (G : Nat → Int) (K : Nat) :
    (((List.range (K + 1)).filter fun x => 0 < x && t * x * x ≤ M).map fun x => 2 * G (t * x * x)).sum =
      2 * sumP (fun x : Int => if t * x.natAbs * x.natAbs ≤ M then G (t * x.natAbs * x.natAbs) else 0) K := by
  induction K with
  | zero => simp [sumP]
  | succ K ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih]
    simp only [sumP]
    have e : ((K : Int) + 1).natAbs = K + 1 := by omega
    rw [e]
    by_cases h : t * (K + 1) * (K + 1) ≤ M
    · simp [h]; omega
    · simp [h]

/-- `Σ_{(k, c) ∈ θ_t} c G(k) = Σ_{|x| ≤ N, t x² ≤ N} G(t x²)` -/
theorem th_sum (t N : Nat) (G : Nat → Int) :
    ((th t N).map fun kc => kc.2 * G kc.1).sum =
      sumZ (fun x : Int => if t * x.natAbs * x.natAbs ≤ N then G (t * x.natAbs * x.natAbs) else 0) N := by
  rw [sumZ_even (fun x => by simp only [Int.natAbs_neg]), ← filter_sum t N G N]
  simp [th, List.map_map, Function.comp_def]

theorem sumZ_ite (P : Prop) [Decidable P] (f : Int → Int) (B : Nat) :
    (if P then sumZ f B else 0) = sumZ (fun x => if P then f x else 0) B := by
  split
  · rfl
  · exact (sumZ_zero fun _ _ => rfl).symm

/-- the order of a double sum over boxes can be swapped -/
theorem sumZ_comm (f : Int → Int → Int) (B C : Nat) :
    sumZ (fun x => sumZ (fun y => f x y) C) B = sumZ (fun y => sumZ (fun x => f x y) B) C := by
  induction B with
  | zero => rfl
  | succ B ih => simp only [sumZ, ih, sumZ_add]

/-- `Σ_x Σ_y Σ_z F(x, y, z) = Σ_x Σ_y Σ_z F(z, y, x)` over a cube -/
theorem sum3_swap13 (F : Int → Int → Int → Int) (B : Nat) : sum3 F B B B = sum3 (fun x y z => F z y x) B B B := by
  unfold sum3
  rw [sumZ_congr' (fun x => sumZ_comm (fun y z => F x y z) B B), sumZ_comm (fun x z => sumZ (fun y => F x y z) B)]
  exact sumZ_congr' fun z => sumZ_comm (fun x y => F x y z) B B

/-! ## The entry of `count` -/

theorem natAbs_sq_cast (a : Nat) (x : Int) : ((a * x.natAbs * x.natAbs : Nat) : Int) = a * (x * x) := by
  rw [Nat.mul_assoc, Int.natCast_mul, Int.natAbs_mul_self]

/-- **`count` counts.** For `a, b, c ≥ 1` and `n ≤ N`, the entry of `count a b c N` at `n` is the number of
`(x, y, z) ∈ ℤ³` with `a x² + b y² + c z² = n`. Not weaker: every `n ≤ N`. -/
theorem count_eq {a b c : Nat} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {N n : Nat} (hn : n ≤ N) :
    (count a b c N).getD n 0 = Tri a b c n := by
  have l1 : (mulS N (oneL N) (th a N)).length = N + 1 := length_mulS _ (length_oneL N)
  have l2 : (mulS N (mulS N (oneL N) (th a N)) (th b N)).length = N + 1 := length_mulS _ l1
  have i1 : ∀ m, m ≤ N → (mulS N (oneL N) (th a N)).getD m 0 = sumZ (fun x : Int =>
      if a * x.natAbs * x.natAbs ≤ N then (if a * x.natAbs * x.natAbs ≤ m then
        (if m - a * x.natAbs * x.natAbs = 0 then 1 else 0) else 0) else 0) N := fun m hm => by
    rw [getD_mulS _ (length_oneL N) hm]
    have := th_sum a N (fun k => if k ≤ m then (oneL N).getD (m - k) 0 else 0)
    rw [this]
    apply sumZ_congr'; intro x
    by_cases h1 : a * x.natAbs * x.natAbs ≤ N
    · by_cases h2 : a * x.natAbs * x.natAbs ≤ m
      · simp only [h1, h2, ↓reduceIte]; rw [getD_oneL (by omega)]
      · simp only [h1, h2, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
  have i2 : ∀ m, m ≤ N → (mulS N (mulS N (oneL N) (th a N)) (th b N)).getD m 0 = sumZ (fun y : Int =>
      if b * y.natAbs * y.natAbs ≤ N then (if b * y.natAbs * y.natAbs ≤ m then
        (mulS N (oneL N) (th a N)).getD (m - b * y.natAbs * y.natAbs) 0 else 0) else 0) N := fun m hm => by
    rw [getD_mulS _ l1 hm]
    have := th_sum b N (fun k => if k ≤ m then (mulS N (oneL N) (th a N)).getD (m - k) 0 else 0)
    exact this
  unfold count prod3
  rw [getD_mulS _ l2 hn]
  have := th_sum c N (fun k => if k ≤ n then (mulS N (mulS N (oneL N) (th a N)) (th b N)).getD (n - k) 0 else 0)
  rw [this]
  -- the triple sum, with `z` outermost
  have e : sumZ (fun z : Int => if c * z.natAbs * z.natAbs ≤ N then (if c * z.natAbs * z.natAbs ≤ n then
      (mulS N (mulS N (oneL N) (th a N)) (th b N)).getD (n - c * z.natAbs * z.natAbs) 0 else 0) else 0) N =
      sum3 (fun z y x => ind (dg a b c x y z = n)) N N N := by
    unfold sum3
    apply sumZ_congr'; intro z
    by_cases h1 : c * z.natAbs * z.natAbs ≤ n
    · simp only [show c * z.natAbs * z.natAbs ≤ N by omega, h1, ↓reduceIte]
      rw [i2 _ (by omega)]
      apply sumZ_congr'; intro y
      by_cases h2 : b * y.natAbs * y.natAbs ≤ n - c * z.natAbs * z.natAbs
      · simp only [show b * y.natAbs * y.natAbs ≤ N by omega, h2, ↓reduceIte]
        rw [i1 _ (by omega)]
        apply sumZ_congr'; intro x
        have hx := natAbs_sq_cast a x; have hy := natAbs_sq_cast b y; have hz := natAbs_sq_cast c z
        unfold ind dg
        repeat' split
        all_goals omega
      · rw [sumZ_zero fun x _ => ?_]
        · simp only [h2, ↓reduceIte]
          repeat' split
          all_goals omega
        · have hx := natAbs_sq_cast a x; have hy := natAbs_sq_cast b y; have hz := natAbs_sq_cast c z
          unfold ind dg
          repeat' split
          all_goals omega
    · rw [sumZ_zero fun y _ => sumZ_zero fun x _ => ?_]
      · simp only [h1, ↓reduceIte]
        repeat' split
        all_goals omega
      · have hx := natAbs_sq_cast a x; have hy := natAbs_sq_cast b y; have hz := natAbs_sq_cast c z
        dsimp only
        unfold ind dg
        repeat' split
        all_goals omega
  rw [e, sum3_swap13]
  exact tri_box (by omega) (by omega) (by omega) hn

/-! ## Part 1 of `check28.py` as a statement about counts -/

theorem getD_range_map {N n : Nat} {f : Nat → Int} (h : n ≤ N) :
    ((List.range (N + 1)).map f).getD n 0 = f n := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl

theorem wantL_entry {N n : Nat} (hn : n ≤ N) :
    (wantL N).getD n 0 = if n % 6 = 2 then Jp (n / 2) - 3 * Kp (n / 2) else 0 := by
  unfold wantL; dsimp only
  rw [getD_range_map hn, count_eq (by decide) (by decide) (by decide) (by omega : n / 2 ≤ N),
    count_eq (by decide) (by decide) (by decide) (by omega : n / 2 ≤ N)]
  rfl

theorem wantR_entry {N n : Nat} (hn : n ≤ N) :
    (wantR N).getD n 0 = if n % 6 = 2 then J n - I n else 0 := by
  unfold wantR; dsimp only
  rw [getD_range_map hn, count_eq (by decide) (by decide) (by decide) hn,
    count_eq (by decide) (by decide) (by decide) hn, J_tri, I_tri]
  rfl

/-- **Part 1 of `check28.py`, read as counts**: the three checks to `q^400` give
`J'(m) - 3K'(m) = J(2m) - I(2m)` at every `m ≡ 1 (mod 3)` with `2m ≤ 400`, with no hypothesis. Weaker than
`law31_second` only in the range of `m`. -/
theorem step1_counts_400 {m : Nat} (hm : m % 3 = 1) (h : 2 * m ≤ 400) :
    Jp m - 3 * Kp m = J (2 * m) - I (2 * m) := by
  have e := congrArg (fun l => l.getD (2 * m) 0) (step1_left_400.symm.trans (step1_sides_400.trans step1_right_400))
  rw [wantL_entry h, wantR_entry h] at e
  simpa [show 2 * m % 6 = 2 by omega, show 2 * m / 2 = m by omega] using e

end ThetaLaws.Ternary
