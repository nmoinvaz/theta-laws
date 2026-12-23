import ThetaLaws.Ternary.Inert261Rank

/-!
# Subspaces of `𝔽₂ⁿ` and their dimensions, for (257) and (258)

`proofs/inert-257.md`, Step 4, and `proofs/inert-258.md`, Step 3. A subspace of `𝔽₂ⁿ = Vec n` is a predicate that holds
at 0 and is closed under sums (`Closed`); its dimension is `dim n p = log₂ (cnt n p)`, and `cnt_pow2` shows
`cnt n p = 2 ^ dim n p` (from `pow2_of_closed`). A linear map `f : Vec n → Vec m` is a function with
`f (x + y) = f x + f y`; `kerOf p f` is the part of `p` that `f` kills and `imgOf p f` the image of `p`.

* `rank_nullity_gen`: `#p = #(ker) · #(img)` for every subspace `p` and every linear `f` (the fibers over the image
  are translates of the kernel, the others are empty), so `dim_nullity`: `dim p = dim ker + dim img`.
* `mul_le`, `dim_add_le`: if two subspaces `V`, `W` of `R` meet only in 0, then `#V · #W ≤ #R` and
  `dim V + dim W ≤ dim R` (the map `(v, w) ↦ v + w` is injective).
* `eq_of_cnt`: a subspace inside another of the same size is equal to it.
* `cnt_le_one`, `cnt_zero_only`: a set with at most one element has at most one element; a subspace that is `{0}` has one.

The `mutant_*` theorems show that `V ∩ W ≠ 0` breaks `mul_le` and that a non-closed set breaks `cnt_pow2`.
-/

namespace ThetaLaws.Ternary.Inert257Dim

open ThetaLaws.Ternary.F2Sum
open ThetaLaws.Ternary.Inert261Gen
open ThetaLaws.Ternary.Inert261Dim
open ThetaLaws.Ternary.Inert261Rank

/-- a subspace: 0 is in it and it is closed under sums -/
def Closed (n : Nat) (p : Vec n → Bool) : Prop :=
  p (zero n) = true ∧ ∀ x y, p x = true → p y = true → p (vadd x y) = true

/-- the dimension of a subspace, `log₂` of its size -/
def dim (n : Nat) (p : Vec n → Bool) : Nat := Nat.log2 (cnt n p)

theorem cnt_pow2 {n : Nat} {p : Vec n → Bool} (h : Closed n p) : cnt n p = 2 ^ dim n p := by
  obtain ⟨d, hd⟩ := pow2_of_closed n p h.1 h.2
  unfold dim
  rw [hd, Nat.log2_two_pow]

theorem b2n_and (a b : Bool) : b2n (a && b) = b2n a * b2n b := by cases a <;> cases b <;> rfl

theorem csum_le : ∀ (n : Nat) (f g : Vec n → Nat), (∀ x, f x ≤ g x) → csum n f ≤ csum n g
  | 0, f, g, h => h _
  | n + 1, f, g, h => by
    simp only [csum]
    have h1 := csum_le n (fun v => f (cons false v)) (fun v => g (cons false v)) (fun v => h _)
    have h2 := csum_le n (fun v => f (cons true v)) (fun v => g (cons true v)) (fun v => h _)
    omega

theorem cnt_mono {n : Nat} {p q : Vec n → Bool} (h : ∀ x, p x = true → q x = true) : cnt n p ≤ cnt n q := by
  unfold cnt
  apply csum_le
  intro x
  cases hp : p x
  · simp [b2n]
  · simp [b2n, h x hp]

theorem isZ_vadd_iff {n : Nat} (z x : Vec n) : isZ n (vadd z x) = true ↔ z = x :=
  ⟨fun h => vadd_eq_zero ((isZ_iff _ _).mp h), fun h => (isZ_iff _ _).mpr (by rw [h]; exact vadd_self x)⟩

theorem cnt_le_one {n : Nat} (p : Vec n → Bool) (h : ∀ x y, p x = true → p y = true → x = y) :
    cnt n p ≤ 1 := by
  by_cases hex : ∃ x, p x = true
  · obtain ⟨x0, hx0⟩ := hex
    have key : cnt n p ≤ csum n (fun z => b2n (isZ n (vadd z x0))) := by
      unfold cnt
      apply csum_le
      intro z
      cases hz : p z
      · simp [b2n]
      · have hzx : isZ n (vadd z x0) = true := (isZ_vadd_iff z x0).mpr (h z x0 hz hx0)
        simp [b2n, hzx]
    rw [csum_point] at key
    exact key
  · have : cnt n p = 0 := by
      unfold cnt
      rw [← csum_zero n]
      apply csum_congr
      intro x
      cases hp : p x
      · simp [b2n]
      · exact absurd ⟨x, hp⟩ hex
    omega

theorem cnt_zero_only {n : Nat} {p : Vec n → Bool} (hp : Closed n p) (h : ∀ x, p x = true → x = zero n) :
    cnt n p = 1 := by
  have h1 : cnt n p ≤ 1 := cnt_le_one p (fun x y hx hy => by rw [h x hx, h y hy])
  have h2 := cnt_pow2 hp
  have : 1 ≤ 2 ^ dim n p := Nat.one_le_two_pow
  omega

/-- strict inclusion adds a point -/
theorem cnt_succ_le {n : Nat} {p q : Vec n → Bool} (h : ∀ x, p x = true → q x = true) (x0 : Vec n)
    (hq : q x0 = true) (hp : p x0 = false) : cnt n p + 1 ≤ cnt n q := by
  have key : csum n (fun x => b2n (p x) + b2n (isZ n (vadd x x0))) ≤ cnt n q := by
    unfold cnt
    apply csum_le
    intro x
    cases hpx : p x
    · cases hz : isZ n (vadd x x0)
      · simp [b2n]
      · have : x = x0 := (isZ_vadd_iff x x0).mp hz
        subst this
        simp [b2n, hq]
    · have hqx := h x hpx
      have hz : isZ n (vadd x x0) = false := by
        cases hz : isZ n (vadd x x0)
        · rfl
        · have : x = x0 := (isZ_vadd_iff x x0).mp hz
          subst this
          rw [hp] at hpx
          exact absurd hpx (by simp)
      simp [b2n, hqx, hz]
  rw [csum_add, csum_point] at key
  unfold cnt
  exact key

/-- a subspace inside another of the same size is the other -/
theorem eq_of_cnt {n : Nat} {p q : Vec n → Bool} (h : ∀ x, p x = true → q x = true) (hc : cnt n p = cnt n q)
    (x : Vec n) (hx : q x = true) : p x = true := by
  by_cases hp : p x = true
  · exact hp
  · have hp' : p x = false := by simpa using hp
    have := cnt_succ_le h x hx hp'
    omega

/-! ## Linear maps -/

section Linear
variable {n m : Nat}

theorem lin_zero {f : Vec n → Vec m} (hf : ∀ x y, f (vadd x y) = vadd (f x) (f y)) : f (zero n) = zero m := by
  have h := hf (zero n) (zero n)
  rw [vadd_self] at h
  rw [h]
  exact vadd_self _

/-- the part of `p` that `f` kills -/
def kerOf (p : Vec n → Bool) (f : Vec n → Vec m) (x : Vec n) : Bool := p x && isZ m (f x)

/-- the image of `p` under `f` -/
def imgOf (p : Vec n → Bool) (f : Vec n → Vec m) (z : Vec m) : Bool :=
  anyV n fun x => p x && isZ m (vadd (f x) z)

theorem imgOf_iff (p : Vec n → Bool) (f : Vec n → Vec m) (z : Vec m) :
    imgOf p f z = true ↔ ∃ x, p x = true ∧ f x = z := by
  unfold imgOf
  rw [anyV_iff]
  refine exists_congr fun x => ?_
  rw [Bool.and_eq_true, isZ_iff]
  exact and_congr Iff.rfl ⟨vadd_eq_zero, fun h => by rw [h]; exact vadd_self z⟩

theorem kerOf_iff (p : Vec n → Bool) (f : Vec n → Vec m) (x : Vec n) :
    kerOf p f x = true ↔ p x = true ∧ f x = zero m := by
  unfold kerOf
  rw [Bool.and_eq_true, isZ_iff]

theorem closed_ker {p : Vec n → Bool} {f : Vec n → Vec m} (hp : Closed n p)
    (hf : ∀ x y, f (vadd x y) = vadd (f x) (f y)) : Closed n (kerOf p f) := by
  constructor
  · rw [kerOf_iff]
    exact ⟨hp.1, lin_zero hf⟩
  · intro x y hx hy
    rw [kerOf_iff] at hx hy ⊢
    refine ⟨hp.2 x y hx.1 hy.1, ?_⟩
    rw [hf, hx.2, hy.2]
    exact vadd_self _

theorem closed_img {p : Vec n → Bool} {f : Vec n → Vec m} (hp : Closed n p)
    (hf : ∀ x y, f (vadd x y) = vadd (f x) (f y)) : Closed m (imgOf p f) := by
  constructor
  · rw [imgOf_iff]
    exact ⟨zero n, hp.1, lin_zero hf⟩
  · intro z w hz hw
    rw [imgOf_iff] at hz hw ⊢
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨y, hy, rfl⟩ := hw
    exact ⟨vadd x y, hp.2 x y hx hy, hf x y⟩

theorem closed_and {p q : Vec n → Bool} (hp : Closed n p) (hq : Closed n q) :
    Closed n (fun x => p x && q x) := by
  constructor
  · simp [hp.1, hq.1]
  · intro x y hx hy
    simp only [Bool.and_eq_true] at hx hy ⊢
    exact ⟨hp.2 x y hx.1 hy.1, hq.2 x y hx.2 hy.2⟩

theorem closed_comp {l : Vec m → Bool} {f : Vec n → Vec m} (hl : Closed m l)
    (hf : ∀ x y, f (vadd x y) = vadd (f x) (f y)) : Closed n (fun x => l (f x)) := by
  constructor
  · simp only [lin_zero hf]
    exact hl.1
  · intro x y hx hy
    simp only [hf]
    exact hl.2 _ _ hx hy

theorem closed_zero (n : Nat) : Closed n (isZ n) := by
  constructor
  · exact (isZ_iff _ _).mpr rfl
  · intro x y hx hy
    rw [isZ_iff] at hx hy ⊢
    rw [hx, hy]
    exact vadd_self _

/-- the number of `x ∈ p` with `f x = z` -/
def fib (p : Vec n → Bool) (f : Vec n → Vec m) (z : Vec m) : Nat :=
  cnt n fun x => p x && isZ m (vadd (f x) z)

theorem fib_in {p : Vec n → Bool} {f : Vec n → Vec m} (hp : Closed n p)
    (hf : ∀ x y, f (vadd x y) = vadd (f x) (f y)) (x0 : Vec n) (hx0 : p x0 = true) (z : Vec m)
    (hz : f x0 = z) : fib p f z = cnt n (kerOf p f) := by
  unfold fib cnt
  calc csum n (fun x => b2n (p x && isZ m (vadd (f x) z)))
      = csum n (fun x => b2n (kerOf p f (vadd x x0))) := by
        refine csum_congr n fun x => ?_
        have h1 : p (vadd x x0) = p x := by
          rw [Bool.eq_iff_iff]
          constructor
          · intro h
            have := hp.2 _ _ h hx0
            rwa [vadd_assoc, vadd_self, vadd_zero] at this
          · intro h
            exact hp.2 _ _ h hx0
        unfold kerOf
        rw [h1, hf, hz]
    _ = csum n (fun x => b2n (kerOf p f x)) := csum_shift n x0 (fun y => b2n (kerOf p f y))

theorem fib_out {p : Vec n → Bool} {f : Vec n → Vec m} (z : Vec m) (h : imgOf p f z = false) :
    fib p f z = 0 := by
  unfold fib cnt
  rw [← csum_zero n]
  refine csum_congr n fun x => ?_
  have : (p x && isZ m (vadd (f x) z)) = false := by
    cases hx : (p x && isZ m (vadd (f x) z))
    · rfl
    · have : imgOf p f z = true := by
        rw [imgOf_iff]
        rw [Bool.and_eq_true, isZ_iff] at hx
        exact ⟨x, hx.1, vadd_eq_zero hx.2⟩
      rw [h] at this
      exact absurd this (by simp)
  simp [this, b2n]

theorem sum_fib (p : Vec n → Bool) (f : Vec n → Vec m) : csum m (fun z => fib p f z) = cnt n p := by
  unfold fib cnt
  rw [← csum_swap n m (fun x z => b2n (p x && isZ m (vadd (f x) z)))]
  refine csum_congr n fun x => ?_
  have : ∀ z, b2n (p x && isZ m (vadd (f x) z)) = b2n (p x) * b2n (isZ m (vadd z (f x))) := by
    intro z
    rw [b2n_and, vadd_comm z (f x)]
  rw [csum_congr m this, csum_mul, csum_point, Nat.mul_one]

/-- **rank-nullity**: `#p = #(ker) · #(img)` for a linear map on a subspace -/
theorem rank_nullity_gen {p : Vec n → Bool} {f : Vec n → Vec m} (hp : Closed n p)
    (hf : ∀ x y, f (vadd x y) = vadd (f x) (f y)) :
    cnt n p = cnt n (kerOf p f) * cnt m (imgOf p f) := by
  calc cnt n p = csum m (fun z => fib p f z) := (sum_fib p f).symm
    _ = csum m (fun z => cnt n (kerOf p f) * b2n (imgOf p f z)) := by
        refine csum_congr m fun z => ?_
        cases h : imgOf p f z
        · rw [fib_out z h]
          simp [b2n]
        · obtain ⟨x0, hx0, hz⟩ := (imgOf_iff p f z).mp h
          rw [fib_in hp hf x0 hx0 z hz]
          simp [b2n]
    _ = cnt n (kerOf p f) * cnt m (imgOf p f) := csum_mul m _ _

/-- `dim p = dim ker + dim img` -/
theorem dim_nullity {p : Vec n → Bool} {f : Vec n → Vec m} (hp : Closed n p)
    (hf : ∀ x y, f (vadd x y) = vadd (f x) (f y)) :
    dim n p = dim n (kerOf p f) + dim m (imgOf p f) := by
  have h := rank_nullity_gen hp hf
  rw [cnt_pow2 hp, cnt_pow2 (closed_ker hp hf), cnt_pow2 (closed_img hp hf), ← Nat.pow_add] at h
  exact (Nat.pow_right_inj (by decide : 1 < 2)).mp h

end Linear

/-! ## Two subspaces that meet in 0 -/

/-- `V ∩ W = 0` and both inside `R`: `#V · #W ≤ #R` -/
theorem mul_le {n : Nat} {V W R : Vec n → Bool} (hV : Closed n V) (hW : Closed n W) (hR : Closed n R)
    (hVR : ∀ x, V x = true → R x = true) (hWR : ∀ x, W x = true → R x = true)
    (hint : ∀ x, V x = true → W x = true → x = zero n) : cnt n V * cnt n W ≤ cnt n R := by
  have step1 : cnt n V * cnt n W =
      csum n (fun z1 => csum n (fun s => b2n (V z1 && W (vadd s z1)))) := by
    unfold cnt
    rw [Nat.mul_comm, ← csum_mul]
    refine csum_congr n fun z1 => ?_
    have e1 : csum n (fun s => b2n (W (vadd s z1))) = csum n (fun x => b2n (W x)) :=
      csum_shift n z1 (fun x => b2n (W x))
    rw [← e1, Nat.mul_comm, ← csum_mul]
    refine csum_congr n fun s => ?_
    rw [b2n_and]
  rw [step1, csum_swap]
  have step2 : ∀ s, csum n (fun z1 => b2n (V z1 && W (vadd s z1))) ≤ b2n (R s) := by
    intro s
    have hle : cnt n (fun z1 => V z1 && W (vadd s z1)) ≤ 1 := by
      apply cnt_le_one
      intro x y hx hy
      simp only [Bool.and_eq_true] at hx hy
      have h1 := hV.2 x y hx.1 hy.1
      have h2 := hW.2 _ _ hx.2 hy.2
      have h3 : vadd (vadd s x) (vadd s y) = vadd x y := by
        funext i
        simp only [vadd]
        cases s i <;> cases x i <;> cases y i <;> rfl
      rw [h3] at h2
      have h4 := hint _ h1 h2
      have := vadd_eq_zero h4
      exact this
    cases hRs : R s
    · have : csum n (fun z1 => b2n (V z1 && W (vadd s z1))) = 0 := by
        rw [← csum_zero n]
        refine csum_congr n fun z1 => ?_
        cases hv : V z1
        · simp [b2n]
        · cases hw : W (vadd s z1)
          · simp [b2n]
          · have h1 := hVR _ hv
            have h2 := hWR _ hw
            have h3 := hR.2 _ _ h1 h2
            have h4 : vadd z1 (vadd s z1) = s := by
              funext i
              simp only [vadd]
              cases s i <;> cases z1 i <;> rfl
            rw [h4, hRs] at h3
            exact absurd h3 (by simp)
      rw [this]
      exact Nat.zero_le _
    · simpa [b2n, cnt] using hle
  exact csum_le n _ _ step2

/-- `dim V + dim W ≤ dim R` -/
theorem dim_add_le {n : Nat} {V W R : Vec n → Bool} (hV : Closed n V) (hW : Closed n W) (hR : Closed n R)
    (hVR : ∀ x, V x = true → R x = true) (hWR : ∀ x, W x = true → R x = true)
    (hint : ∀ x, V x = true → W x = true → x = zero n) : dim n V + dim n W ≤ dim n R := by
  have h := mul_le hV hW hR hVR hWR hint
  rw [cnt_pow2 hV, cnt_pow2 hW, cnt_pow2 hR, ← Nat.pow_add] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

/-! ## Mutants -/

/-- `V = W = {0, (1,0)}` meet in more than 0, and `#V · #W = 4 > 2 = #R` for `R = V` -/
def lineX : Vec 2 → Bool := fun x => !x 1

theorem mutant_not_independent : cnt 2 lineX * cnt 2 lineX = 4 ∧ cnt 2 lineX = 2 := by decide

theorem mutant_mul_le : ¬ (∀ x : Vec 2, lineX x = true → lineX x = true → x = zero 2) := by
  intro h
  have := h (fun i => decide (i.val = 0)) (by decide) (by decide)
  have h0 : ((fun i : Fin 2 => decide (i.val = 0)) : Vec 2) 0 = (zero 2) 0 := by rw [this]
  revert h0
  decide

theorem mutant_not_closed : ¬ Closed 2 (fun x => !(x 0 && x 1)) := by
  intro h
  have := h.2 (fun i => decide (i.val = 0)) (fun i => decide (i.val = 1)) (by decide) (by decide)
  revert this
  decide

end ThetaLaws.Ternary.Inert257Dim

#print axioms ThetaLaws.Ternary.Inert257Dim.cnt_pow2
#print axioms ThetaLaws.Ternary.Inert257Dim.rank_nullity_gen
#print axioms ThetaLaws.Ternary.Inert257Dim.dim_nullity
#print axioms ThetaLaws.Ternary.Inert257Dim.mul_le
#print axioms ThetaLaws.Ternary.Inert257Dim.dim_add_le
#print axioms ThetaLaws.Ternary.Inert257Dim.eq_of_cnt
#print axioms ThetaLaws.Ternary.Inert257Dim.cnt_zero_only
#print axioms ThetaLaws.Ternary.Inert257Dim.mutant_not_independent
#print axioms ThetaLaws.Ternary.Inert257Dim.mutant_mul_le
#print axioms ThetaLaws.Ternary.Inert257Dim.mutant_not_closed
