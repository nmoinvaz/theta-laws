import ThetaLaws.Ternary.Integral28

/-!
# Law (31), second line: `twists-28.md`, Step 1 at every `n`

The coefficient of `θ_a θ_b θ_c` at `qⁿ` is the number of `(x, y, z) ∈ ℤ³` with `a x² + b y² + c z² = n`. This
module reads the two sides of Step 1 as restricted counts at every `n`, the four bullets of the step, by
substitutions `x ↦ s x` and congruences mod 6. With Sturm's bound as a hypothesis, a check at `n ≤ 36` then gives
`J'(m) - 3K'(m) = J(2m) - I(2m)` at every `m ≡ 1 (mod 3)`.
-/

namespace ThetaLaws.Ternary

/-! ## Sums over boxes -/

/-- `Σ` over `[-Bx, Bx] × [-By, By] × [-Bz, Bz]` -/
def sum3 (F : Int → Int → Int → Int) (Bx By Bz : Nat) : Int :=
  sumZ (fun x => sumZ (fun y => sumZ (fun z => F x y z) Bz) By) Bx

theorem sumZ_add (f g : Int → Int) (B : Nat) : sumZ (fun x => f x + g x) B = sumZ f B + sumZ g B := by
  induction B with
  | zero => rfl
  | succ B ih => simp only [sumZ, ih]; omega

theorem sumZ_mul (c : Int) (f : Int → Int) (B : Nat) : sumZ (fun x => c * f x) B = c * sumZ f B := by
  induction B with
  | zero => rfl
  | succ B ih => simp only [sumZ, ih, Int.mul_add]

theorem sum3_congr {F G : Int → Int → Int → Int} {Bx By Bz : Nat} (h : ∀ x y z, F x y z = G x y z) :
    sum3 F Bx By Bz = sum3 G Bx By Bz := by
  unfold sum3; simp only [h]

theorem sum3_add (F G : Int → Int → Int → Int) (Bx By Bz : Nat) :
    sum3 (fun x y z => F x y z + G x y z) Bx By Bz = sum3 F Bx By Bz + sum3 G Bx By Bz := by
  unfold sum3; simp only [sumZ_add]

theorem sum3_mul (c : Int) (F : Int → Int → Int → Int) (Bx By Bz : Nat) :
    sum3 (fun x y z => c * F x y z) Bx By Bz = c * sum3 F Bx By Bz := by
  unfold sum3; simp only [sumZ_mul]

theorem sum3_sub (F G : Int → Int → Int → Int) (Bx By Bz : Nat) :
    sum3 (fun x y z => F x y z - G x y z) Bx By Bz = sum3 F Bx By Bz - sum3 G Bx By Bz := by
  have := sum3_add F (fun x y z => -1 * G x y z) Bx By Bz
  rw [sum3_mul] at this
  rw [sum3_congr (G := fun x y z => F x y z + -1 * G x y z) (fun x y z => by omega), this]; omega

theorem sum3_list {α : Type} (L : List α) (F : α → Int → Int → Int → Int) (Bx By Bz : Nat) :
    (L.map fun i => sum3 (F i) Bx By Bz).sum = sum3 (fun x y z => (L.map fun i => F i x y z).sum) Bx By Bz := by
  induction L with
  | nil => unfold sum3; simp only [List.map_nil, List.sum_nil]; exact (sumZ_zero fun _ _ =>
      sumZ_zero fun _ _ => sumZ_zero fun _ _ => rfl).symm
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (sum3_add (F a) _ Bx By Bz).symm

/-- if `F` vanishes outside the smaller box, the sums over the two boxes agree -/
theorem sum3_shrink {F : Int → Int → Int → Int} {Bx By Bz Cx Cy Cz : Nat} (hx : Bx ≤ Cx) (hy : By ≤ Cy)
    (hz : Bz ≤ Cz) (h : ∀ x y z, F x y z ≠ 0 → x.natAbs ≤ Bx ∧ y.natAbs ≤ By ∧ z.natAbs ≤ Bz) :
    sum3 F Cx Cy Cz = sum3 F Bx By Bz := by
  have h0 : ∀ x y z, (Bx < x.natAbs ∨ By < y.natAbs ∨ Bz < z.natAbs) → F x y z = 0 := fun x y z e => by
    by_cases hF : F x y z = 0
    · exact hF
    · have := h x y z hF; omega
  unfold sum3
  have inner : ∀ x y, sumZ (fun z => F x y z) Cz = sumZ (fun z => F x y z) Bz := fun x y =>
    sumZ_shrink hz fun z hz' => h0 x y z (by omega)
  have mid : ∀ x, sumZ (fun y => sumZ (fun z => F x y z) Cz) Cy = sumZ (fun y => sumZ (fun z => F x y z) Bz) By :=
    fun x => by
      rw [sumZ_congr' (fun y => inner x y)]
      exact sumZ_shrink hy fun y hy' => sumZ_zero fun z _ => h0 x y z (by omega)
  rw [sumZ_congr' mid]
  exact sumZ_shrink hx fun x hx' => sumZ_zero fun y _ => sumZ_zero fun z _ => h0 x y z (by omega)

/-! ## The substitution `x ↦ s x` -/

theorem sumZ_shell (f : Int → Int) (B k : Nat) :
    sumZ f (B + k) = sumZ f B + sumP (fun j => f ((B : Int) + j) + f (-((B : Int) + j))) k := by
  induction k with
  | zero => simp [sumP]
  | succ k ih =>
    show sumZ f ((B + k) + 1) = _
    simp only [sumZ, sumP]
    rw [ih]
    have e : ((B + k : Nat) : Int) + 1 = (B : Int) + ((k : Int) + 1) := by omega
    rw [e]; omega

theorem not_dvd_shell {s : Nat} {B : Nat} {j : Int} (h1 : 1 ≤ j) (h2 : j < s) : ¬ (s : Int) ∣ (s * B : Nat) + j := by
  intro h
  have : (s : Int) ∣ j := by
    have h' : (s : Int) ∣ ((s * B : Nat) : Int) := ⟨B, by push_cast; rfl⟩
    have := Int.dvd_sub h h'
    rwa [show ((s * B : Nat) : Int) + j - ((s * B : Nat) : Int) = j by omega] at this
  have := Int.le_of_dvd (by omega) this
  omega

/-- `Σ_{|x| ≤ B} g(s x) = Σ_{|x| ≤ s B, s ∣ x} g(x)` -/
theorem sumZ_reindex {s : Nat} (hs : 0 < s) (g : Int → Int) (B : Nat) :
    sumZ (fun x => g (s * x)) B = sumZ (fun x => ind ((s : Int) ∣ x) * g x) (s * B) := by
  induction B with
  | zero => simp [sumZ, ind]
  | succ B ih =>
    rw [Nat.mul_succ, sumZ_shell (fun x => ind ((s : Int) ∣ x) * g x) (s * B) s, ← ih]
    simp only [sumZ]
    have hS : sumP (fun j => ind ((s : Int) ∣ ((s * B : Nat) : Int) + j) * g (((s * B : Nat) : Int) + j) +
        ind ((s : Int) ∣ -(((s * B : Nat) : Int) + j)) * g (-(((s * B : Nat) : Int) + j))) s =
        g (s * ((B : Int) + 1)) + g (s * -((B : Int) + 1)) := by
      apply sumP_single (s : Int) _ (by omega) (by omega)
      intro j h1 h2
      by_cases hj : j = s
      · subst hj
        have d1 : (s : Int) ∣ ((s * B : Nat) : Int) + s := ⟨B + 1, by push_cast; rw [Int.mul_add, Int.mul_one]⟩
        have d2 : (s : Int) ∣ -(((s * B : Nat) : Int) + s) := Int.dvd_neg.2 d1
        have e1 : ((s * B : Nat) : Int) + s = s * ((B : Int) + 1) := by push_cast; rw [Int.mul_add, Int.mul_one]
        have e2 : -(((s * B : Nat) : Int) + s) = s * -((B : Int) + 1) := by rw [e1, Int.mul_neg]
        simp only [ind, d1, d2, ↓reduceIte, Int.one_mul]
        rw [e1, Int.mul_neg]
      · have n1 := not_dvd_shell (B := B) h1 (by omega : j < s)
        have n2 : ¬ (s : Int) ∣ -(((s * B : Nat) : Int) + j) := fun h => n1 (Int.dvd_neg.1 h)
        simp only [ind, n1, n2, ↓reduceIte, Int.zero_mul, Int.add_zero, hj]
    rw [hS]; omega

theorem sum3_reindex {s1 s2 s3 : Nat} (h1 : 0 < s1) (h2 : 0 < s2) (h3 : 0 < s3) (F : Int → Int → Int → Int)
    (Bx By Bz : Nat) :
    sum3 (fun x y z => F (s1 * x) (s2 * y) (s3 * z)) Bx By Bz =
      sum3 (fun x y z => ind ((s1 : Int) ∣ x) * (ind ((s2 : Int) ∣ y) * (ind ((s3 : Int) ∣ z) * F x y z)))
        (s1 * Bx) (s2 * By) (s3 * Bz) := by
  unfold sum3
  have i1 : ∀ x y, sumZ (fun z => F (s1 * x) (s2 * y) (s3 * z)) Bz =
      sumZ (fun z => ind ((s3 : Int) ∣ z) * F (s1 * x) (s2 * y) z) (s3 * Bz) := fun x y =>
    sumZ_reindex h3 (fun z => F (s1 * x) (s2 * y) z) Bz
  simp only [i1]
  have i2 : ∀ x, sumZ (fun y => sumZ (fun z => ind ((s3 : Int) ∣ z) * F (s1 * x) (s2 * y) z) (s3 * Bz)) By =
      sumZ (fun y => ind ((s2 : Int) ∣ y) * sumZ (fun z => ind ((s3 : Int) ∣ z) * F (s1 * x) y z) (s3 * Bz))
        (s2 * By) := fun x =>
    sumZ_reindex h2 (fun y => sumZ (fun z => ind ((s3 : Int) ∣ z) * F (s1 * x) y z) (s3 * Bz)) By
  simp only [i2]
  rw [sumZ_reindex h1 (fun x => sumZ (fun y => ind ((s2 : Int) ∣ y) *
    sumZ (fun z => ind ((s3 : Int) ∣ z) * F x y z) (s3 * Bz)) (s2 * By)) Bx]
  simp only [← sumZ_mul]

/-! ## Theta products as counts -/

/-- `a x² + b y² + c z²` -/
def dg (a b c : Int) (x y z : Int) : Int := a * (x * x) + b * (y * y) + c * (z * z)

/-- the coefficient of `θ_a θ_b θ_c` at `qⁿ`: `#{(x, y, z) ∈ ℤ³ : a x² + b y² + c z² = n}`, over `[-n, n]³` -/
def Tri (a b c : Int) (n : Nat) : Int := cnt3 (dg a b c) n n

theorem dg_bound {a b c x y z : Int} {n : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (h : dg a b c x y z = n) :
    x.natAbs ≤ n ∧ y.natAbs ≤ n ∧ z.natAbs ≤ n := by
  unfold dg at h
  have := Int.mul_le_mul_of_nonneg_right ha (sq_nonneg x)
  have := Int.mul_le_mul_of_nonneg_right hb (sq_nonneg y)
  have := Int.mul_le_mul_of_nonneg_right hc (sq_nonneg z)
  have := natAbs_le_sq x; have := natAbs_le_sq y; have := natAbs_le_sq z
  have := sq_nonneg x; have := sq_nonneg y; have := sq_nonneg z
  omega

/-- `θ_{s₁² a} θ_{s₂² b} θ_{s₃² c}` at `qⁿ` counts the solutions of `a x² + b y² + c z² = n` with `s₁ ∣ x`,
`s₂ ∣ y`, `s₃ ∣ z` -/
theorem tri_scale {A B C a b c : Int} {s1 s2 s3 : Nat} (h1 : 0 < s1) (h2 : 0 < s2) (h3 : 0 < s3) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hA : A = s1 * s1 * a) (hB : B = s2 * s2 * b) (hC : C = s3 * s3 * c) (n : Nat) :
    Tri A B C n = sum3 (fun x y z => ind ((s1 : Int) ∣ x) * (ind ((s2 : Int) ∣ y) * (ind ((s3 : Int) ∣ z) *
      ind (dg a b c x y z = n)))) n n n := by
  have e : Tri A B C n = sum3 (fun x y z => (fun x y z => ind (dg a b c x y z = n)) (s1 * x) (s2 * y) (s3 * z))
      n n n := by
    unfold Tri cnt3
    show sum3 _ n n n = _
    apply sum3_congr; intro x y z
    have : dg A B C x y z = dg a b c (s1 * x) (s2 * y) (s3 * z) := by subst hA hB hC; unfold dg; grind
    simp only [this]
  rw [e]
  refine (sum3_reindex h1 h2 h3 (fun x y z => ind (dg a b c x y z = n)) n n n).trans ?_
  apply sum3_shrink (Nat.le_mul_of_pos_left n h1) (Nat.le_mul_of_pos_left n h2) (Nat.le_mul_of_pos_left n h3)
  intro x y z hne
  by_cases hd : dg a b c x y z = n
  · exact dg_bound ha hb hc hd
  · simp [ind, hd] at hne

/-- the box of `Tri` can be any box that holds every solution -/
theorem tri_box {a b c : Int} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) {n : Nat} {B : Nat} (hB : n ≤ B) :
    sum3 (fun x y z => ind (dg a b c x y z = n)) B B B = Tri a b c n := by
  apply sum3_shrink hB hB hB
  intro x y z hne
  by_cases hd : dg a b c x y z = n
  · exact dg_bound ha hb hc hd
  · simp [ind, hd] at hne

/-! ## The left side -/

/-- `J'(m) = #{x² + 3y² + 6z² = m}` -/
def Jp (m : Nat) : Int := Tri 1 3 6 m

/-- `K'(m) = #{x² + 2y² + 9z² = m}` -/
def Kp (m : Nat) : Int := Tri 1 2 9 m

/-- the left side of Step 1 at `qⁿ`: `(θ₂ - θ₁₈) θ₆ θ₁₂ - 3 (θ₂ - θ₁₈) θ₃₆ θ₁₈` -/
def P1 (n : Nat) : Int := Tri 2 6 12 n - Tri 18 6 12 n - 3 * (Tri 2 36 18 n - Tri 18 36 18 n)

theorem left_a (n : Nat) (x y z : Int) :
    ind ((1 : Int) ∣ x) * (ind ((1 : Int) ∣ y) * (ind ((1 : Int) ∣ z) * ind (dg 2 6 12 x y z = n))) -
      ind ((3 : Int) ∣ x) * (ind ((1 : Int) ∣ y) * (ind ((1 : Int) ∣ z) * ind (dg 2 6 12 x y z = n))) =
      ind (n % 6 = 2) * ind (dg 1 3 6 x y z = (n / 2 : Nat)) := by
  have hx := sq_mod3 x
  unfold ind dg
  simp only [Int.one_dvd, ↓reduceIte, Int.one_mul]
  split at hx <;> split <;> split <;> split <;> split <;> omega

theorem left_b (n : Nat) (x y z : Int) :
    ind ((1 : Int) ∣ x) * (ind ((3 : Int) ∣ y) * (ind ((1 : Int) ∣ z) * ind (dg 2 4 18 x y z = n))) -
      ind ((3 : Int) ∣ x) * (ind ((3 : Int) ∣ y) * (ind ((1 : Int) ∣ z) * ind (dg 2 4 18 x y z = n))) =
      ind (n % 6 = 2) * ind (dg 1 2 9 x y z = (n / 2 : Nat)) := by
  have hx := sq_mod3 x; have hy := sq_mod3 y
  unfold ind dg
  simp only [Int.one_dvd, ↓reduceIte, Int.one_mul]
  split at hx <;> split at hy <;> split <;> split <;> split <;> split <;> split <;> omega

/-- **Step 1, the left side read as counts**, at every `n`:
`(θ₂ - θ₁₈) θ₆ θ₁₂ - 3 (θ₂ - θ₁₈) θ₃₆ θ₁₈ = Σ_{m ≡ 1 (3)} (J'(m) - 3K'(m)) q^{2m}`. Not weaker: every `n`. -/
theorem P1_reading (n : Nat) : P1 n = ind (n % 6 = 2) * (Jp (n / 2) - 3 * Kp (n / 2)) := by
  have t1 := tri_scale (A := 2) (B := 6) (C := 12) (a := 2) (b := 6) (c := 12) (s1 := 1) (s2 := 1) (s3 := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n
  have t2 := tri_scale (A := 18) (B := 6) (C := 12) (a := 2) (b := 6) (c := 12) (s1 := 3) (s2 := 1) (s3 := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n
  have t3 := tri_scale (A := 2) (B := 36) (C := 18) (a := 2) (b := 4) (c := 18) (s1 := 1) (s2 := 3) (s3 := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n
  have t4 := tri_scale (A := 18) (B := 36) (C := 18) (a := 2) (b := 4) (c := 18) (s1 := 3) (s2 := 3) (s3 := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n
  push_cast at t1 t2 t3 t4
  unfold P1
  rw [t1, t2, t3, t4, ← sum3_sub, ← sum3_sub, sum3_congr (left_a n), sum3_congr (left_b n), sum3_mul, sum3_mul]
  have b1 := tri_box (a := 1) (b := 3) (c := 6) (by decide) (by decide) (by decide) (n := n / 2) (B := n) (by omega)
  have b2 := tri_box (a := 1) (b := 2) (c := 9) (by decide) (by decide) (by decide) (n := n / 2) (B := n) (by omega)
  unfold Jp Kp
  rw [← b1, ← b2]
  grind

/-! ## The right side -/

/-- `e = θ₄ - θ₃₆`, as `Σ c θ_{s²}` over the pairs `(c, s)` -/
def eT : List (Int × Nat) := [(1, 2), (-1, 6)]
/-- `o = θ₁ - θ₄ - θ₉ + θ₃₆` -/
def oT : List (Int × Nat) := [(1, 1), (-1, 2), (-1, 3), (1, 6)]
/-- `θ₉ - θ₃₆` -/
def z1T : List (Int × Nat) := [(1, 3), (-1, 6)]
/-- `θ₃₆` -/
def t36T : List (Int × Nat) := [(1, 6)]

/-- the product of three such sums, expanded into `c θ_{s₁²} θ_{s₂²} θ_{s₃²}` -/
def prodT (A B C : List (Int × Nat)) : List (Int × Nat × Nat × Nat) :=
  A.flatMap fun a => B.flatMap fun b => C.map fun c => (a.1 * b.1 * c.1, a.2, b.2, c.2)

def negT (L : List (Int × Nat × Nat × Nat)) : List (Int × Nat × Nat × Nat) := L.map fun t => (-t.1, t.2)

/-- the right side of Step 1, `e (e θ₃₆ + o (θ₉ - θ₃₆)) - θ₃₆ (e² + o²)`, expanded; the factors of each product are
in the order `e e θ₃₆`, `o e (θ₉ - θ₃₆)`, `e e θ₃₆`, `o o θ₃₆` -/
def rhsT : List (Int × Nat × Nat × Nat) :=
  prodT eT eT t36T ++ prodT oT eT z1T ++ negT (prodT eT eT t36T) ++ negT (prodT oT oT t36T)

/-- the right side of Step 1 at `qⁿ` -/
def P2 (n : Nat) : Int :=
  (rhsT.map fun t => t.1 * Tri ((t.2.1 * t.2.1 : Nat) : Int) ((t.2.2.1 * t.2.2.1 : Nat) : Int)
    ((t.2.2.2 * t.2.2.2 : Nat) : Int) n).sum

/-- the weight of a term on `x² + y² + z²` -/
def wt (t : Int × Nat × Nat × Nat) (x y z : Int) : Int :=
  ind ((t.2.1 : Int) ∣ x) * (ind ((t.2.2.1 : Int) ∣ y) * ind ((t.2.2.2 : Int) ∣ z))

def Wfin (x y z : Int) : Int := (rhsT.map fun t => t.1 * wt t x y z).sum

/-- the weight of `Σ_{n ≡ 2 (6)} (J(n) - I(n)) qⁿ` on `x² + y² + z²`: `J` with `y = 2y'`, `z = 3z'` and `I` with
`z = 6z'` -/
def tgt (x y z : Int) : Int :=
  ind ((x * x + y * y + z * z) % 6 = 2) * (ind ((2 : Int) ∣ y) * ind ((3 : Int) ∣ z) - ind ((6 : Int) ∣ z))

theorem rhsT_pos : ∀ t ∈ rhsT, 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 := by decide

theorem rhsT_dvd : ∀ t ∈ rhsT, (t.2.1 : Int) ∣ 6 ∧ (t.2.2.1 : Int) ∣ 6 ∧ (t.2.2.2 : Int) ∣ 6 := by decide

theorem ind_dvd_mod6 {s : Int} (hs : s ∣ 6) (x : Int) : ind (s ∣ x) = ind (s ∣ x % 6) := by
  have h6 : s ∣ 6 * (x / 6) := Int.dvd_trans hs (Int.dvd_mul_right 6 _)
  have e : s ∣ x ↔ s ∣ x % 6 := by
    constructor
    · intro h; have := Int.dvd_sub h h6; rwa [show x - 6 * (x / 6) = x % 6 by omega] at this
    · intro h; have := Int.dvd_add h h6; rwa [show x % 6 + 6 * (x / 6) = x by omega] at this
  simp only [ind, e]

theorem sq_mod6 (x : Int) : (x * x) % 6 = ((x % 6) * (x % 6)) % 6 := by
  have e : x * x = (x % 6) * (x % 6) + 6 * (6 * (x / 6) * (x / 6) + 2 * (x / 6) * (x % 6)) := by
    conv => lhs; rw [← Int.emod_add_mul_ediv x 6]
    grind
  omega

theorem Wfin_mod (x y z : Int) : Wfin x y z = Wfin (x % 6) (y % 6) (z % 6) := by
  unfold Wfin; congr 1; apply List.map_congr_left; intro t ht
  obtain ⟨d1, d2, d3⟩ := rhsT_dvd t ht
  unfold wt; rw [ind_dvd_mod6 d1 x, ind_dvd_mod6 d2 y, ind_dvd_mod6 d3 z]

theorem tgt_mod (x y z : Int) : tgt x y z = tgt (x % 6) (y % 6) (z % 6) := by
  unfold tgt
  have e : (x * x + y * y + z * z) % 6 = ((x % 6) * (x % 6) + (y % 6) * (y % 6) + (z % 6) * (z % 6)) % 6 := by
    have := sq_mod6 x; have := sq_mod6 y; have := sq_mod6 z; omega
  rw [e, ind_dvd_mod6 (by decide) y, ind_dvd_mod6 (by decide : (3 : Int) ∣ 6) z,
    ind_dvd_mod6 (by decide : (6 : Int) ∣ 6) z]

/-- the weights agree on the 216 residues mod 6 -/
theorem Wfin_res : ∀ a : Nat, a < 6 → ∀ b : Nat, b < 6 → ∀ c : Nat, c < 6 →
    Wfin a b c = tgt a b c := by decide +kernel

theorem Wfin_eq (x y z : Int) : Wfin x y z = tgt x y z := by
  have hx : (((x % 6).toNat : Nat) : Int) = x % 6 := Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))
  have hy : (((y % 6).toNat : Nat) : Int) = y % 6 := Int.toNat_of_nonneg (Int.emod_nonneg y (by decide))
  have hz : (((z % 6).toNat : Nat) : Int) = z % 6 := Int.toNat_of_nonneg (Int.emod_nonneg z (by decide))
  have := Wfin_res (x % 6).toNat (by omega) (y % 6).toNat (by omega) (z % 6).toNat (by omega)
  rw [hx, hy, hz] at this
  rw [Wfin_mod, this, ← tgt_mod]

theorem list_sum_mul {α : Type} (L : List α) (f g : α → Int) (k : Int) :
    (L.map fun t => f t * (g t * k)).sum = (L.map fun t => f t * g t).sum * k := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, Int.add_mul, Int.mul_assoc]

theorem right_pt (n : Nat) (x y z : Int) :
    tgt x y z * ind (dg 1 1 1 x y z = n) = ind (n % 6 = 2) *
      (ind ((1 : Int) ∣ x) * (ind ((2 : Int) ∣ y) * (ind ((3 : Int) ∣ z) * ind (dg 1 1 1 x y z = n))) -
        ind ((1 : Int) ∣ x) * (ind ((1 : Int) ∣ y) * (ind ((6 : Int) ∣ z) * ind (dg 1 1 1 x y z = n)))) := by
  unfold tgt ind dg
  simp only [Int.one_dvd, ↓reduceIte, Int.one_mul]
  split <;> split <;> split <;> split <;> split <;> omega

theorem J_tri (n : Nat) : J n = Tri 1 4 9 n := by
  unfold J Tri; congr 1; funext x y z; unfold dg; omega

theorem I_tri (n : Nat) : I n = Tri 1 1 36 n := by
  unfold I Tri; congr 1; funext x y z; unfold dg Iform; omega

/-- **Step 1, the right side read as counts**, at every `n`:
`e (e θ₃₆ + o (θ₉ - θ₃₆)) - θ₃₆ (e² + o²) = Σ_{n ≡ 2 (6)} (J(n) - I(n)) qⁿ`. Not weaker: every `n`. -/
theorem P2_reading (n : Nat) : P2 n = ind (n % 6 = 2) * (J n - I n) := by
  have e1 : P2 n = (rhsT.map fun t => sum3 (fun x y z => t.1 * (wt t x y z * ind (dg 1 1 1 x y z = n))) n n n).sum := by
    unfold P2; congr 1; apply List.map_congr_left; intro t ht
    obtain ⟨p1, p2, p3⟩ := rhsT_pos t ht
    rw [tri_scale p1 p2 p3 (a := 1) (b := 1) (c := 1) (by decide) (by decide) (by decide)
      (by push_cast; omega) (by push_cast; omega) (by push_cast; omega) n, ← sum3_mul]
    apply sum3_congr; intro x y z; unfold wt; simp only [Int.mul_assoc]
  rw [e1, sum3_list]
  have e2 := sum3_congr (Bx := n) (By := n) (Bz := n) (fun x y z =>
    (list_sum_mul rhsT (fun t => t.1) (fun t => wt t x y z) (ind (dg 1 1 1 x y z = n))).trans
      (by rw [show (rhsT.map fun t => t.1 * wt t x y z).sum = Wfin x y z from rfl, Wfin_eq]))
  rw [e2, sum3_congr (right_pt n), sum3_mul, sum3_sub, J_tri, I_tri,
    tri_scale (s1 := 1) (s2 := 2) (s3 := 3) (a := 1) (b := 1) (c := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n,
    tri_scale (s1 := 1) (s2 := 1) (s3 := 6) (a := 1) (b := 1) (c := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n]
  push_cast; rfl

/-! ## The check to the Sturm bound -/

/-- two boxes that hold every nonzero term give the same sum -/
theorem sum3_eq {F : Int → Int → Int → Int} {Bx By Bz Cx Cy Cz : Nat}
    (hB : ∀ x y z, F x y z ≠ 0 → x.natAbs ≤ Bx ∧ y.natAbs ≤ By ∧ z.natAbs ≤ Bz)
    (hC : ∀ x y z, F x y z ≠ 0 → x.natAbs ≤ Cx ∧ y.natAbs ≤ Cy ∧ z.natAbs ≤ Cz) :
    sum3 F Cx Cy Cz = sum3 F Bx By Bz := by
  have hm : ∀ x y z, F x y z ≠ 0 → x.natAbs ≤ min Bx Cx ∧ y.natAbs ≤ min By Cy ∧ z.natAbs ≤ min Bz Cz :=
    fun x y z e => by have := hB x y z e; have := hC x y z e; omega
  rw [sum3_shrink (Nat.min_le_right _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _) hm,
    sum3_shrink (Nat.min_le_left _ _) (Nat.min_le_left _ _) (Nat.min_le_left _ _) hm]

/-- `Tri` over a smaller box `[-Bx, Bx] × [-By, By] × [-Bz, Bz]` with `n < a (Bx + 1)²` and so on -/
theorem tri_box3 {a b c : Int} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) {n : Nat} {Bx By Bz : Nat}
    (hx : (n : Int) < a * (((Bx : Int) + 1) * ((Bx : Int) + 1)))
    (hy : (n : Int) < b * (((By : Int) + 1) * ((By : Int) + 1)))
    (hz : (n : Int) < c * (((Bz : Int) + 1) * ((Bz : Int) + 1))) :
    Tri a b c n = sum3 (fun x y z => ind (dg a b c x y z = n)) Bx By Bz := by
  show sum3 _ n n n = _
  apply sum3_eq
  · intro x y z hne
    by_cases hd : dg a b c x y z = n
    · unfold dg at hd
      have := Int.mul_le_mul_of_nonneg_left (sq_nonneg y) (show 0 ≤ b by omega)
      have := Int.mul_le_mul_of_nonneg_left (sq_nonneg z) (show 0 ≤ c by omega)
      have := Int.mul_le_mul_of_nonneg_left (sq_nonneg x) (show 0 ≤ a by omega)
      have := sq_nonneg x; have := sq_nonneg y; have := sq_nonneg z
      simp only [Int.mul_zero] at *
      exact ⟨natAbs_le_of_sq (c := a) (K := 1) (n := (n : Int)) (B := Bx) (by omega) (by omega) (by omega),
        natAbs_le_of_sq (c := b) (K := 1) (n := (n : Int)) (B := By) (by omega) (by omega) (by omega),
        natAbs_le_of_sq (c := c) (K := 1) (n := (n : Int)) (B := Bz) (by omega) (by omega) (by omega)⟩
    · simp [ind, hd] at hne
  · intro x y z hne
    by_cases hd : dg a b c x y z = n
    · exact dg_bound ha hb hc hd
    · simp [ind, hd] at hne

/-- the left and right sides agree to `q^36`, the Sturm bound: at `n = 2, 8, …, 32` both are `J'(n/2) - 3K'(n/2)`
and `J(n) - I(n)`, counted here, and at other `n ≤ 36` both are 0. Not weaker: a finite check. -/
theorem step1_sturm_range : ∀ n, n ≤ 36 → P1 n = P2 n := by
  intro n hn
  rw [P1_reading, P2_reading]
  by_cases h : n % 6 = 2
  · unfold Jp Kp
    rw [J_tri, I_tri,
      tri_box3 (Bx := 4) (By := 2) (Bz := 1) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega),
      tri_box3 (Bx := 4) (By := 2) (Bz := 1) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega),
      tri_box3 (Bx := 5) (By := 2) (Bz := 1) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega),
      tri_box3 (Bx := 5) (By := 5) (Bz := 0) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)]
    have : n = 2 ∨ n = 8 ∨ n = 14 ∨ n = 20 ∨ n = 26 ∨ n = 32 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · simp [ind, h]

/-! ## The identity -/

/-- **Shimura and Sturm.** `θ_t ∈ M_{1/2}(4t, (t/·))` (Shimura, *On modular forms of half integral weight*,
Ann. of Math. 97 (1973), Proposition 2.2, [doi:10.2307/1970831](https://doi.org/10.2307/1970831)). In every product of
`P1` and `P2` the three indices multiply to a square, so both sides are `q`-expansions of forms in `M_{3/2}(144)` with
trivial character, and Sturm's theorem (Sturm, *On the congruence of modular forms*, LNM 1240 (1987), Theorem 1)
with bound `(3/2)·288/12 = 36` makes forms that agree to `q^36` equal. -/
def Sturm31F : Prop := (∀ n, n ≤ 36 → P1 n = P2 n) → ∀ n, P1 n = P2 n

/-- **The second line of (31), Step 1**: `J'(m) - 3K'(m) = J(2m) - I(2m)` at every `m ≡ 1 (mod 3)`, squarefree or
not, with `J'`, `K'`, `J`, `I` the numbers of representations by `x² + 3y² + 6z²`, `x² + 2y² + 9z²`,
`x² + 4y² + 9z²` and `x² + y² + 36z²`. Weaker only through `Sturm31F`. -/
theorem law31_second (hS : Sturm31F) {m : Nat} (hm : m % 3 = 1) : Jp m - 3 * Kp m = J (2 * m) - I (2 * m) := by
  have := hS step1_sturm_range (2 * m)
  rw [P1_reading, P2_reading] at this
  simpa [ind, show 2 * m % 6 = 2 by omega, show 2 * m / 2 = m by omega] using this

end ThetaLaws.Ternary
