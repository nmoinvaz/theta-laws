import ThetaLaws.Ternary.Sums

/-!
# The orbit count of `twists-28.md`, Step 3

Sign changes of `x, y, z` act on the solutions of `p = x² + 4y² + 9z²`. An orbit has 8 points if no coordinate
is 0 and 4 if one is, and no solution has two zero coordinates. So `J ≡ 4 (N_x + N_y + N_z) (mod 8)`, with
`N_x` the number of solutions with `x = 0` and `y, z > 0`. The binary counts come from the uniqueness of
`p = a² + b²`, and give `J ≡ 4 [3 ∣ a] (mod 8)` and `K ≡ 0 (mod 4)`.
-/

namespace ThetaLaws.Ternary

/-! ## The orbit decomposition -/

/-- `#{(x, y, z) ∈ [-B, B]³ : Q(x, y, z) = n}` -/
def cnt3 (Q : Int → Int → Int → Int) (n : Int) (B : Nat) : Int :=
  sumZ (fun x => sumZ (fun y => sumZ (fun z => ind (Q x y z = n)) B) B) B

/-- `#{(x, y) ∈ [1, B]² : Q(x, y) = n}` -/
def cntP2 (Q : Int → Int → Int) (n : Int) (B : Nat) : Int :=
  sumP (fun x => sumP (fun y => ind (Q x y = n)) B) B

/-- `#{x ∈ [1, B] : Q(x) = n}` -/
def cntP1 (Q : Int → Int) (n : Int) (B : Nat) : Int := sumP (fun x => ind (Q x = n)) B

/-- The orbits of the sign changes: for `f` even in each coordinate, the sum over `[-B, B]³` is the value at 0,
plus twice the sums over the three half-axes, plus 4 times those over the three open quarter-planes, plus 8
times the sum over the open octant. -/
theorem sum3_even (f : Int → Int → Int → Int) (B : Nat) (hx : ∀ x y z, f (-x) y z = f x y z)
    (hy : ∀ x y z, f x (-y) z = f x y z) (hz : ∀ x y z, f x y (-z) = f x y z) :
    sumZ (fun x => sumZ (fun y => sumZ (fun z => f x y z) B) B) B =
      f 0 0 0 + 2 * (sumP (fun x => f x 0 0) B + sumP (fun y => f 0 y 0) B + sumP (fun z => f 0 0 z) B)
      + 4 * (sumP (fun x => sumP (fun y => f x y 0) B) B + sumP (fun x => sumP (fun z => f x 0 z) B) B
        + sumP (fun y => sumP (fun z => f 0 y z) B) B)
      + 8 * sumP (fun x => sumP (fun y => sumP (fun z => f x y z) B) B) B := by
  have e1 : (fun x => sumZ (fun y => sumZ (fun z => f x y z) B) B) =
      fun x => sumZ (fun y => f x y 0 + 2 * sumP (fun z => f x y z) B) B := by
    funext x; congr 1; funext y; exact sumZ_even (hz x y) B
  have e2 : (fun x => sumZ (fun y => f x y 0 + 2 * sumP (fun z => f x y z) B) B) =
      fun x => (f x 0 0 + 2 * sumP (fun z => f x 0 z) B) +
        2 * sumP (fun y => f x y 0 + 2 * sumP (fun z => f x y z) B) B := by
    funext x; exact sumZ_even (fun y => by simp only [hy]) B
  rw [e1, e2, sumZ_even (fun x => by simp only [hx]) B]
  simp only [sumP_add, sumP_mul]
  omega

/-- the same for a count `cnt3 Q n B`, with `Q` even in each coordinate -/
theorem cnt3_orbits (Q : Int → Int → Int → Int) (n : Int) (B : Nat) (hx : ∀ x y z, Q (-x) y z = Q x y z)
    (hy : ∀ x y z, Q x (-y) z = Q x y z) (hz : ∀ x y z, Q x y (-z) = Q x y z) :
    cnt3 Q n B = ind (Q 0 0 0 = n)
      + 2 * (cntP1 (fun x => Q x 0 0) n B + cntP1 (fun y => Q 0 y 0) n B + cntP1 (fun z => Q 0 0 z) n B)
      + 4 * (cntP2 (fun x y => Q x y 0) n B + cntP2 (fun x z => Q x 0 z) n B + cntP2 (fun y z => Q 0 y z) n B)
      + 8 * sumP (fun x => sumP (fun y => sumP (fun z => ind (Q x y z = n)) B) B) B := by
  unfold cnt3 cntP1 cntP2
  exact sum3_even (fun x y z => ind (Q x y z = n)) B (fun x y z => by simp only [hx])
    (fun x y z => by simp only [hy]) (fun x y z => by simp only [hz])

/-! ## One-point and empty counts -/

theorem cntP1_zero {Q : Int → Int} {n : Int} {B : Nat} (h : ∀ x, 1 ≤ x → Q x ≠ n) : cntP1 Q n B = 0 :=
  sumP_zero fun x h1 _ => by simp [ind, h x h1]

theorem cntP2_zero {Q : Int → Int → Int} {n : Int} {B : Nat} (h : ∀ x y, 1 ≤ x → 1 ≤ y → Q x y ≠ n) :
    cntP2 Q n B = 0 :=
  sumP_zero fun x h1 _ => sumP_zero fun y h2 _ => by simp [ind, h x y h1 h2]

theorem cntP2_one {Q : Int → Int → Int} {n : Int} {B : Nat} (x₀ y₀ : Int) (hx₀ : 1 ≤ x₀) (hx₁ : x₀ ≤ B)
    (hy₀ : 1 ≤ y₀) (hy₁ : y₀ ≤ B) (h : ∀ x y, 1 ≤ x → 1 ≤ y → (Q x y = n ↔ x = x₀ ∧ y = y₀)) :
    cntP2 Q n B = 1 := by
  unfold cntP2
  refine sumP_single x₀ 1 hx₀ hx₁ fun x h1 _ => ?_
  by_cases hx : x = x₀
  · simp only [hx, ↓reduceIte]
    rw [hx] at h1
    exact sumP_single y₀ 1 hy₀ hy₁ fun y h2 _ => by
      by_cases hy : y = y₀
      · subst hy; simp [ind, (h x₀ y h1 h2).2 ⟨rfl, rfl⟩]
      · simp [ind, h x₀ y h1 h2, hy]
  · simp only [hx, ↓reduceIte]
    exact sumP_zero fun y h2 _ => by simp [ind, h x y h1 h2, hx]

/-! ## Squares mod 2, 3 and 4 -/

theorem sq_mod2 (x : Int) : (x * x) % 2 = x % 2 := by
  rw [Int.mul_emod]
  rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h | h <;> rw [h] <;> decide

theorem sq_mod3 (x : Int) : (x * x) % 3 = if x % 3 = 0 then 0 else 1 := by
  rw [Int.mul_emod]
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h | h | h <;> rw [h] <;> decide

theorem sq_mod4 (x : Int) : (x * x) % 4 = if x % 2 = 0 then 0 else 1 := by
  have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rw [Int.mul_emod]
  rcases this with h | h | h | h <;> rw [h] <;> simp <;> omega

/-- `|x| ≤ x²`, so a solution of `x² + ... = n` has `|x| ≤ n` -/
theorem natAbs_le_sq (x : Int) : (x.natAbs : Int) ≤ x * x := by
  have h := Nat.le_mul_self x.natAbs
  have e : ((x.natAbs * x.natAbs : Nat) : Int) = x * x := Int.natAbs_mul_self
  omega

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by rw [← Int.natAbs_mul_self]; exact Int.natCast_nonneg _

/-! ## The setting -/

/-- `p = a² + b²` with `a` odd, `b` even and `a, b > 0`, and this is the only such representation -/
structure TwoSquares (p a b : Int) : Prop where
  eq : p = a * a + b * b
  a_pos : 0 < a
  b_pos : 0 < b
  a_odd : a % 2 = 1
  b_even : b % 2 = 0
  unique : ∀ x y : Int, 0 < x → 0 < y → x % 2 = 1 → y % 2 = 0 → x * x + y * y = p → x = a ∧ y = b

/-- `J = #{p = x² + 4y² + 9z²}` and `K = #{p = x² + 9y² + 16z²}`, over `[-p, p]³`, which holds every solution -/
def J (p : Nat) : Int := cnt3 (fun x y z => x * x + 4 * (y * y) + 9 * (z * z)) p p
def K (p : Nat) : Int := cnt3 (fun x y z => x * x + 9 * (y * y) + 16 * (z * z)) p p

/-- every solution lies in the box `[-p, p]³`, so `J` and `K` count all of them -/
theorem J_box {p : Nat} {x y z : Int} (h : x * x + 4 * (y * y) + 9 * (z * z) = p) :
    x.natAbs ≤ p ∧ y.natAbs ≤ p ∧ z.natAbs ≤ p := by
  have := natAbs_le_sq x; have := natAbs_le_sq y; have := natAbs_le_sq z
  have := sq_nonneg x; have := sq_nonneg y; have := sq_nonneg z
  omega

theorem K_box {p : Nat} {x y z : Int} (h : x * x + 9 * (y * y) + 16 * (z * z) = p) :
    x.natAbs ≤ p ∧ y.natAbs ≤ p ∧ z.natAbs ≤ p := by
  have := natAbs_le_sq x; have := natAbs_le_sq y; have := natAbs_le_sq z
  have := sq_nonneg x; have := sq_nonneg y; have := sq_nonneg z
  omega

section counts

variable {p : Nat} {a b : Int} (T : TwoSquares p a b) (h3 : (p : Int) % 3 = 1) (hsq : ∀ x : Int, x * x ≠ p)
include T

theorem TwoSquares.a_le : a ≤ p := by
  have := natAbs_le_sq a; have := sq_nonneg b; have := T.eq; have := T.a_pos; omega

theorem TwoSquares.b_le : b ≤ p := by
  have := natAbs_le_sq b; have := sq_nonneg a; have := T.eq; have := T.b_pos; omega

theorem TwoSquares.p_odd : (p : Int) % 2 = 1 := by
  have h1 := sq_mod2 a; have h2 := sq_mod4 b; have := T.eq; have := T.a_odd; have := T.b_even
  simp only [T.b_even, ↓reduceIte] at h2; omega

include h3 in
/-- exactly one of `a, b` is divisible by 3 -/
theorem TwoSquares.three : (a % 3 = 0 ∧ b % 3 ≠ 0) ∨ (a % 3 ≠ 0 ∧ b % 3 = 0) := by
  have ha := sq_mod3 a; have hb := sq_mod3 b; have := T.eq
  by_cases h1 : a % 3 = 0 <;> by_cases h2 : b % 3 = 0 <;> simp only [h1, h2, ↓reduceIte] at ha hb <;>
    omega

/-- a representation `x² + y² = p` with `x, y > 0` is `(a, b)` or `(b, a)` -/
theorem TwoSquares.cases {x y : Int} (hx : 0 < x) (hy : 0 < y) (h : x * x + y * y = p) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have hp := T.p_odd
  have e1 := sq_mod2 x; have e2 := sq_mod2 y
  rcases (by omega : x % 2 = 1 ∧ y % 2 = 0 ∨ x % 2 = 0 ∧ y % 2 = 1) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (T.unique x y hx hy h1 h2 h)
  · have := T.unique y x hy hx h2 h1 (by omega)
    exact Or.inr ⟨this.2, this.1⟩

/-- `x² + (2y)² = p` forces `x = a`, `2y = b` -/
theorem TwoSquares.even_second {x y : Int} (hx : 0 < x) (hy : 0 < y) (h : x * x + (2 * y) * (2 * y) = p) :
    x = a ∧ 2 * y = b := by
  rcases T.cases hx (by omega) h with h | h
  · exact h
  · have := T.a_odd; omega

include h3 in
/-- `N_y` of `J` and `N_z` of `K`: `x² + 9z² = p` has exactly one solution with `x, z > 0` -/
theorem TwoSquares.count_1_9 (B : Nat) (hB : p ≤ B) :
    cntP2 (fun x z => x * x + 9 * (z * z)) p B = 1 := by
  have ha := T.a_le; have hb := T.b_le; have hap := T.a_pos; have hbp := T.b_pos
  rcases T.three h3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine cntP2_one b (a / 3) (by omega) (by omega) (by omega) (by omega) fun x z hx hz => ⟨fun h => ?_, ?_⟩
    · have h' : x * x + (3 * z) * (3 * z) = p := by rw [← h]; grind
      rcases T.cases hx (by omega) h' with h' | h' <;> omega
    · rintro ⟨rfl, rfl⟩
      have e : a = 3 * (a / 3) := by omega
      have := T.eq; rw [e] at this ⊢; grind
  · refine cntP2_one a (b / 3) (by omega) (by omega) (by omega) (by omega) fun x z hx hz => ⟨fun h => ?_, ?_⟩
    · have h' : x * x + (3 * z) * (3 * z) = p := by rw [← h]; grind
      rcases T.cases hx (by omega) h' with h' | h' <;> omega
    · rintro ⟨rfl, rfl⟩
      have e : b = 3 * (b / 3) := by omega
      have := T.eq; rw [e] at this ⊢; grind

theorem TwoSquares.count_1_4 (B : Nat) (hB : p ≤ B) :
    cntP2 (fun x y => x * x + 4 * (y * y)) p B = 1 := by
  have ha := T.a_le; have hb := T.b_le; have hap := T.a_pos; have hbp := T.b_pos; have := T.b_even
  have := T.a_odd
  refine cntP2_one a (b / 2) (by omega) (by omega) (by omega) (by omega) fun x y hx hy => ⟨fun h => ?_, ?_⟩
  · have h' : x * x + (2 * y) * (2 * y) = p := by rw [← h]; grind
    have := T.even_second hx hy h'; omega
  · rintro ⟨rfl, rfl⟩
    have e : b = 2 * (b / 2) := by omega
    have := T.eq; rw [e] at this ⊢; grind

/-- `N_x` of `J`: `4y² + 9z² = p` has one solution with `y, z > 0` if `3 ∣ a`, and none otherwise -/
theorem TwoSquares.count_4_9 (B : Nat) (hB : p ≤ B) :
    cntP2 (fun y z => 4 * (y * y) + 9 * (z * z)) p B = if a % 3 = 0 then 1 else 0 := by
  have ha := T.a_le; have hb := T.b_le; have hap := T.a_pos; have hbp := T.b_pos; have := T.b_even
  have := T.a_odd
  have key : ∀ y z : Int, 0 < y → 0 < z → 4 * (y * y) + 9 * (z * z) = p → 3 * z = a ∧ 2 * y = b := by
    intro y z hy hz h
    have h' : (3 * z) * (3 * z) + (2 * y) * (2 * y) = p := by rw [← h]; grind
    rcases T.cases (x := 3 * z) (y := 2 * y) (by omega) (by omega) h' with h' | h' <;> omega
  by_cases h1 : a % 3 = 0
  · simp only [h1, ↓reduceIte]
    refine cntP2_one (b / 2) (a / 3) (by omega) (by omega) (by omega) (by omega) fun y z hy hz => ⟨fun h => ?_, ?_⟩
    · have := key y z hy hz h; omega
    · rintro ⟨rfl, rfl⟩
      have e : b = 2 * (b / 2) := by omega
      have e' : a = 3 * (a / 3) := by omega
      have := T.eq; rw [e, e'] at this; rw [this]; grind
  · simp only [h1, ↓reduceIte]
    exact cntP2_zero fun y z hy hz h => by have := key y z hy hz h; omega

/-- `N_y` of `K`: `x² + 16z² = p` has one solution with `x, z > 0` if `4 ∣ b`, and none otherwise -/
theorem TwoSquares.count_1_16 (B : Nat) (hB : p ≤ B) :
    cntP2 (fun x z => x * x + 16 * (z * z)) p B = if b % 4 = 0 then 1 else 0 := by
  have ha := T.a_le; have hb := T.b_le; have hap := T.a_pos; have hbp := T.b_pos
  have key : ∀ x z : Int, 0 < x → 0 < z → x * x + 16 * (z * z) = p → x = a ∧ 4 * z = b := by
    intro x z hx hz h
    have h' : x * x + (2 * (2 * z)) * (2 * (2 * z)) = p := by rw [← h]; grind
    have := T.even_second (x := x) (y := 2 * z) hx (by omega) h'; omega
  by_cases h1 : b % 4 = 0
  · simp only [h1, ↓reduceIte]
    refine cntP2_one a (b / 4) (by omega) (by omega) (by omega) (by omega) fun x z hx hz => ⟨fun h => ?_, ?_⟩
    · have := key x z hx hz h; omega
    · rintro ⟨rfl, rfl⟩
      have e : b = 4 * (b / 4) := by omega
      have := T.eq; rw [e] at this; rw [this]; grind
  · simp only [h1, ↓reduceIte]
    exact cntP2_zero fun x z hx hz h => by have := key x z hx hz h; omega

/-- `N_x` of `K`: `9y² + 16z² = p` has one solution with `y, z > 0` if `3 ∣ a` and `4 ∣ b`, and none
otherwise -/
theorem TwoSquares.count_9_16 (B : Nat) (hB : p ≤ B) :
    cntP2 (fun y z => 9 * (y * y) + 16 * (z * z)) p B = if a % 3 = 0 ∧ b % 4 = 0 then 1 else 0 := by
  have ha := T.a_le; have hb := T.b_le; have hap := T.a_pos; have hbp := T.b_pos
  have key : ∀ y z : Int, 0 < y → 0 < z → 9 * (y * y) + 16 * (z * z) = p → 3 * y = a ∧ 4 * z = b := by
    intro y z hy hz h
    have h' : (3 * y) * (3 * y) + (2 * (2 * z)) * (2 * (2 * z)) = p := by rw [← h]; grind
    have := T.even_second (x := 3 * y) (y := 2 * z) (by omega) (by omega) h'; omega
  by_cases h1 : a % 3 = 0 ∧ b % 4 = 0
  · simp only [h1]
    refine cntP2_one (a / 3) (b / 4) (by omega) (by omega) (by omega) (by omega) fun y z hy hz => ⟨fun h => ?_, ?_⟩
    · have := key y z hy hz h; omega
    · rintro ⟨rfl, rfl⟩
      have e : b = 4 * (b / 4) := by omega
      have e' : a = 3 * (a / 3) := by omega
      have := T.eq; rw [e, e'] at this; rw [this]; grind
  · simp only [h1, ↓reduceIte]
    exact cntP2_zero fun y z hy hz h => by have := key y z hy hz h; omega

include h3 hsq in
/-- `J ≡ 4 [3 ∣ a] (mod 8)`: the orbits with a zero coordinate number `N_x + N_y + N_z = [3 ∣ a] + 1 + 1` -/
theorem TwoSquares.J_mod8 : J p % 8 = if a % 3 = 0 then 4 else 0 := by
  have hp := T.p_odd
  rw [J, cnt3_orbits _ _ _ (fun x y z => by simp only [Int.neg_mul_neg]) (fun x y z => by simp only [Int.neg_mul_neg])
    (fun x y z => by simp only [Int.neg_mul_neg])]
  simp only [Int.mul_zero, Int.add_zero, Int.zero_add]
  have e0 : ind ((0 : Int) = p) = 0 := by simp [ind]; omega
  have e1 : cntP1 (fun x => x * x) p p = 0 := cntP1_zero fun x _ => hsq x
  have e2 : cntP1 (fun y => 4 * (y * y)) p p = 0 := cntP1_zero fun y _ h => by omega
  have e3 : cntP1 (fun z => 9 * (z * z)) p p = 0 := cntP1_zero fun z _ h => by omega
  rw [e0, e1, e2, e3, T.count_1_4 p (Nat.le_refl _), T.count_1_9 h3 p (Nat.le_refl _),
    T.count_4_9 p (Nat.le_refl _)]
  by_cases h1 : a % 3 = 0 <;> simp only [h1, ↓reduceIte] <;> omega

include h3 hsq in
/-- `K ≡ 4 ([3 ∣ a] [4 ∣ b] + [4 ∣ b] + 1) ≡ 0 (mod 4)` -/
theorem TwoSquares.K_mod4 : K p % 4 = 0 := by
  have hp := T.p_odd
  rw [K, cnt3_orbits _ _ _ (fun x y z => by simp only [Int.neg_mul_neg]) (fun x y z => by simp only [Int.neg_mul_neg])
    (fun x y z => by simp only [Int.neg_mul_neg])]
  simp only [Int.mul_zero, Int.add_zero, Int.zero_add]
  have e0 : ind ((0 : Int) = p) = 0 := by simp [ind]; omega
  have e1 : cntP1 (fun x => x * x) p p = 0 := cntP1_zero fun x _ => hsq x
  have e2 : cntP1 (fun y => 9 * (y * y)) p p = 0 := cntP1_zero fun y _ h => by omega
  have e3 : cntP1 (fun z => 16 * (z * z)) p p = 0 := cntP1_zero fun z _ h => by omega
  rw [e0, e1, e2, e3, T.count_1_9 h3 p (Nat.le_refl _), T.count_1_16 p (Nat.le_refl _),
    T.count_9_16 p (Nat.le_refl _)]
  omega

include h3 hsq in
/-- **Step 3, the counts.** `J ≡ 4 [3 ∣ a] (mod 8)` and `K ≡ 0 (mod 4)`, so `(J - 2K)/4` is an integer and
`(J - 2K)/4 ≡ [3 ∣ a] (mod 2)`. -/
theorem TwoSquares.parity : (J p - 2 * K p) % 4 = 0 ∧
    ((J p - 2 * K p) / 4) % 2 = if a % 3 = 0 then 1 else 0 := by
  have hJ := T.J_mod8 h3 hsq; have hK := T.K_mod4 h3 hsq
  by_cases h1 : a % 3 = 0 <;> simp only [h1, ↓reduceIte] at hJ ⊢ <;> omega

end counts

end ThetaLaws.Ternary
