import ThetaLaws.Ternary.Orbit

/-!
# Dombrowsky's four ternary forms and `Θ(d)`

`Θ_s = (θ_{Q₄} - θ_{Q₇})/2` and `Θ_i = (θ_{Q₁₂} - θ_{Q₁₃})/2`, with the forms of `sqrt-7.md`. Each count
`r_Q(n)` is taken over `[-n, n]³`, which holds every solution as `Q(v) ≥ v_i²`. For `n ≤ 94` the
sums-of-squares bounds below shrink the box to a few hundred points, so the 16 values of `twists-45.md`,
Step 4, are recomputed here by `decide`.
-/

namespace ThetaLaws.Ternary

/-! ## The forms -/

def Q4 (x y z : Int) : Int := 28 * (x * x) + y * y + 14 * (z * z) + 14 * (x * z)
def Q7 (x y z : Int) : Int := 49 * (x * x) + 2 * (y * y) + 4 * (z * z) + 2 * (y * z)
def Q12 (x y z : Int) : Int :=
  12 * (x * x) + 3 * (y * y) + 12 * (z * z) + 2 * (x * y) + 10 * (x * z) + 2 * (y * z)
def Q13 (x y z : Int) : Int :=
  17 * (x * x) + 5 * (y * y) + 5 * (z * z) + 2 * (x * y) - 2 * (x * z) + 4 * (y * z)

/-- `r_Q(n) = #{v ∈ ℤ³ : Q(v) = n}`, over `[-n, n]³` -/
def rQ (Q : Int → Int → Int → Int) (n : Nat) : Int := cnt3 Q n n

/-- the count over the box `[-Bx, Bx] × [-By, By] × [-Bz, Bz]` -/
def cntBox (Q : Int → Int → Int → Int) (n : Int) (Bx By Bz : Nat) : Int :=
  sumZ (fun x => sumZ (fun y => sumZ (fun z => ind (Q x y z = n)) Bz) By) Bx

/-- if every solution lies in the smaller box, the counts over the two boxes agree -/
theorem cntBox_shrink {Q : Int → Int → Int → Int} {n : Int} {Bx By Bz Cx Cy Cz : Nat} (hx : Bx ≤ Cx) (hy : By ≤ Cy)
    (hz : Bz ≤ Cz) (h : ∀ x y z, Q x y z = n → x.natAbs ≤ Bx ∧ y.natAbs ≤ By ∧ z.natAbs ≤ Bz) :
    cntBox Q n Cx Cy Cz = cntBox Q n Bx By Bz := by
  unfold cntBox
  have inner : ∀ x y, sumZ (fun z => ind (Q x y z = n)) Cz = sumZ (fun z => ind (Q x y z = n)) Bz := fun x y =>
    sumZ_shrink hz fun z hz' => by
      simp only [ind]; split
      · rename_i e; have := (h x y z e).2.2; omega
      · rfl
  have mid : ∀ x, sumZ (fun y => sumZ (fun z => ind (Q x y z = n)) Cz) Cy =
      sumZ (fun y => sumZ (fun z => ind (Q x y z = n)) Bz) By := fun x => by
    rw [sumZ_congr' (fun y => inner x y)]
    exact sumZ_shrink hy fun y hy' => sumZ_zero fun z _ => by
      simp only [ind]; split
      · rename_i e; have := (h x y z e).2.1; omega
      · rfl
  rw [sumZ_congr' mid]
  exact sumZ_shrink hx fun x hx' => sumZ_zero fun y _ => sumZ_zero fun z _ => by
    simp only [ind]; split
    · rename_i e; have := (h x y z e).1; omega
    · rfl

/-- two boxes that both hold every solution give the same count -/
theorem cntBox_eq {Q : Int → Int → Int → Int} {n : Int} {Bx By Bz Cx Cy Cz : Nat}
    (hB : ∀ x y z, Q x y z = n → x.natAbs ≤ Bx ∧ y.natAbs ≤ By ∧ z.natAbs ≤ Bz)
    (hC : ∀ x y z, Q x y z = n → x.natAbs ≤ Cx ∧ y.natAbs ≤ Cy ∧ z.natAbs ≤ Cz) :
    cntBox Q n Cx Cy Cz = cntBox Q n Bx By Bz := by
  have hm : ∀ x y z, Q x y z = n → x.natAbs ≤ min Bx Cx ∧ y.natAbs ≤ min By Cy ∧ z.natAbs ≤ min Bz Cz :=
    fun x y z e => by have := hB x y z e; have := hC x y z e; omega
  rw [cntBox_shrink (Nat.min_le_right _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _) hm,
    cntBox_shrink (Nat.min_le_left _ _) (Nat.min_le_left _ _) (Nat.min_le_left _ _) hm]

/-- `c x² ≤ K n < c (B + 1)²` bounds `|x| ≤ B` -/
theorem natAbs_le_of_sq {x : Int} {c K n : Int} {B : Nat} (hc : 0 < c) (h1 : c * (x * x) ≤ K * n)
    (h2 : K * n < c * (((B : Int) + 1) * ((B : Int) + 1))) : x.natAbs ≤ B := by
  rcases Nat.lt_or_ge B x.natAbs with h | h
  · have m := Nat.mul_le_mul h h
    have e : ((x.natAbs * x.natAbs : Nat) : Int) = x * x := Int.natAbs_mul_self
    have e2 : (((B + 1) * (B + 1) : Nat) : Int) = ((B : Int) + 1) * ((B : Int) + 1) := by
      rw [Int.natCast_mul]; rfl
    have : ((B : Int) + 1) * ((B : Int) + 1) ≤ x * x := by rw [← e, ← e2]; exact Int.ofNat_le.2 m
    have := Int.mul_le_mul_of_nonneg_left this (Int.le_of_lt hc)
    omega
  · exact h

/-! ## Coordinate bounds: `K Q(v) - c K v_i² ` is a sum of squares -/

theorem Q4_sos (x y z : Int) :
    2 * Q4 x y z - 49 * (x * x) = 2 * (y * y) + 7 * ((x + 2 * z) * (x + 2 * z)) ∧
    4 * Q4 x y z - 4 * (y * y) = 7 * ((4 * x + z) * (4 * x + z)) + 49 * (z * z) ∧
    4 * Q4 x y z - 49 * (z * z) = 7 * ((4 * x + z) * (4 * x + z)) + 4 * (y * y) := by
  unfold Q4; refine ⟨?_, ?_, ?_⟩ <;> grind

theorem Q7_sos (x y z : Int) :
    2 * Q7 x y z - 98 * (x * x) = (2 * y + z) * (2 * y + z) + 7 * (z * z) ∧
    4 * Q7 x y z - 7 * (y * y) = 196 * (x * x) + (y + 4 * z) * (y + 4 * z) ∧
    2 * Q7 x y z - 7 * (z * z) = 98 * (x * x) + (2 * y + z) * (2 * y + z) := by
  unfold Q7; refine ⟨?_, ?_, ?_⟩ <;> grind

theorem Q12_sos (x y z : Int) :
    60 * Q12 x y z - 585 * (x * x) =
      20 * ((x + 3 * y + z) * (x + 3 * y + z)) + 28 * ((2 * x + 5 * z) * (2 * x + 5 * z)) + 3 * (x * x) ∧
    204 * Q12 x y z - 561 * (y * y) = 17 * ((12 * x + y + 5 * z) * (12 * x + y + 5 * z)) +
      7 * ((y + 17 * z) * (y + 17 * z)) + 27 * (y * y) ∧
    60 * Q12 x y z - 585 * (z * z) = 5 * ((12 * x + y + 5 * z) * (12 * x + y + 5 * z)) +
      7 * ((5 * y + z) * (5 * y + z)) + 3 * (z * z) := by
  unfold Q12; refine ⟨?_, ?_, ?_⟩ <;> grind

theorem Q13_sos (x y z : Int) :
    60 * Q13 x y z - 975 * (x * x) = 12 * ((x + 5 * y + 2 * z) * (x + 5 * y + 2 * z)) +
      28 * ((-x + 3 * z) * (-x + 3 * z)) + 5 * (x * x) ∧
    204 * Q13 x y z - 816 * (y * y) = 12 * ((17 * x + y - z) * (17 * x + y - z)) +
      7 * ((5 * y + 12 * z) * (5 * y + 12 * z)) + 17 * (y * y) ∧
    204 * Q13 x y z - 816 * (z * z) = 12 * ((17 * x + y - z) * (17 * x + y - z)) +
      7 * ((12 * y + 5 * z) * (12 * y + 5 * z)) + 17 * (z * z) := by
  unfold Q13; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- each coordinate has `v_i² ≤ Q(v)`, so `[-n, n]³` holds every solution of `Q(v) = n` -/
theorem box_all {Q : Int → Int → Int → Int} (hb : ∀ x y z, x * x ≤ Q x y z ∧ y * y ≤ Q x y z ∧ z * z ≤ Q x y z)
    {n : Nat} {x y z : Int} (h : Q x y z = n) : x.natAbs ≤ n ∧ y.natAbs ≤ n ∧ z.natAbs ≤ n := by
  have := hb x y z; have := natAbs_le_sq x; have := natAbs_le_sq y; have := natAbs_le_sq z; omega

theorem Q4_ge (x y z : Int) : x * x ≤ Q4 x y z ∧ y * y ≤ Q4 x y z ∧ z * z ≤ Q4 x y z := by
  have := Q4_sos x y z; have := sq_nonneg x; have := sq_nonneg y; have := sq_nonneg z
  have := sq_nonneg (x + 2 * z); have := sq_nonneg (4 * x + z); omega

theorem Q7_ge (x y z : Int) : x * x ≤ Q7 x y z ∧ y * y ≤ Q7 x y z ∧ z * z ≤ Q7 x y z := by
  have := Q7_sos x y z; have := sq_nonneg x; have := sq_nonneg y; have := sq_nonneg z
  have := sq_nonneg (2 * y + z); have := sq_nonneg (y + 4 * z); omega

theorem Q12_ge (x y z : Int) : x * x ≤ Q12 x y z ∧ y * y ≤ Q12 x y z ∧ z * z ≤ Q12 x y z := by
  have := Q12_sos x y z; have := sq_nonneg x; have := sq_nonneg y; have := sq_nonneg z
  have := sq_nonneg (x + 3 * y + z); have := sq_nonneg (2 * x + 5 * z); have := sq_nonneg (12 * x + y + 5 * z)
  have := sq_nonneg (y + 17 * z); have := sq_nonneg (5 * y + z); omega

theorem Q13_ge (x y z : Int) : x * x ≤ Q13 x y z ∧ y * y ≤ Q13 x y z ∧ z * z ≤ Q13 x y z := by
  have := Q13_sos x y z; have := sq_nonneg x; have := sq_nonneg y; have := sq_nonneg z
  have := sq_nonneg (x + 5 * y + 2 * z); have := sq_nonneg (-x + 3 * z); have := sq_nonneg (17 * x + y - z)
  have := sq_nonneg (5 * y + 12 * z); have := sq_nonneg (12 * y + 5 * z); omega

/-! ## The small boxes for `n ≤ 94` -/

theorem rQ4_box {n : Nat} (hn : n ≤ 94) : rQ Q4 n = cntBox Q4 n 1 9 2 := by
  apply cntBox_eq _ (fun x y z h => box_all Q4_ge h)
  intro x y z h
  obtain ⟨s1, s2, s3⟩ := Q4_sos x y z
  have := sq_nonneg y; have := sq_nonneg z; have := sq_nonneg (x + 2 * z); have := sq_nonneg (4 * x + z)
  refine ⟨natAbs_le_of_sq (c := 49) (K := 2) (n := n) (by decide) (by omega) (by push_cast; omega),
    natAbs_le_of_sq (c := 4) (K := 4) (n := n) (by decide) (by omega) (by push_cast; omega),
    natAbs_le_of_sq (c := 49) (K := 4) (n := n) (by decide) (by omega) (by push_cast; omega)⟩

theorem rQ7_box {n : Nat} (hn : n ≤ 94) : rQ Q7 n = cntBox Q7 n 1 7 5 := by
  apply cntBox_eq _ (fun x y z h => box_all Q7_ge h)
  intro x y z h
  obtain ⟨s1, s2, s3⟩ := Q7_sos x y z
  have := sq_nonneg x; have := sq_nonneg z; have := sq_nonneg (2 * y + z); have := sq_nonneg (y + 4 * z)
  refine ⟨natAbs_le_of_sq (c := 98) (K := 2) (n := n) (by decide) (by omega) (by push_cast; omega),
    natAbs_le_of_sq (c := 7) (K := 4) (n := n) (by decide) (by omega) (by push_cast; omega),
    natAbs_le_of_sq (c := 7) (K := 2) (n := n) (by decide) (by omega) (by push_cast; omega)⟩

theorem rQ12_box {n : Nat} (hn : n ≤ 94) : rQ Q12 n = cntBox Q12 n 3 5 3 := by
  apply cntBox_eq _ (fun x y z h => box_all Q12_ge h)
  intro x y z h
  obtain ⟨s1, s2, s3⟩ := Q12_sos x y z
  have := sq_nonneg x; have := sq_nonneg y; have := sq_nonneg z
  have := sq_nonneg (x + 3 * y + z); have := sq_nonneg (2 * x + 5 * z); have := sq_nonneg (12 * x + y + 5 * z)
  have := sq_nonneg (y + 17 * z); have := sq_nonneg (5 * y + z)
  refine ⟨natAbs_le_of_sq (c := 585) (K := 60) (n := n) (by decide) (by omega) (by push_cast; omega),
    natAbs_le_of_sq (c := 561) (K := 204) (n := n) (by decide) (by omega) (by push_cast; omega),
    natAbs_le_of_sq (c := 585) (K := 60) (n := n) (by decide) (by omega) (by push_cast; omega)⟩

theorem rQ13_box {n : Nat} (hn : n ≤ 94) : rQ Q13 n = cntBox Q13 n 2 4 4 := by
  apply cntBox_eq _ (fun x y z h => box_all Q13_ge h)
  intro x y z h
  obtain ⟨s1, s2, s3⟩ := Q13_sos x y z
  have := sq_nonneg x; have := sq_nonneg y; have := sq_nonneg z
  have := sq_nonneg (x + 5 * y + 2 * z); have := sq_nonneg (-x + 3 * z); have := sq_nonneg (17 * x + y - z)
  have := sq_nonneg (5 * y + 12 * z); have := sq_nonneg (12 * y + 5 * z)
  refine ⟨natAbs_le_of_sq (c := 975) (K := 60) (n := n) (by decide) (by omega) (by push_cast; omega),
    natAbs_le_of_sq (c := 816) (K := 204) (n := n) (by decide) (by omega) (by push_cast; omega),
    natAbs_le_of_sq (c := 816) (K := 204) (n := n) (by decide) (by omega) (by push_cast; omega)⟩

/-! ## `r_Q(n)` is even, and `Θ(d)` -/

/-- `v ↦ -v` pairs the solutions of `Q(v) = n ≠ Q(0)`, so their number is even -/
theorem cnt3_even {Q : Int → Int → Int → Int} {n : Int} (hQ : ∀ x y z, Q (-x) (-y) (-z) = Q x y z)
    (h0 : Q 0 0 0 ≠ n) (B : Nat) : cnt3 Q n B % 2 = 0 := by
  have G : ∀ x y, sumZ (fun z => ind (Q (-x) (-y) z = n)) B = sumZ (fun z => ind (Q x y z = n)) B := fun x y => by
    rw [← sumZ_neg]; simp only [hQ]
  have F : ∀ x, sumZ (fun y => sumZ (fun z => ind (Q (-x) y z = n)) B) B =
      sumZ (fun y => sumZ (fun z => ind (Q x y z = n)) B) B := fun x => by
    rw [← sumZ_neg]; simp only [G]
  unfold cnt3
  rw [sumZ_even F]
  have G0 : ∀ y, sumZ (fun z => ind (Q 0 (-y) z = n)) B = sumZ (fun z => ind (Q 0 y z = n)) B := fun y => by
    have := G 0 y; simp only [Int.neg_zero] at this; exact this
  rw [sumZ_even G0]
  have H0 : ∀ z, ind (Q 0 0 (-z) = n) = ind (Q 0 0 z = n) := fun z => by
    have := hQ 0 0 z; simp only [Int.neg_zero] at this; rw [this]
  rw [sumZ_even H0]
  have : ind (Q 0 0 0 = n) = 0 := by simp [ind, h0]
  omega

theorem Q4_neg (x y z : Int) : Q4 (-x) (-y) (-z) = Q4 x y z := by unfold Q4; simp only [Int.neg_mul_neg]
theorem Q7_neg (x y z : Int) : Q7 (-x) (-y) (-z) = Q7 x y z := by unfold Q7; simp only [Int.neg_mul_neg]
theorem Q12_neg (x y z : Int) : Q12 (-x) (-y) (-z) = Q12 x y z := by unfold Q12; simp only [Int.neg_mul_neg]
theorem Q13_neg (x y z : Int) : Q13 (-x) (-y) (-z) = Q13 x y z := by unfold Q13; simp only [Int.neg_mul_neg]

/-- the coefficient of `q^n` in `Θ_s = (θ_{Q₄} - θ_{Q₇})/2` -/
def thetaS (n : Nat) : Int := (rQ Q4 n - rQ Q7 n) / 2

/-- the coefficient of `q^n` in `Θ_i = (θ_{Q₁₂} - θ_{Q₁₃})/2` -/
def thetaI (n : Nat) : Int := (rQ Q12 n - rQ Q13 n) / 2

theorem two_thetaS {n : Nat} (hn : 0 < n) : 2 * thetaS n = rQ Q4 n - rQ Q7 n := by
  have h1 := cnt3_even (n := n) Q4_neg (by unfold Q4; simp; omega) n
  have h2 := cnt3_even (n := n) Q7_neg (by unfold Q7; simp; omega) n
  unfold thetaS rQ; omega

theorem two_thetaI {n : Nat} (hn : 0 < n) : 2 * thetaI n = rQ Q12 n - rQ Q13 n := by
  have h1 := cnt3_even (n := n) Q12_neg (by unfold Q12; simp; omega) n
  have h2 := cnt3_even (n := n) Q13_neg (by unfold Q13; simp; omega) n
  unfold thetaI rQ; omega

/-- `(n/7)` -/
def leg7 (n : Nat) : Int :=
  if n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 then 1 else if n % 7 = 0 then 0 else -1

/-- `Θ(d)` of (45): from `Θ_s` at `(d/7) = 1` and from `Θ_i` otherwise -/
def Θ (d : Nat) : Int := if leg7 d = 1 then thetaS d else thetaI d

/-- `Θ_s` and `Θ_i` over the small boxes, for `n ≤ 94` -/
def thetaSbox (n : Nat) : Int := (cntBox Q4 n 1 9 2 - cntBox Q7 n 1 7 5) / 2
def thetaIbox (n : Nat) : Int := (cntBox Q12 n 3 5 3 - cntBox Q13 n 2 4 4) / 2
def Θbox (d : Nat) : Int := if leg7 d = 1 then thetaSbox d else thetaIbox d

theorem Θ_box {d : Nat} (hd : d ≤ 94) : Θ d = Θbox d := by
  unfold Θ Θbox thetaS thetaI thetaSbox thetaIbox
  rw [rQ4_box hd, rQ7_box hd, rQ12_box hd, rQ13_box hd]

end ThetaLaws.Ternary
