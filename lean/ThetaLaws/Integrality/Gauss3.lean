import ThetaLaws.Integrality.TheoremV

/-!
# A valued field for the models: `ℚ(i)` at the inert prime 3

`v₃` on `ℤ` and `ℚ`, then `ℚ(i)` with `v(x) = v₃(N x)`. As 3 is inert, `v₃(a² + b²) = 2 min(v₃ a, v₃ b)`, so `v` is a
discrete valuation with the ultrametric inequality, its ring `𝒪` and ideal `3𝒪` form an `Order`, and `ℚ(i)` holds
`μ₄` and `1/2`.
-/

namespace ThetaLaws.Integrality.Gauss3

open Lean.Grind ThetaLaws.Integrality ThetaLaws.Integrality.TheoremI ThetaLaws.Integrality.TheoremV

/-! ## The exponent of 3 -/

/-- the exponent of 3 in `n`, with `v3 0 = 0` -/
def v3 (n : Nat) : Nat := if h : 0 < n ∧ n % 3 = 0 then v3 (n / 3) + 1 else 0
termination_by n
decreasing_by omega

theorem v3_spec (n : Nat) (hn : 0 < n) : ∃ u, n = 3 ^ v3 n * u ∧ u % 3 ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n % 3 = 0
    · obtain ⟨u, hu, hu3⟩ := ih (n / 3) (by omega) (by omega)
      refine ⟨u, ?_, hu3⟩
      rw [v3, dite_eq_left ⟨hn, h⟩, Nat.pow_succ]
      calc n = 3 * (n / 3) := by omega
        _ = 3 * (3 ^ v3 (n / 3) * u) := by rw [← hu]
        _ = 3 ^ v3 (n / 3) * 3 * u := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]
    · refine ⟨n, ?_, h⟩
      rw [v3, dite_eq_right (fun h' => h h'.2), Nat.pow_zero, Nat.one_mul]

theorem mod3_mul {u w : Nat} (hu : u % 3 ≠ 0) (hw : w % 3 ≠ 0) : u * w % 3 ≠ 0 := by
  rw [Nat.mul_mod]
  have h1 : u % 3 = 1 ∨ u % 3 = 2 := by omega
  have h2 : w % 3 = 1 ∨ w % 3 = 2 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

theorem v3_unique (k u : Nat) (hu : u % 3 ≠ 0) : v3 (3 ^ k * u) = k := by
  induction k with
  | zero => rw [Nat.pow_zero, Nat.one_mul, v3, dite_eq_right (fun h => hu h.2)]
  | succ k ih =>
    have e : 3 ^ (k + 1) * u = 3 * (3 ^ k * u) := by rw [Nat.pow_succ, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc]
    have hpos : 0 < 3 ^ (k + 1) * u := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    rw [v3, dite_eq_left ⟨hpos, by rw [e]; simp⟩, e, Nat.mul_div_cancel_left _ (by decide), ih]

theorem v3_one : v3 1 = 0 := by simpa using v3_unique 0 1 (by decide)

theorem v3_mul {a b : Nat} (ha : 0 < a) (hb : 0 < b) : v3 (a * b) = v3 a + v3 b := by
  obtain ⟨u, hu, hu3⟩ := v3_spec a ha
  obtain ⟨w, hw, hw3⟩ := v3_spec b hb
  generalize v3 a = i at hu ⊢
  generalize v3 b = j at hw ⊢
  subst hu; subst hw
  rw [show 3 ^ i * u * (3 ^ j * w) = 3 ^ (i + j) * (u * w) by rw [Nat.pow_add]; ac_rfl]
  exact v3_unique _ _ (mod3_mul hu3 hw3)

theorem pow_dvd_iff {n k : Nat} (hn : 0 < n) : 3 ^ k ∣ n ↔ k ≤ v3 n := by
  obtain ⟨u, hu, hu3⟩ := v3_spec n hn
  generalize v3 n = i at hu ⊢
  subst hu
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro hik
    have h1 : 3 ^ i * 3 ∣ 3 ^ i * u := by rw [← Nat.pow_succ]; exact Nat.dvd_trans (Nat.pow_dvd_pow 3 hik) h
    have := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)) h1
    omega
  · intro h
    exact Nat.dvd_trans (Nat.pow_dvd_pow 3 h) (Nat.dvd_mul_right _ _)

/-! ## On `ℤ` -/

/-- `v₃` on `ℤ`, with `vZ 0 = 0` -/
def vZ (x : Int) : Nat := v3 x.natAbs

theorem vZ_nat (n : Nat) : vZ (n : Int) = v3 n := by simp [vZ]

theorem vZ_mul {x y : Int} (hx : x ≠ 0) (hy : y ≠ 0) : vZ (x * y) = vZ x + vZ y := by
  simp only [vZ, Int.natAbs_mul]; exact v3_mul (by omega) (by omega)

theorem vZ_pow3 (k : Nat) : vZ ((3 : Int) ^ k) = k := by
  simp only [vZ, Int.natAbs_pow]; simpa using v3_unique k 1 (by decide)

theorem pow_dvd_iff_int {x : Int} {k : Nat} (hx : x ≠ 0) : (3 : Int) ^ k ∣ x ↔ k ≤ vZ x := by
  rw [show (3 : Int) ^ k = ((3 ^ k : Nat) : Int) by rw [Int.natCast_pow]; rfl, Int.ofNat_dvd_left]
  exact pow_dvd_iff (by omega)

theorem sq_mod3 {A B : Int} (h : ¬ (3 ∣ A ∧ 3 ∣ B)) : (A * A + B * B) % 3 ≠ 0 := by
  have hA : A % 3 = 0 ∨ A % 3 = 1 ∨ A % 3 = 2 := by omega
  have hB : B % 3 = 0 ∨ B % 3 = 1 ∨ B % 3 = 2 := by omega
  rw [Int.add_emod, Int.mul_emod A A, Int.mul_emod B B]
  rcases hA with hA | hA | hA <;> rcases hB with hB | hB | hB <;> simp [hA, hB] <;> omega

/-- **3 is inert in `ℤ[i]`**: with `3^k` the exact power dividing both `A` and `B`, `v₃(A² + B²) = 2k` -/
theorem inert_int {A B : Int} {k : Nat} (hA : (3 : Int) ^ k ∣ A) (hB : (3 : Int) ^ k ∣ B)
    (h : ¬ ((3 : Int) ^ (k + 1) ∣ A ∧ (3 : Int) ^ (k + 1) ∣ B)) : A * A + B * B ≠ 0 ∧ vZ (A * A + B * B) = 2 * k := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  have h3 : ¬ (3 ∣ a ∧ 3 ∣ b) := by
    rintro ⟨⟨c, rfl⟩, ⟨d, rfl⟩⟩
    exact h ⟨⟨c, by rw [Int.pow_succ, Int.mul_assoc]⟩, ⟨d, by rw [Int.pow_succ, Int.mul_assoc]⟩⟩
  have hm := sq_mod3 h3
  have hne : a * a + b * b ≠ 0 := fun h0 => hm (by rw [h0]; rfl)
  have hp : (3 : Int) ^ k ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))
  have hpp : (3 : Int) ^ k * 3 ^ k ≠ 0 := Int.mul_ne_zero hp hp
  have e : 3 ^ k * a * (3 ^ k * a) + 3 ^ k * b * (3 ^ k * b) = (3 : Int) ^ k * 3 ^ k * (a * a + b * b) := by grind
  rw [e]
  refine ⟨Int.mul_ne_zero hpp hne, ?_⟩
  rw [vZ_mul hpp hne, vZ_mul hp hp, vZ_pow3]
  have : vZ (a * a + b * b) = 0 := by
    simp only [vZ]; simpa using v3_unique 0 (a * a + b * b).natAbs (by omega)
  omega

/-! ## On `ℚ` -/

/-- `v₃` on `ℚ`, with `vQ 0 = 0` -/
def vQ (q : Rat) : Int := (vZ q.num : Int) - (v3 q.den : Int)

theorem cross (n : Int) {d : Nat} (hd : d ≠ 0) : (mkRat n d).num * d = n * (mkRat n d).den :=
  (Rat.mkRat_eq_iff (Rat.den_nz _) hd).mp (Rat.mkRat_self _)

theorem vQ_mk {n : Int} {d : Nat} (hn : n ≠ 0) (hd : d ≠ 0) : vQ (mkRat n d) = vZ n - v3 d := by
  have e := cross n hd
  have h1 : (mkRat n d).num ≠ 0 := by rw [Ne, Rat.num_eq_zero, Rat.mkRat_eq_zero hd]; exact hn
  have h2 := Rat.den_nz (mkRat n d)
  have := congrArg vZ e
  rw [vZ_mul h1 (by omega), vZ_mul hn (by omega), vZ_nat, vZ_nat] at this
  unfold vQ; omega

theorem num_ne {a : Rat} (ha : a ≠ 0) : a.num ≠ 0 := by rwa [Ne, Rat.num_eq_zero]

theorem vQ_mul {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : vQ (a * b) = vQ a + vQ b := by
  rw [Rat.mul_def', vQ_mk (Int.mul_ne_zero (num_ne ha) (num_ne hb)) (Nat.mul_ne_zero a.den_nz b.den_nz),
    vZ_mul (num_ne ha) (num_ne hb), v3_mul (Nat.pos_of_ne_zero a.den_nz) (Nat.pos_of_ne_zero b.den_nz)]
  unfold vQ; omega

theorem vQ_intCast (z : Int) : vQ (z : Rat) = vZ z := by
  simp [vQ, Rat.num_intCast, Rat.den_intCast, v3_one]

theorem vQ_one : vQ 1 = 0 := by simpa [vZ, v3_one] using vQ_intCast 1

theorem vQ_neg (a : Rat) : vQ (-a) = vQ a := by simp [vQ, Rat.neg_num, Rat.neg_den, vZ]

/-- `a = 0` or `v₃(a) ≥ k` -/
def GeQ (a : Rat) (k : Int) : Prop := a = 0 ∨ k ≤ vQ a

/-- the ultrametric inequality on `ℚ` -/
theorem geQ_add {a b : Rat} {k : Int} (ha : GeQ a k) (hb : GeQ b k) : GeQ (a + b) k := by
  by_cases ha0 : a = 0
  · subst ha0; rw [Rat.zero_add]; exact hb
  by_cases hb0 : b = 0
  · subst hb0; rw [Rat.add_zero]; exact ha
  by_cases hab : a + b = 0
  · exact Or.inl hab
  right
  have ha' := ha.resolve_left ha0
  have hb' := hb.resolve_left hb0
  have hna := num_ne ha0
  have hnb := num_ne hb0
  have hda := a.den_nz
  have hdb := b.den_nz
  rw [Rat.add_def'] at hab ⊢
  have hS : a.num * b.den + b.num * a.den ≠ 0 := fun h => hab (by rw [h, Rat.zero_mkRat])
  rw [vQ_mk hS (Nat.mul_ne_zero hda hdb), v3_mul (Nat.pos_of_ne_zero hda) (Nat.pos_of_ne_zero hdb)]
  unfold vQ at ha' hb'
  by_cases hK : k + v3 a.den + v3 b.den ≤ 0
  · omega
  · obtain ⟨K, hK⟩ : ∃ K : Nat, (K : Int) = k + v3 a.den + v3 b.den := ⟨(k + v3 a.den + v3 b.den).toNat, by omega⟩
    have h1 : (3 : Int) ^ K ∣ a.num * b.den :=
      (pow_dvd_iff_int (Int.mul_ne_zero hna (by omega))).mpr (by rw [vZ_mul hna (by omega), vZ_nat]; omega)
    have h2 : (3 : Int) ^ K ∣ b.num * a.den :=
      (pow_dvd_iff_int (Int.mul_ne_zero hnb (by omega))).mpr (by rw [vZ_mul hnb (by omega), vZ_nat]; omega)
    have := (pow_dvd_iff_int hS).mp (Int.dvd_add h1 h2)
    omega

theorem common (a b : Rat) : ∃ A B : Int, ∃ D : Nat, D ≠ 0 ∧ a = mkRat A D ∧ b = mkRat B D := by
  refine ⟨a.num * b.den, b.num * a.den, a.den * b.den, Nat.mul_ne_zero a.den_nz b.den_nz, ?_, ?_⟩
  · conv => lhs; rw [← Rat.mkRat_self a]
    rw [Rat.mkRat_eq_iff a.den_nz (Nat.mul_ne_zero a.den_nz b.den_nz), Int.natCast_mul]; grind
  · conv => lhs; rw [← Rat.mkRat_self b]
    rw [Rat.mkRat_eq_iff b.den_nz (Nat.mul_ne_zero a.den_nz b.den_nz), Int.natCast_mul]; grind

theorem geQ_mk {A : Int} {D : Nat} (hD : D ≠ 0) (k : Int) : GeQ (mkRat A D) k ↔ A = 0 ∨ k ≤ vZ A - v3 D := by
  unfold GeQ
  by_cases hA : A = 0
  · subst hA; simp [Rat.zero_mkRat]
  · rw [Rat.mkRat_eq_zero hD, vQ_mk hA hD]

/-- **3 is inert in `ℚ(i)`**: `a² + b² ≠ 0` and `v₃(a² + b²) ≥ 2k ⟺ v₃(a), v₃(b) ≥ k`, with `v₃(a² + b²)` even -/
theorem inert_rat {a b : Rat} (hab : ¬ (a = 0 ∧ b = 0)) :
    a * a + b * b ≠ 0 ∧ (∃ j : Int, vQ (a * a + b * b) = 2 * j) ∧
      ∀ k : Int, (2 * k ≤ vQ (a * a + b * b) ↔ GeQ a k ∧ GeQ b k) := by
  obtain ⟨A, B, D, hD, rfl, rfl⟩ := common a b
  rw [Rat.mkRat_eq_zero hD, Rat.mkRat_eq_zero hD] at hab
  have hDD : D * D ≠ 0 := Nat.mul_ne_zero hD hD
  have hn : mkRat A D * mkRat A D + mkRat B D * mkRat B D = mkRat (A * A + B * B) (D * D) := by
    rw [Rat.mkRat_mul_mkRat, Rat.mkRat_mul_mkRat, Rat.mkRat_add_mkRat _ _ hDD hDD,
      Rat.mkRat_eq_iff (Nat.mul_ne_zero hDD hDD) hDD, Int.natCast_mul]
    grind
  rw [hn]
  -- the exact power of 3 dividing `A` and `B`
  obtain ⟨k0, hk0, h1, h2, h3⟩ : ∃ k0 : Nat, (k0 : Int) = (if A = 0 then (vZ B : Int) else if B = 0 then vZ A
      else min (vZ A : Int) (vZ B)) ∧ (3 : Int) ^ k0 ∣ A ∧ (3 : Int) ^ k0 ∣ B ∧
      ¬ ((3 : Int) ^ (k0 + 1) ∣ A ∧ (3 : Int) ^ (k0 + 1) ∣ B) := by
    by_cases hA : A = 0
    · have hB : B ≠ 0 := fun h => hab ⟨hA, h⟩
      refine ⟨vZ B, by simp [hA], by rw [hA]; exact Int.dvd_zero _, (pow_dvd_iff_int hB).mpr (Nat.le_refl _), ?_⟩
      rintro ⟨-, h⟩; have := (pow_dvd_iff_int hB).mp h; omega
    by_cases hB : B = 0
    · refine ⟨vZ A, by simp [hA, hB], (pow_dvd_iff_int hA).mpr (Nat.le_refl _), by rw [hB]; exact Int.dvd_zero _, ?_⟩
      rintro ⟨h, -⟩; have := (pow_dvd_iff_int hA).mp h; omega
    refine ⟨min (vZ A) (vZ B), by simp [hA, hB]; omega, (pow_dvd_iff_int hA).mpr (Nat.min_le_left _ _),
      (pow_dvd_iff_int hB).mpr (Nat.min_le_right _ _), ?_⟩
    rintro ⟨h, h'⟩
    have := (pow_dvd_iff_int hA).mp h; have := (pow_dvd_iff_int hB).mp h'; omega
  obtain ⟨hne, hv⟩ := inert_int h1 h2 h3
  have hD2 := v3_mul (Nat.pos_of_ne_zero hD) (Nat.pos_of_ne_zero hD)
  refine ⟨by rw [Ne, Rat.mkRat_eq_zero hDD]; exact hne, ⟨(k0 : Int) - v3 D, ?_⟩, fun k => ?_⟩
  · rw [vQ_mk hne hDD, hv, hD2]; omega
  · rw [vQ_mk hne hDD, hv, hD2, geQ_mk hD, geQ_mk hD]
    by_cases hA : A = 0 <;> by_cases hB : B = 0 <;> simp only [hA, hB, ↓reduceIte] at hk0 <;> omega

/-! ## `ℚ(i)` -/

/-- `ℚ(i)`, as pairs `re + im ⋅ i` -/
structure GI where
  re : Rat
  im : Rat

namespace GI

theorem ext' : ∀ {x y : GI}, x.re = y.re → x.im = y.im → x = y
  | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

instance : Add GI := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Mul GI := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : Neg GI := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub GI := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : NatCast GI := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast GI := ⟨fun n => ⟨n, 0⟩⟩
instance (n : Nat) : OfNat GI n := ⟨⟨n, 0⟩⟩

/-- `x^n` -/
def pow (x : GI) : Nat → GI
  | 0 => 1
  | n + 1 => pow x n * x

instance : HPow GI Nat GI := ⟨pow⟩
instance : SMul Nat GI := ⟨fun n x => (n : GI) * x⟩
instance : SMul Int GI := ⟨fun n x => (n : GI) * x⟩

@[simp] theorem re_add (x y : GI) : (x + y).re = x.re + y.re := rfl
@[simp] theorem im_add (x y : GI) : (x + y).im = x.im + y.im := rfl
@[simp] theorem re_mul (x y : GI) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem im_mul (x y : GI) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem re_neg (x : GI) : (-x).re = -x.re := rfl
@[simp] theorem im_neg (x : GI) : (-x).im = -x.im := rfl
@[simp] theorem re_sub (x y : GI) : (x - y).re = x.re - y.re := rfl
@[simp] theorem im_sub (x y : GI) : (x - y).im = x.im - y.im := rfl
@[simp] theorem re_natCast (n : Nat) : (n : GI).re = n := rfl
@[simp] theorem im_natCast (n : Nat) : (n : GI).im = 0 := rfl
@[simp] theorem re_intCast (n : Int) : (n : GI).re = n := rfl
@[simp] theorem im_intCast (n : Int) : (n : GI).im = 0 := rfl
@[simp] theorem re_ofNat (n : Nat) : (no_index (OfNat.ofNat n : GI)).re = (n : Rat) := rfl
@[simp] theorem im_ofNat (n : Nat) : (no_index (OfNat.ofNat n : GI)).im = 0 := rfl
@[simp] theorem re_zero : (0 : GI).re = 0 := rfl
@[simp] theorem im_zero : (0 : GI).im = 0 := rfl
@[simp] theorem re_one : (1 : GI).re = 1 := rfl
@[simp] theorem im_one : (1 : GI).im = 0 := rfl

theorem pow_zero' (x : GI) : x ^ 0 = 1 := rfl
theorem pow_succ' (x : GI) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl

instance : CommRing GI where
  add_zero a := ext' (by simp <;> grind) (by simp <;> grind)
  add_comm a b := ext' (by simp <;> grind) (by simp <;> grind)
  add_assoc a b c := ext' (by simp <;> grind) (by simp <;> grind)
  mul_assoc a b c := ext' (by simp <;> grind) (by simp <;> grind)
  mul_one a := ext' (by simp <;> grind) (by simp <;> grind)
  one_mul a := ext' (by simp <;> grind) (by simp <;> grind)
  left_distrib a b c := ext' (by simp <;> grind) (by simp <;> grind)
  right_distrib a b c := ext' (by simp <;> grind) (by simp <;> grind)
  zero_mul a := ext' (by simp <;> grind) (by simp <;> grind)
  mul_zero a := ext' (by simp <;> grind) (by simp <;> grind)
  pow_zero := pow_zero'
  pow_succ := pow_succ'
  ofNat_succ n := ext' (by simp <;> grind) (by simp <;> grind)
  ofNat_eq_natCast n := rfl
  nsmul_eq_natCast_mul n a := rfl
  neg_add_cancel a := ext' (by simp <;> grind) (by simp <;> grind)
  sub_eq_add_neg a b := ext' (by simp <;> grind) (by simp <;> grind)
  neg_zsmul i a := ext' (show ((-i : Int) : Rat) * a.re - 0 * a.im = -((i : Rat) * a.re - 0 * a.im) by grind)
    (show ((-i : Int) : Rat) * a.im + 0 * a.re = -((i : Rat) * a.im + 0 * a.re) by grind)
  zsmul_natCast_eq_nsmul n a := rfl
  intCast_ofNat n := ext' rfl rfl
  intCast_neg i := ext' (by simp <;> grind) (by simp <;> grind)
  mul_comm a b := ext' (by simp <;> grind) (by simp <;> grind)

theorem eq_zero_iff (x : GI) : x = 0 ↔ x.re = 0 ∧ x.im = 0 :=
  ⟨fun h => by subst h; simp, fun ⟨h1, h2⟩ => ext' (by simp [h1]) (by simp [h2])⟩

/-- `i` -/
def i : GI := ⟨0, 1⟩

/-- the norm `re² + im²` -/
def nrm (x : GI) : Rat := x.re * x.re + x.im * x.im

theorem nrm_mul (x y : GI) : nrm (x * y) = nrm x * nrm y := by simp [nrm]; grind

theorem nrm_ne_zero {x : GI} (hx : x ≠ 0) : nrm x ≠ 0 :=
  (inert_rat (fun h => hx ((eq_zero_iff x).mpr h))).1

/-- the inverse, `x̄ / N x` -/
def inv (x : GI) : GI := ⟨x.re / nrm x, -x.im / nrm x⟩

theorem mul_inv {x : GI} (hx : x ≠ 0) : x * inv x = 1 := by
  have h := nrm_ne_zero hx
  simp only [nrm] at h
  exact ext' (by simp [inv, nrm]; grind) (by simp [inv, nrm]; grind)

theorem domain (a b : GI) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  by_cases hb : b = 0
  · exact Or.inr hb
  have e := nrm_mul a b
  rw [h, show nrm 0 = 0 by simp only [nrm, re_zero, im_zero]; grind] at e
  rcases Rat.mul_eq_zero.mp e.symm with h1 | h1
  · exact absurd h1 (nrm_ne_zero ha)
  · exact absurd h1 (nrm_ne_zero hb)

end GI

open GI

/-- `v(x) = v₃(N x)`, so `v(3) = 2` -/
def vG (x : GI) : Int := vQ (nrm x)

/-- the valuation ring `𝒪` -/
def OG (x : GI) : Prop := x = 0 ∨ 0 ≤ vG x

/-- its ideal `3𝒪` -/
def IG (x : GI) : Prop := x = 0 ∨ 1 ≤ vG x

theorem vG_mul {x y : GI} (hx : x ≠ 0) (hy : y ≠ 0) : vG (x * y) = vG x + vG y := by
  simp only [vG, nrm_mul]; exact vQ_mul (nrm_ne_zero hx) (nrm_ne_zero hy)

theorem vG_neg (x : GI) : vG (-x) = vG x := by simp only [vG, nrm, re_neg, im_neg]; congr 1; grind

theorem vG_one : vG 1 = 0 := by
  simp only [vG, nrm, re_one, im_one]; rw [show (1 : Rat) * 1 + 0 * 0 = 1 by grind]; exact vQ_one

theorem ge_iff {x : GI} (hx : x ≠ 0) (k : Int) : 2 * k ≤ vG x ↔ GeQ x.re k ∧ GeQ x.im k :=
  (inert_rat (fun h => hx ((eq_zero_iff x).mpr h))).2.2 k

theorem vG_even {x : GI} (hx : x ≠ 0) : ∃ j, vG x = 2 * j :=
  (inert_rat (fun h => hx ((eq_zero_iff x).mpr h))).2.1

/-- **`v` is a discrete valuation with the ultrametric inequality** -/
theorem uval : UVal OG vG where
  zero := Or.inl rfl
  one_ne := fun h => by have := congrArg GI.re h; simp at this
  ne_zero_mul := fun hx hy h => by
    rcases GI.domain _ _ h with h | h
    · exact hx h
    · exact hy h
  mul := vG_mul
  mem := fun hx => ⟨fun h => h.resolve_left hx, Or.inr⟩
  ultra := by
    intro x y m hx hy
    by_cases hx0 : x = 0
    · subst hx0; rw [show (0 : GI) + y = y from ext' (by simp <;> grind) (by simp <;> grind)]; exact hy
    by_cases hy0 : y = 0
    · subst hy0; rw [show x + (0 : GI) = x from ext' (by simp <;> grind) (by simp <;> grind)]; exact hx
    by_cases hxy : x + y = 0
    · exact Or.inl hxy
    right
    have hx' := hx.resolve_left hx0
    have hy' := hy.resolve_left hy0
    obtain ⟨j1, hj1⟩ := vG_even hx0
    obtain ⟨j2, hj2⟩ := vG_even hy0
    obtain ⟨j3, hj3⟩ := vG_even hxy
    have ax := (ge_iff hx0 ((m + 1) / 2)).mp (by omega)
    have ay := (ge_iff hy0 ((m + 1) / 2)).mp (by omega)
    have := (ge_iff hxy ((m + 1) / 2)).mpr
      ⟨by rw [re_add]; exact geQ_add ax.1 ay.1, by rw [im_add]; exact geQ_add ax.2 ay.2⟩
    omega

theorem dval : DVal OG vG := uval.toDVal

theorem ge_add {x y : GI} {m : Int} (hx : Ge vG x m) (hy : Ge vG y m) : Ge vG (x + y) m := uval.ultra hx hy

/-- **`(𝒪, 3𝒪)` is an `Order`** -/
theorem order : Order OG IG where
  zero := Or.inl rfl
  one := Or.inr (by rw [vG_one]; decide)
  add := fun hx hy => ge_add hx hy
  neg := fun {x} hx => by
    rcases hx with h | h
    · exact Or.inl (by subst h; exact ext' (by simp <;> grind) (by simp <;> grind))
    · exact Or.inr (by rw [vG_neg]; exact h)
  mul := fun {x y} hx hy => by
    by_cases hx0 : x = 0
    · exact Or.inl (by subst hx0; exact ext' (by simp <;> grind) (by simp <;> grind))
    by_cases hy0 : y = 0
    · exact Or.inl (by subst hy0; exact ext' (by simp <;> grind) (by simp <;> grind))
    exact Or.inr (by rw [vG_mul hx0 hy0]; have := hx.resolve_left hx0; have := hy.resolve_left hy0; omega)
  le := fun {x} hx => hx.elim Or.inl (fun h => Or.inr (by omega))
  iadd := fun hx hy => ge_add hx hy
  imul := fun {a x} ha hx => by
    by_cases ha0 : a = 0
    · exact Or.inl (by subst ha0; exact ext' (by simp <;> grind) (by simp <;> grind))
    by_cases hx0 : x = 0
    · exact Or.inl (by subst hx0; exact ext' (by simp <;> grind) (by simp <;> grind))
    exact Or.inr (by rw [vG_mul ha0 hx0]; have := ha.resolve_left ha0; have := hx.resolve_left hx0; omega)
  unit := fun {z} hz => by
    by_cases hz0 : z = 0
    · exact ⟨1, Or.inr (by rw [vG_one]; decide), by subst hz0; exact ext' (by simp <;> grind) (by simp <;> grind)⟩
    have hz' := hz.resolve_left hz0
    have h1 : (1 : GI) + z ≠ 0 := by
      intro h
      have : z = -1 := ext' (by have := congrArg GI.re h; simp at this; grind)
        (by have := congrArg GI.im h; simp at this; grind)
      rw [this, vG_neg, vG_one] at hz'; omega
    have hge : Ge vG (1 + z) 0 := ge_add (Or.inr (by rw [vG_one]; decide)) (Or.inr (by omega))
    have hle : vG (1 + z) ≤ 0 := by
      apply Int.not_lt.mp
      intro hlt
      have := ge_add (x := 1 + z) (y := -z) (m := 1) (Or.inr hlt) (Or.inr (by rw [vG_neg]; exact hz'))
      rw [show (1 : GI) + z + -z = 1 from ext' (by simp; grind) (by simp <;> grind)] at this
      rcases this with h | h
      · exact absurd (congrArg GI.re h) (by simp <;> grind)
      · rw [vG_one] at h; omega
    refine ⟨inv (1 + z), Or.inr ?_, mul_inv h1⟩
    have hinv : inv (1 + z) ≠ 0 := fun h => by
      have := mul_inv h1; rw [h] at this
      exact absurd (congrArg GI.re this) (by simp <;> grind)
    have := vG_mul h1 hinv
    rw [mul_inv h1, vG_one] at this
    omega

end ThetaLaws.Integrality.Gauss3
