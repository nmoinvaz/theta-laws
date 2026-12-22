import ThetaLaws.Ternary.Inert190

/-!
# Law (190) at `d = 19`: `proofs/inert-190.md`, Step 5

`E = [0, 0, 1, -38, 90]`, of conductor 361 with CM by `ℚ(√-19)`. With `Λ(m) = √(19m) L(E^{(-m)}, 1)/Ω`, (190)
reads `Λ(m) = 4 g₊(m)²` where `(-m/19) = 1` and `Λ(m) = 2 g₋(m)²` where `(-m/19) = -1`, at every fundamental `-m`
with `19 ∤ m`. `g₊` combines the weighted counts `S_Q(3m)` of three forms and `g₋` of five, with the auxiliary prime
3. Waldspurger's corollary makes `Λ/g²` constant on each class of `ℚ₂^×/□ × ℚ₁₉^×/□`; here the counts are
recomputed at one `m` per class and the constants checked exactly. The values of `Λ` there, from PARI's modular
symbols, are data under `ModSym19`.
-/

namespace ThetaLaws.Ternary

/-! ## The weighted counts -/

/-- `(a/19)` -/
def l19 (a : Int) : Int :=
  let r := a % 19
  if r = 0 then 0 else if r = 1 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 9 ∨ r = 11 ∨ r = 16 ∨ r = 17 then 1 else -1

/-- `(a/3)` -/
def l3 (a : Int) : Int :=
  let r := a % 3
  if r = 0 then 0 else if r = 1 then 1 else -1

/-- a form of `inert-190.md` at `d = 19`: `Q`, its weight `(μ/19) ω`, its coefficient in `g±`, and the bounds
`cx x² ≤ kx n`, `cy y² ≤ ky n`, `cz z² ≤ kz n` at `Q(x, y, z) = n` -/
structure TForm where
  Q : Int → Int → Int → Int
  w : Int → Int → Int → Int
  c : Rat
  cx : Int
  kx : Int
  cy : Int
  ky : Int
  cz : Int
  kz : Int

def TForm.Bounds (f : TForm) : Prop :=
  ∀ x y z n : Int, f.Q x y z = n → f.cx * (x * x) ≤ f.kx * n ∧ f.cy * (y * y) ≤ f.ky * n ∧ f.cz * (z * z) ≤ f.kz * n

def TForm.Pos (f : TForm) : Prop := 0 < f.kx ∧ f.kx ≤ f.cx ∧ 0 < f.ky ∧ f.ky ≤ f.cy ∧ 0 < f.kz ∧ f.kz ≤ f.cz

/-- the box `[-bx, bx] × [-by, by] × [-bz, bz]` holds every solution of `Q = n` by the bounds -/
def TForm.Ok (f : TForm) (n : Nat) (b : Nat × Nat × Nat) : Prop :=
  f.kx * (n : Int) < f.cx * (((b.1 : Int) + 1) * ((b.1 : Int) + 1)) ∧
  f.ky * (n : Int) < f.cy * (((b.2.1 : Int) + 1) * ((b.2.1 : Int) + 1)) ∧
  f.kz * (n : Int) < f.cz * (((b.2.2 : Int) + 1) * ((b.2.2 : Int) + 1))

instance (f : TForm) (n : Nat) (b : Nat × Nat × Nat) : Decidable (f.Ok n b) := by unfold TForm.Ok; infer_instance
instance (f : TForm) : Decidable f.Pos := by unfold TForm.Pos; infer_instance

/-- `S_Q(n) = Σ w` over `Q = n`, over `[-n, n]³`, which holds every solution (`TForm.S_box`) -/
def TForm.S (f : TForm) (n : Nat) : Int := wBox f.Q f.w n n n n

theorem TForm.S_box {f : TForm} (hb : f.Bounds) (hp : f.Pos) {n : Nat} {b : Nat × Nat × Nat} (h : f.Ok n b) :
    f.S n = wBox f.Q f.w n b.1 b.2.1 b.2.2 := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  have hb' : ∀ x y z, f.Q x y z = n → x.natAbs ≤ b.1 ∧ y.natAbs ≤ b.2.1 ∧ z.natAbs ≤ b.2.2 := fun x y z e => by
    obtain ⟨b1, b2, b3⟩ := hb x y z n e
    exact ⟨abs_le (by omega) b1 hx, abs_le (by omega) b2 hy, abs_le (by omega) b3 hz⟩
  have hn : ∀ x y z, f.Q x y z = n → x.natAbs ≤ n ∧ y.natAbs ≤ n ∧ z.natAbs ≤ n := fun x y z e => by
    obtain ⟨b1, b2, b3⟩ := hb x y z n e
    have h0 : (0 : Int) ≤ n := Int.natCast_nonneg n
    have t1 := big_box p2 h0 b1 p1; have t2 := big_box p4 h0 b2 p3; have t3 := big_box p6 h0 b3 p5
    simp only [Int.toNat_natCast] at t1 t2 t3
    exact ⟨t1, t2, t3⟩
  unfold TForm.S
  have m1 : wBox f.Q f.w n n n n = wBox f.Q f.w n (min b.1 n) (min b.2.1 n) (min b.2.2 n) :=
    wBox_shrink (Nat.min_le_right _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _) fun x y z e => by
      have := hb' x y z e; have := hn x y z e; omega
  have m2 : wBox f.Q f.w n b.1 b.2.1 b.2.2 = wBox f.Q f.w n (min b.1 n) (min b.2.1 n) (min b.2.2 n) :=
    wBox_shrink (Nat.min_le_left _ _) (Nat.min_le_left _ _) (Nat.min_le_left _ _) fun x y z e => by
      have := hb' x y z e; have := hn x y z e; omega
  exact m1.trans m2.symm

/-- `Σ c S_Q(n)` over a list of forms -/
def gOf (fs : List TForm) (n : Nat) : Rat := (fs.map fun f => f.c * ((f.S n : Int) : Rat)).sum

/-- the same over boxes -/
def gBox (fs : List TForm) (bs : List (Nat × Nat × Nat)) (n : Nat) : Rat :=
  ((fs.zip bs).map fun p => p.1.c * ((wBox p.1.Q p.1.w n p.2.1 p.2.2.1 p.2.2.2 : Int) : Rat)).sum

def AllOk (fs : List TForm) (bs : List (Nat × Nat × Nat)) (n : Nat) : Prop :=
  fs.length = bs.length ∧ ∀ p ∈ fs.zip bs, p.1.Ok n p.2

instance (fs : List TForm) (bs : List (Nat × Nat × Nat)) (n : Nat) : Decidable (AllOk fs bs n) := by
  unfold AllOk; infer_instance

theorem gOf_box {fs : List TForm} (hf : ∀ f ∈ fs, f.Bounds ∧ f.Pos) {bs : List (Nat × Nat × Nat)} {n : Nat}
    (h : AllOk fs bs n) : gOf fs n = gBox fs bs n := by
  induction fs generalizing bs with
  | nil => simp [gOf, gBox]
  | cons f fs ih =>
    obtain ⟨hl, ho⟩ := h
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      have h1 := hf f (List.mem_cons_self ..)
      have e := TForm.S_box h1.1 h1.2 (ho (f, b) (List.mem_cons_self ..))
      have ih' := ih (fun g hg => hf g (List.mem_cons_of_mem _ hg))
        ⟨by simpa using hl, fun p hp => ho p (List.mem_cons_of_mem _ hp)⟩
      simp only [gOf, gBox, List.map_cons, List.sum_cons, List.zip_cons_cons] at ih' ⊢
      rw [e, ih']

/-! ## The forms -/

/-- `Q = x·Gx/2` with `G = [[18, -8, -6], [-8, 88, 28], [-6, 28, 154]]`, `μ = (18, 11, 13)` and `v = (1, 0, 0)` -/
def Q19a (x y z : Int) : Int := 9 * (x * x) + 44 * (y * y) + 77 * (z * z) - 8 * (x * y) - 6 * (x * z) + 28 * (y * z)
def w19a (x y z : Int) : Int :=
  l19 (18 * x + 11 * y + 13 * z) *
    (if (18 * x - 8 * y - 6 * z) % 3 ≠ 0 then l3 (18 * x - 8 * y - 6 * z) else if y % 3 = 0 ∧ z % 3 = 0 then l3 x else 0)

theorem Q19a_bounds {x y z n : Int} (h : Q19a x y z = n) :
    19314944 * (x * x) ≤ 2247168 * n ∧ 3950784 * (y * y) ≤ 98496 * n ∧ 3950784 * (z * z) ≤ 54720 * n := by
  have e1 : 2247168 * Q19a x y z = 12768 * ((-8 * x + 88 * y + 28 * z) * (-8 * x + 88 * y + 28 * z)) + (-304 * x + 12768 * z) * (-304 * x + 12768 * z) + 19314944 * (x * x) := by unfold Q19a; grind
  have e2 : 98496 * Q19a x y z = 2736 * ((18 * x - 8 * y - 6 * z) * (18 * x - 8 * y - 6 * z)) + (456 * y + 2736 * z) * (456 * y + 2736 * z) + 3950784 * (y * y) := by unfold Q19a; grind
  have e3 : 54720 * Q19a x y z = 1520 * ((18 * x - 8 * y - 6 * z) * (18 * x - 8 * y - 6 * z)) + (1520 * y + 456 * z) * (1520 * y + 456 * z) + 3950784 * (z * z) := by unfold Q19a; grind
  have := sq_nonneg (-8 * x + 88 * y + 28 * z); have := sq_nonneg (-304 * x + 12768 * z); have := sq_nonneg (18 * x - 8 * y - 6 * z); have := sq_nonneg (456 * y + 2736 * z); have := sq_nonneg (18 * x - 8 * y - 6 * z); have := sq_nonneg (1520 * y + 456 * z)
  rw [h] at e1 e2 e3
  omega

def f19a : TForm := ⟨Q19a, w19a, 1 / 2, 19314944, 2247168, 3950784, 98496, 3950784, 54720⟩
theorem f19a_ok : f19a.Bounds ∧ f19a.Pos := ⟨fun _ _ _ _ h => Q19a_bounds h, by decide⟩

/-- `Q = x·Gx/2` with `G = [[10, -2, -4], [-2, 122, 16], [-4, 16, 184]]`, `μ = (10, 17, 15)` and `v = (1, 0, 1)` -/
def Q19b (x y z : Int) : Int := 5 * (x * x) + 61 * (y * y) + 92 * (z * z) - 2 * (x * y) - 4 * (x * z) + 16 * (y * z)
def w19b (x y z : Int) : Int :=
  l19 (10 * x + 17 * y + 15 * z) *
    (if (6 * x + 14 * y + 180 * z) % 3 ≠ 0 then l3 (6 * x + 14 * y + 180 * z) else if y % 3 = 0 ∧ (z - x) % 3 = 0 then l3 x else 0)

theorem Q19b_bounds {x y z n : Int} (h : Q19b x y z = n) :
    26777536 * (x * x) ≤ 5414848 * n ∧ 2194880 * (y * y) ≤ 36480 * n ∧ 2194880 * (z * z) ≤ 24320 * n := by
  have e1 : 5414848 * Q19b x y z = 22192 * ((-2 * x + 122 * y + 16 * z) * (-2 * x + 122 * y + 16 * z)) + (-456 * x + 22192 * z) * (-456 * x + 22192 * z) + 26777536 * (x * x) := by unfold Q19b; grind
  have e2 : 36480 * Q19b x y z = 1824 * ((10 * x - 2 * y - 4 * z) * (10 * x - 2 * y - 4 * z)) + (152 * y + 1824 * z) * (152 * y + 1824 * z) + 2194880 * (y * y) := by unfold Q19b; grind
  have e3 : 24320 * Q19b x y z = 1216 * ((10 * x - 2 * y - 4 * z) * (10 * x - 2 * y - 4 * z)) + (1216 * y + 152 * z) * (1216 * y + 152 * z) + 2194880 * (z * z) := by unfold Q19b; grind
  have := sq_nonneg (-2 * x + 122 * y + 16 * z); have := sq_nonneg (-456 * x + 22192 * z); have := sq_nonneg (10 * x - 2 * y - 4 * z); have := sq_nonneg (152 * y + 1824 * z); have := sq_nonneg (10 * x - 2 * y - 4 * z); have := sq_nonneg (1216 * y + 152 * z)
  rw [h] at e1 e2 e3
  omega

def f19b : TForm := ⟨Q19b, w19b, 1 / 2, 26777536, 5414848, 2194880, 36480, 2194880, 24320⟩
theorem f19b_ok : f19b.Bounds ∧ f19b.Pos := ⟨fun _ _ _ _ h => Q19b_bounds h, by decide⟩

/-- `Q = x·Gx/2` with `G = [[8, -4, -4], [-4, 154, -36], [-4, -36, 192]]`, `μ = (8, 15, 15)` and `v = (0, 0, 1)` -/
def Q19c (x y z : Int) : Int := 4 * (x * x) + 77 * (y * y) + 96 * (z * z) - 4 * (x * y) - 4 * (x * z) - 36 * (y * z)
def w19c (x y z : Int) : Int :=
  l19 (8 * x + 15 * y + 15 * z) *
    (if (-4 * x - 36 * y + 192 * z) % 3 ≠ 0 then l3 (-4 * x - 36 * y + 192 * z) else if x % 3 = 0 ∧ y % 3 = 0 then l3 z else 0)

theorem Q19c_bounds {x y z n : Int} (h : Q19c x y z = n) :
    33801152 * (x * x) ≤ 8707776 * n ∧ 1755904 * (y * y) ≤ 24320 * n ∧ 1755904 * (z * z) ≤ 19456 * n := by
  have e1 : 8707776 * Q19c x y z = 28272 * ((-4 * x + 154 * y - 36 * z) * (-4 * x + 154 * y - 36 * z)) + (-760 * x + 28272 * z) * (-760 * x + 28272 * z) + 33801152 * (x * x) := by unfold Q19c; grind
  have e2 : 24320 * Q19c x y z = 1520 * ((8 * x - 4 * y - 4 * z) * (8 * x - 4 * y - 4 * z)) + (-304 * y + 1520 * z) * (-304 * y + 1520 * z) + 1755904 * (y * y) := by unfold Q19c; grind
  have e3 : 19456 * Q19c x y z = 1216 * ((8 * x - 4 * y - 4 * z) * (8 * x - 4 * y - 4 * z)) + (1216 * y - 304 * z) * (1216 * y - 304 * z) + 1755904 * (z * z) := by unfold Q19c; grind
  have := sq_nonneg (-4 * x + 154 * y - 36 * z); have := sq_nonneg (-760 * x + 28272 * z); have := sq_nonneg (8 * x - 4 * y - 4 * z); have := sq_nonneg (-304 * y + 1520 * z); have := sq_nonneg (8 * x - 4 * y - 4 * z); have := sq_nonneg (1216 * y - 304 * z)
  rw [h] at e1 e2 e3
  omega

def f19c : TForm := ⟨Q19c, w19c, (-1 / 4), 33801152, 8707776, 1755904, 24320, 1755904, 19456⟩
theorem f19c_ok : f19c.Bounds ∧ f19c.Pos := ⟨fun _ _ _ _ h => Q19c_bounds h, by decide⟩

/-- `Q = x·Gx/2` with `G = [[58, -8, -6], [-8, 64, -28], [-6, -28, 74]]`, `μ = (1, 11, 13)` and `v = (1, 0, 1)` -/
def Q19d (x y z : Int) : Int := 29 * (x * x) + 32 * (y * y) + 37 * (z * z) - 8 * (x * y) - 6 * (x * z) - 28 * (y * z)
def w19d (x y z : Int) : Int :=
  l19 (x + 11 * y + 13 * z) *
    (if (52 * x - 36 * y + 68 * z) % 3 ≠ 0 then l3 (52 * x - 36 * y + 68 * z) else if y % 3 = 0 ∧ (z - x) % 3 = 0 then l3 x else 0)

theorem Q19d_bounds {x y z n : Int} (h : Q19d x y z = n) :
    14047232 * (x * x) ≤ 505856 * n ∧ 12730304 * (y * y) ≤ 493696 * n ∧ 12730304 * (z * z) ≤ 423168 * n := by
  have e1 : 505856 * Q19d x y z = 3952 * ((-8 * x + 64 * y - 28 * z) * (-8 * x + 64 * y - 28 * z)) + (-608 * x + 3952 * z) * (-608 * x + 3952 * z) + 14047232 * (x * x) := by unfold Q19d; grind
  have e2 : 493696 * Q19d x y z = 4256 * ((58 * x - 8 * y - 6 * z) * (58 * x - 8 * y - 6 * z)) + (-1672 * y + 4256 * z) * (-1672 * y + 4256 * z) + 12730304 * (y * y) := by unfold Q19d; grind
  have e3 : 423168 * Q19d x y z = 3648 * ((58 * x - 8 * y - 6 * z) * (58 * x - 8 * y - 6 * z)) + (3648 * y - 1672 * z) * (3648 * y - 1672 * z) + 12730304 * (z * z) := by unfold Q19d; grind
  have := sq_nonneg (-8 * x + 64 * y - 28 * z); have := sq_nonneg (-608 * x + 3952 * z); have := sq_nonneg (58 * x - 8 * y - 6 * z); have := sq_nonneg (-1672 * y + 4256 * z); have := sq_nonneg (58 * x - 8 * y - 6 * z); have := sq_nonneg (3648 * y - 1672 * z)
  rw [h] at e1 e2 e3
  omega

def f19d : TForm := ⟨Q19d, w19d, (-1 / 2), 14047232, 505856, 12730304, 493696, 12730304, 423168⟩
theorem f19d_ok : f19d.Bounds ∧ f19d.Pos := ⟨fun _ _ _ _ h => Q19d_bounds h, by decide⟩

/-- `Q = x·Gx/2` with `G = [[42, -2, -14], [-2, 58, 26], [-14, 26, 106]]`, `μ = (4, 17, 5)` and `v = (1, 0, 0)` -/
def Q19e (x y z : Int) : Int := 21 * (x * x) + 29 * (y * y) + 53 * (z * z) - 2 * (x * y) - 14 * (x * z) + 26 * (y * z)
def w19e (x y z : Int) : Int :=
  l19 (4 * x + 17 * y + 5 * z) *
    (if (42 * x - 2 * y - 14 * z) % 3 ≠ 0 then l3 (42 * x - 2 * y - 14 * z) else if y % 3 = 0 ∧ z % 3 = 0 then l3 x else 0)

theorem Q19e_bounds {x y z n : Int} (h : Q19e x y z = n) :
    12730304 * (x * x) ≤ 634752 * n ∧ 9218496 * (y * y) ≤ 357504 * n ∧ 9218496 * (z * z) ≤ 204288 * n := by
  have e1 : 634752 * Q19e x y z = 5472 * ((-2 * x + 58 * y + 26 * z) * (-2 * x + 58 * y + 26 * z)) + (-760 * x + 5472 * z) * (-760 * x + 5472 * z) + 12730304 * (x * x) := by unfold Q19e; grind
  have e2 : 357504 * Q19e x y z = 4256 * ((42 * x - 2 * y - 14 * z) * (42 * x - 2 * y - 14 * z)) + (1064 * y + 4256 * z) * (1064 * y + 4256 * z) + 9218496 * (y * y) := by unfold Q19e; grind
  have e3 : 204288 * Q19e x y z = 2432 * ((42 * x - 2 * y - 14 * z) * (42 * x - 2 * y - 14 * z)) + (2432 * y + 1064 * z) * (2432 * y + 1064 * z) + 9218496 * (z * z) := by unfold Q19e; grind
  have := sq_nonneg (-2 * x + 58 * y + 26 * z); have := sq_nonneg (-760 * x + 5472 * z); have := sq_nonneg (42 * x - 2 * y - 14 * z); have := sq_nonneg (1064 * y + 4256 * z); have := sq_nonneg (42 * x - 2 * y - 14 * z); have := sq_nonneg (2432 * y + 1064 * z)
  rw [h] at e1 e2 e3
  omega

def f19e : TForm := ⟨Q19e, w19e, 1 / 2, 12730304, 634752, 9218496, 357504, 9218496, 204288⟩
theorem f19e_ok : f19e.Bounds ∧ f19e.Pos := ⟨fun _ _ _ _ h => Q19e_bounds h, by decide⟩

/-- `Q = x·Gx/2` with `G = [[42, -16, -14], [-16, 64, -20], [-14, -20, 106]]`, `μ = (4, 3, 5)` and `v = (1, 0, 0)` -/
def Q19f (x y z : Int) : Int := 21 * (x * x) + 32 * (y * y) + 53 * (z * z) - 16 * (x * y) - 14 * (x * z) - 20 * (y * z)
def w19f (x y z : Int) : Int :=
  l19 (4 * x + 3 * y + 5 * z) *
    (if (42 * x - 16 * y - 14 * z) % 3 ≠ 0 then l3 (42 * x - 16 * y - 14 * z) else if y % 3 = 0 ∧ z % 3 = 0 then l3 x else 0)

theorem Q19f_bounds {x y z n : Int} (h : Q19f x y z = n) :
    14047232 * (x * x) ≤ 817152 * n ∧ 9218496 * (y * y) ≤ 357504 * n ∧ 9218496 * (z * z) ≤ 204288 * n := by
  have e1 : 817152 * Q19f x y z = 6384 * ((-16 * x + 64 * y - 20 * z) * (-16 * x + 64 * y - 20 * z)) + (-1216 * x + 6384 * z) * (-1216 * x + 6384 * z) + 14047232 * (x * x) := by unfold Q19f; grind
  have e2 : 357504 * Q19f x y z = 4256 * ((42 * x - 16 * y - 14 * z) * (42 * x - 16 * y - 14 * z)) + (-1064 * y + 4256 * z) * (-1064 * y + 4256 * z) + 9218496 * (y * y) := by unfold Q19f; grind
  have e3 : 204288 * Q19f x y z = 2432 * ((42 * x - 16 * y - 14 * z) * (42 * x - 16 * y - 14 * z)) + (2432 * y - 1064 * z) * (2432 * y - 1064 * z) + 9218496 * (z * z) := by unfold Q19f; grind
  have := sq_nonneg (-16 * x + 64 * y - 20 * z); have := sq_nonneg (-1216 * x + 6384 * z); have := sq_nonneg (42 * x - 16 * y - 14 * z); have := sq_nonneg (-1064 * y + 4256 * z); have := sq_nonneg (42 * x - 16 * y - 14 * z); have := sq_nonneg (2432 * y - 1064 * z)
  rw [h] at e1 e2 e3
  omega

def f19f : TForm := ⟨Q19f, w19f, 1 / 2, 14047232, 817152, 9218496, 357504, 9218496, 204288⟩
theorem f19f_ok : f19f.Bounds ∧ f19f.Pos := ⟨fun _ _ _ _ h => Q19f_bounds h, by decide⟩

/-- `Q = x·Gx/2` with `G = [[24, -4, -4], [-4, 26, -12], [-4, -12, 368]]`, `μ = (5, 15, 15)` and `v = (1, 0, 0)` -/
def Q19g (x y z : Int) : Int := 12 * (x * x) + 13 * (y * y) + 184 * (z * z) - 4 * (x * y) - 4 * (x * z) - 12 * (y * z)
def w19g (x y z : Int) : Int :=
  l19 (5 * x + 15 * y + 15 * z) *
    (if (24 * x - 4 * y - 4 * z) % 3 ≠ 0 then l3 (24 * x - 4 * y - 4 * z) else if y % 3 = 0 ∧ z % 3 = 0 then l3 x else 0)

theorem Q19g_bounds {x y z n : Int} (h : Q19g x y z = n) :
    5706688 * (x * x) ≤ 490048 * n ∧ 5267712 * (y * y) ≤ 423168 * n ∧ 5267712 * (z * z) ≤ 29184 * n := by
  have e1 : 490048 * Q19g x y z = 9424 * ((-4 * x + 26 * y - 12 * z) * (-4 * x + 26 * y - 12 * z)) + (-152 * x + 9424 * z) * (-152 * x + 9424 * z) + 5706688 * (x * x) := by unfold Q19g; grind
  have e2 : 423168 * Q19g x y z = 8816 * ((24 * x - 4 * y - 4 * z) * (24 * x - 4 * y - 4 * z)) + (-304 * y + 8816 * z) * (-304 * y + 8816 * z) + 5267712 * (y * y) := by unfold Q19g; grind
  have e3 : 29184 * Q19g x y z = 608 * ((24 * x - 4 * y - 4 * z) * (24 * x - 4 * y - 4 * z)) + (608 * y - 304 * z) * (608 * y - 304 * z) + 5267712 * (z * z) := by unfold Q19g; grind
  have := sq_nonneg (-4 * x + 26 * y - 12 * z); have := sq_nonneg (-152 * x + 9424 * z); have := sq_nonneg (24 * x - 4 * y - 4 * z); have := sq_nonneg (-304 * y + 8816 * z); have := sq_nonneg (24 * x - 4 * y - 4 * z); have := sq_nonneg (608 * y - 304 * z)
  rw [h] at e1 e2 e3
  omega

def f19g : TForm := ⟨Q19g, w19g, 1 / 2, 5706688, 490048, 5267712, 423168, 5267712, 29184⟩
theorem f19g_ok : f19g.Bounds ∧ f19g.Pos := ⟨fun _ _ _ _ h => Q19g_bounds h, by decide⟩

/-- `Q = x·Gx/2` with `G = [[16, -4, -4], [-4, 58, 20], [-4, 20, 248]]`, `μ = (16, 15, 15)` and `v = (1, 1, 0)` -/
def Q19h (x y z : Int) : Int := 8 * (x * x) + 29 * (y * y) + 124 * (z * z) - 4 * (x * y) - 4 * (x * z) + 20 * (y * z)
def w19h (x y z : Int) : Int :=
  l19 (16 * x + 15 * y + 15 * z) *
    (if (12 * x + 54 * y + 16 * z) % 3 ≠ 0 then l3 (12 * x + 54 * y + 16 * z) else if (y - x) % 3 = 0 ∧ z % 3 = 0 then l3 x else 0)

theorem Q19h_bounds {x y z n : Int} (h : Q19h x y z = n) :
    12730304 * (x * x) ≤ 1622144 * n ∧ 3511808 * (y * y) ≤ 126464 * n ∧ 3511808 * (z * z) ≤ 29184 * n := by
  have e1 : 1622144 * Q19h x y z = 13984 * ((-4 * x + 58 * y + 20 * z) * (-4 * x + 58 * y + 20 * z)) + (-152 * x + 13984 * z) * (-152 * x + 13984 * z) + 12730304 * (x * x) := by unfold Q19h; grind
  have e2 : 126464 * Q19h x y z = 3952 * ((16 * x - 4 * y - 4 * z) * (16 * x - 4 * y - 4 * z)) + (304 * y + 3952 * z) * (304 * y + 3952 * z) + 3511808 * (y * y) := by unfold Q19h; grind
  have e3 : 29184 * Q19h x y z = 912 * ((16 * x - 4 * y - 4 * z) * (16 * x - 4 * y - 4 * z)) + (912 * y + 304 * z) * (912 * y + 304 * z) + 3511808 * (z * z) := by unfold Q19h; grind
  have := sq_nonneg (-4 * x + 58 * y + 20 * z); have := sq_nonneg (-152 * x + 13984 * z); have := sq_nonneg (16 * x - 4 * y - 4 * z); have := sq_nonneg (304 * y + 3952 * z); have := sq_nonneg (16 * x - 4 * y - 4 * z); have := sq_nonneg (912 * y + 304 * z)
  rw [h] at e1 e2 e3
  omega

def f19h : TForm := ⟨Q19h, w19h, 1 / 2, 12730304, 1622144, 3511808, 126464, 3511808, 29184⟩
theorem f19h_ok : f19h.Bounds ∧ f19h.Pos := ⟨fun _ _ _ _ h => Q19h_bounds h, by decide⟩

/-- `g₊` and `g₋`, from `inert_190_proof.py --d 19 --q 3` -/
def plus19 : List TForm := [f19a, f19b, f19c]
def minus19 : List TForm := [f19d, f19e, f19f, f19g, f19h]

def combo19 (m : Nat) : List TForm := if l19 (-(m : Int)) = 1 then plus19 else minus19

/-- `g±(m) = Σ c S_Q(3m)` by the class of `m` -/
def g19 (m : Nat) : Rat := gOf (combo19 m) (3 * m)
def c19 (m : Nat) : Rat := if l19 (-(m : Int)) = 1 then 4 else 2

theorem combo19_ok (m : Nat) : ∀ f ∈ combo19 m, f.Bounds ∧ f.Pos := by
  intro f hf
  unfold combo19 plus19 minus19 at hf
  split at hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact f19a_ok
    · exact f19b_ok
    · exact f19c_ok
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact f19d_ok
    · exact f19e_ok
    · exact f19f_ok
    · exact f19g_ok
    · exact f19h_ok

/-! ## The classes -/

/-- the class of `-m` in `ℚ₂^×/□ × ℚ₁₉^×/□`, as `cls190` with `(-m/19)` -/
def cls19 (m : Nat) : (Nat × Nat) × Int :=
  (if m % 4 = 3 then (0, m % 8) else if m / 4 % 2 = 1 then (1, m / 4 % 8) else (2, m / 8 % 8), l19 (-(m : Int)))

/-! ## Step 5: one `m` per class -/

/-- `m`, `Λ(m) = -s(-m)` from `inert_190_proof.py`, and a box for each count `S_Q(3m)` -/
def table19 : List (Nat × Rat × List (Nat × Nat × Nat)) :=
  [(4, 2, [(0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 0, 0), (1, 0, 0)]),
   (132, 36, [(6, 3, 2), (8, 2, 2), (10, 2, 2)]),
   (264, 8, [(5, 5, 5), (6, 5, 4), (6, 5, 4), (8, 7, 2), (10, 5, 2)]),
   (136, 16, [(6, 3, 2), (9, 2, 2), (10, 2, 2)]),
   (20, 18, [(1, 1, 1), (1, 1, 1), (1, 1, 1), (2, 2, 0), (2, 1, 0)]),
   (52, 16, [(4, 1, 1), (5, 1, 1), (6, 1, 1)]),
   (24, 8, [(1, 1, 1), (1, 1, 1), (2, 1, 1), (2, 2, 0), (3, 1, 0)]),
   (88, 16, [(5, 2, 1), (7, 2, 1), (8, 1, 1)]),
   (104, 32, [(3, 3, 3), (3, 3, 2), (4, 3, 2), (5, 5, 1), (6, 3, 1)]),
   (40, 16, [(3, 1, 1), (4, 1, 1), (5, 1, 1)]),
   (120, 8, [(3, 3, 3), (4, 3, 2), (4, 3, 2), (5, 5, 1), (6, 3, 1)]),
   (56, 16, [(4, 2, 1), (5, 1, 1), (6, 1, 1)]),
   (11, 2, [(1, 1, 1), (1, 1, 0), (1, 1, 0), (1, 1, 0), (2, 1, 0)]),
   (3, 4, [(1, 0, 0), (1, 0, 0), (1, 0, 0)]),
   (7, 2, [(0, 0, 0), (1, 0, 0), (1, 0, 0), (1, 1, 0), (1, 0, 0)]),
   (15, 4, [(2, 1, 0), (3, 0, 0), (3, 0, 0)])]

def RowOK19 (m : Nat) (r : Rat) (bs : List (Nat × Nat × Nat)) : Prop :=
  fundB m = true ∧ m % 19 ≠ 0 ∧ 0 < m ∧ AllOk (combo19 m) bs (3 * m) ∧ gBox (combo19 m) bs (3 * m) ≠ 0 ∧
  r = c19 m * gBox (combo19 m) bs (3 * m) ^ 2

instance (m : Nat) (r : Rat) (bs : List (Nat × Nat × Nat)) : Decidable (RowOK19 m r bs) := by
  unfold RowOK19; infer_instance

abbrev RowOK19' (row : Nat × Rat × List (Nat × Nat × Nat)) : Prop := RowOK19 row.1 row.2.1 row.2.2

/-- **Step 5 at `d = 19`, the table.** Each row has `-m` fundamental, `19 ∤ m`, each count `S_Q(3m)` recomputed
over a box that the bounds of its form allow, and `Λ(m) = c± g(m)²`; the rows fill the 16 classes, each once.
Weaker: the values of `Λ` are data, not computed; the counts are recomputed. -/
theorem table19_ok : table19.all (fun row => decide (RowOK19' row)) ∧
    (table19.map fun row => cls19 row.1).Perm classes190 := by
  decide +kernel

theorem g19_row {m : Nat} {r : Rat} {bs : List (Nat × Nat × Nat)} (h : RowOK19 m r bs) :
    g19 m = gBox (combo19 m) bs (3 * m) :=
  gOf_box (combo19_ok m) h.2.2.2.1

/-! ## The cited theorems -/

/-- **Waldspurger's Corollaire 2** (Pacetti–Tornaría, Theorem 4.12, [arXiv:1005.5135](https://arxiv.org/abs/1005.5135))
for `g₊` and `g₋` at `d = 19`: on each class of `ℚ₂^×/□ × ℚ₁₉^×/□`, `g(m₁)² Λ(m₂) = g(m₂)² Λ(m₁)`. It stands also
for Steps 1–3 of `inert-190.md` at `d = 19` (Shimura's theta formula, Sturm's bound, the Shimura lift and Niwa's
level), and for Serre's description of the classes by `cls19`. -/
def Waldspurger19 (Λ : Nat → Rat) : Prop :=
  ∀ m₁ m₂ : Nat, Fund190 m₁ → Fund190 m₂ → m₁ % 19 ≠ 0 → m₂ % 19 ≠ 0 → cls19 m₁ = cls19 m₂ →
    g19 m₁ ^ 2 * Λ m₂ = g19 m₂ ^ 2 * Λ m₁

/-- **Birch's formula with PARI's modular symbols** (`inert_190_proof.py --d 19 --q 3`, `--step classes`): `Λ = -s(-m)`
at the representatives -/
def ModSym19 (Λ : Nat → Rat) : Prop := ∀ row ∈ table19, Λ row.1 = row.2.1

/-! ## (190) at `d = 19` -/

theorem l19_unit {a : Int} (h : a % 19 ≠ 0) : l19 a = 1 ∨ l19 a = -1 := by
  unfold l19; simp only [h, ↓reduceIte]; split <;> simp

theorem cls19_mem {m : Nat} (hf : Fund190 m) (h19 : m % 19 ≠ 0) : cls19 m ∈ classes190 := by
  have hu : l19 (-(m : Int)) = 1 ∨ l19 (-(m : Int)) = -1 := l19_unit (by omega)
  have two : (if m % 4 = 3 then (0, m % 8) else if m / 4 % 2 = 1 then (1, m / 4 % 8) else (2, m / 8 % 8)) ∈
      [(0, 3), (0, 7), (1, 1), (1, 5), (2, 1), (2, 3), (2, 5), (2, 7)] := by
    rcases hf with ⟨h4, _⟩ | ⟨h4, h2, _⟩
    · simp only [h4, ↓reduceIte]
      rcases (by omega : m % 8 = 3 ∨ m % 8 = 7) with e | e <;> rw [e] <;> decide
    · have h3 : m % 4 ≠ 3 := by omega
      simp only [h3, ↓reduceIte]
      rcases h2 with h2 | h2
      · simp only [show m / 4 % 2 = 1 by omega, ↓reduceIte]
        rcases (by omega : m / 4 % 8 = 1 ∨ m / 4 % 8 = 5) with e | e <;> rw [e] <;> decide
      · simp only [show m / 4 % 2 ≠ 1 by omega, ↓reduceIte]
        rcases (by omega : m / 8 % 8 = 1 ∨ m / 8 % 8 = 3 ∨ m / 8 % 8 = 5 ∨ m / 8 % 8 = 7) with e | e | e | e <;>
          rw [e] <;> decide
  unfold cls19 classes190
  generalize (if m % 4 = 3 then (0, m % 8) else if m / 4 % 2 = 1 then (1, m / 4 % 8) else (2, m / 8 % 8)) = c at two
  simp only [List.mem_cons, List.not_mem_nil, or_false] at two
  rcases hu with u | u <;> rw [u] <;>
    rcases two with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **(190) at `d = 19`**: `Λ(m) = 4 g₊(m)²` where `(-m/19) = 1` and `2 g₋(m)²` where `(-m/19) = -1`, at every
fundamental `-m` with `19 ∤ m`.
Weaker: `Λ` is any function that satisfies `Waldspurger19` and `ModSym19`. -/
theorem law190_19 {Λ : Nat → Rat} (hW : Waldspurger19 Λ) (hM : ModSym19 Λ) {m : Nat} (hf : Fund190 m)
    (h19 : m % 19 ≠ 0) : Λ m = c19 m * g19 m ^ 2 := by
  have hc := cls19_mem hf h19
  rw [← table19_ok.2.mem_iff] at hc
  obtain ⟨row, hrow, hcl⟩ := List.mem_map.1 hc
  have t := of_decide_eq_true (List.all_eq_true.1 table19_ok.1 row hrow)
  have hΛ := hM _ hrow
  obtain ⟨e, r, bs⟩ := row
  simp only [RowOK19'] at t
  have hg := g19_row t
  obtain ⟨t1, t2, t3, _, t5, t6⟩ := t
  simp only at hΛ hcl
  have hw := hW m e hf (fund_of_B t1 t3) h19 t2 hcl.symm
  rw [hΛ, hg, t6] at hw
  have hce : c19 e = c19 m := by
    unfold c19; rw [show l19 (-(e : Int)) = l19 (-(m : Int)) from congrArg (fun c => c.2) hcl]
  rw [hce] at hw
  grind

/-- the hypotheses hold together: `Λ = c g²` satisfies `Waldspurger19` and `ModSym19` -/
theorem law190_19_consistent : ∃ Λ : Nat → Rat, Waldspurger19 Λ ∧ ModSym19 Λ := by
  refine ⟨fun m => c19 m * g19 m ^ 2, ?_, ?_⟩
  · intro m₁ m₂ _ _ _ _ h
    have hc : c19 m₁ = c19 m₂ := by
      unfold c19; rw [show l19 (-(m₁ : Int)) = l19 (-(m₂ : Int)) from congrArg (fun c => c.2) h]
    simp only [hc]; grind
  · intro row hrow
    have t := of_decide_eq_true (List.all_eq_true.1 table19_ok.1 row hrow)
    obtain ⟨e, r, bs⟩ := row
    simp only [RowOK19'] at t
    show c19 e * g19 e ^ 2 = r
    rw [g19_row t]
    exact t.2.2.2.2.2.symm

end ThetaLaws.Ternary
