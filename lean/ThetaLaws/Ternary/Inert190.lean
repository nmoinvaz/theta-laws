import ThetaLaws.Ternary.Twists29

/-!
# Law (190) at `d = 11`: `proofs/inert-190.md`, Step 5

`E = [0, -1, 1, -7, 10]`, of conductor 121 with CM by `ℚ(√-11)`. With `Λ(m) = √(11m) L(E^{(-m)}, 1)/Ω`, (190) reads
`Λ(m) = S₊(7m)²/4` where `(-m/11) = 1` and `Λ(m) = S₋(7m)²/2` where `(-m/11) = -1`, at every fundamental `-m` with
`11 ∤ m`. `S±` are the weighted counts of `Q₊ = 4x² + 33y² + 45z² - 4xz - 22yz` and
`Q₋ = 13x² + 21y² + 24z² - 6xy - 4xz - 16yz`. Waldspurger's corollary makes `Λ/S²` constant on each class of
`ℚ₂^×/□ × ℚ₁₁^×/□`; here the counts are recomputed at one `m` per class and the constants checked exactly. The values
of `Λ` there, from PARI's modular symbols, are data under `ModSym190`.
-/

namespace ThetaLaws.Ternary

/-! ## The weighted counts -/

/-- `(a/11)` -/
def l11 (a : Int) : Int :=
  let r := a % 11
  if r = 0 then 0 else if r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 9 then 1 else -1

/-- `(a/7)` -/
def l7 (a : Int) : Int :=
  let r := a % 7
  if r = 0 then 0 else if r = 1 ∨ r = 2 ∨ r = 4 then 1 else -1

def Qp190 (x y z : Int) : Int := 4 * (x * x) + 33 * (y * y) + 45 * (z * z) - 4 * (x * z) - 22 * (y * z)
def Qm190 (x y z : Int) : Int :=
  13 * (x * x) + 21 * (y * y) + 24 * (z * z) - 6 * (x * y) - 4 * (x * z) - 16 * (y * z)

/-- `(μ₊/11) ω₊` with `μ₊ = 2x - z` and `v₊ = (1, 3, 0)`, `⟨v₊, x⟩ ≡ x + 2y (mod 7)` -/
def wp190 (x y z : Int) : Int :=
  l11 (2 * x - z) *
    (if (x + 2 * y) % 7 ≠ 0 then l7 (x + 2 * y) else if (y - 3 * x) % 7 = 0 ∧ z % 7 = 0 then l7 x else 0)

/-- `(μ₋/11) ω₋` with `μ₋ = x + 4y - z` and `v₋ = (0, 1, 0)`, `⟨v₋, x⟩ ≡ x + 5z (mod 7)` -/
def wm190 (x y z : Int) : Int :=
  l11 (x + 4 * y - z) * (if (x + 5 * z) % 7 ≠ 0 then l7 (x + 5 * z) else if x % 7 = 0 ∧ z % 7 = 0 then l7 y else 0)

/-- `Σ w(x, y, z)` over `Q(x, y, z) = n` in the box `[-Bx, Bx] × [-By, By] × [-Bz, Bz]` -/
def wBox (Q w : Int → Int → Int → Int) (n : Int) (Bx By Bz : Nat) : Int :=
  sumZ (fun x => sumZ (fun y => sumZ (fun z => if Q x y z = n then w x y z else 0) Bz) By) Bx

/-- `S₊(n)`, over `[-n, n]³`, which holds every solution (`Qp_bounds`) -/
def Sp190 (n : Nat) : Int := wBox Qp190 wp190 n n n n
/-- `S₋(n)`, over `[-n, n]³`, which holds every solution (`Qm_bounds`) -/
def Sm190 (n : Nat) : Int := wBox Qm190 wm190 n n n n

theorem wBox_shrink {Q w : Int → Int → Int → Int} {n : Int} {Bx By Bz Cx Cy Cz : Nat} (hx : Bx ≤ Cx)
    (hy : By ≤ Cy) (hz : Bz ≤ Cz) (h : ∀ x y z, Q x y z = n → x.natAbs ≤ Bx ∧ y.natAbs ≤ By ∧ z.natAbs ≤ Bz) :
    wBox Q w n Cx Cy Cz = wBox Q w n Bx By Bz := by
  unfold wBox
  have inner : ∀ x y, sumZ (fun z => if Q x y z = n then w x y z else 0) Cz =
      sumZ (fun z => if Q x y z = n then w x y z else 0) Bz := fun x y =>
    sumZ_shrink hz fun z hz' => by
      split
      · rename_i e; have := (h x y z e).2.2; omega
      · rfl
  have mid : ∀ x, sumZ (fun y => sumZ (fun z => if Q x y z = n then w x y z else 0) Cz) Cy =
      sumZ (fun y => sumZ (fun z => if Q x y z = n then w x y z else 0) Bz) By := fun x => by
    rw [sumZ_congr' (fun y => inner x y)]
    exact sumZ_shrink hy fun y hy' => sumZ_zero fun z _ => by
      split
      · rename_i e; have := (h x y z e).2.1; omega
      · rfl
  rw [sumZ_congr' mid]
  exact sumZ_shrink hx fun x hx' => sumZ_zero fun y _ => sumZ_zero fun z _ => by
    split
    · rename_i e; have := (h x y z e).1; omega
    · rfl

/-! ## Every solution is in a small box -/

theorem Qp_bounds {x y z n : Int} (h : Qp190 x y z = n) :
    5445 * (x * x) ≤ 1395 * n ∧ 5445 * (y * y) ≤ 180 * n ∧ 121 * (z * z) ≤ 3 * n := by
  have e1 : 1395 * Qp190 x y z = 31 * ((-2 * x - 11 * y + 45 * z) * (-2 * x - 11 * y + 45 * z)) +
      11 * ((-x + 62 * y) * (-x + 62 * y)) + 5445 * (x * x) := by unfold Qp190; grind
  have e2 : 180 * Qp190 x y z = 4 * ((-2 * x - 11 * y + 45 * z) * (-2 * x - 11 * y + 45 * z)) +
      11 * ((8 * x - y) * (8 * x - y)) + 5445 * (y * y) := by unfold Qp190; grind
  have e3 : 3 * Qp190 x y z = 11 * ((3 * y - z) * (3 * y - z)) + 3 * ((2 * x - z) * (2 * x - z)) +
      121 * (z * z) := by unfold Qp190; grind
  have := sq_nonneg (-2 * x - 11 * y + 45 * z); have := sq_nonneg (-x + 62 * y); have := sq_nonneg (8 * x - y)
  have := sq_nonneg (3 * y - z); have := sq_nonneg (2 * x - z)
  rw [h] at e1 e2 e3
  omega

theorem Qm_bounds {x y z n : Int} (h : Qm190 x y z = n) :
    363 * (x * x) ≤ 30 * n ∧ 726 * (y * y) ≤ 42 * n ∧ 847 * (z * z) ≤ 42 * n := by
  have e1 : 30 * Qm190 x y z = 5 * ((-x - 4 * y + 12 * z) * (-x - 4 * y + 12 * z)) +
      22 * ((-x + 5 * y) * (-x + 5 * y)) + 363 * (x * x) := by unfold Qm190; grind
  have e2 : 42 * Qm190 x y z = 7 * ((-x - 4 * y + 12 * z) * (-x - 4 * y + 12 * z)) +
      11 * ((7 * x - 2 * y) * (7 * x - 2 * y)) + 726 * (y * y) := by unfold Qm190; grind
  have e3 : 42 * Qm190 x y z = 2 * ((-3 * x + 21 * y - 8 * z) * (-3 * x + 21 * y - 8 * z)) +
      33 * ((4 * x - z) * (4 * x - z)) + 847 * (z * z) := by unfold Qm190; grind
  have := sq_nonneg (-x - 4 * y + 12 * z); have := sq_nonneg (-x + 5 * y); have := sq_nonneg (7 * x - 2 * y)
  have := sq_nonneg (-3 * x + 21 * y - 8 * z); have := sq_nonneg (4 * x - z)
  rw [h] at e1 e2 e3
  omega

/-- the bound `|t| ≤ B` from `c t² ≤ K n` and `K n < c (B + 1)²` -/
theorem abs_le {t : Int} {c K : Int} {n B : Nat} (hc : 0 < c) (h1 : c * (t * t) ≤ K * n)
    (h2 : K * n < c * (((B : Int) + 1) * ((B : Int) + 1))) : t.natAbs ≤ B :=
  natAbs_le_of_sq (c := c) (K := K) (n := n) hc h1 h2

/-- the box `[-n, n]³` holds every solution, as `t² ≤ n` -/
theorem big_box {t c K n : Int} (hc : K ≤ c) (h0 : 0 ≤ n) (h : c * (t * t) ≤ K * n) (hK : 0 < K) :
    t.natAbs ≤ n.toNat := by
  have := natAbs_le_sq t; have := sq_nonneg t
  have : K * (t * t) ≤ K * n := Int.le_trans (Int.mul_le_mul_of_nonneg_right hc this) h
  have : t * t ≤ n := Int.le_of_mul_le_mul_left this hK
  omega

/-- `Sp190 n` over a box `(Bx, By, Bz)` that the bounds of `Qp_bounds` allow -/
def OkP (n Bx By Bz : Nat) : Prop :=
  1395 * (n : Int) < 5445 * (((Bx : Int) + 1) * ((Bx : Int) + 1)) ∧
  180 * (n : Int) < 5445 * (((By : Int) + 1) * ((By : Int) + 1)) ∧
  3 * (n : Int) < 121 * (((Bz : Int) + 1) * ((Bz : Int) + 1))

/-- `Sm190 n` over a box `(Bx, By, Bz)` that the bounds of `Qm_bounds` allow -/
def OkM (n Bx By Bz : Nat) : Prop :=
  30 * (n : Int) < 363 * (((Bx : Int) + 1) * ((Bx : Int) + 1)) ∧
  42 * (n : Int) < 726 * (((By : Int) + 1) * ((By : Int) + 1)) ∧
  42 * (n : Int) < 847 * (((Bz : Int) + 1) * ((Bz : Int) + 1))

theorem Sp_box {n Bx By Bz : Nat} (h : OkP n Bx By Bz) : Sp190 n = wBox Qp190 wp190 n Bx By Bz := by
  obtain ⟨hx, hy, hz⟩ := h
  have hb : ∀ x y z, Qp190 x y z = n → x.natAbs ≤ Bx ∧ y.natAbs ≤ By ∧ z.natAbs ≤ Bz := fun x y z e => by
    obtain ⟨b1, b2, b3⟩ := Qp_bounds e
    exact ⟨abs_le (by omega) b1 hx, abs_le (by omega) b2 hy, abs_le (by omega) b3 hz⟩
  have hn : ∀ x y z, Qp190 x y z = n → x.natAbs ≤ n ∧ y.natAbs ≤ n ∧ z.natAbs ≤ n := fun x y z e => by
    obtain ⟨b1, b2, b3⟩ := Qp_bounds e
    have h0 : (0 : Int) ≤ n := Int.natCast_nonneg n
    have t1 := big_box (by omega) h0 b1 (by omega); have t2 := big_box (by omega) h0 b2 (by omega)
    have t3 := big_box (by omega) h0 b3 (by omega)
    simp only [Int.toNat_natCast] at t1 t2 t3
    exact ⟨t1, t2, t3⟩
  unfold Sp190
  have m1 : wBox Qp190 wp190 n n n n = wBox Qp190 wp190 n (min Bx n) (min By n) (min Bz n) :=
    wBox_shrink (Nat.min_le_right _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _) fun x y z e => by
      have := hb x y z e; have := hn x y z e; omega
  have m2 : wBox Qp190 wp190 n Bx By Bz = wBox Qp190 wp190 n (min Bx n) (min By n) (min Bz n) :=
    wBox_shrink (Nat.min_le_left _ _) (Nat.min_le_left _ _) (Nat.min_le_left _ _) fun x y z e => by
      have := hb x y z e; have := hn x y z e; omega
  exact m1.trans m2.symm

theorem Sm_box {n Bx By Bz : Nat} (h : OkM n Bx By Bz) : Sm190 n = wBox Qm190 wm190 n Bx By Bz := by
  obtain ⟨hx, hy, hz⟩ := h
  have hb : ∀ x y z, Qm190 x y z = n → x.natAbs ≤ Bx ∧ y.natAbs ≤ By ∧ z.natAbs ≤ Bz := fun x y z e => by
    obtain ⟨b1, b2, b3⟩ := Qm_bounds e
    exact ⟨abs_le (by omega) b1 hx, abs_le (by omega) b2 hy, abs_le (by omega) b3 hz⟩
  have hn : ∀ x y z, Qm190 x y z = n → x.natAbs ≤ n ∧ y.natAbs ≤ n ∧ z.natAbs ≤ n := fun x y z e => by
    obtain ⟨b1, b2, b3⟩ := Qm_bounds e
    have h0 : (0 : Int) ≤ n := Int.natCast_nonneg n
    have t1 := big_box (by omega) h0 b1 (by omega); have t2 := big_box (by omega) h0 b2 (by omega)
    have t3 := big_box (by omega) h0 b3 (by omega)
    simp only [Int.toNat_natCast] at t1 t2 t3
    exact ⟨t1, t2, t3⟩
  unfold Sm190
  have m1 : wBox Qm190 wm190 n n n n = wBox Qm190 wm190 n (min Bx n) (min By n) (min Bz n) :=
    wBox_shrink (Nat.min_le_right _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _) fun x y z e => by
      have := hb x y z e; have := hn x y z e; omega
  have m2 : wBox Qm190 wm190 n Bx By Bz = wBox Qm190 wm190 n (min Bx n) (min By n) (min Bz n) :=
    wBox_shrink (Nat.min_le_left _ _) (Nat.min_le_left _ _) (Nat.min_le_left _ _) fun x y z e => by
      have := hb x y z e; have := hn x y z e; omega
  exact m1.trans m2.symm

/-! ## The classes -/

/-- `-m` is a fundamental discriminant: `m ≡ 3 (mod 4)` squarefree, or `m = 4n` with `n ≡ 1, 2 (mod 4)` squarefree -/
def Fund190 (m : Nat) : Prop :=
  (m % 4 = 3 ∧ Sqfree m) ∨ (m % 4 = 0 ∧ (m / 4 % 4 = 1 ∨ m / 4 % 4 = 2) ∧ Sqfree (m / 4))

def fundB (m : Nat) : Bool :=
  (m % 4 == 3 && sqfreeB m) || (m % 4 == 0 && (m / 4 % 4 == 1 || m / 4 % 4 == 2) && sqfreeB (m / 4))

/-- the class of `-m` in `ℚ₂^×/□ × ℚ₁₁^×/□`: `m ≡ 3 (mod 4)` and `m mod 8`, `m = 4n` with `n` odd and `n mod 8`, or
`m = 8n'` and `n' mod 8`; then `(-m/11)` (Serre, *A Course in Arithmetic*, Ch. II, §3.3) -/
def cls190 (m : Nat) : (Nat × Nat) × Int :=
  (if m % 4 = 3 then (0, m % 8) else if m / 4 % 2 = 1 then (1, m / 4 % 8) else (2, m / 8 % 8), l11 (-(m : Int)))

/-- the 16 classes -/
def classes190 : List ((Nat × Nat) × Int) :=
  [(0, 3), (0, 7), (1, 1), (1, 5), (2, 1), (2, 3), (2, 5), (2, 7)].flatMap fun c => [1, -1].map fun e => (c, e)

/-- `S±(7m)` by the class of `m`, and the constant `1/4` or `1/2` -/
def S190 (m : Nat) : Int := if l11 (-(m : Int)) = 1 then Sp190 (7 * m) else Sm190 (7 * m)
def c190 (m : Nat) : Rat := if l11 (-(m : Int)) = 1 then 1 / 4 else 1 / 2

/-! ## Step 5: one `m` per class -/

/-- `m`, `S(7m)`, `Λ(m) = -s(-m)` from `inert_190_proof.py`, and a box for `S(7m)` -/
def table190 : List (Nat × Int × Rat × Nat × Nat × Nat) :=
  [(35, -4, 4, 7, 2, 2), (7, 4, 4, 3, 1, 1), (68, -4, 4, 11, 3, 3), (52, 8, 16, 9, 3, 3), (8, -4, 4, 3, 1, 1),
   (24, 4, 4, 6, 2, 2), (40, -4, 4, 8, 3, 2), (120, 4, 4, 14, 5, 4), (3, 2, 2, 1, 1, 1), (15, -2, 2, 2, 2, 2),
   (4, 2, 2, 1, 1, 1), (20, 2, 2, 3, 2, 2), (328, -4, 8, 13, 11, 10), (152, 4, 8, 9, 7, 7), (104, -4, 8, 7, 6, 6),
   (312, 12, 72, 13, 11, 10)]

def RowOK (m : Nat) (s : Int) (r : Rat) (bx by_ bz : Nat) : Prop :=
  fundB m = true ∧ m % 11 ≠ 0 ∧ 0 < m ∧ s ≠ 0 ∧
  (l11 (-(m : Int)) = 1 → OkP (7 * m) bx by_ bz ∧ wBox Qp190 wp190 (7 * m) bx by_ bz = s) ∧
  (l11 (-(m : Int)) ≠ 1 → OkM (7 * m) bx by_ bz ∧ wBox Qm190 wm190 (7 * m) bx by_ bz = s) ∧
  r = c190 m * (s : Rat) ^ 2

instance (m : Nat) (s : Int) (r : Rat) (bx by_ bz : Nat) : Decidable (RowOK m s r bx by_ bz) := by
  unfold RowOK OkP OkM; infer_instance

/-- `RowOK` at a row of the table -/
abbrev RowOK' (row : Nat × Int × Rat × Nat × Nat × Nat) : Prop :=
  RowOK row.1 row.2.1 row.2.2.1 row.2.2.2.1 row.2.2.2.2.1 row.2.2.2.2.2

/-- **Step 5, the table.** Each row has `-m` fundamental, `11 ∤ m`, the count `S(7m)` recomputed over a box that
`Qp_bounds` or `Qm_bounds` allows, and `Λ(m) = c S(7m)²`; the rows fill the 16 classes, each once.
Weaker: the values of `Λ` are data, not computed; the counts are recomputed. -/
theorem table190_ok : table190.all (fun row => decide (RowOK' row)) ∧ (table190.map fun row => cls190 row.1).Perm classes190 := by
  decide +kernel

theorem S190_row {m : Nat} {s : Int} {r : Rat} {bx by_ bz : Nat} (h : RowOK m s r bx by_ bz) : S190 m = s := by
  obtain ⟨_, _, _, _, hp, hm, _⟩ := h
  simp only [S190]
  split
  · rename_i e; obtain ⟨h1, h2⟩ := hp e; rw [Sp_box h1]; exact h2
  · rename_i e; obtain ⟨h1, h2⟩ := hm e; rw [Sm_box h1]; exact h2

/-! ## The cited theorems -/

/-- **Waldspurger's Corollaire 2** (Pacetti–Tornaría, Theorem 4.12, [arXiv:1005.5135](https://arxiv.org/abs/1005.5135))
for `g₊ = -S₊/4` and `g₋ = S₋/2`: on each class of `ℚ₂^×/□ × ℚ₁₁^×/□`, `S(7m₁)² Λ(m₂) = S(7m₂)² Λ(m₁)`. It stands
also for Steps 1–3 of `inert-190.md` (Shimura's theta formula, Sturm's bound, the Shimura lift and Niwa's level)
and for Serre's description of the classes by `cls190`. -/
def Waldspurger190 (Λ : Nat → Rat) : Prop :=
  ∀ m₁ m₂ : Nat, Fund190 m₁ → Fund190 m₂ → m₁ % 11 ≠ 0 → m₂ % 11 ≠ 0 → cls190 m₁ = cls190 m₂ →
    ((S190 m₁ : Int) : Rat) ^ 2 * Λ m₂ = ((S190 m₂ : Int) : Rat) ^ 2 * Λ m₁

/-- **Birch's formula with PARI's modular symbols** (`inert_190_proof.py`, `--step classes`): `Λ = -s(-m)` at the
representatives -/
def ModSym190 (Λ : Nat → Rat) : Prop := ∀ row ∈ table190, Λ row.1 = row.2.2.1

/-! ## (190) at `d = 11` -/

theorem fund_of_B {m : Nat} (h : fundB m = true) (h0 : 0 < m) : Fund190 m := by
  simp only [fundB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨h4, hs⟩ | ⟨⟨h4, h2⟩, hs⟩
  · exact Or.inl ⟨h4, sqfree_of_B h0 hs⟩
  · refine Or.inr ⟨h4, by simpa using h2, sqfree_of_B ?_ hs⟩
    rcases h2 with h2 | h2 <;> omega

theorem l11_unit {a : Int} (h : a % 11 ≠ 0) : l11 a = 1 ∨ l11 a = -1 := by
  unfold l11; simp only [h, ↓reduceIte]; split <;> simp

theorem cls190_mem {m : Nat} (hf : Fund190 m) (h11 : m % 11 ≠ 0) : cls190 m ∈ classes190 := by
  have hu : l11 (-(m : Int)) = 1 ∨ l11 (-(m : Int)) = -1 := l11_unit (by omega)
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
  unfold cls190 classes190
  generalize (if m % 4 = 3 then (0, m % 8) else if m / 4 % 2 = 1 then (1, m / 4 % 8) else (2, m / 8 % 8)) = c at two
  simp only [List.mem_cons, List.not_mem_nil, or_false] at two
  rcases hu with u | u <;> rw [u] <;>
    rcases two with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **(190) at `d = 11`**: `Λ(m) = S₊(7m)²/4` where `(-m/11) = 1` and `S₋(7m)²/2` where `(-m/11) = -1`, at every
fundamental `-m` with `11 ∤ m`.
Weaker: `Λ` is any function that satisfies `Waldspurger190` and `ModSym190`. -/
theorem law190 {Λ : Nat → Rat} (hW : Waldspurger190 Λ) (hM : ModSym190 Λ) {m : Nat} (hf : Fund190 m)
    (h11 : m % 11 ≠ 0) : Λ m = c190 m * ((S190 m : Int) : Rat) ^ 2 := by
  have hc := cls190_mem hf h11
  rw [← table190_ok.2.mem_iff] at hc
  obtain ⟨row, hrow, hcl⟩ := List.mem_map.1 hc
  have t := of_decide_eq_true (List.all_eq_true.1 table190_ok.1 row hrow)
  have hΛ := hM _ hrow
  obtain ⟨e, s, r, bx, by_, bz⟩ := row
  simp only [RowOK'] at t
  have hS := S190_row t
  obtain ⟨t1, t2, t3, t4, _, _, t6⟩ := t
  simp only at hS hΛ hcl
  have hw := hW m e hf (fund_of_B t1 t3) h11 t2 hcl.symm
  rw [hΛ, hS, t6] at hw
  have hce : c190 e = c190 m := by
    unfold c190; rw [show l11 (-(e : Int)) = l11 (-(m : Int)) from congrArg (fun c => c.2) hcl]
  rw [hce] at hw
  have hs : (s : Rat) ≠ 0 := by exact_mod_cast t4
  grind

/-- the hypotheses hold together: `Λ = c S²` satisfies `Waldspurger190` and `ModSym190` -/
theorem law190_consistent : ∃ Λ : Nat → Rat, Waldspurger190 Λ ∧ ModSym190 Λ := by
  refine ⟨fun m => c190 m * ((S190 m : Int) : Rat) ^ 2, ?_, ?_⟩
  · intro m₁ m₂ _ _ _ _ h
    have hc : c190 m₁ = c190 m₂ := by
      unfold c190; rw [show l11 (-(m₁ : Int)) = l11 (-(m₂ : Int)) from congrArg (fun c => c.2) h]
    simp only [hc]; grind
  · intro row hrow
    have t := of_decide_eq_true (List.all_eq_true.1 table190_ok.1 row hrow)
    obtain ⟨e, s, r, bx, by_, bz⟩ := row
    simp only [RowOK'] at t
    simp only [S190_row t]
    exact t.2.2.2.2.2.2.symm

end ThetaLaws.Ternary
