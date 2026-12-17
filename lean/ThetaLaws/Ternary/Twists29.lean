import ThetaLaws.Ternary.Twists45

/-!
# Law (29): `twists-29.md`, Steps 3–4

`E: y² = x³ + 1`. With `Λ₊(d) = L(E^{(d)}, 1)√d/Ω⁺` and `Λ₋(n) = L(E^{(-n)}, 1)√n/Ω⁻`, the first two lines of (29)
read `4(3 - (d/3)) Λ₊(d) = c₂ (J(d) - 2K(d))²` and `4(3 - (n/3)) Λ₋(n) = (I(n) - J(n))²`. Waldspurger's corollary
makes `Λ/a²` constant on each class of `ℚ₂^×/□ × ℚ₃^×/□`; here the counts `I, J, K` are recomputed at one `d`
per class and the constants checked exactly. The values of `r` from PARI's modular symbols, and `w(1) = 2/3`, are
data under `ModSym29`.
-/

namespace ThetaLaws.Ternary

/-! ## The counts -/

def Iform (x y z : Int) : Int := x * x + y * y + 36 * (z * z)
def Jform (x y z : Int) : Int := x * x + 4 * (y * y) + 9 * (z * z)
def Kform (x y z : Int) : Int := x * x + 9 * (y * y) + 16 * (z * z)

/-- `I(n) = #{n = x² + y² + 36z²}`, over `[-n, n]³`; `J` and `K` are those of `Orbit.lean` -/
def I (n : Nat) : Int := cnt3 Iform n n

theorem I_box_all {n : Nat} {x y z : Int} (h : Iform x y z = n) : x.natAbs ≤ n ∧ y.natAbs ≤ n ∧ z.natAbs ≤ n := by
  unfold Iform at h
  have := natAbs_le_sq x; have := natAbs_le_sq y; have := natAbs_le_sq z
  have := sq_nonneg x; have := sq_nonneg y; have := sq_nonneg z; omega

theorem I_box {n : Nat} (hn : n ≤ 86) : I n = cntBox Iform n 9 9 1 := by
  apply cntBox_eq _ (fun x y z h => I_box_all h)
  intro x y z h; unfold Iform at h
  have := sq_nonneg x; have := sq_nonneg y; have := sq_nonneg z
  exact ⟨natAbs_le_of_sq (c := 1) (K := 1) (n := n) (by decide) (by omega) (by push_cast; omega),
    natAbs_le_of_sq (c := 1) (K := 1) (n := n) (by decide) (by omega) (by push_cast; omega),
    natAbs_le_of_sq (c := 36) (K := 1) (n := n) (by decide) (by omega) (by push_cast; omega)⟩

theorem J_box' {n : Nat} (hn : n ≤ 86) : J n = cntBox Jform n 9 4 3 := by
  apply cntBox_eq _ (fun x y z h => J_box h)
  intro x y z h
  have := sq_nonneg x; have := sq_nonneg y; have := sq_nonneg z
  exact ⟨natAbs_le_of_sq (c := 1) (K := 1) (n := n) (by decide) (by omega) (by push_cast; omega),
    natAbs_le_of_sq (c := 4) (K := 1) (n := n) (by decide) (by omega) (by push_cast; omega),
    natAbs_le_of_sq (c := 9) (K := 1) (n := n) (by decide) (by omega) (by push_cast; omega)⟩

theorem K_box' {n : Nat} (hn : n ≤ 86) : K n = cntBox Kform n 9 3 2 := by
  apply cntBox_eq _ (fun x y z h => K_box h)
  intro x y z h
  have := sq_nonneg x; have := sq_nonneg y; have := sq_nonneg z
  exact ⟨natAbs_le_of_sq (c := 1) (K := 1) (n := n) (by decide) (by omega) (by push_cast; omega),
    natAbs_le_of_sq (c := 9) (K := 1) (n := n) (by decide) (by omega) (by push_cast; omega),
    natAbs_le_of_sq (c := 16) (K := 1) (n := n) (by decide) (by omega) (by push_cast; omega)⟩

/-! ## The classes -/

/-- `(n/3)` -/
def leg3 (n : Nat) : Int := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- the Tamagawa number at 2 of `E^{(d)}`: 3 at `d ≡ 1 (mod 8)`, else 1 -/
def c2 (d : Nat) : Int := if d % 8 = 1 then 3 else 1

/-- the class of squarefree `n > 0` prime to 3 in `ℚ₂^×/□ × ℚ₃^×/□`: whether `n` is even, its odd part mod 8, and
`n mod 3` -/
def cls29 (n : Nat) : Bool × Nat × Nat := (n % 2 == 0, oddPart n % 8, n % 3)

/-- the 4 classes of the first line, `d ≡ 1 (mod 4)` -/
def classes29a : List (Bool × Nat × Nat) := [1, 5].flatMap fun o => [1, 2].map fun t => (false, o, t)

/-- the 12 classes of the second line, `n ≢ 3 (mod 4)` -/
def classes29b : List (Bool × Nat × Nat) :=
  classes29a ++ [1, 3, 5, 7].flatMap fun o => [1, 2].map fun t => (true, o, t)

/-! ## Step 4: one `d` per class -/

/-- first line: `d`, `w(d)`, `r = L(E^{(d)}, 1)√d/Ω⁺`. At `d > 1`, `w(d) = J(d) - 2K(d)`. -/
def table29a : List (Nat × Rat × Rat) := [(1, 2/3, 1/6), (5, 4, 1), (13, 4, 2), (17, 4, 3)]

/-- second line: `n`, `I(n) - J(n)`, `r = L(E^{(-n)}, 1)√|D|/Ω⁻` with `D = -4n` -/
def table29b : List (Nat × Int × Rat) :=
  [(1, 2, 1), (5, 4, 2), (13, -4, 4), (17, -4, 2), (2, 4, 2), (10, 4, 4), (14, -8, 8), (22, -8, 16),
   (34, -4, 4), (46, 8, 16), (74, -8, 8), (86, 16, 32)]

/-- **Step 4, the tables.** First line: at `d = 5, 13, 17`, `w(d) = J(d) - 2K(d)` counted here, and at each row
`4r(3 - (d/3)) = c₂ w(d)²`. Second line: `I(n) - J(n)` counted here and `4r(3 - (n/3))√(n/|D|) = (I - J)²`, with
`√(n/|D|) = ½`. The rows fill the 4 and the 12 classes, each once.
Weaker: the values of `r` and `w(1) = 2/3` are data, not computed; the counts are recomputed. -/
theorem table29_ok :
    table29a.all (fun (d, w, r) => sqfreeB d && d % 3 != 0 &&
        (d == 1 || w == ((cntBox Jform d 9 4 3 - 2 * cntBox Kform d 9 3 2 : Int) : Rat)) &&
        4 * r * ((3 - leg3 d : Int) : Rat) == ((c2 d : Int) : Rat) * w ^ 2) ∧
    table29b.all (fun (n, g, r) => sqfreeB n && n % 3 != 0 && decide (0 < n) &&
        g == cntBox Iform n 9 9 1 - cntBox Jform n 9 4 3 &&
        4 * r * ((3 - leg3 n : Int) : Rat) * (1 / 2) == (g : Rat) ^ 2 && g != 0) ∧
    (table29a.map fun row => cls29 row.1).Perm classes29a ∧ (table29b.map fun row => cls29 row.1).Perm classes29b := by
  decide +kernel

/-! ## The cited theorems -/

/-- **Waldspurger's theorem in Purkait's form** (Purkait, LMS J. Comput. Math. 16 (2013), Corollary 5.2,
[arXiv:1208.4329](https://arxiv.org/abs/1208.4329)), applied to `w ∈ S_{3/2}(576, φ')` and to
`G = Σ (I - J) qⁿ ∈ S_{3/2}(144, φ)`: on each class of `ℚ₂^×/□ × ℚ₃^×/□`, `a(n₁)² Λ(n₂) = a(n₂)² Λ(n₁)`. It stands
also for the memberships of `twists-29.md`, Steps 1–2 (PARI's Hecke matrices, Sturm's bound, Siegel's theorem
and Purkait's Theorem 2), and for Serre's description of the classes by `cls29`. -/
def Waldspurger29 (Λp Λm w : Nat → Rat) : Prop :=
  (∀ n₁ n₂ : Nat, Sqfree n₁ → Sqfree n₂ → n₁ % 4 = 1 → n₂ % 4 = 1 → n₁ % 3 ≠ 0 → n₂ % 3 ≠ 0 →
    cls29 n₁ = cls29 n₂ → w n₁ ^ 2 * Λp n₂ = w n₂ ^ 2 * Λp n₁) ∧
  (∀ n₁ n₂ : Nat, Sqfree n₁ → Sqfree n₂ → 0 < n₁ → 0 < n₂ → n₁ % 4 ≠ 3 → n₂ % 4 ≠ 3 → n₁ % 3 ≠ 0 → n₂ % 3 ≠ 0 →
    cls29 n₁ = cls29 n₂ → ((I n₁ - J n₁ : Int) : Rat) ^ 2 * Λm n₂ = ((I n₂ - J n₂ : Int) : Rat) ^ 2 * Λm n₁)

/-- **Step 1 of `twists-29.md`** (PARI, with Sturm's bound): `w`, the `φ'` part of `G₁ = Σ (J - 2K) qⁿ`, has
`w(d) = J(d) - 2K(d)` at odd squarefree `d > 1` and `w(1) = 2/3`. -/
def Step1w (w : Nat → Rat) : Prop :=
  w 1 = 2 / 3 ∧ ∀ d : Nat, Sqfree d → d % 2 = 1 → 1 < d → w d = ((J d - 2 * K d : Int) : Rat)

/-- **Birch's formula with PARI's modular symbols** (`check29.py`, part 4): at the representatives,
`Λ₊(d) = r` and `Λ₋(n) = r √(n/|D|) = r/2`. -/
def ModSym29 (Λp Λm : Nat → Rat) : Prop :=
  (∀ row ∈ table29a, Λp row.1 = row.2.2) ∧ (∀ row ∈ table29b, Λm row.1 = row.2.2 / 2)

/-! ## The first two lines of (29) -/

theorem cls29_mem_a {d : Nat} (h4 : d % 4 = 1) (h3 : d % 3 ≠ 0) : cls29 d ∈ classes29a := by
  have hc : cls29 d = (false, d % 8, d % 3) := by unfold cls29 oddPart; simp [show d % 2 ≠ 0 by omega]
  rw [hc]
  rcases (by omega : d % 8 = 1 ∨ d % 8 = 5) with h | h <;> rcases (by omega : d % 3 = 1 ∨ d % 3 = 2) with t | t <;>
    rw [h, t] <;> decide

theorem cls29_mem_b {n : Nat} (hs : Sqfree n) (h4 : n % 4 ≠ 3) (h3 : n % 3 ≠ 0) : cls29 n ∈ classes29b := by
  have h4' : n % 4 ≠ 0 := fun h => by have := hs 2 (Nat.dvd_of_mod_eq_zero h); omega
  unfold cls29 oddPart
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with e | e
  · simp only [e, ↓reduceIte]
    rcases (by omega : n / 2 % 8 = 1 ∨ n / 2 % 8 = 3 ∨ n / 2 % 8 = 5 ∨ n / 2 % 8 = 7) with o | o | o | o <;>
      rcases (by omega : n % 3 = 1 ∨ n % 3 = 2) with t | t <;> rw [o, t] <;> decide
  · have : (n % 2 == 0) = false := by simp [e]
    simp only [this, show n % 2 ≠ 0 by omega, ↓reduceIte]
    rcases (by omega : n % 8 = 1 ∨ n % 8 = 5) with o | o <;>
      rcases (by omega : n % 3 = 1 ∨ n % 3 = 2) with t | t <;> rw [o, t] <;> decide

theorem leg3_ne {n : Nat} (h3 : n % 3 ≠ 0) : ((3 - leg3 n : Int) : Rat) ≠ 0 := by
  unfold leg3
  by_cases a : n % 3 = 1
  · simp only [a, ↓reduceIte]; decide +kernel
  · simp only [show n % 3 = 2 by omega, ↓reduceIte]; decide +kernel

theorem cls29_eq {e d : Nat} (h : cls29 e = cls29 d) :
    e % 2 = d % 2 ∧ oddPart e % 8 = oddPart d % 8 ∧ e % 3 = d % 3 := by
  unfold cls29 at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, h2, h3⟩
  by_cases a : e % 2 = 0 <;> by_cases b : d % 2 = 0 <;> simp_all <;> omega

theorem table29a_facts : ∀ row ∈ table29a, Sqfree row.1 ∧ row.1 % 4 = 1 ∧ row.1 % 3 ≠ 0 ∧ 0 < row.1 := by
  intro row h
  simp only [table29a, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨sqfree_of_B (by decide) (by decide), by decide, by decide, by decide⟩

/-- `w` at the four representatives: `w(1) = 2/3`, and `J(d) - 2K(d) = 4` at `d = 5, 13, 17` -/
theorem w_table {w : Nat → Rat} (hS : Step1w w) : ∀ row ∈ table29a, w row.1 = row.2.1 := by
  intro row h
  simp only [table29a, List.mem_cons, List.not_mem_nil, or_false] at h
  have e5 : ((J 5 - 2 * K 5 : Int) : Rat) = 4 := by rw [J_box' (by decide), K_box' (by decide)]; decide +kernel
  have e13 : ((J 13 - 2 * K 13 : Int) : Rat) = 4 := by rw [J_box' (by decide), K_box' (by decide)]; decide +kernel
  have e17 : ((J 17 - 2 * K 17 : Int) : Rat) = 4 := by rw [J_box' (by decide), K_box' (by decide)]; decide +kernel
  rcases h with rfl | rfl | rfl | rfl
  · exact hS.1
  · rw [hS.2 5 (sqfree_of_B (by decide) (by decide)) (by decide) (by decide)]; exact e5
  · rw [hS.2 13 (sqfree_of_B (by decide) (by decide)) (by decide) (by decide)]; exact e13
  · rw [hS.2 17 (sqfree_of_B (by decide) (by decide)) (by decide) (by decide)]; exact e17

/-- **(29), first line**: `4(3 - (d/3)) Λ₊(d) = c₂ w(d)²` at every squarefree `d > 0`, `d ≡ 1 (mod 4)`, prime to 3,
and so `= c₂ (J(d) - 2K(d))²` at `d > 1` by `Step1w`.
Weaker: `Λ₊`, `Λ₋` and `w` are any functions that satisfy `Waldspurger29`, `Step1w` and `ModSym29`. -/
theorem law29_first {Λp Λm w : Nat → Rat} (hW : Waldspurger29 Λp Λm w) (hS : Step1w w) (hM : ModSym29 Λp Λm)
    {d : Nat} (hs : Sqfree d) (h4 : d % 4 = 1) (h3 : d % 3 ≠ 0) :
    4 * ((3 - leg3 d : Int) : Rat) * Λp d = ((c2 d : Int) : Rat) * w d ^ 2 := by
  have hc := cls29_mem_a h4 h3
  rw [← table29_ok.2.2.1.mem_iff] at hc
  obtain ⟨row, hrow, hcl⟩ := List.mem_map.1 hc
  have hΛ := hM.1 _ hrow
  have hwe := w_table hS _ hrow
  obtain ⟨f1, f2, f3, _⟩ := table29a_facts _ hrow
  have t := List.all_eq_true.1 table29_ok.1 row hrow
  obtain ⟨e, ww, r⟩ := row
  simp only [Bool.and_eq_true, beq_iff_eq] at t
  have t4 := t.2
  simp only at hΛ hwe f1 f2 f3 hcl
  obtain ⟨e1, e2, e3⟩ := cls29_eq hcl
  have ho : oddPart d = d := by unfold oddPart; simp [show d % 2 ≠ 0 by omega]
  have ho' : oddPart e = e := by unfold oddPart; simp [show e % 2 ≠ 0 by omega]
  have hl : leg3 e = leg3 d := by unfold leg3; rw [e3]
  have hc2 : c2 e = c2 d := by unfold c2; rw [show e % 8 = d % 8 by rw [← ho, ← ho']; exact e2]
  have hw := hW.1 d e hs f1 h4 f2 h3 f3 hcl.symm
  rw [hΛ, hwe] at hw
  rw [hl, hc2] at t4
  have hne : ww ≠ 0 := by
    intro h0; rw [h0] at t4; have := leg3_ne h3
    have hr : r ≠ 0 := by
      intro r0; rw [r0] at hΛ
      simp only [table29a, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow
      rcases hrow with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [r0] at h <;> revert h <;> decide +kernel
    grind
  have h3' := leg3_ne h3
  grind

/-- **(29), first line in counts**: `4(3 - (d/3)) Λ₊(d) = c₂ (J(d) - 2K(d))²` at every squarefree `d > 1`,
`d ≡ 1 (mod 4)`, prime to 3. At `d = 1` it fails: `J(1) - 2K(1) = -2` while `w(1) = 2/3`.
Weaker in the same way as `law29_first`. -/
theorem law29_first_counts {Λp Λm w : Nat → Rat} (hW : Waldspurger29 Λp Λm w) (hS : Step1w w)
    (hM : ModSym29 Λp Λm) {d : Nat} (hs : Sqfree d) (h1 : 1 < d) (h4 : d % 4 = 1) (h3 : d % 3 ≠ 0) :
    4 * ((3 - leg3 d : Int) : Rat) * Λp d = ((c2 d : Int) : Rat) * ((J d - 2 * K d : Int) : Rat) ^ 2 := by
  rw [law29_first hW hS hM hs h4 h3, hS.2 d hs (by omega) h1]

/-- the count at `d = 1`, where the first line needs `w(1)` -/
theorem law29_one : J 1 - 2 * K 1 = -2 := by decide +kernel

/-- **(29), second line**: `4(3 - (n/3)) Λ₋(n) = (I(n) - J(n))²` at every squarefree `n > 0` prime to 3 with
`n ≢ 3 (mod 4)`, odd or even. Weaker in the same way as `law29_first`. -/
theorem law29_second {Λp Λm w : Nat → Rat} (hW : Waldspurger29 Λp Λm w) (hM : ModSym29 Λp Λm) {n : Nat}
    (hs : Sqfree n) (hn : 0 < n) (h4 : n % 4 ≠ 3) (h3 : n % 3 ≠ 0) :
    4 * ((3 - leg3 n : Int) : Rat) * Λm n = ((I n - J n : Int) : Rat) ^ 2 := by
  have hc := cls29_mem_b hs h4 h3
  rw [← table29_ok.2.2.2.mem_iff] at hc
  obtain ⟨row, hrow, hcl⟩ := List.mem_map.1 hc
  have t := List.all_eq_true.1 table29_ok.2.1 row hrow
  have hΛ := hM.2 _ hrow
  obtain ⟨e, g, r⟩ := row
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := t
  have hmem := List.mem_map_of_mem (f := fun row : Nat × Int × Rat => row.1) hrow
  simp only [table29b, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
  have he86 : e ≤ 86 := by omega
  have he4 : e % 4 ≠ 3 := by omega
  obtain ⟨_, _, e3⟩ := cls29_eq hcl
  have hw := hW.2 n e hs (sqfree_of_B t3 t1) hn t3 h4 he4 h3 (by simpa using t2) hcl.symm
  rw [hΛ, I_box he86, J_box' he86, ← t4] at hw
  have hl : leg3 e = leg3 n := by unfold leg3; rw [show e % 3 = n % 3 from e3]
  rw [hl] at t5
  have hne : (g : Rat) ≠ 0 := by exact_mod_cast t6
  have h3' := leg3_ne h3
  simp only at hw
  grind

end ThetaLaws.Ternary
