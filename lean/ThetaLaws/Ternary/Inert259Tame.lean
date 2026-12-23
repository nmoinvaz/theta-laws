/-!
# Law (259), Proposition C, case B2: the tame quotient of order 32

`inert-259.md`, Proposition C, case B2. `Γ = ⟨φ, t | t⁴, φ⁸, φtφ⁻¹ = t^q⟩`, a finite quotient of the tame group of
`ℚ_q`, has the element `t^k φ^a` as `8k + a`. `V ⊂ 𝔽₂³` is the sum-zero plane, `φ` swaps the last two coordinates, and the
classes are `ξ(g) = (y₁(g), y₂(g), y₂(φ⁻¹gφ))` on the subgroup `H` of even `φ`-exponent, with `y₁(φ) = u`,
`y₂(t) = t₂`, `y₂(φ²) = ν`. A case is the pair `(ξ, ξ')` of the classes `0` and `λ = (u, u, 1)`: A is `(0, λ)`, B1 is
`(λ, 0)` and B2 is `(λ, λ)`.

`b'_L = b₁ + b₂` solves `db₁ = y₁ ∪ y₁'` on `Γ` and `db₂ = y₂ ∪ y₂'` on `H`; `hom_form` shows that every solution is
a particular one plus a character, so four bits give each. `b = Cor b'_L` satisfies `db = ξ ∪ ξ'` and `M* = ψ ∪ b + c* ∪ ξ'`
with `c* = (1 + ω)ξ` is a 2-cocycle. The invariant `ε` is the central bit of the relation word `φ t φ⁻¹ t^{-q}` in the
extension of `Γ` by `M*`. `tame_all` proves, at `q mod 8 = 1, 3, 5, 7`, for the three cases and `u = 0, 1`, and for every
`b₁, b₂`, that `ε = b₁(t) + τ`, with `τ = 1` exactly in case B2 with `u = 1`.
-/

namespace ThetaLaws.Ternary.Inert259Tame

def idx (k a : Nat) : Nat := 8 * (k % 4) + a % 8
def gk (g : Nat) : Nat := g / 8
def ga (g : Nat) : Nat := g % 8
def pw (q a : Nat) : Nat := q ^ a % 4

/-- the product in `Γ` -/
def mul (q g h : Nat) : Nat := idx (gk g + gk h * pw q (ga g)) (ga g + ga h)

def phi : Nat := 1
def phiInv : Nat := 7
def tt : Nat := 8
def tInv : Nat := 24

abbrev Cls := Nat × Nat × Nat

def y1 (c : Cls) (g : Nat) : Nat := c.1 * (ga g % 2) % 2
def y2 (c : Cls) (g : Nat) : Nat := (c.2.2 * gk g + c.2.1 * (ga g / 2)) % 2

/-- `ξ(g)` as a vector of `𝔽₂³` -/
def xi (q : Nat) (c : Cls) (g : Nat) : Nat × Nat × Nat :=
  if ga g % 2 = 0 then (y1 c g, y2 c g, y2 c (mul q (mul q phiInv g) phi))
  else (y1 c g, y2 c (mul q g phi), y2 c (mul q phiInv g))

def perm (g : Nat) (v : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if ga g % 2 = 0 then v else (v.1, v.2.2, v.2.1)

def rot (v : Nat × Nat × Nat) : Nat × Nat × Nat := (v.2.2, v.1, v.2.1)

def dot (x y : Nat × Nat × Nat) : Nat := (x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2) % 2

def zero : Cls := (0, 0, 0)
def lam (u : Nat) : Cls := (u, u, 1)

/-- the particular solution of `db = χ ∪ χ'` for the character `a ↦ a mod 2` -/
def binom2 (z : Nat) : Nat := z * (z - 1) / 2 % 2

def zv (c : Cls) (g : Nat) : Nat := (c.2.2 * gk g + c.2.1 * (ga g / 2)) % 4

/-- the cases `0` A, `1` B1, `2` B2: the pair `(ξ, ξ')` at `u` -/
def pair (case u : Nat) : Cls × Cls :=
  if case = 0 then (zero, lam u) else if case = 1 then (lam u, zero) else (lam u, lam u)

def sol1 (case u g : Nat) : Nat :=
  ((pair case u).1.1 * (pair case u).2.1 * binom2 (ga g)) % 2

def sol2 (case u g : Nat) : Nat := if case = 2 then binom2 (zv (lam u) g) else 0

/-- a solution of `db₁ = y₁ ∪ y₁'` is `sol1` plus a character with values `d₁ₜ` at `t`, `d₁φ` at `φ` -/
def b1p (case u d1t d1p g : Nat) : Nat := (sol1 case u g + gk g * d1t + ga g * d1p) % 2

def b2p (case u d2t d2p g : Nat) : Nat :=
  if ga g % 2 = 0 then (sol2 case u g + gk g * d2t + (ga g / 2) * d2p) % 2 else 0

/-- `B₁` read at the elements of `Γ`, mod 2 -/
def w1 (B : Nat → Nat) (g : Nat) : Nat := B (g % 32) % 2

/-- `B₂` read at the elements of `H` -/
def w2 (B : Nat → Nat) (g : Nat) : Nat := if ga g % 2 = 0 then B (g % 32) % 2 else 0

def bfun (q : Nat) (B1 B2 : Nat → Nat) (g : Nat) : Nat :=
  if ga g % 2 = 0 then (B1 g + B2 g + B2 (mul q (mul q phiInv g) phi)) % 2
  else (B1 g + B2 (mul q g phi) + B2 (mul q phiInv g)) % 2

def ffun (q : Nat) (c c' : Cls) (B : Nat → Nat) (g h : Nat) : Nat :=
  ((ga g % 2) * B h + dot (rot (xi q c g)) (perm g (xi q c' h))) % 2

def emul (q : Nat) (f : Nat → Nat → Nat) (x y : Nat × Nat) : Nat × Nat :=
  (mul q x.1 y.1, (x.2 + y.2 + f x.1 y.1) % 2)

def iter (q : Nat) (f : Nat → Nat → Nat) (w : Nat × Nat) : Nat → Nat × Nat
  | 0 => w
  | n + 1 => iter q f (emul q f w (tInv, f tt tInv)) n

/-- the relation word `φ t φ⁻¹ t^{-q}` in the extension defined by `M*` -/
def word (q q8 : Nat) (f : Nat → Nat → Nat) : Nat × Nat :=
  iter q f (emul q f (emul q f (phi, 0) (tt, 0)) (phiInv, f phi phiInv)) q8


/-! ## The finite check at every solution of the form `sol + character` -/

def tau (case u : Nat) : Nat := if case = 2 ∧ u = 1 then 1 else 0

def allUpTo (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p

theorem allUpTo_iff {n : Nat} {p : Nat → Bool} : allUpTo n p = true ↔ ∀ i, i < n → p i = true := by
  unfold allUpTo
  rw [List.all_eq_true]
  simp [List.mem_range]

/-- `M*` is a 2-cocycle on the elements `g, h < 32` and `k < 8` -/
def cocyD (q : Nat) (f : Nat → Nat → Nat) : Bool :=
  allUpTo 32 fun g => allUpTo 32 fun h => allUpTo 8 fun k =>
    (f h k + f (mul q g h) k + f g (mul q h k) + f g h) % 2 == 0

/-- at the solution `sol + (d₁ₜ, d₁φ, d₂ₜ, d₂φ)` of the case at `q`: `db = ξ ∪ ξ'` -/
def chkDb (q case u d1t d1p d2t d2p : Nat) : Bool :=
  let ca := (pair case u).1
  let cb := (pair case u).2
  let B := bfun q (w1 (b1p case u d1t d1p)) (w2 (b2p case u d2t d2p))
  allUpTo 32 fun g => allUpTo 32 fun h =>
    (B g + B h + B (mul q g h)) % 2 == dot (xi q ca g) (perm g (xi q cb h))

/-- the relation word is trivial in `Γ` and its central bit is `ε = b₁(t) + τ` -/
def chkWord (q q8 case u d1t d1p d2t d2p : Nat) : Bool :=
  let f := ffun q (pair case u).1 (pair case u).2 (bfun q (w1 (b1p case u d1t d1p)) (w2 (b2p case u d2t d2p)))
  (word q q8 f).1 == 0 && (word q q8 f).2 == (d1t + tau case u) % 2

def chkQ (q : Nat) : Bool :=
  allUpTo 3 fun case => allUpTo 2 fun u => allUpTo 2 fun d1t => allUpTo 2 fun d1p =>
    allUpTo 2 fun d2t => allUpTo 2 fun d2p =>
      chkDb q case u d1t d1p d2t d2p && chkWord q q case u d1t d1p d2t d2p

def cocQ (q : Nat) : Bool :=
  allUpTo 3 fun case => allUpTo 2 fun u =>
    cocyD q (ffun q (pair case u).1 (pair case u).2
      (bfun q (w1 (b1p case u 0 0)) (w2 (b2p case u 0 0))))

def solQ (q : Nat) : Bool :=
  allUpTo 3 fun case => allUpTo 2 fun u => allUpTo 32 fun g => allUpTo 32 fun h =>
    ((xi q (pair case u).1 g).1 + (xi q (pair case u).1 g).2.1 + (xi q (pair case u).1 g).2.2) % 2 == 0 &&
    ((xi q (pair case u).2 g).1 + (xi q (pair case u).2 g).2.1 + (xi q (pair case u).2 g).2.2) % 2 == 0 &&
    (sol1 case u g + sol1 case u h + sol1 case u (mul q g h)) % 2 == y1 (pair case u).1 g * y1 (pair case u).2 h % 2 &&
    (ga g % 2 != 0 || ga h % 2 != 0 ||
      (sol2 case u g + sol2 case u h + sol2 case u (mul q g h)) % 2 == y2 (pair case u).1 g * y2 (pair case u).2 h % 2)


set_option maxRecDepth 100000

theorem sol_1 : solQ 1 = true := by decide +kernel
theorem sol_3 : solQ 3 = true := by decide +kernel
theorem sol_5 : solQ 5 = true := by decide +kernel
theorem sol_7 : solQ 7 = true := by decide +kernel
theorem coc_1 : cocQ 1 = true := by decide +kernel
theorem coc_3 : cocQ 3 = true := by decide +kernel
theorem coc_5 : cocQ 5 = true := by decide +kernel
theorem coc_7 : cocQ 7 = true := by decide +kernel
theorem chk_1 : chkQ 1 = true := by decide +kernel
theorem chk_3 : chkQ 3 = true := by decide +kernel
theorem chk_5 : chkQ 5 = true := by decide +kernel
theorem chk_7 : chkQ 7 = true := by decide +kernel

/-! ## Every solution is a particular one plus a character -/

theorem mul_zero_zero (q : Nat) : mul q 0 0 = 0 := by simp [mul, idx, gk, ga]

theorem mul_lt (q g h : Nat) : mul q g h < 32 := by unfold mul idx; omega

theorem ga_mul (q g h : Nat) : ga (mul q g h) = (ga g + ga h) % 8 := by unfold mul idx ga; omega

theorem mul_step_a (q a : Nat) (h : a < 7) : mul q a 1 = a + 1 := by
  simp only [mul, idx, gk, ga]
  have : a / 8 = 0 := by omega
  have : 1 / 8 = 0 := by omega
  simp [*]
  omega

theorem mul_step_t (q k : Nat) (h : k < 3) : mul q (8 * k) 8 = 8 * (k + 1) := by
  simp only [mul, idx, gk, ga, pw]
  have e1 : 8 * k / 8 = k := by omega
  have e2 : 8 * k % 8 = 0 := by omega
  rw [e1, e2]
  simp
  omega

theorem mul_split (q g : Nat) (h : g < 32) : mul q (8 * (g / 8)) (g % 8) = g := by
  simp only [mul, idx, gk, ga, pw]
  have e1 : 8 * (g / 8) / 8 = g / 8 := by omega
  have e2 : 8 * (g / 8) % 8 = 0 := by omega
  have e3 : g % 8 / 8 = 0 := by omega
  rw [e1, e2, e3]
  simp
  omega

theorem hom_all (q : Nat) (δ : Nat → Nat) (hδ : ∀ g, g < 32 → ∀ h, h < 32 → (δ g + δ h + δ (mul q g h)) % 2 = 0) :
    ∀ g, g < 32 → δ g % 2 = (gk g * δ 8 + ga g * δ 1) % 2 := by
  have z := hδ 0 (by decide) 0 (by decide)
  rw [mul_zero_zero] at z
  have sa : ∀ a, a < 8 → δ a % 2 = (a * δ 1) % 2 := by
    intro a
    induction a with
    | zero => intro _; omega
    | succ a ih =>
      intro ha
      have h1 := hδ a (by omega) 1 (by omega)
      rw [mul_step_a q a (by omega)] at h1
      have := ih (by omega)
      rw [Nat.add_mul]
      omega
  have st : ∀ k, k < 4 → δ (8 * k) % 2 = (k * δ 8) % 2 := by
    intro k
    induction k with
    | zero => intro _; simp only [Nat.mul_zero, Nat.zero_mul]; omega
    | succ k ih =>
      intro hk
      have h1 := hδ (8 * k) (by omega) 8 (by omega)
      rw [mul_step_t q k (by omega)] at h1
      have := ih (by omega)
      rw [Nat.add_mul]
      omega
  intro g hg
  have h1 := hδ (8 * (g / 8)) (by omega) (g % 8) (by omega)
  rw [mul_split q g hg] at h1
  have a1 := st (g / 8) (by omega)
  have a2 := sa (g % 8) (by omega)
  simp only [gk, ga]
  omega

theorem mul_step_even (q j : Nat) (h : j < 3) : mul q (2 * j) 2 = 2 * (j + 1) := by
  simp only [mul, idx, gk, ga]
  have e1 : 2 * j / 8 = 0 := by omega
  rw [e1]
  simp
  omega

theorem hom_even (q : Nat) (δ : Nat → Nat)
    (hδ : ∀ g, g < 32 → ∀ h, h < 32 → ga g % 2 = 0 → ga h % 2 = 0 → (δ g + δ h + δ (mul q g h)) % 2 = 0) :
    ∀ g, g < 32 → ga g % 2 = 0 → δ g % 2 = (gk g * δ 8 + (ga g / 2) * δ 2) % 2 := by
  have se : ∀ j, j < 4 → δ (2 * j) % 2 = (j * δ 2) % 2 := by
    intro j
    induction j with
    | zero =>
      intro _
      have z := hδ 0 (by decide) 0 (by decide) (by decide) (by decide)
      rw [mul_zero_zero] at z
      simp only [Nat.mul_zero, Nat.zero_mul]
      omega
    | succ j ih =>
      intro hj
      have h1 := hδ (2 * j) (by omega) 2 (by omega) (by simp only [ga]; omega) (by decide)
      rw [mul_step_even q j (by omega)] at h1
      have := ih (by omega)
      rw [Nat.add_mul]
      omega
  have st : ∀ k, k < 4 → δ (8 * k) % 2 = (k * δ 8) % 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      have z := hδ 0 (by decide) 0 (by decide) (by decide) (by decide)
      rw [mul_zero_zero] at z
      simp only [Nat.mul_zero, Nat.zero_mul]
      omega
    | succ k ih =>
      intro hk
      have h1 := hδ (8 * k) (by omega) 8 (by omega) (by simp only [ga]; omega) (by decide)
      rw [mul_step_t q k (by omega)] at h1
      have := ih (by omega)
      rw [Nat.add_mul]
      omega
  intro g hg he
  have h1 := hδ (8 * (g / 8)) (by omega) (g % 8) (by omega) (by simp only [ga]; omega) (by simp only [ga] at he ⊢; omega)
  rw [mul_split q g hg] at h1
  have a1 := st (g / 8) (by omega)
  have a2 := se (g % 8 / 2) (by simp only [ga] at he; omega)
  have e : 2 * (g % 8 / 2) = g % 8 := by simp only [ga] at he; omega
  rw [e] at a2
  simp only [gk, ga]
  omega

/-! ## The theorem -/

theorem shift_core (x1 x2 x3 x4 z a b y1 y2 y3 y4 y5 y6 : Nat) (la : a < 2) (lb : b < 2)
    (hga : z = (a + b) % 2) (hb : (y3 + y1 + y5) % 2 = (y4 + y2 + y6) % 2)
    (e : ((b * y2 + x1) % 2 + (z * y2 + x2) % 2 + (a * y6 + x3) % 2 + (a * y4 + x4) % 2) % 2 = 0) :
    ((b * y1 + x1) % 2 + (z * y1 + x2) % 2 + (a * y5 + x3) % 2 + (a * y3 + x4) % 2) % 2 = 0 := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
    simp at hga <;> subst hga <;> simp only [Nat.zero_mul, Nat.one_mul] at e ⊢ <;> omega

theorem cocycle_shift (q : Nat) (c c' : Cls) (B B0 : Nat → Nat)
    (hB : ∀ g, g < 32 → ∀ h, h < 32 → (B g + B h + B (mul q g h)) % 2 = (B0 g + B0 h + B0 (mul q g h)) % 2)
    (h0 : cocyD q (ffun q c c' B0) = true) : cocyD q (ffun q c c' B) = true := by
  simp only [cocyD, allUpTo_iff, beq_iff_eq] at h0 ⊢
  intro g hg h hh k hk
  have e := h0 g hg h hh k hk
  have hb := hB h hh k (by omega)
  have la : ga g % 2 < 2 := Nat.mod_lt _ (by decide)
  have lb : ga h % 2 < 2 := Nat.mod_lt _ (by decide)
  have hga : ga (mul q g h) % 2 = (ga g % 2 + ga h % 2) % 2 := by rw [ga_mul]; omega
  simp only [ffun] at e ⊢
  generalize dot (rot (xi q c h)) (perm h (xi q c' k)) = x1 at e ⊢
  generalize dot (rot (xi q c (mul q g h))) (perm (mul q g h) (xi q c' k)) = x2 at e ⊢
  generalize dot (rot (xi q c g)) (perm g (xi q c' (mul q h k))) = x3 at e ⊢
  generalize dot (rot (xi q c g)) (perm g (xi q c' h)) = x4 at e ⊢
  generalize ga (mul q g h) % 2 = z at hga e ⊢
  generalize ga g % 2 = a at la hga e ⊢
  generalize ga h % 2 = b at lb hga e ⊢
  generalize B k = y1 at hb e ⊢
  generalize B0 k = y2 at hb e ⊢
  generalize B h = y3 at hb e ⊢
  generalize B0 h = y4 at hb e ⊢
  generalize B (mul q h k) = y5 at hb e ⊢
  generalize B0 (mul q h k) = y6 at hb e ⊢
  exact shift_core x1 x2 x3 x4 z a b y1 y2 y3 y4 y5 y6 la lb hga hb e

theorem sol_get {q : Nat} (h : solQ q = true) {case u : Nat} (hc : case < 3) (hu : u < 2) {g : Nat} (hg : g < 32)
    {h' : Nat} (hh : h' < 32) :
    (sol1 case u g + sol1 case u h' + sol1 case u (mul q g h')) % 2 =
        y1 (pair case u).1 g * y1 (pair case u).2 h' % 2 ∧
      (ga g % 2 = 0 → ga h' % 2 = 0 →
        (sol2 case u g + sol2 case u h' + sol2 case u (mul q g h')) % 2 =
          y2 (pair case u).1 g * y2 (pair case u).2 h' % 2) := by
  simp only [solQ, allUpTo_iff, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  have := h case hc u hu g hg h' hh
  obtain ⟨⟨⟨-, -⟩, e1⟩, e2⟩ := this
  refine ⟨e1, fun a b => ?_⟩
  rcases e2 with (e2 | e2) | e2
  · exact absurd a e2
  · exact absurd b e2
  · exact e2

theorem chk_get {q : Nat} (h : chkQ q = true) {case u d1t d1p d2t d2p : Nat} (hc : case < 3) (hu : u < 2)
    (a : d1t < 2) (b : d1p < 2) (c : d2t < 2) (d : d2p < 2) :
    chkDb q case u d1t d1p d2t d2p = true ∧ chkWord q q case u d1t d1p d2t d2p = true := by
  simp only [chkQ, allUpTo_iff, Bool.and_eq_true] at h
  exact h case hc u hu d1t a d1p b d2t c d2p d

theorem coc_get {q : Nat} (h : cocQ q = true) {case u : Nat} (hc : case < 3) (hu : u < 2) :
    cocyD q (ffun q (pair case u).1 (pair case u).2
      (bfun q (w1 (b1p case u 0 0)) (w2 (b2p case u 0 0)))) = true := by
  simp only [cocQ, allUpTo_iff] at h
  exact h case hc u hu

theorem db_get {q case u d1t d1p d2t d2p : Nat} (h : chkDb q case u d1t d1p d2t d2p = true) {g h' : Nat}
    (hg : g < 32) (hh : h' < 32) :
    (bfun q (w1 (b1p case u d1t d1p)) (w2 (b2p case u d2t d2p)) g +
        bfun q (w1 (b1p case u d1t d1p)) (w2 (b2p case u d2t d2p)) h' +
        bfun q (w1 (b1p case u d1t d1p)) (w2 (b2p case u d2t d2p)) (mul q g h')) % 2 =
      dot (xi q (pair case u).1 g) (perm g (xi q (pair case u).2 h')) := by
  simp only [chkDb, allUpTo_iff, beq_iff_eq] at h
  exact h g hg h' hh

theorem sol_small : ∀ case, case < 3 → ∀ u, u < 2 →
    sol1 case u 8 = 0 ∧ sol1 case u 1 = 0 ∧ sol2 case u 8 = 0 ∧ sol2 case u 2 = 0 := by decide

theorem pm (a d x : Nat) : (x + a * (d % 2)) % 2 = (x + a * d) % 2 := by
  simp [Nat.add_mod, Nat.mul_mod]

theorem pm' (a d : Nat) : a * (d % 2) % 2 = a * d % 2 := by
  have := pm a d 0
  simpa only [Nat.zero_add] using this

/-- Proposition C, case B2: at `q mod 8 = 1, 3, 5, 7` and in each of the cases A, B1, B2 (`case = 0, 1, 2`) at `u = 0, 1`, for
every `b₁, b₂` with `db₁ = y₁ ∪ y₁'` on `Γ` and `db₂ = y₂ ∪ y₂'` on `H`, the cochain `b = Cor(b₁ + b₂)` gives a 2-cocycle `M*`,
the relation word is trivial in `Γ` and its central bit is `ε = b₁(t) + τ` -/
theorem tame_all {q case u : Nat} (hq : q = 1 ∨ q = 3 ∨ q = 5 ∨ q = 7) (hc : case < 3) (hu : u < 2)
    (B1 B2 : Nat → Nat)
    (h1 : ∀ g, g < 32 → ∀ h, h < 32 →
      (B1 g + B1 h + B1 (mul q g h)) % 2 = y1 (pair case u).1 g * y1 (pair case u).2 h % 2)
    (h2 : ∀ g, g < 32 → ∀ h, h < 32 → ga g % 2 = 0 → ga h % 2 = 0 →
      (B2 g + B2 h + B2 (mul q g h)) % 2 = y2 (pair case u).1 g * y2 (pair case u).2 h % 2) :
    cocyD q (ffun q (pair case u).1 (pair case u).2 (bfun q (w1 B1) (w2 B2))) = true ∧
      (word q q (ffun q (pair case u).1 (pair case u).2 (bfun q (w1 B1) (w2 B2)))).1 = 0 ∧
      (word q q (ffun q (pair case u).1 (pair case u).2 (bfun q (w1 B1) (w2 B2)))).2 = (B1 8 + tau case u) % 2 := by
  have hS : solQ q = true := by
    rcases hq with rfl | rfl | rfl | rfl
    · exact sol_1
    · exact sol_3
    · exact sol_5
    · exact sol_7
  have hC : cocQ q = true := by
    rcases hq with rfl | rfl | rfl | rfl
    · exact coc_1
    · exact coc_3
    · exact coc_5
    · exact coc_7
  have hK : chkQ q = true := by
    rcases hq with rfl | rfl | rfl | rfl
    · exact chk_1
    · exact chk_3
    · exact chk_5
    · exact chk_7
  have hd1 : ∀ g, g < 32 → ∀ h, h < 32 →
      ((B1 g + sol1 case u g) % 2 + (B1 h + sol1 case u h) % 2 + (B1 (mul q g h) + sol1 case u (mul q g h)) % 2) % 2 = 0 := by
    intro g hg h hh
    have a := h1 g hg h hh
    have b := (sol_get hS hc hu hg hh).1
    generalize y1 (pair case u).1 g * y1 (pair case u).2 h % 2 = R at a b
    omega
  have hd2 : ∀ g, g < 32 → ∀ h, h < 32 → ga g % 2 = 0 → ga h % 2 = 0 →
      ((B2 g + sol2 case u g) % 2 + (B2 h + sol2 case u h) % 2 + (B2 (mul q g h) + sol2 case u (mul q g h)) % 2) % 2 = 0 := by
    intro g hg h hh e1 e2
    have a := h2 g hg h hh e1 e2
    have b := (sol_get hS hc hu hg hh).2 e1 e2
    generalize y2 (pair case u).1 g * y2 (pair case u).2 h % 2 = R at a b
    omega
  have F1 := hom_all q (fun x => (B1 x + sol1 case u x) % 2) hd1
  have F2 := hom_even q (fun x => (B2 x + sol2 case u x) % 2) hd2
  obtain ⟨s8, s1, t8, t2⟩ := sol_small case hc u hu
  have E1 : w1 B1 = w1 (b1p case u (B1 8 % 2) (B1 1 % 2)) := by
    funext g
    have hm : g % 32 < 32 := Nat.mod_lt _ (by decide)
    have f := F1 (g % 32) hm
    simp only [s8, s1, Nat.add_zero] at f
    have p1 := pm' (gk (g % 32)) (B1 8)
    have p2 := pm' (ga (g % 32)) (B1 1)
    simp only [w1, b1p]
    omega
  have E2 : w2 B2 = w2 (b2p case u (B2 8 % 2) (B2 2 % 2)) := by
    funext g
    have hm : g % 32 < 32 := Nat.mod_lt _ (by decide)
    have hga : ga (g % 32) = ga g := by simp only [ga]; omega
    simp only [w2, b2p, hga]
    by_cases he : ga g % 2 = 0
    · have f := F2 (g % 32) hm (by rw [hga]; exact he)
      simp only [t8, t2, Nat.add_zero] at f
      have p1 := pm' (gk (g % 32)) (B2 8)
      have p2 := pm' (ga (g % 32) / 2) (B2 2)
      rw [hga] at f p2
      simp only [he, ite_true]
      omega
    · simp [he]
  rw [E1, E2]
  have dP := chk_get hK hc hu (Nat.mod_lt (B1 8) (by decide)) (Nat.mod_lt (B1 1) (by decide))
    (Nat.mod_lt (B2 8) (by decide)) (Nat.mod_lt (B2 2) (by decide))
  have dZ := chk_get hK hc hu (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 2)
  refine ⟨cocycle_shift q _ _ _ _ (fun g hg h hh => ?_) (coc_get hC hc hu), ?_⟩
  · rw [db_get dP.1 hg hh, db_get dZ.1 hg hh]
  · have := dP.2
    simp only [chkWord, Bool.and_eq_true, beq_iff_eq] at this
    refine ⟨this.1, ?_⟩
    rw [this.2]
    omega

end ThetaLaws.Ternary.Inert259Tame

#print axioms ThetaLaws.Ternary.Inert259Tame.hom_all
#print axioms ThetaLaws.Ternary.Inert259Tame.hom_even
#print axioms ThetaLaws.Ternary.Inert259Tame.cocycle_shift
#print axioms ThetaLaws.Ternary.Inert259Tame.sol_3
#print axioms ThetaLaws.Ternary.Inert259Tame.coc_3
#print axioms ThetaLaws.Ternary.Inert259Tame.chk_3
#print axioms ThetaLaws.Ternary.Inert259Tame.tame_all
