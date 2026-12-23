/-!
# Law (216): `U(p) mod 4`, the lattice of the principal form

`docs/inert-2.md`, "Hopkins's sum", (216) (there is no page in `proofs/`; the proof is the bullets under the statement). The
proof has three steps:

1. `θ_{[a,-b,c]} = θ_{[a,b,c]}` and Hopkins's Theorem 3.6 (each term is `±Θ_{[R]}` times one number, every `Θ_{[R]} = c`
   even): `U(p) ≡ c(Λ_{Q₀}) (mod 4)`. `theta_inv` proves the symmetry from `y ↦ -y` on the sum over `ℤ²`, `sum_mod4` the
   congruence: the classes are `Q₀` and pairs `Q, Q⁻¹`, so the sum is `w(Q₀)` plus twice a sum of even numbers.
2. `Λ_{Q₀}` has a vector of norm 2, so it is `𝒪_K²` or the lattice of minimum 2 (`hcls`, cited); `c` is `0` at `𝒪_K²` by (214)
   and `c₂` at the other.
3. `Λ_{Q₀} ≅ 𝒪_K²` exactly when `u, v ∈ 𝒪_K²` with `|u|² = 2c`, `|v|² = 2`, `u₁v̄₁ + u₂v̄₂ = -1` exist (`hlat`, the lattice
   step of (214), cited). Here that is proved to be `p = x² + dy²`: in `𝒪_K = ℤ[ω]`, `ω² = ω - c₀`, `d = 4c₀ - 1 ≥ 11` the
   vectors of norm 2 of `𝒪_K²` are `(±1, ±1)` (`norm2_vectors`), so `u = (u₁, -1 - u₁)` up to signs, and
   `2N(u₁) + Tr(u₁) = (p-1)/2`, that is `(2x + y + 1)² + d y² = p` (`exists_iff_rep`).

`law216` joins them: `U(p) ≡ 0 (mod 4)` where `p = x² + dy²` and `U(p) ≡ c₂` otherwise, for the model of the cited facts below.
`four_dvd_163`, `four_dvd_43` and `iff_11` give the page's table from `c₂ = 2, 2, 4, 6, 20` at `d = 11, 19, 43, 67, 163`.

Cited, as hypotheses of `law216`: Hopkins's Theorem 3.6 (`h36`), that `c` is a constant of the class of `Λ_Q` and even
(`hcL`, `heven`), the classification of `Λ_{Q₀}` (`hcls`), `c = 0` at `𝒪_K²` and `c₂` at the other lattice, the lattice
step (`hlat`; `Lattice214.lattice_step` proves it from the primality of the elements of norm `p` and the unimodularity of
the form on `Λ_Q`), and the structure of the classes of discriminant `-p` (`hcl`: `Q₀` and `h - 1` others in pairs `Q, Q⁻¹`).
Not proved: those, and the value of `c₂`. The models `modelA` (`d = 11`, `p = 47 = 6² + 11`) and `modelB` (`p = 7`) meet every
hypothesis; mutants fail without evenness, with a second ambiguous class, and at `d = 7`.
-/

namespace ThetaLaws.Ternary.Hopkins216

open Lean.Grind
open Classical

attribute [local instance] Semiring.natCast Ring.intCast

/-! ## `𝒪_K = ℤ[ω]`, `ω² = ω - c₀` -/

structure O where
  x : Int
  y : Int
deriving DecidableEq

namespace O

def add (z w : O) : O := ⟨z.x + w.x, z.y + w.y⟩
def neg (z : O) : O := ⟨-z.x, -z.y⟩
/-- `(x₁ + y₁ω)(x₂ + y₂ω) = (x₁x₂ - c₀y₁y₂) + (x₁y₂ + y₁x₂ + y₁y₂)ω` -/
def mul (c0 : Int) (z w : O) : O := ⟨z.x * w.x - c0 * z.y * w.y, z.x * w.y + z.y * w.x + z.y * w.y⟩
/-- `ω̄ = 1 - ω` -/
def conj (z : O) : O := ⟨z.x + z.y, -z.y⟩
/-- the norm `x² + xy + c₀y²` -/
def N (c0 : Int) (z : O) : Int := z.x * z.x + z.x * z.y + c0 * (z.y * z.y)
def Tr (z : O) : Int := 2 * z.x + z.y

theorem mul_conj (c0 : Int) (z : O) : mul c0 z (conj z) = ⟨N c0 z, 0⟩ := by
  unfold mul conj N; cases z; simp only [O.mk.injEq]; constructor <;> grind

theorem N_conj (c0 : Int) (z : O) : N c0 (conj z) = N c0 z := by unfold N conj; grind

/-- the hermitian product on `𝒪_K²`: `u₁v̄₁ + u₂v̄₂` -/
def herm (c0 : Int) (u v : O × O) : O := add (mul c0 u.1 (conj v.1)) (mul c0 u.2 (conj v.2))

end O

open O

theorem sq_nonneg' (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (by omega : 0 ≤ -a) (by omega : 0 ≤ -a); grind

theorem sq_ge_one {a : Int} (h : a ≠ 0) : 1 ≤ a * a := by
  rcases Int.lt_or_gt_of_ne h with h | h
  · have := Int.mul_le_mul (by omega : 1 ≤ -a) (by omega : 1 ≤ -a) (by omega) (by omega); grind
  · have := Int.mul_le_mul (by omega : 1 ≤ a) (by omega : 1 ≤ a) (by omega) (by omega); grind

theorem sq_ge_four {a : Int} (h : 2 ≤ a ∨ a ≤ -2) : 4 ≤ a * a := by
  rcases h with h | h
  · have := Int.mul_le_mul h h (by omega) (by omega); grind
  · have := Int.mul_le_mul (by omega : 2 ≤ -a) (by omega : 2 ≤ -a) (by omega) (by omega); grind

/-- `4N = (2x + y)² + (4c₀ - 1)y²`, so `N ≥ 3` where `y ≠ 0` and `c₀ ≥ 3` (that is `d ≥ 11`) -/
theorem norm_ge3 {c0 : Int} (hc : 3 ≤ c0) {z : O} (hy : z.y ≠ 0) : 3 ≤ N c0 z := by
  have h4 : 4 * N c0 z = (2 * z.x + z.y) * (2 * z.x + z.y) + (4 * c0 - 1) * (z.y * z.y) := by unfold N; grind
  have hy2 : 1 ≤ z.y * z.y := sq_ge_one hy
  have hsq : 0 ≤ (2 * z.x + z.y) * (2 * z.x + z.y) := sq_nonneg' _
  have h5 : 11 * 1 ≤ (4 * c0 - 1) * (z.y * z.y) := Int.mul_le_mul (by omega) hy2 (by omega) (by omega)
  omega

theorem norm_nonneg' {c0 : Int} (hc : 3 ≤ c0) (z : O) : 0 ≤ N c0 z := by
  by_cases hy : z.y = 0
  · unfold N; rw [hy]; simp; exact sq_nonneg' _
  · have := norm_ge3 hc hy; omega

/-- the norm is 0, 1 or at least 3 -/
theorem norm_cases {c0 : Int} (hc : 3 ≤ c0) (z : O) : N c0 z = 0 ∨ N c0 z = 1 ∨ 3 ≤ N c0 z := by
  by_cases hy : z.y = 0
  · have : N c0 z = z.x * z.x := by unfold N; rw [hy]; simp
    have hx : z.x = 0 ∨ z.x = 1 ∨ z.x = -1 ∨ 2 ≤ z.x ∨ z.x ≤ -2 := by omega
    rcases hx with h | h | h | h | h
    · left; rw [this, h]; rfl
    · right; left; rw [this, h]; rfl
    · right; left; rw [this, h]; rfl
    · right; right; rw [this]; have := sq_ge_four (Or.inl h); omega
    · right; right; rw [this]; have := sq_ge_four (Or.inr h); omega
  · right; right; exact norm_ge3 hc hy

/-- the vectors of norm 2 of `𝒪_K²` at `d ≥ 11` are `(±1, ±1)` -/
theorem norm2_vectors {c0 : Int} (hc : 3 ≤ c0) {v : O × O} (h : N c0 v.1 + N c0 v.2 = 2) :
    (v.1 = ⟨1, 0⟩ ∨ v.1 = ⟨-1, 0⟩) ∧ (v.2 = ⟨1, 0⟩ ∨ v.2 = ⟨-1, 0⟩) := by
  have key : ∀ z : O, N c0 z = 1 → z = ⟨1, 0⟩ ∨ z = ⟨-1, 0⟩ := by
    intro z hz
    by_cases hy : z.y = 0
    · have : z.x * z.x = 1 := by unfold N at hz; rw [hy] at hz; simpa using hz
      have hxx := this
      have : z.x = 1 ∨ z.x = -1 := by
        rcases (by omega : z.x = 0 ∨ z.x = 1 ∨ z.x = -1 ∨ 2 ≤ z.x ∨ z.x ≤ -2) with h | h | h | h | h
        · rw [h] at hxx; omega
        · exact Or.inl h
        · exact Or.inr h
        · have := sq_ge_four (Or.inl h); omega
        · have := sq_ge_four (Or.inr h); omega
      cases z; simp only [O.mk.injEq] at *; omega
    · have := norm_ge3 hc hy; omega
  have h1 := norm_nonneg' hc v.1
  have h2 := norm_nonneg' hc v.2
  have c1 := norm_cases hc v.1
  have c2 := norm_cases hc v.2
  have e1 : N c0 v.1 = 1 := by omega
  have e2 : N c0 v.2 = 1 := by omega
  exact ⟨key _ e1, key _ e2⟩

/-- the conditions of (214): `|u|² = 2c`, `|v|² = 2a`, `u₁v̄₁ + u₂v̄₂ = -b` -/
def Cond214 (c0 a b c : Int) (u v : O × O) : Prop :=
  N c0 u.1 + N c0 u.2 = 2 * c ∧ N c0 v.1 + N c0 v.2 = 2 * a ∧ herm c0 u v = ⟨-b, 0⟩

theorem sq_odd_mod2 (X : Int) : (X * X) % 2 = X % 2 := by
  rcases (by omega : X % 2 = 0 ∨ X % 2 = 1) with h | h <;> simp [Int.mul_emod, h]

/-- (216), the equation for `u`: at `Q₀ = [1, 1, (p+1)/4]`, `p ≡ 3 (mod 4)`, `u, v` exist exactly when `p = X² + dY²` -/
theorem exists_iff_rep {c0 p : Int} (hc : 3 ≤ c0) (hp : p % 4 = 3) :
    (∃ u v : O × O, Cond214 c0 1 1 ((p + 1) / 4) u v) ↔ ∃ X Y : Int, X * X + (4 * c0 - 1) * (Y * Y) = p := by
  obtain ⟨k, hk⟩ : ∃ k, p = 4 * k - 1 := ⟨(p + 1) / 4, by omega⟩
  have hk' : (p + 1) / 4 = k := by omega
  rw [hk']
  constructor
  · rintro ⟨⟨u1, u2⟩, ⟨v1, v2⟩, hu, hv, hh⟩
    obtain ⟨hv1, hv2⟩ := norm2_vectors hc hv
    obtain ⟨u1x, u1y⟩ := u1
    obtain ⟨u2x, u2y⟩ := u2
    simp only [herm, O.add, O.mul, O.conj, O.mk.injEq] at hh
    unfold N at hu
    simp only at hu
    obtain ⟨h1, h2⟩ := hh
    rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl <;> simp only at h1 h2
    · exact ⟨2 * u1x + u1y + 1, u1y, by rw [hk]; grind⟩
    · exact ⟨2 * u1x + u1y + 1, u1y, by rw [hk]; grind⟩
    · exact ⟨-(2 * u1x + u1y) + 1, -u1y, by rw [hk]; grind⟩
    · exact ⟨-(2 * u1x + u1y) + 1, -u1y, by rw [hk]; grind⟩
  · rintro ⟨X, Y, hXY⟩
    have hd : (4 * c0 - 1) % 2 = 1 := by omega
    have h1 := sq_odd_mod2 X
    have h2 := sq_odd_mod2 Y
    have h3 : ((4 * c0 - 1) * (Y * Y)) % 2 = (Y * Y) % 2 := by rw [Int.mul_emod, hd]; simp
    obtain ⟨x, hx⟩ : ∃ x, X = 2 * x + Y + 1 := ⟨(X - Y - 1) / 2, by omega⟩
    refine ⟨(⟨x, Y⟩, ⟨-1 - x, -Y⟩), (⟨1, 0⟩, ⟨1, 0⟩), ?_, ?_, ?_⟩
    · simp only [N]; subst hx; rw [hk] at hXY; grind
    · simp only [N]; grind
    · simp only [herm, O.add, O.mul, O.conj, O.mk.injEq]; grind

/-! ## `θ_{[a,-b,c]} = θ_{[a,b,c]}` -/

/-- a form `[a, b, c]` -/
structure Form where
  a : Int
  b : Int
  c : Int
deriving DecidableEq

def Form.inv (Q : Form) : Form := ⟨Q.a, -Q.b, Q.c⟩

/-- `θ_Q = Σ_{x,y} f(Q(x,y))` where `Sum2` is the sum over `ℤ²` and `f(n) = e^{2πi τ n}` -/
def theta {R : Type} (Sum2 : (Int → Int → R) → R) (f : Int → R) (Q : Form) : R :=
  Sum2 fun x y => f (Q.a * x * x + Q.b * x * y + Q.c * y * y)

/-- `θ_{[a,-b,c]} = θ_{[a,b,c]}`, by `y ↦ -y`; `hS` is the reindexing of the absolutely convergent sum -/
theorem theta_inv {R : Type} (Sum2 : (Int → Int → R) → R) (hS : ∀ g : Int → Int → R, Sum2 (fun x y => g x (-y)) = Sum2 g)
    (f : Int → R) (Q : Form) : theta Sum2 f Q.inv = theta Sum2 f Q := by
  unfold theta
  rw [← hS (fun x y => f (Q.a * x * x + Q.b * x * y + Q.c * y * y))]
  congr 1
  funext x y
  congr 1
  unfold Form.inv
  grind

/-! ## `U(p) mod 4` -/

theorem sum_even {α : Type} (w : α → Int) (hev : ∀ Q, w Q % 2 = 0) : ∀ l : List α, (l.map w).sum % 2 = 0
  | [] => by simp
  | Q :: l => by
    have := sum_even w hev l
    have := hev Q
    simp only [List.map_cons, List.sum_cons]
    omega

/-- the classes are `Q₀` and `h - 1` others in pairs `Q, Q⁻¹`: the sum is `w(Q₀)` plus twice a sum of even numbers -/
theorem sum_mod4 {α : Type} (Q0 : α) (rs : List α) (inv : α → α) (w : α → Int) (hinv : ∀ Q, w (inv Q) = w Q)
    (hev : ∀ Q, w Q % 2 = 0) : ((Q0 :: (rs ++ rs.map inv)).map w).sum % 4 = w Q0 % 4 := by
  have h1 : (rs.map inv).map w = rs.map w := by
    rw [List.map_map]; congr 1; funext Q; exact hinv Q
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, h1]
  have := sum_even w hev rs
  omega

theorem cast_sub_mul {R : Type} [CommRing R] (a b : Int) (ν : R) :
    ((a - b : Int) : R) * ν = (a : R) * ν - (b : R) * ν := by
  rw [Lean.Grind.Ring.intCast_sub]; grind

/-- (216): `U(p) ≡ 0 (mod 4)` where `p = x² + dy²`, `U(p) ≡ c₂` otherwise. `θ_Q = ε_Q c_Q ν` is Theorem 3.6, `U(p) = |Σ ε_Q c_Q|`.
The list `Q₀ :: (rs ++ rs.map inv)` is the classes of discriminant `-p`, `Q⁻¹ = [a, -b, c]`. -/
theorem law216 {R : Type} [CommRing R] {Lat : Type}
    (p c0 : Int) (hp : p % 4 = 3) (hc : 3 ≤ c0)
    (Q0 : Form) (hQ0 : Q0 = ⟨1, 1, (p + 1) / 4⟩) (rs : List Form)
    (ν : R) (hν : ∀ k : Int, (k : R) * ν = 0 → k = 0)
    (θ : Form → R) (eps c : Form → Int)
    (h36 : ∀ Q, θ Q = ((eps Q * c Q : Int) : R) * ν) (heps : ∀ Q, eps Q = 1 ∨ eps Q = -1) (hsym : ∀ Q, θ Q.inv = θ Q)
    (heven : ∀ Q, c Q % 2 = 0)
    (L : Form → Lat) (cL : Lat → Int) (hcL : ∀ Q, c Q = cL (L Q))
    (std min2 : Lat) (c2 : Int) (hstd : cL std = 0) (hmin : cL min2 = c2) (hcls : L Q0 = std ∨ L Q0 = min2)
    (hlat : L Q0 = std ↔ ∃ u v : O × O, Cond214 c0 Q0.a Q0.b Q0.c u v) :
    ((((Q0 :: (rs ++ rs.map Form.inv)).map fun Q => eps Q * c Q).sum.natAbs : Nat) : Int) % 4 =
      if ∃ X Y : Int, X * X + (4 * c0 - 1) * (Y * Y) = p then 0 else c2 % 4 := by
  have hC : Cond214 c0 Q0.a Q0.b Q0.c = Cond214 c0 1 1 ((p + 1) / 4) := by rw [hQ0]
  rw [hC] at hlat
  have hinv : ∀ Q, eps Q.inv * c Q.inv = eps Q * c Q := by
    intro Q
    have h1 := hsym Q
    rw [h36, h36] at h1
    have h2 : (((eps Q.inv * c Q.inv - eps Q * c Q : Int)) : R) * ν = 0 := by
      rw [cast_sub_mul, h1]; grind
    have := hν _ h2
    omega
  have hev : ∀ Q, (eps Q * c Q) % 2 = 0 := by
    intro Q
    have := heven Q
    rcases heps Q with h | h <;> rw [h] <;> omega
  have hmod := sum_mod4 Q0 rs Form.inv (fun Q => eps Q * c Q) hinv hev
  generalize ((Q0 :: (rs ++ rs.map Form.inv)).map fun Q => eps Q * c Q).sum = s at hmod ⊢
  have hQc := heven Q0
  have hw : (eps Q0 * c Q0) % 4 = c Q0 % 4 := by
    rcases heps Q0 with h | h <;> rw [h] <;> omega
  have hrep := exists_iff_rep hc hp (c0 := c0)
  by_cases hr : ∃ X Y : Int, X * X + (4 * c0 - 1) * (Y * Y) = p
  · have hstd' : L Q0 = std := hlat.2 (hrep.2 hr)
    have : c Q0 = 0 := by rw [hcL, hstd', hstd]
    simp only [hr, ite_true]
    rw [this] at hw hmod
    omega
  · have hne : L Q0 ≠ std := fun h => hr (hrep.1 (hlat.1 h))
    have hm : L Q0 = min2 := hcls.resolve_left hne
    have : c Q0 = c2 := by rw [hcL, hm, hmin]
    simp only [hr, ite_false]
    rw [this] at hw hmod hQc
    omega

/-! ## Models -/

def LA (Q : Form) : Nat := if Q.a = 2 then 1 else 0
def cLA (l : Nat) : Int := if l = 1 then 2 else 0
def cA (Q : Form) : Int := cLA (LA Q)

theorem cA_even (Q : Form) : cA Q % 2 = 0 := by unfold cA cLA; split <;> omega

theorem rep47 : ∃ X Y : Int, X * X + (4 * 3 - 1) * (Y * Y) = 47 := ⟨6, 1, by decide⟩

def clA : List Form := ⟨1, 1, 12⟩ :: ([⟨2, 1, 6⟩, ⟨3, 1, 4⟩] ++ [⟨2, 1, 6⟩, ⟨3, 1, 4⟩].map Form.inv)

/-- `d = 11`, `p = 47 = 6² + 11`, `h(-47) = 5`: every hypothesis of `law216` holds, with `U(47) = 4` -/
theorem modelA : (((clA.map fun Q => (1 : Int) * cA Q).sum.natAbs : Nat) : Int) % 4 = 0 := by
  have := law216 (R := Int) (Lat := Nat) 47 3 (by decide) (by decide) ⟨1, 1, 12⟩ (by decide) [⟨2, 1, 6⟩, ⟨3, 1, 4⟩] 1
    (fun k h => by simpa using h) (fun Q => cA Q) (fun _ => 1) cA (fun Q => by simp) (fun _ => Or.inl rfl)
    (fun Q => by unfold Form.inv cA LA; rfl) cA_even LA cLA (fun _ => rfl) 0 1 2 (by decide) (by decide)
    (Or.inl (by simp [LA])) (Iff.intro (fun _ => ?_) (fun _ => by simp [LA]))
  · rw [ite_eq_left rep47] at this; exact this
  · exact (exists_iff_rep (c0 := 3) (p := 47) (by decide) (by decide)).2 rep47

theorem modelA_value : (clA.map fun Q => (1 : Int) * cA Q).sum = 4 := by decide

theorem not_rep7 : ¬ ∃ X Y : Int, X * X + (4 * 3 - 1) * (Y * Y) = 7 := by
  rintro ⟨X, Y, h⟩
  by_cases hy : Y = 0
  · subst hy
    rcases (by omega : X = 0 ∨ X = 1 ∨ X = -1 ∨ X = 2 ∨ X = -2 ∨ 3 ≤ X ∨ X ≤ -3) with h1 | h1 | h1 | h1 | h1 | h1 | h1
    · subst h1; omega
    · subst h1; omega
    · subst h1; omega
    · subst h1; omega
    · subst h1; omega
    · have := Int.mul_le_mul h1 h1 (by omega) (by omega); omega
    · have := Int.mul_le_mul (by omega : 3 ≤ -X) (by omega : 3 ≤ -X) (by omega) (by omega); grind
  · have h1 := sq_ge_one hy
    have h2 := sq_nonneg' X
    have h3 : 11 * 1 ≤ 11 * (Y * Y) := Int.mul_le_mul_of_nonneg_left h1 (by omega)
    omega

def clB : List Form := ⟨1, 1, 2⟩ :: ([] ++ ([] : List Form).map Form.inv)

/-- `d = 11`, `p = 7`, `h(-7) = 1`, `7 ≠ x² + 11y²`: `Λ_{Q₀}` is the lattice of minimum 2, `U(7) = 2` -/
theorem modelB : (((clB.map fun _ => (1 : Int) * 2).sum.natAbs : Nat) : Int) % 4 = 2 % 4 := by
  have := law216 (R := Int) (Lat := Nat) 7 3 (by decide) (by decide) ⟨1, 1, 2⟩ (by decide) [] 1
    (fun k h => by simpa using h) (fun _ => 2) (fun _ => 1) (fun _ => 2) (fun Q => by simp) (fun _ => Or.inl rfl)
    (fun Q => rfl) (fun _ => by decide) (fun _ => 1) cLA (fun _ => rfl) 0 1 2 (by decide) (by decide)
    (Or.inr rfl) (Iff.intro (fun h => absurd h (by simp))
      (fun h => absurd ((exists_iff_rep (c0 := 3) (p := 7) (by decide) (by decide)).1 h) not_rep7))
  rw [ite_eq_right not_rep7] at this; exact this

/-! ## The table of `c₂` -/

/-- the values `c₂ = 2, 2, 4, 6, 20` at `d = 11, 19, 43, 67, 163` mod 4 -/
theorem c2_table : ([2, 2, 4, 6, 20] : List Int).map (· % 4) = [2, 2, 0, 2, 0] := by decide

/-- from `law216`: where `4 ∣ c₂` (`d = 43, 163`), `4 ∣ U(p)` at every prime; elsewhere `4 ∣ U(p)` exactly where `p = x² + dy²` -/
theorem dvd_cases (U c2 : Int) (rep : Prop) (h : U % 4 = if rep then 0 else c2 % 4) :
    (c2 % 4 = 0 → U % 4 = 0) ∧ (c2 % 4 ≠ 0 → (U % 4 = 0 ↔ rep)) := by
  by_cases hr : rep
  · simp only [hr, ite_true] at h; exact ⟨fun _ => h, fun _ => ⟨fun _ => hr, fun _ => h⟩⟩
  · simp only [hr, ite_false] at h
    exact ⟨fun h2 => by omega, fun h2 => ⟨fun h3 => by omega, fun h3 => absurd h3 hr⟩⟩

/-! ## Mutants -/

/-- odd `c`: three classes with `w = 1` give `3 ≢ 1 (mod 4)` -/
theorem mutant_odd : ([1, 1, 1] : List Int).sum % 4 ≠ 1 % 4 := by decide

/-- a second ambiguous class (even class number, `Q₁⁻¹ = Q₁`): `0 + 2 ≢ 0 (mod 4)` -/
theorem mutant_ambiguous : ([0, 2] : List Int).sum % 4 ≠ 0 % 4 := by decide

/-- `d = 7`: `ω` has norm 2, so `(ω, 0)` is a vector of norm 2 that is not `(±1, ±1)` -/
theorem mutant_d7 : N 2 ⟨0, 1⟩ = 2 ∧ ¬ ((⟨0, 1⟩ : O) = ⟨1, 0⟩ ∨ (⟨0, 1⟩ : O) = ⟨-1, 0⟩) := by decide

/-- `d` replaced by `d + 1`: the witness `(6, 1)` of `47 = 6² + 11` fails -/
theorem mutant_eq : ¬ (6 * 6 + (4 * 3 : Int) * (1 * 1) = 47) := by decide

end ThetaLaws.Ternary.Hopkins216

#print axioms ThetaLaws.Ternary.Hopkins216.norm2_vectors
#print axioms ThetaLaws.Ternary.Hopkins216.exists_iff_rep
#print axioms ThetaLaws.Ternary.Hopkins216.theta_inv
#print axioms ThetaLaws.Ternary.Hopkins216.sum_mod4
#print axioms ThetaLaws.Ternary.Hopkins216.law216
#print axioms ThetaLaws.Ternary.Hopkins216.dvd_cases
#print axioms ThetaLaws.Ternary.Hopkins216.modelA
#print axioms ThetaLaws.Ternary.Hopkins216.modelB
