import ThetaLaws.Pairing.Bridge82
import ThetaLaws.Pairing.Cone82
import ThetaLaws.Pairing.Octic

/-!
# Law (82)

`proofs/two-adic-2.md`, Section 10. For `p ≡ 1 (mod 8)` in class B, with `k = 1` and `u = 1`:

  `V₁(𝔭) ≡ 8 (mod 16) ⟺ (2/p)₈ = 1`.

The steps, each a theorem below:

* *Ш* (`sha_iff`): `V₁ ≡ 8 (mod 16)` exactly where `r = 0` and `a = 2`, and by Fisher's kernels exactly where
  `Θ₂(ν, ν) = -1`.
* *Fisher's formula* (`FisherFormula`, a hypothesis): `Θ₂(ν, η) = (X, η)_ν` for `η = ν, -1` and `X = L_A L_B(P)`,
  `P` any point of `C₂` over `K_ν`, for `ξ` in the soluble coset.
* *The cone points* (`Cone82.lean`) and *the finite check* (`Check82.lean`, `Bridge82.lean`):
  `(X, -ν)_ν = (σ, β)_w` in row (I) and `(X, ν)_ν = (σ', β')_w` in row (II).
* *Reciprocity* (`Octic.lean`): `(σ, β)_w = (σ/𝔓) = -(2/p)₈`.
* *The case split* (`theta_eq`): in either row `Θ₂(ν, ν) = -(2/p)₈`.
-/

namespace ThetaLaws.Pairing

open Zn
open Adic hiding nu

/-! ## Ш -/

/-- `S₂ = Sel_π = ⟨-1, ν⟩` as exponent pairs: `(e, f)` is `(-1)^e ν^f` -/
abbrev S2 := Bool × Bool

def mOne : S2 := (true, false)
def nuE : S2 := (false, true)
def mul2 (ξ η : S2) : S2 := (xor ξ.1 η.1, xor ξ.2 η.2)

/-- **Fisher, Theorem 2.1** ([arXiv:1509.03234](https://arxiv.org/abs/1509.03234)), for the isogeny `π` of `E_D` to
itself, with `S₂ = S₁ = Sel_π = ⟨-1, ν⟩` (Lemma 13, and `Θ₁` alternating and killing `-1`): `Θ₂` is bilinear on
`S₂ × S₂` with values `±1`, its left kernel is `S₃`, and its right kernel contains `-1`, the image of `T`. -/
structure FisherKernel where
  theta : S2 → S2 → Int
  inS3 : S2 → Prop
  pm : ∀ ξ η, theta ξ η = 1 ∨ theta ξ η = -1
  mul_right : ∀ ξ η η', theta ξ (mul2 η η') = theta ξ η * theta ξ η'
  left_kernel : ∀ ξ, inS3 ξ ↔ ∀ η, theta ξ η = 1
  right_kernel : ∀ ξ, theta ξ mOne = 1

/-- `ν ∈ S₃` exactly where `Θ₂(ν, ν) = 1` -/
theorem nu_inS3_iff (F : FisherKernel) : F.inS3 nuE ↔ F.theta nuE nuE = 1 := by
  rw [F.left_kernel]
  refine ⟨fun h => h nuE, fun h η => ?_⟩
  have h0 : F.theta nuE (false, false) = 1 := by
    have := F.mul_right nuE (false, false) (false, false)
    simp only [mul2, Bool.xor_false] at this
    rcases F.pm nuE (false, false) with e | e <;> rw [e] at this ⊢ <;> omega
  have h1 := F.right_kernel nuE
  have h3 : F.theta nuE (true, true) = 1 := by
    have := F.mul_right nuE mOne nuE
    rw [show mul2 mOne nuE = (true, true) from rfl, h1, h] at this
    rw [this]; rfl
  obtain ⟨e1, e2⟩ := η
  cases e1 <;> cases e2
  · exact h0
  · exact h
  · exact h1
  · exact h3

/-- the length of `π²Ш[π³]` for `Ш[2^∞] ≅ 𝒪/π^a` -/
def shaTerm (a : Nat) : Nat := min a 3 - 2

/-- the inputs of the Ш step -/
structure ShaInputs (F : FisherKernel) where
  /-- the rank of `E_D(K)` over `𝒪_K` and `Ш[2^∞] ≅ 𝒪/π^a` where it is finite -/
  r : Nat
  a : Nat
  /-- `V₁(𝔭)` -/
  V1 : Int
  /-- **Lemma 13** (`Sel_π = ⟨-1, ν⟩`, so `r + m = 1`) with **Cassels**: the Cassels–Tate pairing on the finite
  part of Ш is alternating, so it is `M × M` (two-adic.md, Lemma 5). So `r = 1` and `Ш[2^∞] = 0`, or `r = 0` and
  `a ≥ 2` even -/
  cassels : (r = 1 ∧ a = 0) ∨ (r = 0 ∧ 2 ≤ a ∧ a % 2 = 0)
  /-- **Burungale–Flach**, Corollary 1 ([arXiv:2206.09874](https://arxiv.org/abs/2206.09874)), BSD at 2 where
  `L ≠ 0`, with **Burungale–Tian**, Theorem 1.1 ([arXiv:2506.03465](https://arxiv.org/abs/2506.03465)), `r = 0 ⟹
  L ≠ 0`, and the local constants of Lemma 13 and (81): `v₂(V₁) = 2 + a/2` where `r = 0` -/
  bsd0 : r = 0 → ∃ m : Int, m % 2 = 1 ∧ V1 = 2 ^ (2 + a / 2) * m
  /-- **Burungale–Flach**, Corollary 1: `L ≠ 0` gives `E_D(K)` finite, so `L = 0` where `r = 1` -/
  bsd1 : r = 1 → V1 = 0
  /-- **Fisher's exact sequences** (arXiv:1509.03234, Section 2): `S₃/⟨-1⟩ ≅ π²Ш[π³]` where `r = 0`; where `r = 1`,
  `Sel_π` is the image of `E_D(K)`, which lies in every `S_m` -/
  exact0 : r = 0 → (F.inS3 nuE ↔ shaTerm a ≠ 0)
  exact1 : r = 1 → F.inS3 nuE

theorem v1_mod16 {a : Nat} {m : Int} (ha : 2 ≤ a ∧ a % 2 = 0) (hm : m % 2 = 1) :
    (2 ^ (2 + a / 2) * m) % 16 = 8 ↔ a = 2 := by
  constructor
  · intro h
    refine Decidable.byContradiction fun hne => ?_
    have e : 2 + a / 2 = 4 + (a / 2 - 2) := by omega
    rw [e, Int.pow_add] at h
    have : (2 : Int) ^ 4 * 2 ^ (a / 2 - 2) * m = 16 * (2 ^ (a / 2 - 2) * m) := by grind
    rw [this] at h; omega
  · rintro rfl; show (8 * m) % 16 = 8; omega

/-- **The Ш step**: `V₁ ≡ 8 (mod 16)` exactly where `Θ₂(ν, ν) = -1`. Formalized with hypotheses `FisherKernel`
(Fisher, Theorem 2.1) and `ShaInputs` (Lemma 13, Cassels, Burungale–Flach, Burungale–Tian, Fisher's exact
sequences). -/
theorem sha_iff (F : FisherKernel) (S : ShaInputs F) : S.V1 % 16 = 8 ↔ F.theta nuE nuE = -1 := by
  rcases S.cassels with ⟨h1, -⟩ | ⟨h0, ha⟩
  · have hv := S.bsd1 h1
    have hs := (nu_inS3_iff F).mp (S.exact1 h1)
    rw [hv, hs]; decide
  · obtain ⟨m, hm, hv⟩ := S.bsd0 h0
    rw [hv, v1_mod16 ha hm]
    have hx := S.exact0 h0
    rw [nu_inS3_iff F] at hx
    have hpm := F.pm nuE nuE
    unfold shaTerm at hx
    constructor
    · intro h2; rcases hpm with e | e
      · exact absurd (hx.mp e) (by omega)
      · exact e
    · intro e
      refine Decidable.byContradiction fun hne => ?_
      have := hx.mpr (by omega); omega

/-! ## Fisher's formula -/

/-- the global data of one prime `p` in class B: `𝔭 = (λ)`, `β = b₀ + b₁σ` and `β' = c₀ + c₁σ'` of norm `λ`, the
completion `K_ν` given by `A` and `M` -/
structure Prime82 where
  p : Nat
  /-- class B has `p ≡ 9 (mod 16)` (Lemma 13) -/
  hp : p % 16 = 9
  lam0 : Zn
  hnorm : norm lam0 = p
  b0 : Zn
  b1 : Zn
  hbeta : lam 1 b0 b1 = lam0
  c0 : Zn
  c1 : Zn
  hbeta' : lam (-1) c0 c1 = lam0
  A : Adic
  M : Local A

namespace Prime82

variable (P : Prime82)

/-- `x = ±1` with `xλ` a square at `ν`, and `D = xλ` -/
def x : Int := xOf P.lam0

/-- the two-covering `C₂` of row (I), `ξ = λ`: `DW = λs²`, `V = λt²`, and `X = L_A L_B` there -/
def onC2I (l m s t : P.A.O) : Prop :=
  (P.x : P.A.O) * P.A.emb P.lam0 * WO l m = P.A.emb P.lam0 * (s * s) ∧ VO l m = P.A.emb P.lam0 * (t * t)

def XI (l m s t : P.A.O) : P.A.O :=
  planeAI P.x l m s * planeBI (P.A.emb P.b0) (P.A.emb P.b1) l m t

/-- row (II), `ξ = 1`: `DW = s²`, `V = t²` -/
def onC2II (l m s t : P.A.O) : Prop :=
  (P.x : P.A.O) * P.A.emb P.lam0 * WO l m = s * s ∧ VO l m = t * t

def XII (l m s t : P.A.O) : P.A.O :=
  planeAII P.x (P.A.emb P.c0) (P.A.emb P.c1) l m s * planeBII l m t

end Prime82

/-- **Fisher's formula**, reduced to `ν`. Fisher ([arXiv:1509.03234](https://arxiv.org/abs/1509.03234)), Sections 3,
5 and 7: for `x ∈ Sel₂` with covering `C` and `η ∈ Sel_π`, `⟨x, η⟩ = ∏_v (f(P_v), η)_v` with `P_v ∈ C(K_v)` and `f` a
pushout function of `T` on `C`. With the page's *Only ν counts*: at `𝔭, 𝔭̄` both `-1` and `ν` are squares; at the
other odd places `C₂` has good reduction and the cone points and planes are primitive (`Cone82.lean` proves this at
`1 ∓ ν`), so `f(P_v)` is a unit times a square. So `Θ₂(ν, η) = (X, η)_ν` for `η = ν, -1`, `X = L_AL_B(P)`, at any
`P ∈ C₂(K_ν)`, for `ξ` in the soluble coset, which contains `λ` (row I) or `1` (row II).

**Not traced**: the claim that `f = L_A/L_B` is a pushout function of `T` on `C₂`. The page argues it from `T` being
the one rational point of order 2 and the pair of cones being rational; a reading of Fisher's Section 3 did not find
the step there. -/
structure FisherFormula (P : Prime82) (F : FisherKernel) where
  /-- the soluble coset contains `ξ = λ` (row I) or `ξ = 1` (row II) -/
  rowI : Bool
  formulaI : rowI = true → ∀ l m s t, P.onC2I l m s t → P.XI l m s t ≠ 0 →
    F.theta nuE nuE = P.M.hil (P.A.emb Zn.nu) (P.XI l m s t) ∧
    F.theta nuE mOne = P.M.hil (-1) (P.XI l m s t)
  formulaII : rowI = false → ∀ l m s t, P.onC2II l m s t → P.XII l m s t ≠ 0 →
    F.theta nuE nuE = P.M.hil (P.A.emb Zn.nu) (P.XII l m s t) ∧
    F.theta nuE mOne = P.M.hil (-1) (P.XII l m s t)

/-! ## The case split -/

/-- the hypotheses of (82) at one prime -/
structure Inputs82 (P : Prime82) where
  F : FisherKernel
  S : ShaInputs F
  formula : FisherFormula P F
  /-- `(σ/𝔓)` and `(σ'/𝔓')`, `𝔓 = (β)`, `𝔓' = (β')`, both with `(2/p)₈` -/
  symI : SymbolsAtP P.p
  symII : SymbolsAtP P.p
  /-- Hilbert reciprocity in `L` and in `L'`, whose symbol at `w` is the one of `Local.hilL` -/
  recI : ReciprocityL symI.sigma
  recI_w : recI.atW = P.M.hilL 1 (P.A.emb P.b0) (P.A.emb P.b1)
  recII : ReciprocityL symII.sigma
  recII_w : recII.atW = P.M.hilL (-1) (P.A.emb P.c0) (P.A.emb P.c1)

/-- `(2/p)₈` is fixed by its congruence -/
theorem oct_unique {p : Nat} (hp : p % 16 = 9) (S S' : SymbolsAtP p) : S.oct = S'.oct := by
  obtain ⟨c, e⟩ := S.oct_def
  obtain ⟨c', e'⟩ := S'.oct_def
  have hs : (p : Int) ∣ S.oct - S'.oct := ⟨c - c', by grind⟩
  have p9 : (9 : Int) ≤ p := by omega
  rcases S.oct_pm with h | h <;> rcases S'.oct_pm with h' | h' <;> rw [h, h'] at hs ⊢ <;>
    first
    | rfl
    | exact absurd (Int.le_of_dvd (by decide) (show (p : Int) ∣ 2 from hs)) (by omega)
    | exact absurd (Int.le_of_dvd (by decide) (Int.dvd_neg.mp (show (p : Int) ∣ -2 from hs))) (by omega)

/-- `N(λ)` odd makes `b₀` a unit: `λ ≡ b₀² (mod 2)` -/
theorem odd_b0 (ε : Int) (b0 b1 : Zn) (h : norm (lam ε b0 b1) % 2 = 1) : b0.a % 2 = 1 := by
  refine Decidable.byContradiction fun hne => ?_
  have hk : b0.a = 2 * (b0.a / 2) := by omega
  have ha : (lam ε b0 b1).a =
      2 * (2 * (b0.a / 2) * (b0.a / 2) - b0.b * b0.b + 2 * ε * (b1.a * b1.b)) := by
    simp only [lam]; simp; rw [hk]; grind
  have hn : norm (lam ε b0 b1) = 2 * (2 * (2 * (b0.a / 2) * (b0.a / 2) - b0.b * b0.b + 2 * ε * (b1.a * b1.b)) *
      (2 * (b0.a / 2) * (b0.a / 2) - b0.b * b0.b + 2 * ε * (b1.a * b1.b)) +
      (lam ε b0 b1).b * (lam ε b0 b1).b) := by
    unfold norm; rw [ha]; grind
  omega

/-- `N(x) mod 16` depends only on `x mod ν⁵` -/
theorem norm_rd5_mod (y : Zn) : norm (rd 5 y) % 16 = norm y % 16 := by
  have ea := Int.mul_ediv_add_emod y.a 8
  have eb := Int.mul_ediv_add_emod y.b 4
  have : norm y = norm (rd 5 y) + 16 * (4 * (y.a / 8) * (y.a / 8) + (y.a / 8) * (y.a % 8) +
      2 * (y.b / 4) * (y.b / 4) + (y.b / 4) * (y.b % 4)) := by
    simp only [norm, rd5_eq]
    generalize y.a / 8 = q at ea ⊢
    generalize y.a % 8 = a' at ea ⊢
    generalize y.b / 4 = s at eb ⊢
    generalize y.b % 4 = b' at eb ⊢
    rw [← ea, ← eb]; grind
  omega

theorem classB_of {P : Prime82} {ε : Int} {b0 b1 : Zn} (hb : lam ε b0 b1 = P.lam0) :
    classB (P.M.red 5 (lamO ε (P.A.emb b0) (P.A.emb b1))) = true := by
  rw [← emb_lam, P.M.red_emb, classB_rd5, hb]
  unfold classB
  rw [norm_rd5_mod, P.hnorm]
  have := P.hp
  simp only [beq_iff_eq]; omega

theorem unit_of {P : Prime82} {ε : Int} {b0 b1 : Zn} (hb : lam ε b0 b1 = P.lam0) :
    isUnit (P.M.red 1 (P.A.emb b0)) = true := by
  rw [P.M.red_emb, isUnit_rd1]
  have := P.hp
  have h := odd_b0 ε b0 b1 (by rw [hb, P.hnorm]; omega)
  simp only [isUnit, beq_iff_eq]; exact h

/-- **The case split.** In the soluble row, `Θ₂(ν, ν) = -(2/p)₈`. Row (II): `Θ₂(ν, ν) = (X, ν)_ν = (σ', β')_w =
(σ'/𝔓') = -(2/p)₈`. Row (I): `(X, -1)_ν = Θ₂(ν, -1) = 1`, so `Θ₂(ν, ν) = (X, ν)_ν = (X, -1)_ν (X, -ν)_ν =
(σ, β)_w = (σ/𝔓) = -(2/p)₈`. Formalized with the hypotheses of `Inputs82` and `Local`. -/
theorem theta_eq (P : Prime82) (I : Inputs82 P) : I.F.theta nuE nuE = -I.symI.oct := by
  have hxr : xOf (P.M.red 5 (P.A.emb P.lam0)) = P.x := by rw [P.M.red_emb, xOf_rd5]; rfl
  cases hrow : I.formula.rowI
  · -- row (II)
    have hl : lamO (-1) (P.A.emb P.c0) (P.A.emb P.c1) = P.A.emb P.lam0 := by rw [← emb_lam, P.hbeta']
    obtain ⟨l, m, s, t, hW, hV, hX0, hsym⟩ :=
      identityII P.M (P.A.emb P.c0) (P.A.emb P.c1) (unit_of P.hbeta') (classB_of P.hbeta')
    rw [hl, hxr] at hW hX0 hsym
    obtain ⟨hθ, -⟩ := I.formula.formulaII hrow l m s t ⟨hW, hV⟩ hX0
    rw [hθ]
    show P.M.hil (P.A.emb Zn.nu) (P.XII l m s t) = _
    unfold Prime82.XII
    rw [hsym, ← I.recII_w, ← sigma_eq_w I.recII I.symII.sigma_pm, sigma_symbol P.hp,
      oct_unique P.hp I.symII I.symI]
  · -- row (I)
    have hl : lamO 1 (P.A.emb P.b0) (P.A.emb P.b1) = P.A.emb P.lam0 := by rw [← emb_lam, P.hbeta]
    obtain ⟨l, m, s, t, hW, hV, hX0, hsym⟩ :=
      identityI P.M (P.A.emb P.b0) (P.A.emb P.b1) (unit_of P.hbeta) (classB_of P.hbeta)
    rw [hl] at hW hV hX0 hsym
    rw [hxr] at hW hX0 hsym
    obtain ⟨hθ, hm1⟩ := I.formula.formulaI hrow l m s t ⟨hW, hV⟩ hX0
    rw [I.F.right_kernel] at hm1
    rw [hθ]
    have hX : P.XI l m s t ≠ 0 := hX0
    have hm : (-1 : P.A.O) ≠ 0 := by
      intro e; apply P.M.nu_ne_zero; have := P.A.nu_sq; grind
    have hmnu : P.A.emb (-Zn.nu) ≠ 0 := by
      rw [emb_neg, emb_nu]; intro e; apply P.M.nu_ne_zero; grind
    have e : P.A.emb Zn.nu = (-1) * P.A.emb (-Zn.nu) := by rw [emb_neg, emb_nu]; grind
    rw [e, P.M.hil_symm, P.M.hil_mul _ _ _ hX hm hmnu, ← P.M.hil_symm, ← hm1, Int.one_mul, P.M.hil_symm]
    unfold Prime82.XI
    rw [hsym, ← I.recI_w, ← sigma_eq_w I.recI I.symI.sigma_pm, sigma_symbol P.hp]

/-- **Law (82)**: `V₁(𝔭) ≡ 8 (mod 16) ⟺ (2/p)₈ = 1`, for `p` in class B with `k = 1`, `u = 1`. Formalized with the
hypotheses of `Inputs82` (Fisher's Theorem 2.1 and formula, Cassels, Burungale–Flach, Burungale–Tian, Lemma 13,
Euler's criterion, the octic symbol, Hilbert reciprocity in `L` and `L'`; the first two are proved in `Law82Proved.lean`) and of `Local` (the 2-adic model). -/
theorem law82 (P : Prime82) (I : Inputs82 P) : I.S.V1 % 16 = 8 ↔ I.symI.oct = 1 := by
  rw [sha_iff I.F I.S, theta_eq P I]
  rcases I.symI.oct_pm with h | h <;> rw [h] <;> decide

end ThetaLaws.Pairing
