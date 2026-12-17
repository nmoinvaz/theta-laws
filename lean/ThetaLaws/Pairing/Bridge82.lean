import ThetaLaws.Pairing.Check82
import ThetaLaws.Pairing.Model

/-!
# From the residues to `K_ν`: both identities at every `β ∈ 𝒪_w*`

`proofs/two-adic-2.md`, Section 10, last paragraph. For every `β = b₀ + b₁σ` with `b₀, b₁ ∈ 𝒪` and `b₀` a unit, and
`N(β) ≡ 9 (mod 16)`, there is a point `P` of `C₂` over `K_ν` with `(X, -ν)_ν = (σ, β)_w` in row (I) and
`(X, ν)_ν = (σ', β')_w` in row (II), `X = L_A L_B(P)`. The residues `b₀, b₁ mod ν⁸` are a class of `Check82.lean`, so
no class is missed. The point is the candidate the check found, with its last coordinate a root that `Local.hensel`
supplies; `Local.hil_unit` and `Local.hilL_unit` turn the residues into symbols.
-/

namespace ThetaLaws.Pairing

open Zn
open Adic hiding nu

/-! ## Residues -/

theorem rd1_eq (y : Zn) : rd 1 y = ⟨y.a % 2, y.b % 1⟩ := rfl
theorem rd4_eq (y : Zn) : rd 4 y = ⟨y.a % 4, y.b % 4⟩ := rfl
theorem rd5_eq (y : Zn) : rd 5 y = ⟨y.a % 8, y.b % 4⟩ := rfl
theorem rd8_eq (y : Zn) : rd 8 y = ⟨y.a % 16, y.b % 16⟩ := rfl
theorem rd10_eq (y : Zn) : rd 10 y = ⟨y.a % 32, y.b % 32⟩ := rfl

theorem rd5_rd5 (y : Zn) : rd 5 (rd 5 y) = rd 5 y := by
  simp only [rd5_eq]; exact Zn.ext (by dsimp only; omega) (by dsimp only; omega)

theorem rd4_rd4 (y : Zn) : rd 4 (rd 4 y) = rd 4 y := by
  simp only [rd4_eq]; exact Zn.ext (by dsimp only; omega) (by dsimp only; omega)

theorem rd5_rd8 (y : Zn) : rd 5 (rd 8 y) = rd 5 y := by
  simp only [rd5_eq, rd8_eq]; exact Zn.ext (by dsimp only; omega) (by dsimp only; omega)

theorem rd4_rd8 (y : Zn) : rd 4 (rd 8 y) = rd 4 y := by
  simp only [rd4_eq, rd8_eq]; exact Zn.ext (by dsimp only; omega) (by dsimp only; omega)

theorem isUnit_rd1 (y : Zn) : isUnit (rd 1 y) = isUnit y := by
  simp only [isUnit, rd1_eq]
  have : y.a % 2 % 2 = y.a % 2 := by omega
  rw [this]

theorem isUnit_rd5 (y : Zn) : isUnit (rd 5 y) = isUnit y := by
  simp only [isUnit, rd5_eq]
  have : y.a % 8 % 2 = y.a % 2 := by omega
  rw [this]

theorem key5_rd5 (y : Zn) : key5 (rd 5 y) = key5 y := by simp only [key5, rd5_rd5]

theorem inMask5_rd5 (m : Nat) (y : Zn) : inMask5 m (rd 5 y) = inMask5 m y := by
  unfold inMask5; rw [key5_rd5]

theorem critM_rd5 (m : Nat) (y : Zn) : critM m (rd 5 y) = critM m y := by
  unfold critM; rw [inMask5_rd5]

theorem classB_rd5 (y : Zn) : classB (rd 5 y) = classB y := by simp only [classB, rd5_rd5]

theorem critL_rd (ε : Int) (b0 b1 : Zn) : critL ε (rd 5 b0) (rd 4 b1) = critL ε b0 b1 := by
  unfold critL keyL; rw [key5_rd5, rd4_rd4]

theorem eq_of_rd10_sub {x y : Zn} (h : rd 10 (x - y) = ⟨0, 0⟩) : rd 10 x = rd 10 y := by
  simp only [rd10_eq, Zn.sub_a, Zn.sub_b, Zn.mk.injEq] at h ⊢
  omega

theorem mem_reps5 {x : Zn} (ha : 0 ≤ x.a ∧ x.a < 8) (hb : 0 ≤ x.b ∧ x.b < 4) : x ∈ reps 5 := by
  show x ∈ (List.range 8).flatMap fun (a : Nat) =>
    (List.range 4).map fun (b : Nat) => (⟨(a : Int), (b : Int)⟩ : Zn)
  rw [List.mem_flatMap]
  refine ⟨x.a.toNat, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_map]
  exact ⟨x.b.toNat, List.mem_range.mpr (by omega), Zn.ext (by simp; omega) (by simp; omega)⟩

theorem mem_reps8 {x : Zn} (ha : 0 ≤ x.a ∧ x.a < 16) (hb : 0 ≤ x.b ∧ x.b < 16) : x ∈ reps 8 := by
  show x ∈ (List.range 16).flatMap fun (a : Nat) =>
    (List.range 16).map fun (b : Nat) => (⟨(a : Int), (b : Int)⟩ : Zn)
  rw [List.mem_flatMap]
  refine ⟨x.a.toNat, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_map]
  exact ⟨x.b.toNat, List.mem_range.mpr (by omega), Zn.ext (by simp; omega) (by simp; omega)⟩

/-- a unit residue mod `ν⁵` is one of the sixteen of `masks_ok` -/
theorem mem_units5 {x : Zn} (hu : isUnit x = true) : rd 5 x ∈ units5 := by
  unfold units5
  rw [List.mem_filter]
  refine ⟨mem_reps5 ?_ ?_, by rw [isUnit_rd5]; exact hu⟩
  · simp only [rd5_eq]; omega
  · simp only [rd5_eq]; omega

/-- the finite criterion equals the mask at a unit -/
theorem critK_mnu {x : Zn} (hu : isUnit x = true) : critK (-nu) (rd 5 x) = critM mnuMask x := by
  have h := masks_ok
  rw [List.all_eq_true] at h
  have := h _ (mem_units5 hu)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  rw [this.2, critM_rd5]

theorem critK_nu {x : Zn} (hu : isUnit x = true) : critK nu (rd 5 x) = critM nuMask x := by
  have h := masks_ok
  rw [List.all_eq_true] at h
  have := h _ (mem_units5 hu)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  rw [this.1.2, critM_rd5]

/-! ## The chunks cover every class -/

theorem of_chunk {ok : Zn → Zn → Bool} {a : Nat} (h : chunk ok a = true) {b0 b1 : Zn} (ha : b0.a = a)
    (hb : 0 ≤ b0.b ∧ b0.b < 16) (h1 : b1 ∈ reps 8) : ok b0 b1 = true := by
  unfold chunk at h
  rw [List.all_eq_true] at h
  have h2 := h b0.b.toNat (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h2
  have e : b0 = ⟨(a : Int), ((b0.b.toNat : Nat) : Int)⟩ := Zn.ext ha (by simp; omega)
  rw [e]; exact h2 b1 h1

/-- **No class is missed**: the identity of row (I) holds at every unit `b₀` and every `b₁` mod `ν⁸` -/
theorem checkI_all {b0 b1 : Zn} (h0 : 0 ≤ b0.a ∧ b0.a < 16 ∧ 0 ≤ b0.b ∧ b0.b < 16) (hu : isUnit b0 = true)
    (h1 : 0 ≤ b1.a ∧ b1.a < 16 ∧ 0 ≤ b1.b ∧ b1.b < 16) : okI b0 b1 = true := by
  have m1 := mem_reps8 ⟨h1.1, h1.2.1⟩ ⟨h1.2.2.1, h1.2.2.2⟩
  have hb : 0 ≤ b0.b ∧ b0.b < 16 := ⟨h0.2.2.1, h0.2.2.2⟩
  simp only [isUnit, beq_iff_eq] at hu
  have : b0.a = 1 ∨ b0.a = 3 ∨ b0.a = 5 ∨ b0.a = 7 ∨ b0.a = 9 ∨ b0.a = 11 ∨ b0.a = 13 ∨ b0.a = 15 := by omega
  rcases this with h | h | h | h | h | h | h | h
  · exact of_chunk checkI_1 h hb m1
  · exact of_chunk checkI_3 h hb m1
  · exact of_chunk checkI_5 h hb m1
  · exact of_chunk checkI_7 h hb m1
  · exact of_chunk checkI_9 h hb m1
  · exact of_chunk checkI_11 h hb m1
  · exact of_chunk checkI_13 h hb m1
  · exact of_chunk checkI_15 h hb m1

/-- the same for row (II) -/
theorem checkII_all {b0 b1 : Zn} (h0 : 0 ≤ b0.a ∧ b0.a < 16 ∧ 0 ≤ b0.b ∧ b0.b < 16) (hu : isUnit b0 = true)
    (h1 : 0 ≤ b1.a ∧ b1.a < 16 ∧ 0 ≤ b1.b ∧ b1.b < 16) : okII b0 b1 = true := by
  have m1 := mem_reps8 ⟨h1.1, h1.2.1⟩ ⟨h1.2.2.1, h1.2.2.2⟩
  have hb : 0 ≤ b0.b ∧ b0.b < 16 := ⟨h0.2.2.1, h0.2.2.2⟩
  simp only [isUnit, beq_iff_eq] at hu
  have : b0.a = 1 ∨ b0.a = 3 ∨ b0.a = 5 ∨ b0.a = 7 ∨ b0.a = 9 ∨ b0.a = 11 ∨ b0.a = 13 ∨ b0.a = 15 := by omega
  rcases this with h | h | h | h | h | h | h | h
  · exact of_chunk checkII_1 h hb m1
  · exact of_chunk checkII_3 h hb m1
  · exact of_chunk checkII_5 h hb m1
  · exact of_chunk checkII_7 h hb m1
  · exact of_chunk checkII_9 h hb m1
  · exact of_chunk checkII_11 h hb m1
  · exact of_chunk checkII_13 h hb m1
  · exact of_chunk checkII_15 h hb m1

theorem firstSome_spec {f : Cand → Option Int} {cs : List Cand} {s : Int} (h : firstSome f cs = some s) :
    ∃ c ∈ cs, f c = some s := by
  induction cs with
  | nil => simp [firstSome] at h
  | cons c cs ih =>
    simp only [firstSome] at h
    split at h
    · rename_i s' hs; exact ⟨c, List.mem_cons_self, by rw [hs]; exact h⟩
    · obtain ⟨c', hc', e⟩ := ih h; exact ⟨c', List.mem_cons_of_mem _ hc', e⟩

/-! ## The objects over `𝒪` -/

variable {A : Adic}

/-- `W, V` and `λ` over `𝒪` -/
def WO (l m : A.O) : A.O := (1 + A.nu) * (l * l - m * m) - 2 * (l * m)
def VO (l m : A.O) : A.O := (1 - A.nu) * (l * l - m * m) - 2 * (l * m)
def lamO (ε : Int) (b0 b1 : A.O) : A.O := b0 * b0 - (ε : A.O) * (A.nu * (b1 * b1))

/-- row (I): the cone point `p₀ = (νz₀ - z₁, -(1 - ν)z₁, ν(1 - ν))` of `V = λt²`, `z = β(1 - σ)`, and its tangent
plane `((1 - ν)p₀₀ - p₀₁) l - ((1 - ν)p₀₁ + p₀₀) m - λp₀₂ t` -/
def planeBI (b0 b1 l m t : A.O) : A.O :=
  let z0 := b0 - A.nu * b1
  let z1 := b1 - b0
  let p0 := A.nu * z0 - z1
  let p1 := -((1 - A.nu) * z1)
  let p2 := A.nu * (1 - A.nu)
  ((1 - A.nu) * p0 - p1) * l - ((1 - A.nu) * p1 + p0) * m - lamO 1 b0 b1 * p2 * t

/-- row (I): the fixed plane at `(1, x, ν)` of `W = xs²` -/
def planeAI (x : Int) (l m s : A.O) : A.O :=
  ((1 + A.nu) - (x : A.O)) * l - ((1 + A.nu) * (x : A.O) + 1) * m - (x : A.O) * A.nu * s

/-- row (II): `w = β'(1 + σ')u'^[x = -1]`, the cone point `p₁ = (νw₀ - w₁, -(1 + ν)w₁, νλ(1 + ν))` of `DW = s²`,
`D = xλ`, and its tangent plane `D((1 + ν)p₁₀ - p₁₁) l - D((1 + ν)p₁₁ + p₁₀) m - p₁₂ s` -/
def wO (x : Int) (b0 b1 : A.O) : A.O × A.O :=
  let w0 := b0 - A.nu * b1
  let w1 := b0 + b1
  if x = 1 then (w0, w1) else (w0 * -(1 + A.nu) - A.nu * (w1 * -A.nu), w0 * -A.nu + w1 * -(1 + A.nu))

def planeAII (x : Int) (b0 b1 l m s : A.O) : A.O :=
  let w := wO x b0 b1
  let lm := lamO (-1) b0 b1
  let D := (x : A.O) * lm
  let p0 := A.nu * w.1 - w.2
  let p1 := -((1 + A.nu) * w.2)
  let p2 := A.nu * lm * (1 + A.nu)
  (D * ((1 + A.nu) * p0 - p1)) * l - (D * ((1 + A.nu) * p1 + p0)) * m - p2 * s

/-- row (II): the fixed plane at `(1, 1, ν)` of `V = t²` -/
def planeBII (l m t : A.O) : A.O := -(A.nu * l) + (A.nu - 2) * m - A.nu * t

/-! ## The bridge -/

namespace Local

variable (M : Local A)

theorem red_canon (k : Nat) (x : A.O) : M.red k x = rd k (M.red k x) := by
  rw [← M.red_emb]; exact M.red_cong _ _ _ (M.lift k x)

theorem red_of_cong {k : Nat} {x : A.O} {y : Zn} (h : A.cong k x (A.emb y)) : M.red k x = rd k y := by
  rw [M.red_cong _ _ _ h, M.red_emb]

theorem red_rd {k k' : Nat} (hk : k ≤ k') (x : A.O) : M.red k x = rd k (M.red k' x) :=
  M.red_of_cong (cong_mono hk (M.lift k' x))

theorem ne_zero_of_red {k : Nat} {x : A.O} (h : M.red k x ≠ ⟨0, 0⟩) : x ≠ 0 := by
  intro hx
  apply h
  rw [hx, ← emb_zero, M.red_emb]; rfl

theorem unit_ne_zero {x : A.O} (h : isUnit (M.red 1 x) = true) : x ≠ 0 := by
  apply M.ne_zero_of_red (k := 1)
  intro e; rw [e] at h; simp [isUnit] at h

include M in
theorem nu_ne_zero : A.nu ≠ 0 := by
  apply M.ne_zero_of_red (k := 2)
  rw [← emb_nu, M.red_emb]; decide

include M in
theorem pow_ne_zero (n : Nat) {x : A.O} (hx : x ≠ 0) : A.nu ^ n * x ≠ 0 := by
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_zero]; intro e; apply hx; grind
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ]
    have := M.mul_ne_zero _ _ (M.nu_ne_zero) ih
    intro e; apply this; rw [← e]; grind

/-- `(a, ν^n x) = (a, ν)^n (a, x)` -/
theorem hil_pow (a : A.O) (ha : a ≠ 0) (n : Nat) {x : A.O} (hx : x ≠ 0) :
    M.hil a (A.nu ^ n * x) = M.hil a A.nu ^ n * M.hil a x := by
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_zero]; simp; congr 1; grind
  | succ n ih =>
    have e : A.nu ^ (n + 1) * x = A.nu * (A.nu ^ n * x) := by rw [Lean.Grind.Semiring.pow_succ]; grind
    rw [e, M.hil_mul _ _ _ ha M.nu_ne_zero (M.pow_ne_zero n hx), ih]
    simp only [Int.pow_succ]; grind

/-- `(-ν, ν) = 1`, as `(a, -a) = 1` -/
theorem hil_mnu_nu : M.hil (A.emb (-Zn.nu)) A.nu = 1 := by
  rw [emb_neg, emb_nu]
  have h := M.hil_neg (-A.nu) (by intro e; apply M.nu_ne_zero; grind)
  rwa [show -(-A.nu) = A.nu by grind] at h

/-- `(ν, ν) = (ν, -1)(ν, -ν) = 1`, with `(ν, -1) = 1` from the criterion -/
theorem hil_nu_nu : M.hil (A.emb Zn.nu) A.nu = 1 := by
  have hn : A.emb Zn.nu ≠ 0 := by rw [emb_nu]; exact M.nu_ne_zero
  have h1 : M.hil (A.emb Zn.nu) (-(A.emb Zn.nu)) = 1 := M.hil_neg _ hn
  have hm1 : M.red 1 (-1 : A.O) = ⟨1, 0⟩ := by
    have : (-1 : A.O) = A.emb ⟨-1, 0⟩ := by simp only [emb]; grind
    rw [this, M.red_emb]; rfl
  have hu : isUnit (M.red 1 (-1 : A.O)) = true := by rw [hm1]; rfl
  have h2 : M.hil (A.emb Zn.nu) (-1 : A.O) = 1 := by
    rw [M.hil_unit _ _ (Or.inl rfl) hu]
    have : M.red 5 (-1 : A.O) = ⟨7, 0⟩ := by
      have : (-1 : A.O) = A.emb ⟨-1, 0⟩ := by simp only [emb]; grind
      rw [this, M.red_emb]; rfl
    rw [this]; decide
  have e : A.nu = (-1 : A.O) * (-(A.emb Zn.nu)) := by rw [emb_nu]; grind
  have hneg : -(A.emb Zn.nu) ≠ 0 := by rw [emb_nu]; intro h; apply M.nu_ne_zero; grind
  have hm1ne : (-1 : A.O) ≠ 0 := M.unit_ne_zero hu
  rw [e, M.hil_mul _ _ _ hn hm1ne hneg, h1, h2]; rfl

end Local

/-! ## Unpacking the check -/

theorem symIm_spec {mk : Nat} {b0 b1 : Zn} {c : Cand} {s : Int} (h : symIm mk b0 b1 c = some s) :
    isUnit (root (lam 1 b0 b1 * c.r)) = true ∧
    rd 10 (root (lam 1 b0 b1 * c.r) * root (lam 1 b0 b1 * c.r) - lam 1 b0 b1 * c.r) = ⟨0, 0⟩ ∧
    ∃ v Y', v ≤ 3 ∧ isUnit Y' = true ∧
      pw v * Y' = rd 8 (((1 - nu) * (b0 - nu * b1)) * c.l - ((b0 - nu * b1) + ofInt 2 * (b1 - b0)) * c.m -
        (1 - nu) * (pw c.j * root (lam 1 b0 b1 * c.r))) ∧
      s = critM mk c.p * critM mk Y' := by
  unfold symIm at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
    exact ⟨h1, h2, _, _, h3, h5, h4, (Option.some.inj h).symm⟩
  · exact absurd h (by simp)

theorem symII_spec {b0 b1 : Zn} {c : Cand} {s : Int} (h : symII b0 b1 c = some s) :
    isUnit (root (ofInt (xOf (lam (-1) b0 b1)) * lam (-1) b0 b1 * c.r)) = true ∧
    rd 10 (root (ofInt (xOf (lam (-1) b0 b1)) * lam (-1) b0 b1 * c.r) *
      root (ofInt (xOf (lam (-1) b0 b1)) * lam (-1) b0 b1 * c.r) -
      ofInt (xOf (lam (-1) b0 b1)) * lam (-1) b0 b1 * c.r) = ⟨0, 0⟩ ∧
    ∃ v Y', v ≤ 3 ∧ isUnit Y' = true ∧
      pw v * Y' = rd 8 ((ofInt (xOf (lam (-1) b0 b1)) * lam (-1) b0 b1 *
          ((1 + nu) * (wOf (xOf (lam (-1) b0 b1)) b0 b1).1)) * c.l +
        (ofInt (xOf (lam (-1) b0 b1)) * lam (-1) b0 b1 *
          (ofInt 2 * (wOf (xOf (lam (-1) b0 b1)) b0 b1).2 - (wOf (xOf (lam (-1) b0 b1)) b0 b1).1)) * c.m -
        lam (-1) b0 b1 * ((1 + nu) * (pw c.j * root (ofInt (xOf (lam (-1) b0 b1)) * lam (-1) b0 b1 * c.r)))) ∧
      s = critM nuMask c.p * critM nuMask Y' := by
  unfold symII at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
    exact ⟨h1, h2, _, _, h3, h5, h4, (Option.some.inj h).symm⟩
  · exact absurd h (by simp)

theorem xOf_pm (l : Zn) : xOf l = 1 ∨ xOf l = -1 := by
  unfold xOf; split <;> simp

theorem xOf_rd5 (l : Zn) : xOf (rd 5 l) = xOf l := by
  unfold xOf; rw [inMask5_rd5]

theorem candI_ok {x : Int} (hx : x = 1 ∨ x = -1) {c : Cand} (hc : c ∈ candsI x) :
    Wq c.l c.m = ofInt x * (c.s * c.s) ∧ Vq c.l c.m = pw (2 * c.j) * c.r ∧ isUnit c.r = true ∧
      planeA x c = pw c.e * c.p ∧ isUnit c.p = true := by
  have h : candOK x c true = true := by
    rcases hx with rfl | rfl
    · exact List.all_eq_true.mp cands_ok.1 c hc
    · exact List.all_eq_true.mp cands_ok.2.1 c hc
  simp only [candOK, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem candII_ok {c : Cand} (hc : c ∈ candsII) :
    Vq c.l c.m = c.s * c.s ∧ Wq c.l c.m = pw (2 * c.j) * c.r ∧ isUnit c.r = true ∧
      planeB c = pw c.e * c.p ∧ isUnit c.p = true := by
  have h : candOK 1 c false = true := List.all_eq_true.mp cands_ok.2.2 c hc
  simp only [candOK, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- the residue of a canonical pair is in range -/
theorem rd8_range (y : Zn) : 0 ≤ (rd 8 y).a ∧ (rd 8 y).a < 16 ∧ 0 ≤ (rd 8 y).b ∧ (rd 8 y).b < 16 := by
  simp only [rd8_eq]; omega

/-! ## Congruences over `𝒪` -/

/-- build `x ≡ y (mod ν^k)` from the congruences of the leaves -/
macro "cong_tac" : tactic =>
  `(tactic| repeat'
    (first
      | assumption
      | exact cong_refl _ _
      | apply cong_add
      | apply cong_sub
      | apply cong_mul
      | apply cong_neg))

theorem emb_lam (ε : Int) (b0 b1 : Zn) : A.emb (lam ε b0 b1) = lamO ε (A.emb b0) (A.emb b1) := by
  simp only [lam, lamO, emb_sub, emb_mul, emb_ofInt, emb_nu]

/-- `λ` mod `ν¹⁰` from `b₀, b₁` mod `ν⁸` -/
theorem cong_lam (ε : Int) {b0 b1 : A.O} {B0 B1 : Zn} (h0 : A.cong 8 b0 (A.emb B0)) (h1 : A.cong 8 b1 (A.emb B1)) :
    A.cong 10 (lamO ε b0 b1) (A.emb (lam ε B0 B1)) := by
  rw [emb_lam]
  have s0 := cong_sq h0
  have s1 : A.cong 10 (A.nu * (b1 * b1)) (A.nu * (A.emb B1 * A.emb B1)) := cong_mul (cong_refl _ _) (cong_sq h1)
  exact cong_sub s0 (cong_mul (cong_refl _ _) s1)

/-- a unit residue gives a unit -/
theorem Local.unit_of_cong (M : Local A) {k : Nat} (hk : 1 ≤ k) {y : A.O} {Y : Zn} (h : A.cong k y (A.emb Y)) (hu : isUnit Y = true) :
    isUnit (M.red 1 y) = true := by
  rw [M.red_of_cong (cong_mono hk h), isUnit_rd1]; exact hu

/-- `y ≡ ν^v Y' (mod ν⁸)` with `v ≤ 3` is `ν^v` times an element `≡ Y' (mod ν⁵)` -/
theorem split_val {y : A.O} {v : Nat} {Y' : Zn} (hv : v ≤ 3) (h : A.cong 8 y (A.emb (pw v * Y'))) :
    ∃ y', y = A.nu ^ v * y' ∧ A.cong 5 y' (A.emb Y') := by
  obtain ⟨e, he⟩ := h
  refine ⟨A.emb Y' + A.nu ^ (8 - v) * e, ?_, cong_mono (by omega) ⟨e, rfl⟩⟩
  have p8 : A.nu ^ 8 = A.nu ^ v * A.nu ^ (8 - v) := by
    rw [← Lean.Grind.Semiring.pow_add]; congr 1; omega
  rw [he, emb_mul, emb_pw, p8]; grind

/-! ## Row (I) -/

/-- **Row (I) over `K_ν`.** For `β = b₀ + b₁σ ∈ 𝒪_w*`, `σ² = ν`, with `N(β) ≡ 9 (mod 16)` and `x = ±1` with `xλ` a
square at `ν`, there is a point `P = (l, m, s, t)` of `C₂: xλW = λs², V = λt²` over `K_ν` with `X = L_A L_B(P) ≠ 0` and
`(X, -ν)_ν = (σ, β)_w`. Formalized with the hypotheses of `Local`, standing for Hensel's lemma (O'Meara 63:1), the
Hilbert symbol's symmetry and multiplicativity (Serre III.1–2) and the criteria of `Zn.lean` and `Lw.lean`. -/
theorem identityI (M : Local A) (b0 b1 : A.O) (hu : isUnit (M.red 1 b0) = true)
    (hB : classB (M.red 5 (lamO 1 b0 b1)) = true) :
    ∃ l m s t : A.O,
      (xOf (M.red 5 (lamO 1 b0 b1)) : A.O) * lamO 1 b0 b1 * WO l m = lamO 1 b0 b1 * (s * s) ∧
      VO l m = lamO 1 b0 b1 * (t * t) ∧
      planeAI (xOf (M.red 5 (lamO 1 b0 b1))) l m s * planeBI b0 b1 l m t ≠ 0 ∧
      M.hil (A.emb (-Zn.nu)) (planeAI (xOf (M.red 5 (lamO 1 b0 b1))) l m s * planeBI b0 b1 l m t) =
        M.hilL 1 b0 b1 := by
  have hn := A.nu_sq
  -- the class of `β` mod `ν⁸`, as canonical pairs
  obtain ⟨B0, c0, rg0⟩ : ∃ B0 : Zn, A.cong 8 b0 (A.emb B0) ∧
      (0 ≤ B0.a ∧ B0.a < 16 ∧ 0 ≤ B0.b ∧ B0.b < 16) :=
    ⟨_, cong_trans (M.lift 8 b0) (cong_rd 8 (by simp) _), rd8_range _⟩
  obtain ⟨B1, c1, rg1⟩ : ∃ B1 : Zn, A.cong 8 b1 (A.emb B1) ∧
      (0 ≤ B1.a ∧ B1.a < 16 ∧ 0 ≤ B1.b ∧ B1.b < 16) :=
    ⟨_, cong_trans (M.lift 8 b1) (cong_rd 8 (by simp) _), rd8_range _⟩
  have cl := cong_lam 1 c0 c1
  have r5 : M.red 5 (lamO 1 b0 b1) = rd 5 (lam 1 B0 B1) := M.red_of_cong (cong_mono (by omega) cl)
  rw [r5, xOf_rd5]
  rw [r5, classB_rd5] at hB
  have hu0 : isUnit B0 = true := by
    rw [M.red_of_cong (cong_mono (by omega) c0), isUnit_rd1] at hu; exact hu
  -- the check at this class
  have hok := checkI_all rg0 hu0 rg1
  unfold okI at hok
  simp only [hB, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hlu0, -⟩, hfs⟩ := hok
  obtain ⟨c, hc, hs⟩ := firstSome_spec hfs
  obtain ⟨hW, hV, -, hA, hp⟩ := candI_ok (xOf_pm _) hc
  obtain ⟨ht, htt, v, Y', hv, hY'u, hY, hsv⟩ := symIm_spec (mk := mnuMask) hs
  -- `t = ν^j t₁/λ`, `t₁² = λr` by Hensel
  have hlu : isUnit (M.red 1 (lamO 1 b0 b1)) = true := M.unit_of_cong (by omega) cl hlu0
  obtain ⟨linv, hinv⟩ := M.inv _ hlu
  have hred : M.red 10 (lamO 1 b0 b1 * A.emb c.r) =
      rd 10 (root (lam 1 B0 B1 * c.r) * root (lam 1 B0 B1 * c.r)) := by
    rw [M.red_of_cong (k := 10) (y := lam 1 B0 B1 * c.r) (by rw [emb_mul]; exact cong_mul cl (cong_refl _ _))]
    exact (eq_of_rd10_sub htt).symm
  obtain ⟨t1, ht1, ct1⟩ := M.hensel 10 _ _ (by omega) ht hred
  have ct1' : A.cong 8 t1 (A.emb (root (lam 1 B0 B1 * c.r))) := ct1
  -- the plane through the cone point is `νY`, `Y = ν^v Y''`
  have cY : A.cong 8 ((1 - A.nu) * (b0 - A.nu * b1) * A.emb c.l -
      ((b0 - A.nu * b1) + ((2 : Int) : A.O) * (b1 - b0)) * A.emb c.m - (1 - A.nu) * (A.nu ^ c.j * t1))
      (A.emb (pw v * Y')) := by
    rw [hY]
    refine cong_trans ?_ (cong_rd 8 (by simp) _)
    simp only [emb_add, emb_sub, emb_mul, emb_nu, emb_ofInt, emb_pw, emb_one]
    cong_tac
  obtain ⟨Y'', hYeq, cY''⟩ := split_val hv cY
  -- units
  have hpu : isUnit (M.red 1 (A.emb c.p)) = true := by rw [M.red_emb, isUnit_rd1]; exact hp
  have hYu : isUnit (M.red 1 Y'') = true := M.unit_of_cong (by omega) cY'' hY'u
  have hpY : A.emb c.p * Y'' ≠ 0 := M.mul_ne_zero _ _ (M.unit_ne_zero hpu) (M.unit_ne_zero hYu)
  have hmnu : A.emb (-Zn.nu) ≠ 0 := by rw [emb_neg, emb_nu]; intro e; apply M.nu_ne_zero; grind
  -- `X = ν^(e + 1 + v) p Y''`
  have hA' : planeAI (xOf (lam 1 B0 B1)) (A.emb c.l) (A.emb c.m) (A.emb c.s) = A.nu ^ c.e * A.emb c.p := by
    have : planeAI (xOf (lam 1 B0 B1)) (A.emb c.l) (A.emb c.m) (A.emb c.s) =
        A.emb (planeA (xOf (lam 1 B0 B1)) c) := by
      simp only [planeAI, planeA, emb_sub, emb_mul, emb_add, emb_nu, emb_ofInt, emb_one]
    rw [this, hA, emb_mul, emb_pw]
  have hB' : planeBI b0 b1 (A.emb c.l) (A.emb c.m) (A.nu ^ c.j * t1 * linv) = A.nu *
      ((1 - A.nu) * (b0 - A.nu * b1) * A.emb c.l -
        ((b0 - A.nu * b1) + ((2 : Int) : A.O) * (b1 - b0)) * A.emb c.m - (1 - A.nu) * (A.nu ^ c.j * t1)) := by
    simp only [planeBI]; grind
  have hX : planeAI (xOf (lam 1 B0 B1)) (A.emb c.l) (A.emb c.m) (A.emb c.s) *
      planeBI b0 b1 (A.emb c.l) (A.emb c.m) (A.nu ^ c.j * t1 * linv) =
      A.nu ^ (c.e + 1 + v) * (A.emb c.p * Y'') := by
    rw [hA', hB', hYeq, Lean.Grind.Semiring.pow_add, Lean.Grind.Semiring.pow_add]; grind
  refine ⟨A.emb c.l, A.emb c.m, A.emb c.s, A.nu ^ c.j * t1 * linv, ?_, ?_, ?_, ?_⟩
  · have : WO (A.emb c.l) (A.emb c.m) = A.emb (Wq c.l c.m) := by
      simp only [WO, Wq, emb_sub, emb_mul, emb_add, emb_nu, emb_ofInt, emb_one]; grind
    have hx2 : ((xOf (lam 1 B0 B1) : Int) : A.O) * ((xOf (lam 1 B0 B1) : Int) : A.O) = 1 := by
      rcases xOf_pm (lam 1 B0 B1) with e | e <;> rw [e] <;> grind
    rw [this, hW, emb_mul, emb_ofInt, emb_mul]; grind
  · have : VO (A.emb c.l) (A.emb c.m) = A.emb (Vq c.l c.m) := by
      simp only [VO, Vq, emb_sub, emb_mul, emb_nu, emb_ofInt, emb_one]; grind
    have p2 : A.nu ^ (2 * c.j) = A.nu ^ c.j * A.nu ^ c.j := by
      rw [← Lean.Grind.Semiring.pow_add]; congr 1; omega
    rw [this, hV, emb_mul, emb_pw, p2]; grind
  · rw [hX]; exact M.pow_ne_zero _ hpY
  · rw [hX, M.hil_pow _ hmnu _ hpY, M.hil_mnu_nu, Int.one_pow, Int.one_mul,
      M.hil_mul _ _ _ hmnu (M.unit_ne_zero hpu) (M.unit_ne_zero hYu),
      M.hil_unit _ _ (Or.inr rfl) hpu, M.hil_unit _ _ (Or.inr rfl) hYu, M.red_emb, critK_mnu hp,
      M.red_of_cong cY'', critK_mnu hY'u, ← hsv,
      M.hilL_unit 1 b0 b1 (Or.inl rfl) hu, M.red_of_cong (cong_mono (by omega) c0),
      M.red_of_cong (cong_mono (by omega) c1), critL_rd]

/-! ## Row (II) -/

theorem cong_w {x : Int} (hx : x = 1 ∨ x = -1) {b0 b1 : A.O} {B0 B1 : Zn} (h0 : A.cong 8 b0 (A.emb B0))
    (h1 : A.cong 8 b1 (A.emb B1)) :
    A.cong 8 (wO x b0 b1).1 (A.emb (wOf x B0 B1).1) ∧ A.cong 8 (wO x b0 b1).2 (A.emb (wOf x B0 B1).2) := by
  rcases hx with rfl | rfl
  · simp only [wO, wOf, ↓reduceIte, emb_add, emb_sub, emb_mul, emb_nu]
    constructor <;> cong_tac
  · simp only [wO, wOf, Int.reduceEq, ↓reduceIte, emb_add, emb_sub, emb_mul, emb_neg, emb_nu, emb_one]
    constructor <;> cong_tac

/-- **Row (II) over `K_ν`.** For `β' = b₀ + b₁σ' ∈ 𝒪_w*`, `σ'² = -ν`, with `N(β') ≡ 9 (mod 16)` and `D = xλ` a
square at `ν`, there is a point `P = (l, m, s, t)` of `C₂: DW = s², V = t²` over `K_ν` with `X = L_A L_B(P) ≠ 0` and
`(X, ν)_ν = (σ', β')_w`. Formalized with the hypotheses of `Local`, as `identityI`. -/
theorem identityII (M : Local A) (b0 b1 : A.O) (hu : isUnit (M.red 1 b0) = true)
    (hB : classB (M.red 5 (lamO (-1) b0 b1)) = true) :
    ∃ l m s t : A.O,
      (xOf (M.red 5 (lamO (-1) b0 b1)) : A.O) * lamO (-1) b0 b1 * WO l m = s * s ∧
      VO l m = t * t ∧
      planeAII (xOf (M.red 5 (lamO (-1) b0 b1))) b0 b1 l m s * planeBII l m t ≠ 0 ∧
      M.hil (A.emb Zn.nu) (planeAII (xOf (M.red 5 (lamO (-1) b0 b1))) b0 b1 l m s * planeBII l m t) =
        M.hilL (-1) b0 b1 := by
  have hn := A.nu_sq
  obtain ⟨B0, c0, rg0⟩ : ∃ B0 : Zn, A.cong 8 b0 (A.emb B0) ∧
      (0 ≤ B0.a ∧ B0.a < 16 ∧ 0 ≤ B0.b ∧ B0.b < 16) :=
    ⟨_, cong_trans (M.lift 8 b0) (cong_rd 8 (by simp) _), rd8_range _⟩
  obtain ⟨B1, c1, rg1⟩ : ∃ B1 : Zn, A.cong 8 b1 (A.emb B1) ∧
      (0 ≤ B1.a ∧ B1.a < 16 ∧ 0 ≤ B1.b ∧ B1.b < 16) :=
    ⟨_, cong_trans (M.lift 8 b1) (cong_rd 8 (by simp) _), rd8_range _⟩
  have cl := cong_lam (-1) c0 c1
  have r5 : M.red 5 (lamO (-1) b0 b1) = rd 5 (lam (-1) B0 B1) := M.red_of_cong (cong_mono (by omega) cl)
  rw [r5, xOf_rd5]
  rw [r5, classB_rd5] at hB
  have hu0 : isUnit B0 = true := by
    rw [M.red_of_cong (cong_mono (by omega) c0), isUnit_rd1] at hu; exact hu
  have hok := checkII_all rg0 hu0 rg1
  unfold okII at hok
  simp only [hB, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨-, -⟩, hfs⟩ := hok
  obtain ⟨c, hc, hs⟩ := firstSome_spec hfs
  obtain ⟨hV, hW, -, hA, hp⟩ := candII_ok hc
  obtain ⟨ht, htt, v, Y', hv, hY'u, hY, hsv⟩ := symII_spec hs
  have hxpm := xOf_pm (lam (-1) B0 B1)
  generalize xOf (lam (-1) B0 B1) = x at hxpm ht htt hY ⊢
  -- `s = ν^j s₁`, `s₁² = Dr` by Hensel
  have cD : A.cong 10 ((x : A.O) * lamO (-1) b0 b1) (A.emb (ofInt x * lam (-1) B0 B1)) := by
    rw [emb_mul, emb_ofInt]; exact cong_mul (cong_refl _ _) cl
  have hred : M.red 10 ((x : A.O) * lamO (-1) b0 b1 * A.emb c.r) =
      rd 10 (root (ofInt x * lam (-1) B0 B1 * c.r) * root (ofInt x * lam (-1) B0 B1 * c.r)) := by
    rw [M.red_of_cong (k := 10) (y := ofInt x * lam (-1) B0 B1 * c.r)
      (by rw [emb_mul]; exact cong_mul cD (cong_refl _ _))]
    exact (eq_of_rd10_sub htt).symm
  obtain ⟨s1, hs1, cs1⟩ := M.hensel 10 _ _ (by omega) ht hred
  have cs1' : A.cong 8 s1 (A.emb (root (ofInt x * lam (-1) B0 B1 * c.r))) := cs1
  obtain ⟨cw1, cw2⟩ := cong_w hxpm c0 c1
  have cl8 := cong_mono (show 8 ≤ 10 by omega) cl
  -- the plane through the cone point is `νY`, `Y = ν^v Y''`
  have cY : A.cong 8 ((x : A.O) * lamO (-1) b0 b1 * ((1 + A.nu) * (wO x b0 b1).1) * A.emb c.l +
      (x : A.O) * lamO (-1) b0 b1 * (((2 : Int) : A.O) * (wO x b0 b1).2 - (wO x b0 b1).1) * A.emb c.m -
      lamO (-1) b0 b1 * ((1 + A.nu) * (A.nu ^ c.j * s1))) (A.emb (pw v * Y')) := by
    rw [hY]
    refine cong_trans ?_ (cong_rd 8 (by simp) _)
    simp only [emb_add, emb_sub, emb_mul, emb_nu, emb_ofInt, emb_pw, emb_one]
    cong_tac
  obtain ⟨Y'', hYeq, cY''⟩ := split_val hv cY
  have hpu : isUnit (M.red 1 (A.emb c.p)) = true := by rw [M.red_emb, isUnit_rd1]; exact hp
  have hYu : isUnit (M.red 1 Y'') = true := M.unit_of_cong (by omega) cY'' hY'u
  have hpY : A.emb c.p * Y'' ≠ 0 := M.mul_ne_zero _ _ (M.unit_ne_zero hpu) (M.unit_ne_zero hYu)
  have hnu0 : A.emb Zn.nu ≠ 0 := by rw [emb_nu]; exact M.nu_ne_zero
  -- `X = ν^(1 + v + e) Y'' p`
  have hA' : planeAII x b0 b1 (A.emb c.l) (A.emb c.m) (A.nu ^ c.j * s1) = A.nu *
      ((x : A.O) * lamO (-1) b0 b1 * ((1 + A.nu) * (wO x b0 b1).1) * A.emb c.l +
        (x : A.O) * lamO (-1) b0 b1 * (((2 : Int) : A.O) * (wO x b0 b1).2 - (wO x b0 b1).1) * A.emb c.m -
        lamO (-1) b0 b1 * ((1 + A.nu) * (A.nu ^ c.j * s1))) := by
    simp only [planeAII]; grind
  have hB' : planeBII (A.emb c.l) (A.emb c.m) (A.emb c.s) = A.nu ^ c.e * A.emb c.p := by
    have : planeBII (A.emb c.l) (A.emb c.m) (A.emb c.s) = A.emb (planeB c) := by
      simp only [planeBII, planeB, emb_sub, emb_mul, emb_add, emb_neg, emb_nu, emb_ofInt]; grind
    rw [this, hA, emb_mul, emb_pw]
  have hX : planeAII x b0 b1 (A.emb c.l) (A.emb c.m) (A.nu ^ c.j * s1) *
      planeBII (A.emb c.l) (A.emb c.m) (A.emb c.s) = A.nu ^ (1 + v + c.e) * (A.emb c.p * Y'') := by
    rw [hA', hB', hYeq, Lean.Grind.Semiring.pow_add, Lean.Grind.Semiring.pow_add]; grind
  refine ⟨A.emb c.l, A.emb c.m, A.nu ^ c.j * s1, A.emb c.s, ?_, ?_, ?_, ?_⟩
  · have : WO (A.emb c.l) (A.emb c.m) = A.emb (Wq c.l c.m) := by
      simp only [WO, Wq, emb_sub, emb_mul, emb_add, emb_nu, emb_ofInt, emb_one]; grind
    have p2 : A.nu ^ (2 * c.j) = A.nu ^ c.j * A.nu ^ c.j := by
      rw [← Lean.Grind.Semiring.pow_add]; congr 1; omega
    rw [this, hW, emb_mul, emb_pw, p2]; grind
  · have : VO (A.emb c.l) (A.emb c.m) = A.emb (Vq c.l c.m) := by
      simp only [VO, Vq, emb_sub, emb_mul, emb_nu, emb_ofInt, emb_one]; grind
    rw [this, hV, emb_mul]
  · rw [hX]; exact M.pow_ne_zero _ hpY
  · rw [hX, M.hil_pow _ hnu0 _ hpY, M.hil_nu_nu, Int.one_pow, Int.one_mul,
      M.hil_mul _ _ _ hnu0 (M.unit_ne_zero hpu) (M.unit_ne_zero hYu),
      M.hil_unit _ _ (Or.inl rfl) hpu, M.hil_unit _ _ (Or.inl rfl) hYu, M.red_emb, critK_nu hp,
      M.red_of_cong cY'', critK_nu hY'u, ← hsv,
      M.hilL_unit (-1) b0 b1 (Or.inr rfl) hu, M.red_of_cong (cong_mono (by omega) c0),
      M.red_of_cong (cong_mono (by omega) c1), critL_rd]

end ThetaLaws.Pairing
