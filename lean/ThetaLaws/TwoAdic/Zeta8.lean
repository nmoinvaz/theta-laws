import ThetaLaws.TwoAdic.F2
import ThetaLaws.TwoAdic.Zeta8Data
import ThetaLaws.TwoAdic.Floor

/-!
# (81): the 2-Selmer group over `ℚ(√−2)` by a descent over `ℚ(ζ₈)`

`proofs/two-adic.md`, Section 7, the proof of (81), with `proofs/two_adic/zeta8.py`. At one prime `p ≡ 1 (mod 8)`,
`u = 1`, `Sel₂(E_D/K)` lies in `⟨ζ, 1 + √2, 1 − ζ, ϖ, τϖ⟩ ⊂ F*/F*²`, cut out at `𝔓, 𝔓'` by the span of the 2-torsion
and at `√−2` by the image of `E(K_v)`. Every symbol at `𝔓` is a Hilbert symbol at `w = (1 − ζ)` against `ϖ`, or `s`,
so `dim Sel₂` is a function `dimSel(c, s)` of the class `c` of `ϖ` at `w` and the spin `s = (τϖ/𝔓)`. Lean
recomputes it from the PARI tables, checks it against `zeta8.dim_sel` at every case, and checks the claims of the
proof at every case.
-/

namespace ThetaLaws.TwoAdic

namespace Zeta8Tables

variable (Z : Zeta8Tables)

/-- `(a, b)_w = −1`, as 0 or 1 -/
def hil (a b : Nat) : Nat := dot (linApply Z.gram a) b

/-- `τ: ζ ↦ ζ³` on classes at `w` -/
def tauC (a : Nat) : Nat := linApply Z.tau a

/-- the class at `√−2` of the norm to `K` -/
def normC (a : Nat) : Nat := linApply Z.norm a

/-- the number of the `2⁵` products of `ζ, 1 + √2, 1 − ζ, ϖ, τϖ` that lie in the local images, at the class `c` of
`ϖ`, the spin `s` and `D = xλ` (`xm = 1` for `x = −1`), as `zeta8.dim_sel` counts them -/
def selCount (c s xm : Nat) : Nat :=
  let xw := xm * Z.m1
  let base := Z.gens.map (fun g => ((Z.hil g c <<< 1) ||| (Z.hil (Z.tauC g) c <<< 3), g)) ++
    [(1 ||| (s <<< 3), c), ((s <<< 1) ||| 4, Z.tauC c)]
  let v1 := 1 ||| ((s ^^^ Z.hil (xw ^^^ Z.th1) c) <<< 1) ||| 4 ||| ((s ^^^ Z.hil (xw ^^^ Z.th1p) c) <<< 3)
  let v2 := (Z.hil (Z.th1 ^^^ Z.tw) c <<< 1) ||| 4 ||| ((s ^^^ Z.hil (xw ^^^ Z.tw) c) <<< 3)
  ((List.range 32).filter fun e =>
    let vp := (List.range 5).foldl (fun acc i => acc ^^^ ((e >>> i) &&& 1) * (base.getD i (0, 0)).1) 0
    let vw := (List.range 5).foldl (fun acc i => acc ^^^ ((e >>> i) &&& 1) * (base.getD i (0, 0)).2) 0
    (vp == 0 || vp == v1 || vp == v2 || vp == (v1 ^^^ v2)) && Z.imgV.contains vw).length

/-- `dim Sel₂(E_D/K)` -/
def dimSel (c s xm : Nat) : Nat := Nat.log2 (Z.selCount c s xm)

/-- `x = ±1` with `D = xλ` a square at `√−2`, from the class of `λ = N(ϖ)`: 0 for 1, 1 for −1, 2 for neither -/
def xOf (c : Nat) : Nat := if Z.normC c == 0 then 0 else if Z.normC c == Z.vm1 then 1 else 2

/-- the cases of `zeta8.run`: unit classes with `(c, τc)_w = 1`, `D` a square at `√−2` (`(2/p)₄ = 1`) -/
def isCase (c : Nat) : Bool := c % 2 == 0 && Z.hil c (Z.tauC c) == 0 && Z.xOf c != 2 && Z.hil Z.sq2 c == 0

/-- class A: `(−4/p)₈ = ((1 + i)/𝔓) = 1` -/
def classA (c : Nat) : Bool := Z.hil Z.onei c == 0

/-- the symbols `((1 + ζ^j)/𝔓) = −1` at `j = 1, 3, 5, 7`, as 0 or 1 -/
def syms (c : Nat) : List Nat := Z.onez.map fun z => Z.hil z c

end Zeta8Tables

/-- the tables pass: the Gram matrix is symmetric, `τ` has order 2 and preserves the symbol, `−1` is a square at `w`,
the image at `√−2` is a subgroup of order 8, isotropic -/
def Zeta8Tables.ok (Z : Zeta8Tables) : Bool :=
  let all := List.range 64
  all.all (fun a => all.all fun b => Z.hil a b == Z.hil b a && Z.hil (Z.tauC a) (Z.tauC b) == Z.hil a b) &&
    all.all (fun a => Z.tauC (Z.tauC a) == a) && Z.m1 == 0 && Z.imgV.length == 8 &&
    Z.imgV.all (fun a => Z.imgV.all fun b => Z.imgV.contains (a ^^^ b) && Z.hil a b == 0)

theorem zeta8_ok : zeta8Tables.ok = true := by decide +kernel

/-- **Lean's `dimSel` against `zeta8.dim_sel`** at every unit class `c` with `(c, τc)_w = 1`, both `s` and `x = ±1`:
the count is `2^dim` -/
theorem zeta8_dims : zeta8Dims.all (fun (c, s, xm, d) => zeta8Tables.selCount c s xm == 2 ^ d) = true := by
  decide +kernel

/-- the exported list covers every such case -/
theorem zeta8_dims_complete : ((List.range 64).filter fun c => c % 2 == 0 && zeta8Tables.hil c (zeta8Tables.tauC c) == 0).length * 4 =
    zeta8Dims.length := by decide +kernel

/-- the claim of the proof at one case: in class A, the four symbols agree; `dim Sel₂ = 3` exactly where they are
`−1`, and 5 or even elsewhere; in class B, `dim Sel₂ = 3` -/
def claim81 (Z : Zeta8Tables) (c s : Nat) : Bool :=
  let d := Z.dimSel c s (Z.xOf c)
  if Z.classA c then
    (Z.syms c == [1, 1, 1, 1] || Z.syms c == [0, 0, 0, 0]) &&
      ((d == 3) == (Z.syms c == [1, 1, 1, 1])) && (d == 3 || d == 5 || d % 2 == 0)
  else d == 3

/-- **(81), the cases** (`zeta8.py`): at every case, the claim holds -/
theorem claim81_cases : (List.range 64).all (fun c => !zeta8Tables.isCase c ||
    [0, 1].all fun s => claim81 zeta8Tables c s) = true := by decide +kernel

/-- the counts `zeta8.py` prints: (class A, symbols none, dim even), (A, none, 5), (A, all, 3), (B, some, 3) -/
def counts81 (Z : Zeta8Tables) : List Nat :=
  let cases := (List.range 64).filter Z.isCase
  let n (p : Nat → Nat → Bool) := (cases.flatMap fun c => [0, 1].filter (p c)).length
  [n fun c s => Z.classA c && Z.syms c == [0, 0, 0, 0] && Z.dimSel c s (Z.xOf c) % 2 == 0,
   n fun c s => Z.classA c && Z.syms c == [0, 0, 0, 0] && Z.dimSel c s (Z.xOf c) == 5,
   n fun c s => Z.classA c && Z.syms c == [1, 1, 1, 1] && Z.dimSel c s (Z.xOf c) == 3,
   n fun c s => !Z.classA c && Z.syms c != [0, 0, 0, 0] && Z.syms c != [1, 1, 1, 1] && Z.dimSel c s (Z.xOf c) == 3,
   cases.length * 2]

theorem counts81_printed : counts81 zeta8Tables = [4, 4, 8, 16, 32] := by decide +kernel

/-- One class A or B prime `p ≡ 1 (mod 8)` of (81), with `u = 1`, and what the proof takes from outside Lean. -/
structure Zeta8Setting where
  /-- the class of `ϖ` at `w` and the spin `s = (τϖ/𝔓)` -/
  c : Nat
  s : Nat
  hc : c < 64
  hs : s < 2
  /-- `dim Sel₂(E_D/K)` -/
  selDim : Nat
  /-- the true local data -/
  loc : Zeta8Tables
  /-- **PARI**: the tables of `zeta8.py` (`GRAM`, `TAU`, `NORM` by `nfhilbert`, `ideallog`; the image at `√−2` by
  `local_v`'s search for points), exported by `lean/scripts/zeta8_tables.py` -/
  pari : loc = zeta8Tables
  /-- **Reciprocity**: `ϖ` is a unit at `w`, `(ϖ, τϖ)_w = s² = 1` by the product formula, and `λ = ϖ τϖ` puts `D`
  in a square class at `√−2` with `(2/p)₄ = (√2/𝔓) = 1`, as in classes A and B -/
  reciprocity : loc.isCase c = true
  /-- **Schaefer**, [arXiv:1507.08324](https://arxiv.org/abs/1507.08324), Lemma 3.8, with the descent of `zeta8.py`:
  the image at `𝔭` is spanned by the 2-torsion (additive reduction), the image at `√−2` is that of `D = 1` (order 8
  by Schaefer, found whole by the search), and `(g/𝔓) = (g, ϖ)_w` for 2-units `g`. So `dim Sel₂ = dimSel`. -/
  schaefer : selDim = loc.dimSel c s (loc.xOf c)
  /-- **Cassels** (as in `Cited.cassels`): `dim Sel₂ − 1 ≡ corank Sel_{2^∞} (mod 2)`, and the corank is even, so
  `dim Sel₂` is odd -/
  cassels : selDim % 2 = 1
  /-- class A: `(−4/p)₈ = 1` -/
  classA : Prop
  classRule : classA ↔ loc.classA c = true
  /-- `((1 + ζ)/p) = −1` for one `ζ` of order 8, given as an index `j` of `ζ^j`, `j = 1, 3, 5, 7` -/
  j : Nat
  hj : j < 4
  symMinus : Prop
  /-- `((1 + ζ)/p) = ((1 + ζ)/𝔓) = ((1 + ζ), ϖ)_w`, by reciprocity in `F` -/
  symRule : symMinus ↔ (loc.syms c).getD j 0 = 1

/-- **(81), the Selmer group** (`zeta8.py`). In class A, `dim Sel₂ = 3` exactly where `((1 + ζ)/p) = −1`, at each
`ζ` of order 8, and 5 elsewhere; in class B, `dim Sel₂ = 3`.

Formalized with the hypotheses `pari`, `reciprocity`, `schaefer`, `cassels`, `classRule` and `symRule` of
`Zeta8Setting`. -/
theorem law81_sel (x : Zeta8Setting) :
    (x.classA → ((x.selDim = 3 ↔ x.symMinus) ∧ (x.selDim = 3 ∨ x.selDim = 5))) ∧ (¬ x.classA → x.selDim = 3) := by
  have hcase := x.reciprocity
  have hsel := x.schaefer
  have hcl := x.classRule
  have hsym := x.symRule
  have hodd := x.cassels
  rw [x.pari] at hcase hsel hcl hsym
  have h := List.all_eq_true.mp claim81_cases x.c (List.mem_range.mpr x.hc)
  rw [hcase] at h
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at h
  have hs : x.s ∈ [0, 1] := by
    have : x.s = 0 ∨ x.s = 1 := by have := x.hs; omega
    rcases this with h | h <;> simp [h]
  have h := h x.s hs
  unfold claim81 at h
  rw [← hsel] at h
  have hj := x.hj
  constructor
  · intro hA
    have hA' := hcl.mp hA
    simp only [hA', ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨?_, ?_⟩
    · rw [hsym]
      have : x.j = 0 ∨ x.j = 1 ∨ x.j = 2 ∨ x.j = 3 := by omega
      rcases h1 with e | e <;> rw [e] at h2 ⊢ <;> rcases this with r | r | r | r <;> simp [r] at h2 ⊢ <;>
        omega
    · omega
  · intro hB
    have hB' : zeta8Tables.classA x.c = false := by
      cases e : zeta8Tables.classA x.c
      · rfl
      · exact absurd (hcl.mpr e) hB
    simp only [hB', Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h
    exact h

/-- The `𝒪₂`-module step of (81) (`two-adic.md`, Section 7): `Sel_{2^∞} ≅ (K₂/𝒪₂)^r ⊕ ⊕_{j ≤ m} 𝒪₂/(√−2)^{a_j}`,
`𝒪₂ = ℤ₂[√−2]`, a discrete valuation ring. -/
structure Module81 (t : Twist) where
  /-- the corank and the lengths of the finite part -/
  r : Nat
  as : List Nat
  pos : ∀ a ∈ as, 1 ≤ a
  /-- `dim Sel₂(E_D/K)` -/
  selDim : Nat
  /-- **Lemma 13** with the floor of (80): in class A `R̂₀ = 0`, so `dim Sel_{√−2} = 1 + r + m = 3` -/
  lemma13 : r + as.length = 2
  /-- `E_D(K)[2^∞] = ⟨T⟩` (Lemma 3), so `dim Sel₂ = 1 + 2r + Σ min(a_j, 2)` -/
  selDim_eq : selDim = 1 + 2 * r + (as.map (min · 2)).sum
  /-- **Burungale–Flach** and **Burungale–Tian**: `L ≠ 0` exactly where the corank is 0; then `Ш[2^∞]` is the
  finite part, of order `2^{Σ a_j}`, and `v₂(V₁) = 2 + ½ v₂|Ш|` -/
  corank : ¬ t.Lzero ↔ r = 0
  sha : r = 0 → t.v2Sha = as.sum
  bsd : ¬ t.Lzero → 2 * t.v2V = 4 + t.v2Sha

/-- **(81), the module step.** `dim Sel₂ = 3` exactly where `L ≠ 0` and `v₂(V₁) = 3`, that is `V₁ ≡ 8 (mod 16)`. -/
theorem law81_module {t : Twist} (M : Module81 t) : M.selDim = 3 ↔ (¬ t.Lzero ∧ t.v2V = 3) := by
  obtain ⟨r, as, pos, selDim, l13, hs, corank, sha, bsd⟩ := M
  simp only
  rcases as with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩
  · simp at l13 hs
    refine ⟨fun h => by omega, fun ⟨hz, _⟩ => ?_⟩
    have := corank.mp hz
    omega
  · have h1 := pos a1 (by simp)
    simp at l13 hs
    refine ⟨fun h => by omega, fun ⟨hz, _⟩ => ?_⟩
    have := corank.mp hz
    omega
  · have h1 := pos a1 (by simp)
    have h2 := pos a2 (by simp)
    simp at l13 hs
    have hz : ¬ t.Lzero := corank.mpr l13
    have hv := sha l13
    have hb := bsd hz
    simp at hv
    constructor
    · intro h
      refine ⟨hz, ?_⟩
      omega
    · rintro ⟨_, hv3⟩
      omega
  · simp at l13
    omega

end ThetaLaws.TwoAdic
