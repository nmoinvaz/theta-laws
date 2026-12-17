import ThetaLaws.TwoAdic.F2

/-!
# The Selmer function Ψ at the inert fields

`proofs/two-adic.md`, Lemmas 7, 14 and 15. At `d = 11, 19, 43, 67, 163`, `L = K(E[2])` is cyclic cubic over `K`,
2 is totally ramified in `L/K` with one prime `𝔔` over it, and `√−d` splits into `𝔇₁𝔇₂𝔇₃`. A class of
`L_𝔔*/L_𝔔*²` is a vector of `𝔽₂⁸`, bit 0 its valuation; a class at the `𝔇_k` is a vector of `𝔽₂⁶`, bits `2k` and
`2k + 1` the valuation and residue at `𝔇_k`.

`InertTables` holds what PARI computes for these classes, and `psi` is the function of `inert1.py` built from them:
the rank of the norm, the conditions at 2 and `√−d`, and the condition at `𝔭_i`, over the `{2, √−d}`-units of `L`
and the three conjugates `ϖ_m` of `ϖ`.
-/

namespace ThetaLaws.TwoAdic

/-- The PARI tables at one inert field, as `lean/scripts/two_adic_tables.py` exports them from the `Descent` of
`laws/heegner35.py` and the classes of `proofs/two_adic/inert1.py` and `inert2.py`. -/
structure InertTables where
  d : Nat
  /-- row `i`: the Hilbert symbol at `𝔔` of basis class `i` against each basis class -/
  gram : List Nat
  /-- the action of `σ` on the classes at `𝔔`, by the images of the basis classes -/
  sig : List Nat
  /-- `σ𝔇_j = 𝔇_{perm j}` -/
  perm : List Nat
  /-- the classes at `𝔔` of the seven `{2, √−d}`-generators: three units, a generator of `𝔔`, of each `𝔇_k` -/
  cBase : List Nat
  /-- their classes at the `𝔇_k` -/
  dBase : List Nat
  /-- their valuations at the `𝔇_k` -/
  vBase : List (List Nat)
  /-- the class of their norm to `K` on `−1, 2, √−d` -/
  normBase : List Nat
  /-- the image of `E_D(K_2)/2` in `L_𝔔*/L_𝔔*²`, at each of the 16 classes of `D` in `K_2*/K_2*²` -/
  img2 : List (List Nat)
  /-- the image at the `𝔇_k`, at each of the 4 classes of `D` in `K_{√−d}*/K_{√−d}*²` -/
  imgD : List (List Nat)
  /-- the classes at `𝔔` of `(θ − σθ)(θ − σ²θ)`, `θ − σθ` and `θ − σ²θ` -/
  cBeta : List Nat
  /-- the classes at `𝔔` of `w = 1, −1, √−d, −√−d` -/
  cW : List Nat
  /-- the classes at `𝔔` of `υ, συ, σ²υ`, `υ` the unit of (64) (zero at 11, 19, 67) -/
  ups : List Nat
  /-- the classes at 2 and at `√−d` of `u = 1, −1, √−d, −√−d, 2, −2, 2√−d, −2√−d` -/
  u2 : List Nat
  ud : List Nat
  /-- the classes at `𝔔` and valuations at the `𝔇_k` of `α₁α₂` and `α₁α₃`, `α` of `G_d` -/
  alq : List Nat
  alqV : List (List Nat)
  /-- each unit `ε` of `L` mod squares: its class at `𝔔`, its residues at the `𝔇_k` (3 bits), and the class of `σε` -/
  unitC : List Nat
  unitB : List Nat
  unitS : List Nat
  /-- the class of `1 + 4ω` at 2 in `K` -/
  eta2 : Nat
  /-- the classes at `𝔔` of `1 + 4ω` and `−1` -/
  hK : Nat
  m1 : Nat

namespace InertTables

variable (T : InertTables)

/-- `(a, b)_𝔔 = −1`, as 0 or 1 -/
def hil (a b : Nat) : Nat := dot (linApply T.gram a) b

/-- `σ` on a class at `𝔔` -/
def sigma (a : Nat) : Nat := linApply T.sig a

/-- `j` with `σ^m 𝔇_j = 𝔇_k`: the class of `σ^m ϖ` at `𝔇_k` is that of `ϖ` at `𝔇_j` -/
def invPerm (k : Nat) : Nat → Nat
  | 0 => k
  | m + 1 => T.perm.idxOf (invPerm k m)

/-- `g` has no root mod `p_i`: some `(σ^j υ, ϖ)_𝔔 = −1`, `c` the class of `ϖ` -/
def noRoot (c : Nat) : Bool := T.ups.any fun u => T.hil u c == 1

/-- the basis classes of `L_𝔔*/L_𝔔*²` -/
def basis8 : List Nat := (List.range 8).map (1 <<< ·)

/-- each image is a group of order 4 listed as `[0, a, b, a + b]`, `a, b` independent -/
def imageOK (W : List Nat) : Bool :=
  W.length == 4 && W.head? == some 0 && W.all (fun x => W.all fun y => W.contains (x ^^^ y)) &&
    rank ((W.drop 1).take 2) == 2

/-- What Lean checks of the entered tables: the Hilbert symbol at `𝔔` is symmetric and nondegenerate, `σ` has order
3 and keeps it, the images are groups of order 4 and the image at 2 is isotropic, `σ` permutes the `𝔇_k` without a
fixed point, and the class maps are additive where the tables meet: `υ` has conjugates `συ, σ²υ` of product 1,
`(θ − σθ)(θ − σ²θ)` and `−√−d` are products, and `−1` is `w = −1`. -/
def ok : Bool :=
  basis8.all (fun x => basis8.all fun y => T.hil x y == T.hil y x) && rank T.gram == 8 &&
  basis8.all (fun x => T.sigma (T.sigma (T.sigma x)) == x) &&
  basis8.all (fun x => basis8.all fun y => T.hil (T.sigma x) (T.sigma y) == T.hil x y) &&
  T.img2.length == 16 && T.img2.all imageOK && T.imgD.length == 4 && T.imgD.all imageOK &&
  T.img2.all (fun W => W.all fun x => W.all fun y => T.hil x y == 0) &&
  (T.perm == [1, 2, 0] || T.perm == [2, 0, 1]) &&
  T.ups.getD 1 0 == T.sigma (T.ups.getD 0 0) && T.ups.getD 2 0 == T.sigma (T.ups.getD 1 0) &&
  (T.ups.getD 0 0 ^^^ T.ups.getD 1 0 ^^^ T.ups.getD 2 0) == 0 &&
  T.cBeta.getD 0 0 == (T.cBeta.getD 1 0 ^^^ T.cBeta.getD 2 0) &&
  T.cW.getD 0 0 == 0 && T.cW.getD 3 0 == (T.cW.getD 1 0 ^^^ T.cW.getD 2 0) && T.m1 == T.cW.getD 1 0 &&
  T.unitS == T.unitC.map T.sigma

end InertTables

/-- the four classes `b` of `ϖ` at `𝔇₁, 𝔇₂, 𝔇₃` with `Σ b = 0`, as 3-bit masks: `(0,0,0), (1,1,0), (1,0,1), (0,1,1)` -/
def bClasses : List Nat := [0, 3, 5, 6]

/-- the unit classes at `𝔔`, `c = 0, 2, …, 254`: bit 0, the valuation, is clear -/
def unitClasses : List Nat := (List.range 128).map (2 * ·)

/-- bit `k` of `x` -/
def bit (x k : Nat) : Nat := (x >>> k) &&& 1

/-- `Σ_k (vals_k mod 2) 2^k` -/
def vMask (vals : List Nat) : Nat := (vals.getD 0 0 % 2) + 2 * (vals.getD 1 0 % 2) + 4 * (vals.getD 2 0 % 2)

/-! ## Ψ, built in levels

`Ψ` at one case is the rank computation of `Psi.dim` in `inert1.py`. Its pieces depend on few of the six inputs, so
they are built in levels, `c`, then `b`, then `τ`, and the kernel computes each piece once per level. -/

/-- the data of one class `c` of `ϖ` at `𝔔`: its conjugates `ϖ_m = σ^m ϖ`, and the symbols at `𝔓_m` of the fixed
classes, each a mask `Σ_m (x, ϖ_m)_𝔔 2^m` -/
structure LevelC where
  cm : List Nat
  hBase : List Nat
  hW : List Nat
  hBeta : List Nat
  /-- `(ϖ, σ²ϖ)_𝔔` -/
  h02 : Nat

/-- `Σ_m (a, ϖ_m)_𝔔 2^m` for the conjugates `cm` -/
def hMask (T : InertTables) (cm : List Nat) (a : Nat) : Nat :=
  let ga := linApply T.gram a
  dot ga (cm.getD 0 0) + 2 * dot ga (cm.getD 1 0) + 4 * dot ga (cm.getD 2 0)

def levelC (T : InertTables) (c : Nat) : LevelC :=
  let c1 := T.sigma c
  let c2 := T.sigma c1
  let cm := [c, c1, c2]
  { cm := cm, hBase := T.cBase.map (hMask T cm), hW := T.cW.map (hMask T cm), hBeta := T.cBeta.map (hMask T cm),
    h02 := T.hil c c2 }

/-- A class of `V = 𝔽₂⁴ ⊕ 𝔽₂⁸ ⊕ 𝔽₂⁶ ⊕ 𝔽₂⁶`: the class of the norm on `−1, 2, √−d, λ_i` (bits 0–3), the class at `𝔔`
(bits 4–11), the classes at `𝔇₁, 𝔇₂, 𝔇₃` (bits 12–17) and at `𝔓₁, 𝔓₂, 𝔓₃` (bits 18–23). -/
def vcol (n c dc pc : Nat) : Nat := n ||| (c <<< 4) ||| (dc <<< 12) ||| (pc <<< 18)

/-- the data of `(c, b)`: the residues of each `ϖ_m` at the `𝔇_k` (3-bit masks), and the columns in `V` of the seven
`{2, √−d}`-generators, whose symbols at `𝔓_m` are `(x, ϖ_m)_𝔔` times their residues against `ϖ_m` at the `𝔇_k` -/
structure LevelCB where
  bv : List Nat
  base : List Nat

def levelCB (T : InertTables) (c b : Nat) : LevelCB :=
  let C := levelC T c
  -- the class of σ^m ϖ at 𝔇_k is that of ϖ at 𝔇_j, σ^m 𝔇_j = 𝔇_k
  let bvm := fun m => bit b (T.invPerm 0 m) + 2 * bit b (T.invPerm 1 m) + 4 * bit b (T.invPerm 2 m)
  let bv := [bvm 0, bvm 1, bvm 2]
  let sym := fun hm vm m => bit hm m ^^^ dot vm (bv.getD m 0)
  let pcol := fun hm vm => (sym hm vm 0 <<< 1) ||| (sym hm vm 1 <<< 3) ||| (sym hm vm 2 <<< 5)
  let base := ((T.normBase.zip T.cBase).zip ((T.dBase.zip T.vBase).zip C.hBase)).map fun ((n, cb), ((dc, vb), hm)) =>
    vcol n cb dc (pcol hm (vMask vb))
  { bv := bv, base := base }

/-- two generators of the image at 2, in `V`, at `τ` (`y = 1` or `1 + 4ω`): each image is listed as a group of order
4 in increasing order, `[0, a, b, a + b]` (`images_ok`) -/
def img2V (T : InertTables) (tau : Nat) : List Nat := (((T.img2.getD (tau * T.eta2) []).drop 1).take 2).map (· <<< 4)

/-- two generators of the image at the `𝔇_k`, in `V`, at `w` (0, 1, 2, 3 for `1, −1, √−d, −√−d`): the class of `D` at `√−d` has
valuation bit `[w = ±√−d]` and residue bit `[w = −1, −√−d]`, as `σ = 1` there -/
def imgDV (T : InertTables) (w : Nat) : List Nat :=
  (((T.imgD.getD ((w >>> 1) + 2 * (w &&& 1)) []).drop 1).take 2).map (· <<< 12)

/-- The rest at one case: the columns of `ϖ₁, ϖ₂, ϖ₃` (norm `λ_i`, class `ϖ_m` at `𝔔`, residues at the `𝔇_k`, and at
`𝔓_l` valuation 1 at `l = m`, else the spin `s` or `s₂ = s (ϖ, σ²ϖ)_𝔔`), and the three generators of the image at
`𝔭_i`, the classes of the 2-torsion points `Dρ`, `ρ = θ, σθ, σ²θ`. -/
def piCols (T : InertTables) (c b s : Nat) : List Nat :=
  let C := levelC T c
  let B := levelCB T c b
  let s2 := s ^^^ C.h02
  let dm := fun m => let x := B.bv.getD m 0; (bit x 0 <<< 1) ||| (bit x 1 <<< 3) ||| (bit x 2 <<< 5)
  [vcol 8 (C.cm.getD 0 0) (dm 0) (1 ||| (s2 <<< 3) ||| (s <<< 5)),
   vcol 8 (C.cm.getD 1 0) (dm 1) ((s <<< 1) ||| 4 ||| (s2 <<< 5)),
   vcol 8 (C.cm.getD 2 0) (dm 2) ((s2 <<< 1) ||| (s <<< 3) ||| 16)]

/-- the basis of the seven generators and `ϖ₁, ϖ₂, ϖ₃`, at `(c, b, s)` -/
def levelCBS (T : InertTables) (c b s : Nat) : Basis := echelon ((levelCB T c b).base ++ piCols T c b s)

/-- then the image at 2 -/
def levelCBST (T : InertTables) (c b s tau : Nat) : Basis := addRows (levelCBS T c b s) (img2V T tau)

/-- then the image at the `𝔇_k` -/
def levelCBSTW (T : InertTables) (c b s tau w : Nat) : Basis := addRows (levelCBST T c b s tau) (imgDV T w)

/-- the three generators of the image at `𝔭_i`, as classes at `𝔓₁, 𝔓₂, 𝔓₃` -/
def torVecs (T : InertTables) (c b s X w : Nat) : List Nat :=
  let C := levelC T c
  let B := levelCB T c b
  let s2 := s ^^^ C.h02
  let v := w >>> 1
  let sym := fun hm vm m => bit hm m ^^^ dot vm (B.bv.getD m 0)
  let hb := fun e => C.hBeta.getD e 0
  -- the class of D/ϖ_m = w Π' ∏_{l≠m} ϖ_l at 𝔓_m
  let ds := fun m => sym (C.hW.getD w 0) (7 * v) m ^^^ X ^^^ s ^^^ s2
  [(sym (hb 0) 0 0 <<< 1) ||| 4 ||| ((ds 1 ^^^ sym (hb 1) 7 1) <<< 3) ||| 16 ||| ((ds 2 ^^^ sym (hb 2) 7 2) <<< 5),
   1 ||| ((ds 0 ^^^ sym (hb 2) 7 0) <<< 1) ||| (sym (hb 0) 0 1 <<< 3) ||| 16 ||| ((ds 2 ^^^ sym (hb 1) 7 2) <<< 5),
   1 ||| ((ds 0 ^^^ sym (hb 1) 7 0) <<< 1) ||| 4 ||| ((ds 1 ^^^ sym (hb 2) 7 1) <<< 3) ||| (sym (hb 0) 0 2 <<< 5)]

/-- `Ψ(c, b, s, X, w, τ)` of Lemma 14: the dimension of the preimage of `U = 0 ⊕ W₂ ⊕ W_d ⊕ W_𝔭` under the ten
columns, `10 - (dim (span cols + U) - dim U)`. -/
def psi (T : InertTables) (c b s X w tau : Nat) : Nat :=
  let tor := torVecs T c b s X w
  let U := rank (img2V T tau) + rank (imgDV T w) + rank tor
  let E := levelCBSTW T c b s tau w
  -- the rank of E with the three generators is that of E plus that of the generators reduced by E
  10 + U - (basisRank E + rank (tor.map fun t => reduce E (t <<< 18)))

/-- the image at `𝔭_i` has order 4, as `inert1.py` asserts -/
def torOK (T : InertTables) (c b s X w : Nat) : Bool := rank (torVecs T c b s X w) == 2

/-- `f` at all cases with `c` in `cs`: 4 classes `b`, 2 spins `s`, 2 `X`, 4 `w`, 2 `τ`. At `cs = unitClasses` these
are the 16,384 cases of a field (`inert1.py` and `two-adic.md` print 32,768, the two fields together). -/
def allCases (cs : List Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  cs.all fun c => bClasses.all fun b => [0, 1].all fun s => [0, 1].all fun X =>
    [0, 1, 2, 3].all fun w => [0, 1].all fun tau => f c b s X w tau

/-- the index of a case among the 128 of its `c`, in the order of `allCases`; `b / 2` is the index of `b` in
`bClasses` -/
def caseIndex (b s X w tau : Nat) : Nat := ((((b / 2) * 2 + s) * 2 + X) * 4 + w) * 2 + tau

end ThetaLaws.TwoAdic

namespace ThetaLaws.TwoAdic

/-- `Ψ` read from a table: entry `c/2` holds the 128 cases of `c` as 4-bit digits -/
def psiAt (tab : List Nat) (c b s X w tau : Nat) : Nat := (tab.getD (c / 2) 0 >>> (4 * caseIndex b s X w tau)) &&& 15

/-- the unit classes in eight chunks of 16 -/
def unitChunk (k : Nat) : List Nat := (List.range 16).map fun i => 2 * (16 * k + i)

theorem unitClasses_chunks : unitClasses = unitChunk 0 ++ unitChunk 1 ++ unitChunk 2 ++ unitChunk 3 ++
    unitChunk 4 ++ unitChunk 5 ++ unitChunk 6 ++ unitChunk 7 := by decide

theorem allCases_append (l₁ l₂ : List Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Bool) :
    allCases (l₁ ++ l₂) f = (allCases l₁ f && allCases l₂ f) := by
  simp [allCases, List.all_append]

/-- the eight chunks give every unit class -/
theorem allCases_of_chunks {f : Nat → Nat → Nat → Nat → Nat → Nat → Bool}
    (h0 : allCases (unitChunk 0) f = true) (h1 : allCases (unitChunk 1) f = true)
    (h2 : allCases (unitChunk 2) f = true) (h3 : allCases (unitChunk 3) f = true)
    (h4 : allCases (unitChunk 4) f = true) (h5 : allCases (unitChunk 5) f = true)
    (h6 : allCases (unitChunk 6) f = true) (h7 : allCases (unitChunk 7) f = true) :
    allCases unitClasses f = true := by
  rw [unitClasses_chunks]
  simp only [allCases_append, h0, h1, h2, h3, h4, h5, h6, h7, Bool.and_self]

/-- a check at every case gives the claim at each case in range -/
theorem allCases_spec {cs : List Nat} {f : Nat → Nat → Nat → Nat → Nat → Nat → Bool} (h : allCases cs f = true)
    {c b s X w tau : Nat} (hc : c ∈ cs) (hb : b ∈ bClasses) (hs : s < 2) (hX : X < 2) (hw : w < 4)
    (htau : tau < 2) : f c b s X w tau = true := by
  simp only [allCases, List.all_eq_true] at h
  have hs' : s ∈ [0, 1] := by
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl <;> simp
  have hX' : X ∈ [0, 1] := by
    have : X = 0 ∨ X = 1 := by omega
    rcases this with rfl | rfl <;> simp
  have hw' : w ∈ [0, 1, 2, 3] := by
    have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp
  have htau' : tau ∈ [0, 1] := by
    have : tau = 0 ∨ tau = 1 := by omega
    rcases this with rfl | rfl <;> simp
  exact h c hc b hb s hs' X hX' w hw' tau htau'

/-- `Ψ` agrees with a table at the cases of `cs` -/
def psiMatches (T : InertTables) (tab : List Nat) (cs : List Nat) : Bool :=
  allCases cs fun c b s X w tau => psi T c b s X w tau == psiAt tab c b s X w tau

theorem psi_eq_of_matches {T : InertTables} {tab : List Nat} (h : psiMatches T tab unitClasses = true)
    {c b s X w tau : Nat} (hc : c ∈ unitClasses) (hb : b ∈ bClasses) (hs : s < 2) (hX : X < 2) (hw : w < 4)
    (htau : tau < 2) : psi T c b s X w tau = psiAt tab c b s X w tau := by
  have := allCases_spec h hc hb hs hX hw htau
  simpa using this

end ThetaLaws.TwoAdic
