import ThetaLaws.Congruences.RootRam

/-!
# (127): the finite check of Proposition Q at `1 + i`

`proofs/root-numbers-higher.md`, Proposition Q, and `quartic_root.py`. `K = ℚ(i)`, `𝔮 = (1 + i)`, `D = u P` with
`u = i^m (1 + i)^n` and `P` primary. At `𝔮`, `Φ_D = Φ₀ (-D, ·)_𝔮` with `Φ₀(x) = ζ` for units `x ≡ ζ (mod 2 + 2i)`,
`Φ₀^u(1 + i) = ζ₈` and `(·,·)_𝔮` the quartic Hilbert symbol. For every `m, n < 4` and every primary class `P` mod 32
(2,048 triples) the check computes the conductor `a` and the Gauss sum `τ` of `Φ_D` exactly in `ℚ(ζ₅₁₂)`, and shows

`e_𝔮(Φ_D)² = (Φ^u_D(1 + i)^{a+2} τ/|τ|)² = i^m ζ₈^n (u, P)_{𝔮,2} (-1)^{log₂ c + k}`.

As `τ ∈ ℚ(ζ₅₁₂)`, this is `τ = ±√(2^a) ζ₅₁₂^{T/2}` with `T` the exponent of the right side over
`Φ^u_D(1 + i)^{2(a+2)}`, which the check tests coefficient by coefficient. `ℤ[ζ₅₁₂] = ℤ[x]/(x²⁵⁶ + 1)`: the sum of
`ζ^{e}` over the 512 units mod 32 is kept as the counts of the exponents `e < 512`, packed as 16-bit digits of a
natural number, and `ζ^{e + 256} = -ζ^e`.

Inputs:

* The quartic symbol at `𝔮` on classes `(1 + i)^α y`, `y` a unit mod 32 (`1 + 32𝒪 ⊂ K_𝔮^{*4}`), with PARI's values
  on the generators `i, 3i, 1 + 2i` of `(𝒪/32)^*` and on `-1, i, 1 + i`, by the product formula from the tame
  symbols (`Symbol4`). `Symbol4.sym_eq` extends them by bimultiplicativity.
* The quadratic symbol at `𝔮` from `Local2` (`RootRam.F1`).
* `log₂ c + k` mod 2 at `D`, from Tate's algorithm in PARI's `elllocalred` (`tateTab`, entered).
-/

namespace ThetaLaws.Congruences.Quartic

open PropTEval Local2

/-- units mod 32 as codes `a + 32 b`, `a, b < 32` -/
def mul32 (y z : Nat) : Nat :=
  let a := y % 32
  let b := y / 32
  let e := z % 32
  let f := z / 32
  (a * e + 31 * b * f) % 32 + 32 * ((a * f + b * e) % 32)

/-- `g^k` mod 32 -/
def pw (g : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => mul32 (pw g k) g

/-- the generators `i, 3i, 1 + 2i` of `(𝒪/32)^*`, of orders 4, 8, 16 -/
def g0 : Nat := 32
def g1 : Nat := 96
def g2 : Nat := 65

/-- `i^{e₀} (3i)^{e₁} (1 + 2i)^{e₂}` -/
def prodGen (e : List Nat) : Nat := mul32 (mul32 (pw g0 (e.getD 0 0)) (pw g1 (e.getD 1 0))) (pw g2 (e.getD 2 0))

/-- the 512 exponent vectors -/
def box : List (List Nat) :=
  (List.range 4).flatMap fun a => (List.range 8).flatMap fun b => (List.range 16).map fun c => [a, b, c]

def toP (y : Nat) : P := (((y % 32 : Nat) : Int), ((y / 32 : Nat) : Int))

/-- the `k` with `z ≡ i^k (mod 2 + 2i)` -/
def zeta4 (y : Nat) : Nat := RootRam.kOf (toP y)

/-- the 512 units mod 32, each once: the codes of the box are distinct units -/
def boxOK : Bool :=
  let bits := box.foldl (fun acc e => acc ||| (1 <<< prodGen e)) 0
  let units := (List.range 1024).foldl (fun acc y => if (y % 32 + y / 32) % 2 = 1 then acc ||| (1 <<< y) else acc) 0
  box.length == 512 && bits == units

/-- PARI's quartic symbols `(x, z)_𝔮` as exponents of `i`: rows `x = i, 3i, 1 + 2i, -1, i, 1 + i`, columns
`z = i, 3i, 1 + 2i, 1 + i` (`quartic_root.py`'s `S`, by the product formula from the tame symbols at odd primes) -/
def S4 : List (List Nat) := [[0, 2, 1, 0], [2, 0, 3, 1], [3, 1, 2, 1], [0, 0, 2, 0], [0, 2, 1, 0], [0, 3, 3, 0]]

def s4 (i j : Nat) : Nat := (S4.getD i []).getD j 0

/-- the classes `(α, y)` of `(1 + i)^α y` for the rows and columns of `S4` -/
def rowCls (i : Nat) : Nat × Nat := [(0, g0), (0, g1), (0, g2), (0, 31), (0, 32), (1, 1)].getD i (0, 1)
def colCls (j : Nat) : Nat × Nat := [(0, g0), (0, g1), (0, g2), (1, 1)].getD j (0, 1)

/-- `(xᵢ, z)_𝔮` for the row `i` and `z = i^{e₀} (3i)^{e₁} (1 + 2i)^{e₂}`, from `S4` by bimultiplicativity -/
def rowSym (i : Nat) (e : List Nat) : Nat := (e.getD 0 0 * s4 i 0 + e.getD 1 0 * s4 i 1 + e.getD 2 0 * s4 i 2) % 4

/-- `(xᵢ, 1 + i)_𝔮` from `S4` -/
def colSym (i : Nat) : Nat := s4 i 3

/-- the class of `-D = -i^m (1 + i)^n P`, `P = prodGen eP` -/
def clsD (m n : Nat) (eP : List Nat) : Nat × Nat := (n, mul32 31 (mul32 (pw g0 m) (prodGen eP)))

/-- the coefficients of `-D` on the rows: `P = g₀^{e₀} g₁^{e₁} g₂^{e₂}`, then `-1`, `i^m`, `(1 + i)^n` -/
def coef (m n : Nat) (eP : List Nat) : List Nat := [eP.getD 0 0, eP.getD 1 0, eP.getD 2 0, 1, m, n]

def dot (cs rs : List Nat) : Nat := (cs.zip rs).foldl (fun acc cr => acc + cr.1 * cr.2) 0

/-- `quartic_root.py`'s `log₂ c + k` mod 2 at `D = i^m (1 + i)^n P`, by Tate's algorithm (PARI's `elllocalred`):
bit `m + 4n` of the mask at the code of `P` -/
def tateTab : List (Nat × Nat) :=
  [(1, 63729), (5, 65009), (9, 63729), (13, 65009), (17, 63729), (21, 65009), (25, 63729), (29, 65009),
   (67, 64752), (71, 63985), (75, 64752), (79, 63985), (83, 64752), (87, 63985), (91, 64752), (95, 63985),
   (129, 65013), (133, 63733), (137, 65013), (141, 63733), (145, 65013), (149, 63733), (153, 65013), (157, 63733),
   (195, 63984), (199, 64753), (203, 63984), (207, 64753), (211, 63984), (215, 64753), (219, 63984), (223, 64753),
   (257, 63729), (261, 65009), (265, 63729), (269, 65009), (273, 63729), (277, 65009), (281, 63729), (285, 65009),
   (323, 64752), (327, 63985), (331, 64752), (335, 63985), (339, 64752), (343, 63985), (347, 64752), (351, 63985),
   (385, 65013), (389, 63733), (393, 65013), (397, 63733), (401, 65013), (405, 63733), (409, 65013), (413, 63733),
   (451, 63984), (455, 64753), (459, 63984), (463, 64753), (467, 63984), (471, 64753), (475, 63984), (479, 64753),
   (513, 63729), (517, 65009), (521, 63729), (525, 65009), (529, 63729), (533, 65009), (537, 63729), (541, 65009),
   (579, 64752), (583, 63985), (587, 64752), (591, 63985), (595, 64752), (599, 63985), (603, 64752), (607, 63985),
   (641, 65013), (645, 63733), (649, 65013), (653, 63733), (657, 65013), (661, 63733), (665, 65013), (669, 63733),
   (707, 63984), (711, 64753), (715, 63984), (719, 64753), (723, 63984), (727, 64753), (731, 63984), (735, 64753),
   (769, 63729), (773, 65009), (777, 63729), (781, 65009), (785, 63729), (789, 65009), (793, 63729), (797, 65009),
   (835, 64752), (839, 63985), (843, 64752), (847, 63985), (851, 64752), (855, 63985), (859, 64752), (863, 63985),
   (897, 65013), (901, 63733), (905, 65013), (909, 63733), (913, 65013), (917, 63733), (921, 65013), (925, 63733),
   (963, 63984), (967, 64753), (971, 63984), (975, 64753), (979, 63984), (983, 64753), (987, 63984), (991, 64753)]

def tateBit (m n y : Nat) : Nat := (((tateTab.find? (·.1 == y)).map (·.2)).getD 0) / 2 ^ (m + 4 * n) % 2

/-- the valuation of `y - 1` at `1 + i`, at most 10 -/
def vs1 (y : Nat) : Nat := (RootRam.K1.split (1, 1) 10 ((toP y).1 - 1, (toP y).2)).1

/-- the exponent of `e^{-2πi Tr(z/c)}`, `c = (1 + i)^{a+2}`, as a power of `ζ₅₁₂`: `Tr(z/c) = 2 Re(z c̄)/2^{a+2}` -/
def psi (y a : Nat) : Nat :=
  let c := RootRam.K1.pow (1, 1) (a + 2)
  let w := RootRam.K1.mul (toP y) (RootRam.K1.conj c)
  ((-(2 * w.1 * (512 / 2 ^ (a + 2) : Nat))) % 512).toNat

/-- the primary units, with exponent vectors -/
def prims : List (Nat × List Nat) := (box.filter fun e => zeta4 (prodGen e) == 0).map fun e => (prodGen e, e)

/-- `Σ_z f(z) B^{idx z}`, `B = 2^16`, over the units in the order of `box`: a vector of 512 digits -/
def pack (f : List Nat → Nat) : Nat := box.zipIdx.foldl (fun acc ei => acc + f ei.1 <<< (16 * ei.2)) 0

/-- the digit at `idx` -/
def digit (x idx : Nat) : Nat := (x >>> (16 * idx)) % 65536

/-- representatives of `(𝒪/𝔮^a)^*`, `s + t i` with `s < 2^{⌈a/2⌉}`, `t < 2^{⌊a/2⌋}`, `s + t` odd, each once, as their
index in `box` and the exponent `psi z a` -/
def reps (a : Nat) : List (Nat × Nat) :=
  let cs := (List.range (2 ^ ((a + 1) / 2))).flatMap fun s => ((List.range (2 ^ (a / 2))).filter fun t =>
    (s + t) % 2 = 1).map fun t => s + 32 * t
  cs.map fun y => ((box.findIdx? fun e => prodGen e == y).getD 512, psi y a)

/-- The packed data: `ζ₄`-exponents, the six rows of symbols, the masks `vs1 z ≥ v` for `v ≤ 10`, and the
representatives for `a ≤ 7`. -/
structure Packed where
  z4 : Nat
  rows : List Nat
  vmask : List Nat
  mask3 : Nat
  rep : List (List (Nat × Nat))

def packed (symRow : Nat → List Nat → Nat) : Packed :=
  { z4 := pack fun e => zeta4 (prodGen e),
    rows := (List.range 6).map fun i => pack (symRow i),
    vmask := (List.range 11).map fun v => pack fun e => if vs1 (prodGen e) ≥ v then 65535 else 0,
    mask3 := pack fun _ => 3,
    rep := (List.range 8).map reps }

/-- the coefficients of `Σ sᵢ r ζ^{kᵢ}` on `ζ^e`, `e < 256`, packed: positive and negative parts -/
def packMono (r : Nat) (ks : List (Bool × Nat)) : Nat × Nat :=
  ks.foldl (fun acc sk =>
    let k := sk.2 % 512
    let pos := sk.1 != (k ≥ 256)
    let d := r <<< (16 * (k % 256))
    if pos then (acc.1 + d, acc.2) else (acc.1, acc.2 + d)) (0, 0)

/-- `τ = ±r ζ^h` (`a` even) or `±r (ζ^{h+64} - ζ^{h+192})` (`a` odd, `√2 = ζ⁶⁴ - ζ¹⁹²`), for packed counts `acc` -/
def isMono (acc r h a : Nat) (sgn : Bool) : Bool :=
  let ks := if a % 2 = 0 then [(sgn, h)] else [(sgn, h + 64), (!sgn, h + 192)]
  let e := packMono r ks
  let lo := acc % 2 ^ (16 * 256)
  let hi := acc / 2 ^ (16 * 256)
  lo + e.2 == hi + e.1

/-- The identity at `(m, n, P)`, with `cs` the coefficients of `-D` on the rows, `pk` the packed data, `s1` the
symbol `(-D, 1 + i)_𝔮`, `s2 = (u, P)_{𝔮,2}` and `tate = log₂ c + k` mod 2. `ξ(z) = ζ₄(z) + (-D, z)_𝔮` is computed
for all 512 units at once, as digits. `ctl = 1` drops `(u, P)_{𝔮,2}`, `ctl = 2` drops `(-1)^{log₂ c + k}`. -/
def triple (ctl : Nat) (pk : Packed) (cs : List Nat) (s1 s2 tate m n : Nat) : Bool :=
  let xi := (pk.z4 + (cs.zip pk.rows).foldl (fun acc cr => acc + cr.1 * cr.2) 0) &&& pk.mask3
  let a := ((List.range 11).find? fun v => xi &&& pk.vmask.getD v 0 == 0).getD 11
  let unif := 64 + 128 * s1
  let bit := (if ctl = 1 then 0 else s2) + (if ctl = 2 then 0 else tate)
  let target := 128 * m + 64 * n + 256 * (bit % 2)
  let T := (target + 512 * 16 - 2 * (a + 2) * unif % 512) % 512
  if a = 0 then T == 0
  else
    let acc := (pk.rep.getD a []).foldl (fun acc ip =>
      acc + 1 <<< (16 * ((512 - 128 * digit xi ip.1 % 512 + ip.2) % 512))) 0
    let r := 2 ^ (a / 2)
    a ≤ 7 && T % 2 == 0 && (isMono acc r (T / 2) a true || isMono acc r (T / 2) a false)

/-- `u = i^m (1 + i)^n` -/
def uOf (m n : Nat) : P := RootRam.K1.mul (RootRam.K1.pow (0, 1) m) (RootRam.K1.pow (1, 1) n)

/-- the triples at one `m`, from the symbols of the rows at the units and at `1 + i`, the quadratic symbol, and
the bit of Tate's algorithm -/
def checkM (ctl m : Nat) (symRow : Nat → List Nat → Nat) (col : Nat → Nat) (s2 : P → P → Nat)
    (tate : Nat → Nat → Nat → Nat) : List Bool :=
  let pk := packed symRow
  prims.flatMap fun pe => [0, 1, 2, 3].map fun n =>
    let cs := coef m n pe.2
    triple ctl pk cs (dot cs ((List.range 6).map col) % 4) (s2 (uOf m n) (toP pe.1)) (tate m n pe.1) m n

def checkAll (symRow : Nat → List Nat → Nat) (col : Nat → Nat) (s2 : P → P → Nat) (tate : Nat → Nat → Nat → Nat) :
    Bool :=
  [0, 1, 2, 3].all fun m => (checkM 0 m symRow col s2 tate).all id

/-- the quadratic symbol at `1 + i` of `Local2` -/
def symQ : P → P → Nat := RootRam.symOf RootRam.K1 RootRam.F1 (1, 1) RootRam.F1.symG

theorem box_ok : boxOK = true := by decide +kernel

theorem quartic_m0 : (checkM 0 0 rowSym colSym symQ tateBit).all id = true := by decide +kernel
theorem quartic_m1 : (checkM 0 1 rowSym colSym symQ tateBit).all id = true := by decide +kernel
theorem quartic_m2 : (checkM 0 2 rowSym colSym symQ tateBit).all id = true := by decide +kernel
theorem quartic_m3 : (checkM 0 3 rowSym colSym symQ tateBit).all id = true := by decide +kernel

/-- The controls: without `(u, P)_{𝔮,2}` the identity holds at 1,280 of the 2,048 triples, and without
`(-1)^{log₂ c + k}` at 640. -/
theorem quartic_control :
    [1, 2].map (fun ctl => ([0, 1, 2, 3].flatMap fun m => checkM ctl m rowSym colSym symQ tateBit).countP id)
      = [1280, 640] := by decide +kernel

/-- `quartic_root.py`'s check that the quadratic symbol at `1 + i` of two primary units mod 8 is 1 -/
theorem primary_sq : ((List.range 64).filter fun c => RootRam.kOf (((c % 8 : Nat) : Int), ((c / 8 : Nat) : Int)) == 0
    && (c % 8 + c / 8) % 2 == 1).all (fun c => (List.range 64).all fun c' =>
      !(RootRam.kOf (((c' % 8 : Nat) : Int), ((c' / 8 : Nat) : Int)) == 0 && (c' % 8 + c' / 8) % 2 == 1) ||
      symQ (((c % 8 : Nat) : Int), ((c / 8 : Nat) : Int)) (((c' % 8 : Nat) : Int), ((c' / 8 : Nat) : Int)) == 0)
    = true := by decide +kernel

/-! ## The quartic symbol -/

/-- `y` codes a unit mod 32 -/
def isU (y : Nat) : Prop := y < 1024 ∧ (y % 32 + y / 32) % 2 = 1

/-- The quartic Hilbert symbol `(·,·)_𝔮` of `K_𝔮 = ℚ₂(i)` [Neukirch, V §3], as an exponent of `i`, on classes
`(α, y)` of `(1 + i)^α y`, `y` a unit mod 32.

* `mul_left`, `mul_right`: bimultiplicativity [Neukirch V (3.2)], for classes of units. On classes this also uses
  Hensel [Neukirch II (5.5)]: `x ↦ x⁴` maps `1 + 𝔮³` onto `1 + 𝔮⁷`, so `1 + 32𝒪 ⊂ K_𝔮^{*4}`.
* `pari_hilb4`: the values `S4` on the rows `i, 3i, 1 + 2i, -1, i, 1 + i` and the columns `i, 3i, 1 + 2i, 1 + i`,
  as `quartic_root.py` computes them in PARI, by the product formula [Neukirch VI (8.1)] from the tame symbols at
  the odd primes [Neukirch V (3.4)]. -/
structure Symbol4 where
  hb : Nat × Nat → Nat × Nat → Nat
  lt : ∀ a b, hb a b < 4
  mul_left : ∀ a b c, isU a.2 → isU b.2 → isU c.2 → hb (a.1 + b.1, mul32 a.2 b.2) c = (hb a c + hb b c) % 4
  mul_right : ∀ a b c, isU a.2 → isU b.2 → isU c.2 → hb c (a.1 + b.1, mul32 a.2 b.2) = (hb c a + hb c b) % 4
  pari_hilb4 : ∀ i j, i < 6 → j < 4 → hb (rowCls i) (colCls j) = s4 i j

theorem mul32_lt (y z : Nat) : mul32 y z < 1024 := by
  unfold mul32
  dsimp only
  omega

theorem mul32_one_left {y : Nat} (h : y < 1024) : mul32 1 y = y := by
  have h1 : (1 : Nat) / 32 = 0 := rfl
  unfold mul32
  simp only [Nat.one_mod, h1, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.one_mul]
  omega

theorem parity (a b e f : Nat) (h1 : (a + b) % 2 = 1) (h2 : (e + f) % 2 = 1) :
    (a * e + 31 * b * f + (a * f + b * e)) % 2 = 1 := by
  have h : a * e + 31 * b * f + (a * f + b * e) = (a + b) * (e + f) + 30 * (b * f) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    omega
  rw [h, Nat.add_mod, Nat.mul_mod, h1, h2]
  omega

theorem isU_mul {y z : Nat} (hy : isU y) (hz : isU z) : isU (mul32 y z) := by
  have hp := parity (y % 32) (y / 32) (z % 32) (z / 32) hy.2 hz.2
  refine ⟨mul32_lt y z, ?_⟩
  unfold mul32
  dsimp only
  omega

theorem isU_one : isU 1 := by unfold isU; decide

theorem isU_pw {g : Nat} (hg : isU g) (k : Nat) : isU (pw g k) := by
  induction k with
  | zero => exact isU_one
  | succ k ih => exact isU_mul ih hg

theorem isU_g0 : isU g0 := by unfold isU g0; decide
theorem isU_g1 : isU g1 := by unfold isU g1; decide
theorem isU_g2 : isU g2 := by unfold isU g2; decide

theorem isU_prodGen (e : List Nat) : isU (prodGen e) :=
  isU_mul (isU_mul (isU_pw isU_g0 _) (isU_pw isU_g1 _)) (isU_pw isU_g2 _)

theorem isU_rowCls (i : Nat) : isU (rowCls i).2 := by
  by_cases h : i < 6
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (unfold isU rowCls g0 g1 g2; decide)
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 6 := ⟨i - 6, by omega⟩
    simp only [rowCls, List.getD_cons_succ, List.getD_nil]
    exact isU_one

theorem isU_31 : isU 31 := by unfold isU; decide

namespace Symbol4

variable (S : Symbol4)

theorem one_right (c : Nat × Nat) (hc : isU c.2) : S.hb c (0, 1) = 0 := by
  have h := S.mul_right (0, 1) (0, 1) c isU_one isU_one hc
  have h1 : mul32 1 1 = 1 := rfl
  simp only [Nat.add_zero, h1] at h
  have := S.lt c (0, 1)
  omega

theorem one_left (c : Nat × Nat) (hc : isU c.2) : S.hb (0, 1) c = 0 := by
  have h := S.mul_left (0, 1) (0, 1) c isU_one isU_one hc
  have h1 : mul32 1 1 = 1 := rfl
  simp only [Nat.add_zero, h1] at h
  have := S.lt (0, 1) c
  omega

theorem pw_right (c : Nat × Nat) (hc : isU c.2) {g : Nat} (hg : isU g) (k : Nat) :
    S.hb c (0, pw g k) = k * S.hb c (0, g) % 4 := by
  induction k with
  | zero => simp only [pw, S.one_right c hc, Nat.zero_mul, Nat.zero_mod]
  | succ k ih =>
    have h := S.mul_right (0, pw g k) (0, g) c (isU_pw hg k) hg hc
    simp only [Nat.add_zero] at h
    rw [pw, h, ih, Nat.succ_mul]
    omega

theorem pw_left (c : Nat × Nat) (hc : isU c.2) {g : Nat} (hg : isU g) (k : Nat) :
    S.hb (0, pw g k) c = k * S.hb (0, g) c % 4 := by
  induction k with
  | zero => simp only [pw, S.one_left c hc, Nat.zero_mul, Nat.zero_mod]
  | succ k ih =>
    have h := S.mul_left (0, pw g k) (0, g) c (isU_pw hg k) hg hc
    simp only [Nat.add_zero] at h
    rw [pw, h, ih, Nat.succ_mul]
    omega

theorem prodGen_right (c : Nat × Nat) (hc : isU c.2) (e : List Nat) : S.hb c (0, prodGen e) =
    (e.getD 0 0 * S.hb c (0, g0) + e.getD 1 0 * S.hb c (0, g1) + e.getD 2 0 * S.hb c (0, g2)) % 4 := by
  have h1 := S.mul_right (0, mul32 (pw g0 (e.getD 0 0)) (pw g1 (e.getD 1 0))) (0, pw g2 (e.getD 2 0)) c
    (isU_mul (isU_pw isU_g0 _) (isU_pw isU_g1 _)) (isU_pw isU_g2 _) hc
  have h2 := S.mul_right (0, pw g0 (e.getD 0 0)) (0, pw g1 (e.getD 1 0)) c (isU_pw isU_g0 _) (isU_pw isU_g1 _) hc
  simp only [Nat.add_zero] at h1 h2
  unfold prodGen
  rw [h1, h2, S.pw_right c hc isU_g0, S.pw_right c hc isU_g1, S.pw_right c hc isU_g2]
  omega

theorem prodGen_left (c : Nat × Nat) (hc : isU c.2) (e : List Nat) : S.hb (0, prodGen e) c =
    (e.getD 0 0 * S.hb (0, g0) c + e.getD 1 0 * S.hb (0, g1) c + e.getD 2 0 * S.hb (0, g2) c) % 4 := by
  have h1 := S.mul_left (0, mul32 (pw g0 (e.getD 0 0)) (pw g1 (e.getD 1 0))) (0, pw g2 (e.getD 2 0)) c
    (isU_mul (isU_pw isU_g0 _) (isU_pw isU_g1 _)) (isU_pw isU_g2 _) hc
  have h2 := S.mul_left (0, pw g0 (e.getD 0 0)) (0, pw g1 (e.getD 1 0)) c (isU_pw isU_g0 _) (isU_pw isU_g1 _) hc
  simp only [Nat.add_zero] at h1 h2
  unfold prodGen
  rw [h1, h2, S.pw_left c hc isU_g0, S.pw_left c hc isU_g1, S.pw_left c hc isU_g2]
  omega

theorem s4_ge (i j : Nat) (h : 6 ≤ i) : s4 i j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 6 := ⟨i - 6, by omega⟩
  simp [s4, S4]

theorem rowCls_ge (i : Nat) (h : 6 ≤ i) : rowCls i = (0, 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 6 := ⟨i - 6, by omega⟩
  simp [rowCls]

/-- the rows of symbols at the units are `rowSym`, from `S4` -/
theorem rows_eq : (fun i e => S.hb (rowCls i) (0, prodGen e)) = rowSym := by
  funext i e
  rw [S.prodGen_right _ (isU_rowCls i)]
  unfold rowSym
  by_cases h : i < 6
  · have e0 := S.pari_hilb4 i 0 h (by omega)
    have e1 := S.pari_hilb4 i 1 h (by omega)
    have e2 := S.pari_hilb4 i 2 h (by omega)
    simp only [colCls, List.getD_cons_zero, List.getD_cons_succ] at e0 e1 e2
    rw [e0, e1, e2]
  · rw [rowCls_ge i (by omega), S.one_left _ isU_g0, S.one_left _ isU_g1, S.one_left _ isU_g2,
      s4_ge i 0 (by omega), s4_ge i 1 (by omega), s4_ge i 2 (by omega)]

/-- the symbols at `1 + i` are `colSym` -/
theorem col_eq : (fun i => S.hb (rowCls i) (1, 1)) = colSym := by
  funext i
  unfold colSym
  by_cases h : i < 6
  · have e3 := S.pari_hilb4 i 3 h (by omega)
    simp only [colCls, List.getD_cons_zero, List.getD_cons_succ] at e3
    exact e3
  · rw [rowCls_ge i (by omega), S.one_left _ isU_one, s4_ge i 3 (by omega)]

theorem alpha_left (α : Nat) (c : Nat × Nat) (hc : isU c.2) : S.hb (α, 1) c = α * S.hb (1, 1) c % 4 := by
  induction α with
  | zero => simp only [S.one_left c hc, Nat.zero_mul, Nat.zero_mod]
  | succ α ih =>
    have h := S.mul_left (α, 1) (1, 1) c isU_one isU_one hc
    have h1 : mul32 1 1 = 1 := rfl
    simp only [h1] at h
    rw [h, ih, Nat.succ_mul]
    omega

/-- The symbol of `-D` is the combination of the rows that the check computes: `(-D, z)_𝔮 = Σᵢ cᵢ (xᵢ, z)_𝔮` with
`c = coef m n eP`, for every class `z` of a unit. -/
theorem clsD_left (m n : Nat) (eP : List Nat) (c : Nat × Nat) (hc : isU c.2) :
    S.hb (clsD m n eP) c = dot (coef m n eP) ((List.range 6).map fun i => S.hb (rowCls i) c) % 4 := by
  have hY : mul32 31 (mul32 (pw g0 m) (prodGen eP)) < 1024 := mul32_lt _ _
  have hu1 := isU_mul (isU_pw isU_g0 m) (isU_prodGen eP)
  have h0 := S.mul_left (n, 1) (0, mul32 31 (mul32 (pw g0 m) (prodGen eP))) c isU_one (isU_mul isU_31 hu1) hc
  rw [mul32_one_left hY] at h0
  simp only [Nat.add_zero] at h0
  have h1 := S.mul_left (0, 31) (0, mul32 (pw g0 m) (prodGen eP)) c isU_31 hu1 hc
  have h2 := S.mul_left (0, pw g0 m) (0, prodGen eP) c (isU_pw isU_g0 m) (isU_prodGen eP) hc
  simp only [Nat.add_zero] at h1 h2
  unfold clsD
  rw [h0, h1, h2, S.alpha_left n c hc, S.pw_left c hc isU_g0, S.prodGen_left c hc]
  simp only [dot, coef, rowCls, List.range, List.range.loop, List.map, List.zip, List.zipWith, List.foldl,
    List.getD_cons_zero, List.getD_cons_succ, g0]
  omega

end Symbol4

/-- **(127), the finite check of Proposition Q.** Let `S` be the quartic Hilbert symbol at `𝔮 = (1 + i)` with the
properties of `Symbol4`, `Q` the quadratic one with those of `Local2.Two.Symbol2`, and `tate m n y` the bit
`log₂ c + k` mod 2 at `D = i^m (1 + i)^n y` that Tate's algorithm gives, which `pari_elllocalred` takes from PARI.
At each of the 2,048 triples `(m, n, P mod 32)`, the local constant of `Φ_D = Φ₀ (-D, ·)_𝔮` at `𝔮`, computed from
`S` with an exact Gauss sum in `ℚ(ζ₅₁₂)`, satisfies `e_𝔮(Φ_D)² = i^m ζ₈^n (u, P)_{𝔮,2} (-1)^{log₂ c + k}`.

Weaker than the page as `RootSplit.law131_d7` is: the statement is the identity of exponents that the computation
encodes, with Tate's formula `e = Φ^u(c) τ/|τ|` written into `triple`. The symbols `(-D, z)_𝔮` enter as the
combination of rows of `Symbol4.clsD_left`, kept as 16-bit digits of one natural number per row. -/
theorem law127_finite (S : Symbol4) (Q : RootRam.F1.Symbol2) (tate : Nat → Nat → Nat → Nat)
    (pari_elllocalred : ∀ m n y, tate m n y = tateBit m n y) :
    checkAll (fun i e => S.hb (rowCls i) (0, prodGen e)) (fun i => S.hb (rowCls i) (1, 1))
      (RootRam.symOf RootRam.K1 RootRam.F1 (1, 1) Q.hb) tate = true := by
  have hd : RootRam.F1.dataOK = true := by
    have := RootRam.data1
    simp only [Bool.and_eq_true] at this
    exact this.1
  have ht : tate = tateBit := funext fun m => funext fun n => funext fun y => pari_elllocalred m n y
  rw [S.rows_eq, S.col_eq, RootRam.symOf_eq RootRam.K1 RootRam.F1 (1, 1) hd Q, ht]
  show checkAll rowSym colSym symQ tateBit = true
  unfold checkAll
  simp only [List.all_cons, List.all_nil, quartic_m0, quartic_m1, quartic_m2, quartic_m3,
    Bool.and_self]

end ThetaLaws.Congruences.Quartic