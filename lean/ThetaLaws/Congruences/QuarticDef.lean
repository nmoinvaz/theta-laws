import ThetaLaws.Congruences.RootRam

/-!
# (127): the definitions of the finite check of Proposition Q at `1 + i`

The coordinates of `proofs/root-numbers-higher.md`, Proposition Q, and `quartic_root.py`: `ℤ[i]/32` as codes `a + 32 b`, the
generators of its units, PARI's symbol table `S4` and Tate's table `tateTab`, the packed digits of the Gauss sums in
`ℚ(ζ₅₁₂)`, and `triple`, `checkM`, `checkAll`. The theorems are in `QuarticM01.lean`, `QuarticM23.lean`, `QuarticCtl1.lean`,
`QuarticCtl2.lean` and `Quartic.lean`, which has the description of the check. See `docs/lean.md`, the (127) rows of the
Congruences section.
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
