import ThetaLaws.TwoAdic.FormReduce
import ThetaLaws.TwoAdic.Redei7Data

/-!
# Lemma 11: the forms of `redei7.py`

`page7` is `page_form`, the page's Rédei matrix `R` as a form, and `selmer7` is `selmer_form`, the `z₇`- or
`z̄₇`-Selmer matrix, built from the local images of `Redei7Data.lean` by the annihilators under the Hilbert symbol.
Coefficients are on the basis `a, b, a', b'`. `cases7` lists the 160 cases of `part3`: line, side, and class of
`(Σa, Σb, Σa', Σb')` with `Σa + Σa' = k₃`.
-/

namespace ThetaLaws.TwoAdic

/-- `redei7.VEC`, on `a, b, a', b'` -/
def vec7 : String → List Bool
  | "a0" => [true, false, false, false]
  | "b0" => [false, true, false, false]
  | "a1" => [false, false, true, false]
  | "b1" => [false, false, false, true]
  | "m" => [true, false, true, false]
  | "lz" => [true, true, true, false]
  | "lzb" => [true, false, true, true]
  | _ => [false, false, false, false]

/-- the symbols of `−1, z₇, z̄₇, √−7` at `𝔭`: `m, ℓ, ℓ', a` -/
def symb7 : List (List Bool) := [vec7 "m", vec7 "lz", vec7 "lzb", vec7 "a0"]

/-- `heegner22.SWAP`, the conjugate line -/
def swap7 : String → String
  | "a0" => "a1" | "a1" => "a0" | "b0" => "b1" | "b1" => "b0" | "lz" => "lzb" | "lzb" => "lz"
  | x => x

/-- `Σ cᵢ vᵢ` over `𝔽₂` -/
def lin (cs : List Bool) (vs : List (List Bool)) : List Bool := combo cs vs

/-- `redei7.Form(s, t, S, Φ, Ψ, C)`: `σ = (Σa + 1) a + (Σa' + 1) a' + (Σm) t + T m + s` -/
def mk7 (s t S : List Bool) (Phi Psi C : List (List Bool)) : Form Bool :=
  let A := getK S 0
  let A1 := getK S 2
  { d := 4, s := s, S := S, Phi := Phi, Psi := Psi, C := C, zero := 0,
    sigma := addV (addV (addV (smulV (!A) (vec7 "a0")) (smulV (!A1) (vec7 "a1")))
      (addV (smulV (A ^^ A1) t) (smulV (dotK 4 t S) (vec7 "m")))) s }

/-- `page_form(t, s, bd, S)`: `R` with core row sums `s + Σ x_b`, columns `x_b`, rows `y_b`, corner 1 off the
diagonal -/
def page7 (t s : String) (bd : List (String × String)) (S : List Bool) : Form Bool :=
  let q := bd.length
  let score := bd.foldl (fun acc b => addV acc (vec7 b.1)) (vec7 s)
  let J := tab q fun b => tab q fun b2 => if b = b2 then
    (dotK 4 (vec7 (bd.getD b ("", "")).2) S ^^ ((q - 1) % 2 == 1)) else true
  mk7 score (vec7 t) S (bd.map fun b => vec7 b.1) (bd.map fun b => vec7 b.2) J

/-- bit `i` of `x` -/
def bitN (x i : Nat) : Bool := (x >>> i) % 2 == 1

/-- `hilb2`: the Hilbert symbol on `ℚ₂*/ℚ₂*²`, classes as in `heegner33.q2cls` -/
def hilb2 (c e : Nat) : Bool :=
  let v := bitN c 0
  let v2 := bitN e 0
  let eps := bitN c 1
  let eps2 := bitN e 1
  let om := bitN c 1 ^^ bitN c 2
  let om2 := bitN e 1 ^^ bitN e 2
  (eps && eps2) ^^ (v && om2) ^^ (v2 && om)

/-- `hilbt`: the tame symbol, `(−1)^m` the symbol of `−1` -/
def hilbt (m : Bool) (c e : Nat) : Bool :=
  (bitN c 0 && bitN e 0 && m) ^^ (bitN c 1 && bitN e 0) ^^ (bitN e 1 && bitN c 0)

/-- `perp`: a basis of the annihilator of `W` in `𝔽₂ⁿ`, greedily in increasing order -/
def perp (W : List Nat) (n : Nat) (h : Nat → Nat → Bool) : List Nat :=
  let out := (List.range (2 ^ n)).filter fun e => W.all fun w => !h w e
  (out.foldl (fun (acc : List Nat × List Nat) e =>
    if acc.2.contains e then acc else (acc.1 ++ [e], acc.2 ++ acc.2.map (· ^^^ e))) ([], [0])).1

/-- the unit data of `Redei7Data.unit7` -/
def unitData7 (u : String) : List Nat × List (List Nat) :=
  ((unit7.find? (·.1 == u)).map (·.2)).getD ([], [])

def bitsB (l : List Nat) : List Bool := l.map (· == 1)

/-- `selmer_form(u, k₃ odd, t, S, iso)`: the `z₇`- (`iso = 0`) or `z̄₇`-Selmer matrix -/
def selmer7 (u : String) (k3odd : Bool) (t : String) (S : List Bool) (iso : Nat) : Form Bool :=
  let A := getK S 0
  let B := getK S 1
  let A1 := getK S 2
  let B1 := getK S 3
  let tv := vec7 t
  let T := dotK 4 tv S
  let wb := [k3odd ^^ A, false, false, k3odd]
  let ub := bitsB (unitData7 u).1
  let kap := if iso == 0 then [false, false, false, true] else [true, false, false, true]
  let g := addV (addV (addV ub wb) kap) [T, false, false, false]
  let s := lin g symb7
  let cls := (unitData7 u).2.getD ((if k3odd then 2 else 0) + (if A then 1 else 0)) []
  let unitcls := fun (eps om : Bool) => (if eps == om then (if eps then 1 else 0) else (if om then 2 else 3)) * 2
  let dcl0 := cls.getD 0 0 ^^^ unitcls A B
  let dcl1 := cls.getD 1 0 ^^^ unitcls A1 B1
  let dcl2 := cls.getD 2 0
  let img := fun pl dc => ((img7.getD iso []).getD pl []).getD dc []
  let at2 := fun (pl : Nat) (dc : Nat) (lam0 lam1 : List Bool) =>
    (perp (img pl dc) 3 hilb2).map fun e =>
      (addV (smulV (bitN e 1) lam0) (smulV (bitN e 0) lam1),
        ((gen7cls.getD pl []).map fun x => hilb2 x e))
  let rows := at2 0 dcl0 (addV (vec7 "a0") tv) (vec7 "b0") ++ at2 1 dcl1 (addV (vec7 "a1") tv) (vec7 "b1") ++
    (perp (img 2 dcl2) 2 (hilbt true)).map fun e =>
      (smulV (bitN e 0) tv, (gen7cls.getD 2 []).map fun x => hilbt true x e)
  mk7 s tv S symb7 (rows.map (·.1)) (rows.map (·.2))

/-- the classes of `(Σa, Σb, Σa', Σb')` with `Σa + Σa' = k₃`, in `itertools.product` order -/
def sums7 (k3odd : Bool) : List (List Bool) :=
  (prodK 4).filter fun S => (getK S 0 ^^ getK S 2) == k3odd

/-- a case of `part3`: law, unit, `t`, `s`, borders, `S`, `δ` -/
structure Case7 where
  law : Nat
  u : String
  k3odd : Bool
  t : String
  s : String
  bd : List (String × String)
  S : List Bool
  dl : Nat
  deriving Repr

/-- the 160 cases: every line, the conjugate where `ū ≠ u`, every class of the sums -/
def cases7 : List Case7 :=
  laws7.flatMap fun (law, u, ub, k3, t, s, bd, dl) =>
    let sides := if u == ub then [(u, id)] else [(u, id), (ub, swap7)]
    sides.flatMap fun (name, sw) =>
      (sums7 k3).map fun S =>
        { law := law, u := name, k3odd := k3, t := sw t, s := sw s, bd := bd.map (fun b => (sw b.1, sw b.2)),
          S := S, dl := dl }

/-- the page's form of a case -/
def Case7.page (c : Case7) : Form Bool := page7 c.t c.s c.bd c.S

/-- the Selmer form of a case -/
def Case7.selmer (c : Case7) (iso : Nat) : Form Bool := selmer7 c.u c.k3odd c.t c.S iso

/-- `part3`'s check at `iso`: the same `s`, and the reduction matches with `1 − δ` more zero columns -/
def Case7.check (c : Case7) (iso : Nat) : Bool :=
  (c.selmer iso).s == c.page.s && checkCase candsF2 [false, true] 12 (c.selmer iso) c.page (1 - c.dl)

/-- the first `iso` that passes, as `part3` takes it -/
def Case7.iso (c : Case7) : Nat := if c.check 0 then 0 else 1

end ThetaLaws.TwoAdic
