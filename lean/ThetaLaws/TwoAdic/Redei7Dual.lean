import ThetaLaws.TwoAdic.Redei7

/-!
# Lemma 11, `dim Sel_(z₇) = dim Sel_(z̄₇)`: the forms of `redei7.dual`

`transpose7 F t'` is `redei7.transpose`: the form of the transposed matrix, with `F`'s column sums as row sums, `t'`
for `t`, `F`'s border rows as columns and its columns as rows, and the transposed corner. `duals7` lists the 320 cases
of `dual`: line, unit `u` or `ū`, class of the sums, and `iso`. Each compares the `iso` Selmer form with `t = a` to
the transposed `1 − iso` Selmer form with `t = a'`.
-/

namespace ThetaLaws.TwoAdic

/-- the transposed matrix: core `R(t', 1·A)`, borders swapped, corner transposed -/
def transpose7 (F : Form Bool) (t2 : List Bool) : Form Bool :=
  mk7 F.sigma t2 F.S F.Psi F.Phi (tab F.p fun c => tab F.q fun r => F.ent r c)

/-- a case of `dual`: unit, `k₃` odd, `S`, `iso` -/
structure Dual7 where
  law : Nat
  u : String
  k3odd : Bool
  S : List Bool
  iso : Nat
  deriving Repr

/-- the 320 cases -/
def duals7 : List Dual7 :=
  laws7.flatMap fun (law, u, ub, k3, _, _, _, _) =>
    (if u == ub then [u] else [u, ub]).flatMap fun name =>
      (sums7 k3).flatMap fun S => [0, 1].map fun iso => { law := law, u := name, k3odd := k3, S := S, iso := iso }

/-- the `iso` Selmer form with `t = a` -/
def Dual7.left (d : Dual7) : Form Bool := selmer7 d.u d.k3odd "a0" d.S d.iso

/-- the `1 − iso` Selmer form with `t = a'` -/
def Dual7.right (d : Dual7) : Form Bool := selmer7 d.u d.k3odd "a1" d.S (1 - d.iso)

/-- `dual`'s check: the same `s`, the right form square, and the left reduces to the transposed right with the same
number of zero columns -/
def Dual7.check (d : Dual7) : Bool :=
  let T := transpose7 d.right (vec7 "a0")
  d.left.s == T.s && d.right.p == d.right.q && checkCase candsF2 [false, true] 12 d.left T 0

end ThetaLaws.TwoAdic
