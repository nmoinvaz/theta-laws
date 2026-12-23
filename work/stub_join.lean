import ThetaLaws.Congruences.QuarticElem

namespace ThetaLaws.Congruences.Quartic

def mul32 (y z : Nat) : Nat :=
  let a := y % 32
  let b := y / 32
  let e := z % 32
  let f := z / 32
  (a * e + 31 * b * f) % 32 + 32 * ((a * f + b * e) % 32)

def g0 : Nat := 32
def g1 : Nat := 96
def g2 : Nat := 65

def S4 : List (List Nat) := [[0, 2, 1, 0], [2, 0, 3, 1], [3, 1, 2, 1], [0, 0, 2, 0], [0, 2, 1, 0], [0, 3, 3, 0]]

def s4 (i j : Nat) : Nat := (S4.getD i []).getD j 0

def rowCls (i : Nat) : Nat × Nat := [(0, g0), (0, g1), (0, g2), (0, 31), (0, 32), (1, 1)].getD i (0, 1)
def colCls (j : Nat) : Nat × Nat := [(0, g0), (0, g1), (0, g2), (1, 1)].getD j (0, 1)

def isU (y : Nat) : Prop := y < 1024 ∧ (y % 32 + y / 32) % 2 = 1

structure Symbol4 where
  hb : Nat × Nat → Nat × Nat → Nat
  lt : ∀ a b, hb a b < 4
  mul_left : ∀ a b c, isU a.2 → isU b.2 → isU c.2 → hb (a.1 + b.1, mul32 a.2 b.2) c = (hb a c + hb b c) % 4
  mul_right : ∀ a b c, isU a.2 → isU b.2 → isU c.2 → hb c (a.1 + b.1, mul32 a.2 b.2) = (hb c a + hb c b) % 4
  pari_hilb4 : ∀ i j, i < 6 → j < 4 → hb (rowCls i) (colCls j) = s4 i j

end ThetaLaws.Congruences.Quartic

namespace ThetaLaws.Congruences.QuarticElem

def symbolOfElem (E : ElemSymbol4)
    (hp : ∀ i j, i < 6 → j < 4 → E.hbC (Quartic.rowCls i) (Quartic.colCls j) = Quartic.s4 i j) :
    Quartic.Symbol4 where
  hb := E.hbC
  lt := E.hbC_lt
  mul_left a b c ha hb hc := E.hbC_mul_left a b c ha hb hc
  mul_right a b c ha hb hc := E.hbC_mul_right a b c ha hb hc
  pari_hilb4 := hp

end ThetaLaws.Congruences.QuarticElem
