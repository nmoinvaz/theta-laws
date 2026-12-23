import ThetaLaws.Ternary.Inert259Tame
open ThetaLaws.Ternary.Inert259Tame
def test (q8 case u d1t d1p d2t d2p : Nat) :=
  let (c, c') := pair case u
  let B1 := b1p case u d1t d1p
  let B2 := b2p case u d2t d2p
  let B := bfun q8 B1 B2
  let f := ffun q8 c c' B
  (word q8 q8 f, B1 8)
#eval test 3 2 1 0 0 0 0
#eval test 3 2 1 1 0 0 0
#eval test 5 2 0 1 0 1 1
#eval test 5 1 1 1 0 1 1
