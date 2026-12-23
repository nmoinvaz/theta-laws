import ThetaLaws.Ternary.InertLocal2Words
open ThetaLaws.Ternary.InertLocal2S4 ThetaLaws.Ternary.InertLocal2Words
def T : List G := elems.filter fun g => taus.contains (mat g)
#eval (List.range 17).map fun d => (d, count4 d, count2 d, (pairs d).length, bad4 (R om1) d, bad4 (R om2) d, bad2 (R om1) d)
#eval T.map fun g => (ord g, lpow (R om1) (g,false) 4 == lone, lpow (R om2) (g,false) 4 == lone)
