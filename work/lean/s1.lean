open Lean.Grind
#synth CommRing (Fin 13)
#synth IsCharP (Fin 13) 13
#synth Field (Fin 13)
example : (2 : Fin 13)^12 = 1 := by decide
example (a b : Fin 13) (h : a * b = 1) : b * a = 1 := by grind
