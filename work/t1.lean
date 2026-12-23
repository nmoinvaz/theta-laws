import ThetaLaws.Ternary.InertBaseSum

theorem xl (a b : Bool) : xor a (xor a b) = b := by cases a <;> cases b <;> rfl
theorem xr (a b : Bool) : xor a (xor b a) = b := by cases a <;> cases b <;> rfl

macro "f2" : tactic => `(tactic| simp only [Bool.xor_comm, Bool.xor_left_comm, xl, Bool.xor_self, Bool.xor_false, Bool.false_xor])

example (a b c d e f g : Bool) : xor (xor a (xor b c)) (xor (xor d a) (xor c e)) = xor b (xor d e) := by f2
example (a b c : Bool) (h : a = xor b c) (h2 : c = xor a b): False ∨ True := by simp
example (a b c d e f g : Bool) (h : a = xor b c): xor e (xor (xor a f) c) = xor (xor b f) e := by subst h; f2
