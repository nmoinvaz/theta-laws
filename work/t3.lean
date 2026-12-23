structure GI where
  re : Int
  im : Int
instance (n : Nat) : OfNat GI n := ⟨⟨n, 0⟩⟩
theorem a1 (n : Nat) : (OfNat.ofNat n : GI).re = n := rfl
theorem a2 : (2 : GI).re = 2 := by simp [a1]
theorem a3 : (2 : GI).re = 2 := rfl
set_option pp.explicit true in
#print a3
