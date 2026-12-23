import ThetaLaws.Ternary.Lattice214

namespace ThetaLaws.Ternary.Lattice214Hyp

open ThetaLaws.Ternary.Lattice214 ThetaLaws.Ternary.Lattice214.Oc

variable {c0 : Int}

example (a b c p : Int) (hp0 : p ≠ 0) (A : Int) (u1 v1 u2 v2 : Int)
    (hprem : ∀ x y : Int × Int, ∃ r : Oc c0, ((p * p : Int) : Oc c0) * r =
      hermM a b c ((⟨u1, v1⟩ : Oc c0), (⟨u2, v2⟩ : Oc c0)) (mu p a b c (⟨A, 1⟩ : Oc c0) x y)) : False := by
  obtain ⟨r, hr⟩ := hprem (1, 0) (0, 0)
  have hx := congrArg Oc.x hr
  have hy := congrArg Oc.y hr
  simp [hermM, mu, My, Oc.cj] at hx hy
  trace_state
  sorry

end ThetaLaws.Ternary.Lattice214Hyp
