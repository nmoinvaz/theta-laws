import ThetaLaws.TwoAdic.F2Rank
import ThetaLaws.TwoAdic.Transpose

/-!
# The kernel count of a form over `𝔽₂` through `rank`

`bitRows m n M` writes the rows of an `m × n` matrix over `𝔽₂` as numbers, lowest bit first, as `F2.lean` takes them.
`matKer_rank`: the kernel has `2^(n − rank)` elements, by `rank_spec`. `kerN_rank` is the same for the realized
matrix of a form, with `rankF F ρ` its rank, so the corank in a law is `k + q − rank`.
-/

namespace ThetaLaws.TwoAdic

/-- bits to a number, lowest first -/
def ofBits : List Bool → Nat
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * ofBits l

theorem ofBits_lt (l : List Bool) : ofBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [ofBits]
  | cons b l ih => simp only [ofBits, List.length_cons, Nat.pow_succ]; split <;> omega

theorem bitsFrom_succ (i n r : Nat) : bitsFrom (i + 1) n r = bitsFrom i n (r / 2) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [bitsFrom]; rw [Nat.testBit_succ, ih]

theorem toBits_ofBits (l : List Bool) : toBits l.length (ofBits l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [toBits, List.length_cons, bitsFrom]
    rw [bitsFrom_succ]
    have h2 : ofBits (b :: l) / 2 = ofBits l := by simp only [ofBits]; split <;> omega
    have h0 : (ofBits (b :: l)).testBit 0 = b := by
      simp only [ofBits, Nat.testBit_zero]; cases b <;> simp <;> omega
    rw [h2, h0]
    exact congrArg _ ih

theorem dotV_eq_sumN (n : Nat) (l x : List Bool) (hl : l.length = n) (hx : x.length = n) :
    dotV l x = sumN n (fun c => getK l c * getK x c) := by
  induction n generalizing l x with
  | zero =>
    rw [List.length_eq_zero_iff] at hl hx
    subst hl hx; rfl
  | succ n ih =>
    match l, x, hl, hx with
    | a :: l', b :: x', hl, hx =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl hx
      rw [sumN_skip (Nat.zero_le n)]
      simp only [dotV, getK_cons_zero]
      have : ∀ i, skip 0 i = i + 1 := fun i => by simp [skip]
      simp only [this, getK_cons_succ]
      rw [ih l' x' hl hx]
      rfl

/-- the rows of `M` as numbers -/
def bitRows (m n : Nat) (M : Nat → Nat → Bool) : List Nat := (List.range m).map fun r => ofBits (tab n (M r))

theorem allVecs_bool (n : Nat) : allVecs (K := Bool) n = bitVecs n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [allVecs, bitVecs, ih]; rfl

theorem matKer_eq_kerCount (m n : Nat) (M : Nat → Nat → Bool) : matKer m n M = kerCount n (bitRows m n M) := by
  unfold matKer kerCount
  rw [allVecs_bool]
  apply countP_congr
  intro x hx
  have hl : x.length = n := length_of_mem_bitVecs hx
  simp only [kerTest, bitRows, List.all_map, matKerB]
  congr 1
  funext r
  have e := toBits_ofBits (tab n (M r))
  rw [length_tab] at e
  simp only [Function.comp_apply]
  rw [e, dotV_eq_sumN n _ x (length_tab n _) hl]
  have : sumN n (fun c => getK (tab n (M r)) c * getK x c) = mulRow n M x r :=
    sumN_congr fun c hc => by rw [getK_tab]; simp [hc]
  rw [this]
  cases mulRow n M x r <;> rfl

/-- **The kernel of a matrix over `𝔽₂` has `2^(n − rank)` elements** -/
theorem matKer_rank (m n : Nat) (M : Nat → Nat → Bool) :
    matKer m n M = 2 ^ (n - rank (bitRows m n M)) ∧ rank (bitRows m n M) ≤ n := by
  rw [matKer_eq_kerCount]
  apply rank_spec
  intro r hr
  simp only [bitRows, List.mem_map] at hr
  obtain ⟨i, _, rfl⟩ := hr
  have := ofBits_lt (tab n (M i))
  rwa [length_tab] at this

/-- the rank of the realized matrix of a form -/
def rankF (F : Form Bool) (ρ : Real Bool) : Nat := rank (bitRows (ρ.k + F.q) (ρ.k + F.p) (matF F ρ))

theorem kerN_rank (F : Form Bool) (ρ : Real Bool) :
    kerN F ρ = 2 ^ ((ρ.k + F.p) - rankF F ρ) ∧ rankF F ρ ≤ ρ.k + F.p := by
  rw [kerN_eq_matKer]
  exact matKer_rank _ _ _

end ThetaLaws.TwoAdic
