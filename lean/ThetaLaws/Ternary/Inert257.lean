import ThetaLaws.Ternary.Inert257Dim

/-!
# Law (257): the comparison of Step 4 and the table

`proofs/inert-257.md`, Steps 1 to 4. The ambient space is `H = H¹(G_S, V) = 𝔽₂ⁿ` (`Vec n`), with the primes of `n`, the
places outside `S` and `∞` already removed (Step 1). A local condition is a linear map `loc_v : H → Vec m_v` and a
subspace (a line) of the local classes, and a Selmer group is the set of `x ∈ H` whose local classes lie in the
lines (`selOf`). Sizes are those of `Inert257Dim.lean`: `dim = log₂ #`.

`comparison` is Step 4 for any number `t` of primes (`t = 1` here, `t = 2` in `Inert258.lean`): for the relaxed group
`ss = S^T` and the strict group `S_T = ker loc`, the two lines `l0 = H¹_f(E₀)` and `l1 = H¹_f(E₀^F)` at `T`, from

* Lemma 2.11 locally: `l0 ∩ l1 = 0` at `T`,
* Lemma 3.2 of MR: `dim S^T = dim S_T + t`,
* Kramer's parity (MR Theorem 2.7): `d₂(E₀^F) + d₂(E₀) + t` is even,

it proves `Sel(E₀) ∩ Sel(E₀^F) = S_T` (transversality, from the local one), `dim 𝒱 + dim 𝒱^F ≤ t`,
`d₂(E₀^F) + dim 𝒱 = d₂(E₀) + dim 𝒱^F` (that is `d₂(E₀^F) = d₂(E₀) + dim 𝒱^F - dim 𝒱`) and `dim 𝒱 + dim 𝒱^F ≡ t`.
`𝒱 = loc Sel(E₀)` and `𝒱^F = loc Sel(E₀^F)`.

`Data` and `Hyp` are the data and the named hypotheses of Steps 1 to 4 at one prime `q`:

* the lines at 2 for the four classes `c` of `D` (`lam2`), all equal to that of `E` (Step 2), the line at `d` (`D` is a
  square there, Step 1), the line `ℓ_q(D)` for the two ramified classes of `D` at `q` (`ellD`), equal to one line `ℓ_q`
  (Step 3(c)), `ℓ_q ≠ H¹_ur` and both of dimension 1 (Step 3(a), (b); MR Lemma 2.2);
* the base group (Step 2): `Sel(E₀) = {x : x_2 ∈ λ₂, x_d ∈ λ_d, x_q ∈ H¹_ur} = ⟨ξ_E⟩` for each of the four classes at 2,
  with `ξ_E ≠ 0`, and `W = {x : x_q ∈ H¹_ur}` the classes of `L({2, d}, 2)` with square norm, of size 4 (3 nonzero classes);
* Step 3(d): `ξ_E` is 0 at `q` exactly where `P_E ∈ 2E(𝔽_q)` (`P2`);
* Lemma 3.2 and Kramer's theorem for `E₀ = E^{(D₀)}` and `E₀^F ≅ E^{(D)}`, with the norm indices `δ_v` as `dim - dim ∩`.

`conclusion` is the table: `dim Sel(E^{(D)}) = 0` where `P_E ∉ 2E(𝔽_q)` and 2 where `P_E ∈ 2E(𝔽_q)`, for each of the
eight classes of `D` (`one_group`: they give one group). `line_at_q`: where the rank is 2 the image of `G_q` at `q` is a
line (dimension 1), its kernel is `⟨ξ_E⟩`, and every class of `G_q` outside `⟨ξ_E⟩` is nonzero at `q`.

`modelA` (`P_E ∈ 2E(𝔽_q)`, rank 2) and `modelB` (`P_E ∉ 2E(𝔽_q)`, rank 0) satisfy every hypothesis, with nonzero
lines at 2, `d` and `q`. The `mutant_*` theorems drop Kramer's parity, the transversality, or flip `P2`, and each
conclusion fails.

Not proved: the hypotheses themselves (the local images and the base group, which the script computes, MR Lemmas 2.2, 2.10,
2.11, 3.2 and Theorem 2.7), and Step 5.
-/

namespace ThetaLaws.Ternary.Inert257

open ThetaLaws.Ternary.F2Sum
open ThetaLaws.Ternary.Inert261Gen
open ThetaLaws.Ternary.Inert261Dim
open ThetaLaws.Ternary.Inert261Rank
open ThetaLaws.Ternary.Inert257Dim

section Comparison
variable {n m : Nat}

/-- the classes of the relaxed group `ss` whose local class lies in the line `l` -/
def selOf (ss : Vec n → Bool) (loc : Vec n → Vec m) (l : Vec m → Bool) (x : Vec n) : Bool := ss x && l (loc x)

/-- the local classes of a Selmer group -/
def locImg (ss : Vec n → Bool) (loc : Vec n → Vec m) (l : Vec m → Bool) : Vec m → Bool :=
  imgOf (selOf ss loc l) loc

theorem closed_sel {ss : Vec n → Bool} {loc : Vec n → Vec m} {l : Vec m → Bool} (hss : Closed n ss)
    (hloc : ∀ x y, loc (vadd x y) = vadd (loc x) (loc y)) (hl : Closed m l) : Closed n (selOf ss loc l) :=
  closed_and hss (closed_comp hl hloc)

/-- the strict group is the kernel of `loc` on the Selmer group -/
theorem ker_sel {ss : Vec n → Bool} {loc : Vec n → Vec m} {l : Vec m → Bool} (hl : Closed m l)
    (x : Vec n) :
    kerOf (selOf ss loc l) loc x = kerOf ss loc x := by
  unfold kerOf selOf
  cases hz : isZ m (loc x)
  · simp
  · have : loc x = zero m := (isZ_iff _ _).mp hz
    simp [this, hl.1]

theorem dim_sel {ss : Vec n → Bool} {loc : Vec n → Vec m} {l : Vec m → Bool} (hss : Closed n ss)
    (hloc : ∀ x y, loc (vadd x y) = vadd (loc x) (loc y)) (hl : Closed m l) :
    dim n (selOf ss loc l) = dim n (kerOf ss loc) + dim m (locImg ss loc l) := by
  have h := dim_nullity (closed_sel hss hloc hl) hloc
  have e : kerOf (selOf ss loc l) loc = kerOf ss loc := funext (ker_sel hl)
  rw [e] at h
  exact h

/-- Step 4 for `t` primes: the comparison of `E₀` and `E₀^F` -/
theorem comparison {t : Nat} {ss : Vec n → Bool} {loc : Vec n → Vec m} {l0 l1 : Vec m → Bool}
    (hss : Closed n ss) (hloc : ∀ x y, loc (vadd x y) = vadd (loc x) (loc y))
    (h0 : Closed m l0) (h1 : Closed m l1)
    (loc_trans : ∀ z, l0 z = true → l1 z = true → z = zero m)
    (lemma32 : dim n ss = dim n (kerOf ss loc) + t)
    (kramer : (dim n (selOf ss loc l1) + dim n (selOf ss loc l0) + t) % 2 = 0) :
    (∀ x, (selOf ss loc l0 x && selOf ss loc l1 x) = kerOf ss loc x) ∧
    dim m (locImg ss loc l0) + dim m (locImg ss loc l1) ≤ t ∧
    dim n (selOf ss loc l1) + dim m (locImg ss loc l0) =
      dim n (selOf ss loc l0) + dim m (locImg ss loc l1) ∧
    (dim m (locImg ss loc l0) + dim m (locImg ss loc l1) + t) % 2 = 0 := by
  have hs0 := closed_sel hss hloc h0
  have hs1 := closed_sel hss hloc h1
  have d0 := dim_sel hss hloc h0
  have d1 := dim_sel hss hloc h1
  have trans : ∀ x, (selOf ss loc l0 x && selOf ss loc l1 x) = kerOf ss loc x := by
    intro x
    unfold selOf kerOf
    cases hs : ss x
    · simp
    · cases hz : isZ m (loc x)
      · have hne : loc x ≠ zero m := fun h => by rw [(isZ_iff _ _).mpr h] at hz; exact absurd hz (by simp)
        cases ha : l0 (loc x)
        · simp
        · cases hb : l1 (loc x)
          · simp
          · exact absurd (loc_trans _ ha hb) hne
      · have : loc x = zero m := (isZ_iff _ _).mp hz
        simp [this, h0.1, h1.1]
  refine ⟨trans, ?_, ?_, ?_⟩
  · have hR : Closed m (imgOf ss loc) := closed_img hss hloc
    have dR : dim n ss = dim n (kerOf ss loc) + dim m (imgOf ss loc) := dim_nullity hss hloc
    have hRt : dim m (imgOf ss loc) = t := by omega
    rw [← hRt]
    refine dim_add_le (closed_img hs0 hloc) (closed_img hs1 hloc) hR ?_ ?_ ?_
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := (imgOf_iff _ _ z).mp hz
      exact (imgOf_iff _ _ _).mpr ⟨x, by unfold selOf at hx; simp only [Bool.and_eq_true] at hx; exact hx.1, rfl⟩
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := (imgOf_iff _ _ z).mp hz
      exact (imgOf_iff _ _ _).mpr ⟨x, by unfold selOf at hx; simp only [Bool.and_eq_true] at hx; exact hx.1, rfl⟩
    · intro z hz0 hz1
      obtain ⟨x, hx, rfl⟩ := (imgOf_iff _ _ z).mp hz0
      obtain ⟨y, hy, hyz⟩ := (imgOf_iff _ _ _).mp hz1
      have hu1 : selOf ss loc l1 (vadd x y) = true := by
        have hxs : ss x = true := by unfold selOf at hx; simp only [Bool.and_eq_true] at hx; exact hx.1
        have hys : ss y = true := by unfold selOf at hy; simp only [Bool.and_eq_true] at hy; exact hy.1
        unfold selOf
        simp only [Bool.and_eq_true]
        refine ⟨hss.2 x y hxs hys, ?_⟩
        rw [hloc, hyz]
        rw [vadd_self]
        exact h1.1
      have hx1 : selOf ss loc l1 x = true := by
        have := hs1.2 y (vadd x y) hy hu1
        have e : vadd y (vadd x y) = x := vadd_cancel_right y x
        rwa [e] at this
      have := trans x
      rw [hx, hx1] at this
      have hk : kerOf ss loc x = true := by rw [← this]; rfl
      rw [kerOf_iff] at hk
      exact hk.2
  · omega
  · omega

end Comparison

end ThetaLaws.Ternary.Inert257
