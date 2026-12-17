import ThetaLaws.TwoAdic.Form

/-!
# The reduction and `equivalent` of `redei7.py` and `redei3.py`

`Form.step` of the scripts as a list of moves: find border rows whose `Ψ`, with a multiple of `σ`, sum to 0, make
the first of them that sum and remove a pivot of its row (`pivot_row`); else the same for columns with `s`
(`pivot_col`). Candidates come in the scripts' order: subsets by size over `𝔽₂` (`itertools.combinations`), all
coefficient vectors over `𝔽₄` (`itertools.product`). `reduceForm` repeats the step; `equivalent` finds `H, η, G, κ`
by `express` and an inverse of `H` and `G` by search, and compares the transformed form with the other.

None of this search needs a proof: every move it makes is checked as it is applied (`runMoves`), and `checkCase_sound`
uses only `Move.sound`, `rowT_kerN`, `colT_kerN` and `sameForm_sound`.
-/

namespace ThetaLaws.TwoAdic

section
variable {K : Type} [DecidableEq K] [Fld2 K]

/-- `I` with row `r0` replaced by `co` -/
def elemRow (n r0 : Nat) (co : List K) : List (List K) :=
  tab n fun r => if r = r0 then tab n (getK co) else tab n (delta r)

/-- the inverse of `elemRow`, for `co_r0 ≠ 0` -/
def elemRowInv (n r0 : Nat) (co : List K) : List (List K) :=
  tab n fun r => if r = r0 then tab n (fun c => if c = r0 then Fld2.inv (getK co r0)
    else Fld2.inv (getK co r0) * getK co c) else tab n (delta r)

/-- `I + Σ_(r ≠ r0) f_r E_(r, r0)`, its own inverse -/
def addCol (n r0 : Nat) (f : Nat → K) : List (List K) :=
  tab n fun r => tab n fun c => delta r c + (if c = r0 ∧ r ≠ r0 then f r else 0)

/-- `I` with entry `(r0, r0)` set to `x` -/
def scaleM (n r0 : Nat) (x : K) : List (List K) := tab n fun r => tab n fun c => if r = c then
  (if r = r0 then x else 1) else 0

/-- `x e_r0` -/
def unitV (n r0 : Nat) (x : K) : List K := tab n fun r => if r = r0 then x else 0

/-- the first index of a nonzero entry -/
def firstNZ (co : List K) : Nat := ((List.range co.length).find? fun r => getK co r != 0).getD 0

/-- `pivot_row(r)`: row `r` is 0 on the `x` -/
def pivotRowMoves (r : Nat) (F : Form K) : List (Move K) :=
  match (List.range F.p).find? (fun c => F.ent r c != 0) with
  | none => [.zeroRow r]
  | some c =>
    let m1 : Move K := .rowOp (scaleM F.q r (Fld2.inv (F.ent r c))) [] (scaleM F.q r (F.ent r c))
    let F1 := m1.apply F
    let m2 : Move K := .rowOp (addCol F1.q r (fun r2 => F1.ent r2 c)) [] (addCol F1.q r (fun r2 => F1.ent r2 c))
    let F2 := m2.apply F1
    let m3 : Move K := .colOp (addCol F2.p c (fun c2 => F2.ent r c2)) [] (addCol F2.p c (fun c2 => F2.ent r c2))
    [m1, m2, m3, .unitRow r c]

/-- `pivot_col(c)`: column `c` is 0 on the primes -/
def pivotColMoves (c : Nat) (F : Form K) : List (Move K) :=
  match (List.range F.q).find? (fun r => F.ent r c != 0) with
  | none => [.zeroCol c]
  | some r =>
    let m1 : Move K := .colOp (scaleM F.p c (Fld2.inv (F.ent r c))) [] (scaleM F.p c (F.ent r c))
    let F1 := m1.apply F
    let m2 : Move K := .colOp (addCol F1.p c (fun c2 => F1.ent r c2)) [] (addCol F1.p c (fun c2 => F1.ent r c2))
    let F2 := m2.apply F1
    let m3 : Move K := .rowOp (addCol F2.q r (fun r2 => F2.ent r2 c)) [] (addCol F2.q r (fun r2 => F2.ent r2 c))
    [m1, m2, m3, .unitCol r c]

/-- the row half of `step`: `v σ + Σ coᵣ Ψᵣ = 0` -/
def rowPhase (cands : List (List K)) (vs : List K) (F : Form K) : Option (List (Move K)) :=
  (cands.flatMap fun co => vs.map fun v => (co, v)).findSome? fun (co, v) =>
    if isZeroV F.d (addV (smulV v F.sigma) (combo co F.Psi)) then
      let r0 := firstNZ co
      let m : Move K := .rowOp (elemRow F.q r0 co) (unitV F.q r0 v) (elemRowInv F.q r0 co)
      some (m :: pivotRowMoves r0 (m.apply F))
    else none

/-- the column half of `step`: `v s + Σ co_c Φ_c = 0` -/
def colPhase (cands : List (List K)) (vs : List K) (F : Form K) : Option (List (Move K)) :=
  (cands.flatMap fun co => vs.map fun v => (co, v)).findSome? fun (co, v) =>
    if isZeroV F.d (addV (smulV v F.s) (combo co F.Phi)) then
      let c0 := firstNZ co
      let m : Move K := .colOp (elemRow F.p c0 co) (unitV F.p c0 v) (elemRowInv F.p c0 co)
      some (m :: pivotColMoves c0 (m.apply F))
    else none

/-- the moves of one `step`, or none where no move applies -/
def stepMoves (cands : Nat → List (List K)) (vs : List K) (F : Form K) : Option (List (Move K)) :=
  match rowPhase (cands F.q) vs F with
  | some ms => some ms
  | none => colPhase (cands F.p) vs F

/-- `reduce`: steps until none applies, at most `n` -/
def reduceForm (cands : Nat → List (List K)) (vs : List K) : Nat → Form K → Form K
  | 0, F => F
  | n + 1, F =>
    match stepMoves cands vs F with
    | none => F
    | some ms =>
      match runMoves ms F with
      | none => F
      | some F' => reduceForm cands vs n F'

/-- **The reduction is sound** -/
theorem reduceForm_sound (cands : Nat → List (List K)) (vs : List K) (n : Nat) (F : Form K) (ρ : Real K)
    (hv : Valid F ρ) :
    Valid (reduceForm cands vs n F) ρ ∧
      kerN F ρ * card K ^ F.zero = kerN (reduceForm cands vs n F) ρ * card K ^ (reduceForm cands vs n F).zero := by
  induction n generalizing F with
  | zero => exact ⟨hv, rfl⟩
  | succ n ih =>
    simp only [reduceForm]
    split
    · exact ⟨hv, rfl⟩
    · rename_i ms _
      split
      · exact ⟨hv, rfl⟩
      · rename_i F' hF'
        obtain ⟨hv1, he1⟩ := runMoves_sound ms F F' ρ hv hF'
        obtain ⟨hv2, he2⟩ := ih F' hv1
        exact ⟨hv2, he1.trans he2⟩

/-! ## `equivalent` -/

/-- all of `Kⁿ`, in the order of `itertools.product` -/
def prodK : Nat → List (List K)
  | 0 => [[]]
  | n + 1 => (Fld2.elems : List K).flatMap fun a => (prodK n).map (a :: ·)

/-- the first coefficients, in `prodK` order, that give `target` from `gens` -/
def express (d : Nat) (target : List K) (gens : List (List K)) : Option (List K) :=
  (prodK gens.length).find? fun co => (List.range d).all fun j => getK (combo co gens) j == getK target j

/-- `n × n` from a list of entries -/
def reshape (n : Nat) (v : List K) : List (List K) := tab n fun r => tab n fun c => getK v (r * n + c)

/-- a two-sided inverse, by search -/
def findInv (n : Nat) (M : List (List K)) : Option (List (List K)) :=
  ((prodK (n * n)).map (reshape n)).find? fun Minv => leftInv n Minv M && leftInv n M Minv

/-- `Option` map over a list -/
def optMap {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: l => match f a, optMap f l with
    | some b, some bs => some (b :: bs)
    | _, _ => none

/-- `H, η, G, κ` and the inverses: `F2`'s rows from `F1`'s rows and `σ`, its columns from `F1`'s columns and `s` -/
def equivData (F1 F2 : Form K) :
    Option (List (List K) × List K × List (List K) × List (List K) × List K × List (List K)) :=
  match optMap (fun x => express F1.d x (F1.Psi ++ [F1.sigma])) F2.Psi,
      optMap (fun x => express F1.d x (F1.Phi ++ [F1.s])) F2.Phi with
  | some rows, some cols =>
    let H := rows.map (·.take F1.q)
    let G := cols.map (·.take F1.p)
    match findInv F1.q H, findInv F1.p G with
    | some Hinv, some Ginv => some (H, rows.map (getK · F1.q), Hinv, G, cols.map (getK · F1.p), Ginv)
    | _, _ => none
  | _, _ => none

/-- `F2` is `F1` up to the row and column transformations -/
def equivalent (F1 F2 : Form K) : Bool :=
  match equivData F1 F2 with
  | none => false
  | some (H, eta, Hinv, G, kap, Ginv) =>
    leftInv F1.q Hinv H && leftInv F1.p Ginv G && leftInv F1.p G Ginv && sameForm (colT G kap (rowT H eta F1)) F2

theorem equivalent_sound {F1 F2 : Form K} (h : equivalent F1 F2 = true) (ρ : Real K) (hv : Valid F1 ρ) :
    Valid F2 ρ ∧ kerN F1 ρ = kerN F2 ρ := by
  unfold equivalent at h
  split at h
  · contradiction
  · rename_i H eta Hinv G kap Ginv _
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hv1 : Valid (rowT H eta F1) ρ := ⟨hv.rows, hv.cols, hv.sums⟩
    have hv2 : Valid (colT G kap (rowT H eta F1)) ρ := ⟨hv.rows, hv.cols, hv.sums⟩
    obtain ⟨hs1, hs2⟩ := sameForm_sound h4 ρ
    refine ⟨hs1 hv2, ?_⟩
    rw [← hs2, colT_kerN hv1 kap h2 h3, rowT_kerN hv eta h1]

/-- `F` and `R` have the same `d, s, σ, S` -/
def sameBase (F R : Form K) : Bool :=
  F.d == R.d && (List.range F.d).all fun j => getK F.s j == getK R.s j && getK F.sigma j == getK R.sigma j &&
    getK F.S j == getK R.S j

theorem sameBase_valid {F R : Form K} (h : sameBase F R = true) {ρ : Real K} (hv : Valid R ρ) : Valid F ρ := by
  simp only [sameBase, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hd, hs⟩ := h
  have hs' := fun j hj => all_range hs j hj
  simp only [Bool.and_eq_true, beq_iff_eq] at hs'
  refine ⟨fun i hi => ?_, fun l hl => ?_, fun j hj => ?_⟩
  · rw [hv.rows i hi, hd]; exact vecOf_congr (fun j hj => ((hs' j (by rw [hd]; exact hj)).1.1).symm) i
  · rw [hv.cols l hl, hd]; exact vecOf_congr (fun j hj => ((hs' j (by rw [hd]; exact hj)).1.2).symm) l
  · rw [(hs' j hj).2]; exact hv.sums j (by rw [← hd]; exact hj)

/-- one case of the scripts' `part3`: both reduce, the results are equivalent, and the first has `dz` more zero
columns -/
def checkCase (cands : Nat → List (List K)) (vs : List K) (fuel : Nat) (F R : Form K) (dz : Nat) : Bool :=
  let F' := reduceForm cands vs fuel F
  let R' := reduceForm cands vs fuel R
  sameBase F R && equivalent F' R' && F'.zero == R'.zero + dz

/-- **A checked case gives the counts for every realization**: `|ker F| = |K|^dz |ker R|` -/
theorem checkCase_sound {cands : Nat → List (List K)} {vs : List K} {fuel : Nat} {F R : Form K} {dz : Nat}
    (h : checkCase cands vs fuel F R dz = true) (hF : F.zero = 0) (hR : R.zero = 0) (ρ : Real K) (hv : Valid R ρ) :
    kerN F ρ = kerN R ρ * card K ^ dz := by
  simp only [checkCase, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hb, he⟩, hz⟩ := h
  have hvF := sameBase_valid hb hv
  obtain ⟨hvF', eF⟩ := reduceForm_sound cands vs fuel F ρ hvF
  obtain ⟨_, eR⟩ := reduceForm_sound cands vs fuel R ρ hv
  obtain ⟨_, eq⟩ := equivalent_sound he ρ hvF'
  rw [hF, Nat.pow_zero, Nat.mul_one] at eF
  rw [hR, Nat.pow_zero, Nat.mul_one] at eR
  rw [eF, eR, eq, hz, Nat.pow_add, Nat.mul_assoc]

end

/-- a list checked in four chunks -/
theorem all_of_chunks {α : Type} (l : List α) (p : α → Bool) (h0 : ((l.drop 0).take 40).all p = true)
    (h1 : ((l.drop 40).take 40).all p = true) (h2 : ((l.drop 80).take 40).all p = true)
    (h3 : (l.drop 120).all p = true) : ∀ x ∈ l, p x = true := by
  have e : l = (l.drop 0).take 40 ++ ((l.drop 40).take 40 ++ ((l.drop 80).take 40 ++ l.drop 120)) := by
    simp only [List.drop_zero]
    conv => lhs; rw [← List.take_append_drop 40 l]
    congr 1
    conv => lhs; rw [← List.take_append_drop 40 (l.drop 40)]
    rw [List.drop_drop]
    congr 1
    conv => lhs; rw [← List.take_append_drop 40 (l.drop 80)]
    rw [List.drop_drop]
  intro x hx
  rw [e] at hx
  simp only [List.mem_append] at hx
  rcases hx with hx | hx | hx | hx
  · exact List.all_eq_true.mp h0 x hx
  · exact List.all_eq_true.mp h1 x hx
  · exact List.all_eq_true.mp h2 x hx
  · exact List.all_eq_true.mp h3 x hx

/-! ## Candidate orders -/

/-- `itertools.combinations(range(n), size)`, from index `lo` -/
def combs (n : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | s + 1, lo => ((List.range n).filter (lo ≤ ·)).flatMap fun i => (combs n s (i + 1)).map (i :: ·)

/-- the subsets of `redei7.Form.step`: by size, then lexicographic, as 0/1 vectors -/
def candsF2 (n : Nat) : List (List Bool) :=
  ((List.range n).flatMap fun s => combs n (s + 1) 0).map fun sub => tab n fun r => sub.contains r

/-- the coefficient vectors of `redei3.Form.step`: `itertools.product(range(4))`, the zero vector skipped -/
def candsF4 (n : Nat) : List (List F4) := (prodK n).filter fun co => co.any (· != .o)

theorem combs_example : combs 3 2 0 = [[0, 1], [0, 2], [1, 2]] := by decide

end ThetaLaws.TwoAdic
