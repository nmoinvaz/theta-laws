import ThetaLaws.Ternary.InertBaseQ
import ThetaLaws.Ternary.Inert257Join

/-!
# Both halves at `q ≡ 1 (mod 4)`: `Φ_q` and `κ` do not depend on the half

`proofs/inert-base.md`, the remark of Corollary 4 and Remark (1) after Step 4. Let `H` and `H' = H + T₁` be the two
halves of `P_E` in `E(𝔽_q)`, `𝔔_i` the prime of `F` over `𝔮_i` aligned with `H`, `σ𝔔_i` its conjugate, and `x_i =
(D, ξ')_{𝔮_i}`. The symbol of `α` at `σ𝔔_i` is that at `𝔔_i` times `x_i` (`α · σα = ξ'`: `conj`). The alignment
with `H'` replaces one of the two primes by its conjugate (`hex`), and `[H' ∉ 2E(𝔽_q)] = [H ∉ 2E(𝔽_q)] + [T₁ ∉ 2E(𝔽_q)]`.

* `nsm`, `idx2_of_cyclic`: in a cyclic group, two non-squares have a square sum. `half_flip`: if `T ∉ 2A`,
  `H ∈ 2A` exactly when `H + T ∉ 2A`.
* `h_flip`: with `E(𝔽_q)` cyclic and the data of `InertBaseQ.QHyp`, `[H' ∉ 2E] = [H ∉ 2E] + [q ≡ 1 (mod 4)]`: the
  bit flips at `q ≡ 1 (mod 4)` (`T₁ ∉ 2E`) and stays at `q ≡ 3 (mod 4)` (`InertBaseHalves.half_same`).
* `phi_q_same`: with `x₁ = x₂ = [λ = 1][q ≡ 1 (mod 4)]` (Lemma Q), one prime exchanged and `h' = h + [q ≡ 1 (mod 4)]`,
  `Φ_q(H') = Φ_q(H)`, where `Φ_q = s₁ + s₂ + λ h`.
* `phi_q_half`: the same from `QHyp`, the symbols `x_i` being those of Lemma Q.
* `kappa_both_halves`: the hypotheses of `Inert257Join.corollary4_257` for `H` and the data above for `H'` give
  `κ = five(ℓ₂, a_∞, s₁, s₂, h)` and `κ = five(ℓ₂, a_∞, s₁', s₂', h')`: `κ` is the same for both halves at either class
  of `q` mod 4.

`join_model5` (`q = 5`, halves `1` and `4` of `ℤ/6`, with `[H ∉ 2E]` equal to 1 and 0) and `join_model7` (`q = 7`, `ℤ/8`)
meet every hypothesis; `kappa_model5` runs `kappa_both_halves` on `Inert257.modelA` and the model of `cor_model`. The
`mutant_*` theorems drop one ingredient at `q = 5` (the flip of `[H ∉ 2E]`, the exchange of a prime, or exchange both
primes) and `Φ_q` changes. Not proved: that the aligned prime of `H'` is the conjugate of one prime of `H`, and the
hypotheses of Lemma Q and of (257).
-/

namespace ThetaLaws.Ternary.InertBaseBoth

open ThetaLaws.Ternary.F2Sum
open ThetaLaws.Ternary.Inert261Gen
open ThetaLaws.Ternary.Inert257Dim
open ThetaLaws.Ternary.Inert257
open ThetaLaws.Ternary.InertBaseSum
open ThetaLaws.Ternary.InertBaseHalves
open ThetaLaws.Ternary.InertBaseQ
open ThetaLaws.Ternary.Inert257Join (lamQ corollary4_257 xi2 xi2_ok lam_xi2)

/-! ## Cyclic groups -/

section Cyclic
variable {A : Type} [AGrp A]

/-- `n g` -/
def nsm (g : A) : Nat → A
  | 0 => AGrp.zero
  | n + 1 => AGrp.add g (nsm g n)

theorem nsm_add (g : A) (n m : Nat) : nsm g (n + m) = AGrp.add (nsm g n) (nsm g m) := by
  induction n with
  | zero => rw [Nat.zero_add]; exact (AGrp.zero_add _).symm
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [nsm]
    rw [ih, AGrp.add_assoc]

theorem twice_nsm (g : A) (n : Nat) (hn : n % 2 = 0) : Twice (nsm g n) := by
  refine ⟨nsm g (n / 2), ?_⟩
  rw [← nsm_add]; congr 1; omega

theorem twice_add {x y : A} (hx : Twice x) (hy : Twice y) : Twice (AGrp.add x y) := by
  obtain ⟨g, hg⟩ := hx
  obtain ⟨k, hk⟩ := hy
  exact ⟨AGrp.add g k, by rw [AGrp.add_swap, hg, hk]⟩

theorem twice_neg {x : A} (hx : Twice x) : Twice (AGrp.neg x) := by
  obtain ⟨g, hg⟩ := hx
  exact ⟨AGrp.neg g, by rw [← AGrp.neg_add, hg]⟩

/-- in a cyclic group two non-squares have a square sum -/
theorem idx2_of_cyclic (g : A) (hg : ∀ x, ∃ n, nsm g n = x) :
    ∀ x y : A, ¬ Twice x → ¬ Twice y → Twice (AGrp.add x y) := by
  intro x y hx hy
  obtain ⟨n, rfl⟩ := hg x
  obtain ⟨m, rfl⟩ := hg y
  have hn : n % 2 = 1 := by
    cases Nat.mod_two_eq_zero_or_one n with
    | inl h => exact absurd (twice_nsm g n h) hx
    | inr h => exact h
  have hm : m % 2 = 1 := by
    cases Nat.mod_two_eq_zero_or_one m with
    | inl h => exact absurd (twice_nsm g m h) hy
    | inr h => exact h
  rw [← nsm_add]
  exact twice_nsm g (n + m) (by omega)

/-- if `T ∉ 2A` and `A/2A` has at most two classes, `H ∈ 2A` exactly when `H + T ∉ 2A` -/
theorem half_flip (idx2 : ∀ x y : A, ¬ Twice x → ¬ Twice y → Twice (AGrp.add x y)) (T : A) (hT : ¬ Twice T)
    (H : A) : Twice H ↔ ¬ Twice (AGrp.add H T) := by
  constructor
  · intro hH hH'
    apply hT
    have := twice_add (twice_neg hH) hH'
    rwa [← AGrp.add_assoc, AGrp.neg_add_cancel, AGrp.zero_add] at this
  · intro h
    by_cases hH : Twice H
    · exact hH
    exfalso
    apply hT
    have h1 := idx2 H (AGrp.add H T) hH h
    have h2 : Twice (AGrp.add H H) := ⟨H, rfl⟩
    have h3 := twice_add (twice_neg h2) h1
    rwa [← AGrp.add_assoc H H T, ← AGrp.add_assoc, AGrp.neg_add_cancel, AGrp.zero_add] at h3

end Cyclic

/-! ## The bit `[H ∉ 2E]` and the symbols -/

section Bits
variable {K1 K2 L1 L2 A : Type} [AGrp K1] [AGrp K2] [AGrp L1] [AGrp L2] [AGrp A] [DecidableEq A] {q : Nat}

/-- `[H + T₁ ∉ 2E] = [H ∉ 2E] + [q ≡ 1 (mod 4)]` -/
theorem h_flip (Q : QHyp K1 K2 L1 L2 A q)
    (idx2 : ∀ x y : A, ¬ Twice x → ¬ Twice y → Twice (AGrp.add x y)) (Hp : A) {h h' : Bool}
    (hh : h = true ↔ ¬ Twice Hp) (hh' : h' = true ↔ ¬ Twice (AGrp.add Hp Q.T1)) :
    h' = xor h (decide (q % 4 = 1)) := by
  have hq := Q.q_odd
  by_cases h3 : q % 4 = 3
  · have hT : Twice Q.T1 := Q.lemmaQ_T1.mpr h3
    have hs := half_same Q.T1 Q.T1_two hT Hp
    have hq1 : ¬ q % 4 = 1 := by omega
    rw [decide_eq_false hq1, Bool.xor_false, Bool.eq_iff_iff, hh, hh']
    exact not_congr hs.symm
  · have h1 : q % 4 = 1 := by omega
    have hT : ¬ Twice Q.T1 := fun hc => h3 (Q.lemmaQ_T1.mp hc)
    have hs := half_flip idx2 Q.T1 hT Hp
    rw [decide_eq_true h1]
    grind


/-- Lemma Q in bits: the symbol of `ξ'` at `𝔮₁` and at `𝔮₂` is `-1` exactly where `λ = 1` and `q ≡ 1 (mod 4)` -/
theorem sym_bool1 (Q : QHyp K1 K2 L1 L2 A q) : Q.hs Q.ξ1 = (Q.lam && decide (q % 4 = 1)) := by
  rw [Bool.eq_iff_iff]
  simpa using Q.lemmaQ_val

theorem sym_bool2 (Q : QHyp K1 K2 L1 L2 A q) : Q.hs2 Q.ξ2 = (Q.lam && decide (q % 4 = 1)) := by
  rw [← Q.lemmaQ_eq]; exact sym_bool1 Q

end Bits

/-! ## `Φ_q` is the same for both halves -/

/-- `Φ_q = s₁ + s₂ + λ h`: one prime exchanged (`s'_i = s_i + x_i`), `x_i = [λ = 1][q ≡ 1 (mod 4)]`, and
`h' = h + [q ≡ 1 (mod 4)]` give the same `Φ_q` -/
theorem phi_q_same {s1 s2 s1' s2' h h' lam x1 x2 t : Bool} (hx1 : x1 = (lam && t)) (hx2 : x2 = (lam && t))
    (hex : (s1' = xor s1 x1 ∧ s2' = s2) ∨ (s1' = s1 ∧ s2' = xor s2 x2)) (hh : h' = xor h t) :
    xor (xor s1' s2') (lam && h') = xor (xor s1 s2) (lam && h) := by
  subst hx1 hx2 hh
  rcases hex with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> clear h1 h2 <;> revert s1 s2 h lam t <;> decide

section Join
variable {K1 K2 L1 L2 A : Type} [AGrp K1] [AGrp K2] [AGrp L1] [AGrp L2] [AGrp A] [DecidableEq A] {q : Nat}

/-- `Φ_q(H') = Φ_q(H)` at either class of `q` mod 4. `s_i` are the symbols `[(D, α)_{𝔔_i} = -1]` for `H`, `c_i` those
at the conjugate primes (`conj`: `α σα = ξ'`), `(s₁', s₂')` those for `H'`, which has one prime conjugated (`hex`) -/
theorem phi_q_half (Q : QHyp K1 K2 L1 L2 A q)
    (idx2 : ∀ x y : A, ¬ Twice x → ¬ Twice y → Twice (AGrp.add x y)) (Hp : A)
    {s1 s2 c1 c2 s1' s2' h h' : Bool}
    (conj1 : c1 = xor s1 (Q.hs Q.ξ1)) (conj2 : c2 = xor s2 (Q.hs2 Q.ξ2))
    (hex : (s1' = c1 ∧ s2' = s2) ∨ (s1' = s1 ∧ s2' = c2))
    (hh : h = true ↔ ¬ Twice Hp) (hh' : h' = true ↔ ¬ Twice (AGrp.add Hp Q.T1)) :
    xor (xor s1' s2') (Q.lam && h') = xor (xor s1 s2) (Q.lam && h) := by
  have hex' : (s1' = xor s1 (Q.hs Q.ξ1) ∧ s2' = s2) ∨ (s1' = s1 ∧ s2' = xor s2 (Q.hs2 Q.ξ2)) := by
    rw [← conj1, ← conj2]; exact hex
  exact phi_q_same (sym_bool1 Q) (sym_bool2 Q) hex' (h_flip Q idx2 Hp hh hh')

end Join

/-! ## `κ` does not depend on the half -/

section Kappa
variable {K1 K2 L1 L2 A : Type} [AGrp K1] [AGrp K2] [AGrp L1] [AGrp L2] [AGrp A] [DecidableEq A] {q : Nat}

/-- `corollary4_257` for the half `H` and for `H' = H + T₁`: `κ` is the sum of the five terms with `(s₁, s₂, h)` and with
`(s₁', s₂', h')`. The hypotheses are those of `corollary4_257`, Lemma Q at `q` (`Q`, with `Q.lam = λ_q(ξ')`), `E(𝔽_q)`
cyclic (`idx2`), `Hp` a half of `P_E`, `tq` for `H`, and `hex`, `hh`, `hh'` for `H'` -/
theorem kappa_both_halves {n m2 md mq : Nat} {D : Data n m2 md mq} (HD : ThetaLaws.Ternary.Inert257.Hyp D)
    (hP : D.P2 = true) (c : Fin 4) (e : Bool) (ξ' : Vec n) (hG : D.G c e ξ' = true) (h0 : ξ' ≠ zero n)
    (hE : ξ' ≠ D.xiE) {U : List Pl} (hU : U.Nodup) {psi0 : Pl → Bool} {T inv N : Pl → Bool} {t : Bool}
    (H : ThetaLaws.Ternary.InertBaseSum.Hyp U isP isB psi0 Pl.d T inv N t)
    (h2 : Pl.two ∈ U) (hinf : Pl.inf ∈ U) (hq : Pl.q 0 ∈ U)
    (honly : ∀ v ∈ U, isQ v = true → v = Pl.q 0) (hn : ∀ v ∈ U, isP v = false)
    {κ l2 ainf : Bool} (hκ : κ = t) (t2 : Phi T inv Pl.two = l2) (tinf : Phi T inv Pl.inf = ainf)
    (Q : QHyp K1 K2 L1 L2 A q) (hlam : Q.lam = lamQ D ξ')
    (idx2 : ∀ x y : A, ¬ Twice x → ¬ Twice y → Twice (AGrp.add x y)) (Hp : A)
    {s1 s2 c1 c2 s1' s2' h h' : Bool}
    (tq : Phi T inv (Pl.q 0) = xor (xor s1 s2) (lamQ D ξ' && h))
    (conj1 : c1 = xor s1 (Q.hs Q.ξ1)) (conj2 : c2 = xor s2 (Q.hs2 Q.ξ2))
    (hex : (s1' = c1 ∧ s2' = s2) ∨ (s1' = s1 ∧ s2' = c2))
    (hh : h = true ↔ ¬ Twice Hp) (hh' : h' = true ↔ ¬ Twice (AGrp.add Hp Q.T1)) :
    κ = xor l2 (xor ainf (xor s1 (xor s2 h))) ∧ κ = xor l2 (xor ainf (xor s1' (xor s2' h'))) := by
  have hphi := phi_q_half Q idx2 Hp conj1 conj2 hex hh hh'
  rw [hlam] at hphi
  exact ⟨corollary4_257 HD hP c e ξ' hG h0 hE hU H h2 hinf hq honly hn hκ t2 tinf tq,
    corollary4_257 HD hP c e ξ' hG h0 hE hU H h2 hinf hq honly hn hκ t2 tinf (tq.trans hphi.symm)⟩

end Kappa

/-! ## Models and mutants -/

section Models

theorem nsm_one6 (k : Nat) : (nsm (1 : Fin 6) k).val = k % 6 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (1 + nsm (1 : Fin 6) k).val = (k + 1) % 6
    rw [Fin.val_add, ih]
    show (1 + k % 6) % 6 = (k + 1) % 6
    omega

theorem nsm_one8 (k : Nat) : (nsm (1 : Fin 8) k).val = k % 8 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (1 + nsm (1 : Fin 8) k).val = (k + 1) % 8
    rw [Fin.val_add, ih]
    show (1 + k % 8) % 8 = (k + 1) % 8
    omega

theorem cyc6 : ∀ x : Fin 6, ∃ n, nsm (1 : Fin 6) n = x :=
  fun x => ⟨x.val, Fin.ext (by rw [nsm_one6]; exact Nat.mod_eq_of_lt x.isLt)⟩

theorem cyc8 : ∀ x : Fin 8, ∃ n, nsm (1 : Fin 8) n = x :=
  fun x => ⟨x.val, Fin.ext (by rw [nsm_one8]; exact Nat.mod_eq_of_lt x.isLt)⟩

/-- `q = 5`: `E(𝔽₅) = ℤ/6`, `T₁ = 3`, the halves `1` and `4`; `[H ∉ 2E] = 1, 0`; one prime conjugated; `Φ_q = 0` for both
halves with `(s₁, s₂) = (1, 1)` and `(0, 1)` -/
theorem join_model5 :
    xor (xor false true) (modelQ5.lam && false) = xor (xor true true) (modelQ5.lam && true) :=
  phi_q_half modelQ5 (idx2_of_cyclic (1 : Fin 6) cyc6) (1 : Fin 6) (s1 := true) (s2 := true) (c1 := false)
    (c2 := false) (s1' := false) (s2' := true) (h := true) (h' := false) (by decide) (by decide)
    (Or.inl ⟨rfl, rfl⟩)
    ⟨fun _ => by rw [twice6]; decide, fun _ => rfl⟩
    ⟨fun h => absurd h (by decide), fun h => absurd ⟨2, by decide⟩ h⟩

/-- `q = 7`: `E(𝔽₇) = ℤ/8`, `T₁ = 4 ∈ 2E`; both halves have the same bit; the symbols are `+1` -/
theorem join_model7 :
    xor (xor true false) (modelQ7.lam && true) = xor (xor true false) (modelQ7.lam && true) :=
  phi_q_half modelQ7 (idx2_of_cyclic (1 : Fin 8) cyc8) (1 : Fin 8) (s1 := true) (s2 := false) (c1 := true)
    (c2 := false) (s1' := true) (s2' := false) (h := true) (h' := true) (by decide) (by decide)
    (Or.inl ⟨rfl, rfl⟩)
    ⟨fun _ => by rw [twice8]; decide, fun _ => rfl⟩
    ⟨fun _ => by
        show ¬ Twice (AGrp.add (1 : Fin 8) (4 : Fin 8))
        rw [twice8]; decide,
      fun _ => rfl⟩

/-- `κ` for both halves, on `Inert257.modelA` and the model of `cor_model`, with `q = 5` -/
theorem kappa_model5 : ssum U1 T1 = five true true true true true ∧ ssum U1 T1 = five true true false true false :=
  kappa_both_halves (D := modelA) modelA_hyp rfl 0 false xi2 xi2_ok.1 xi2_ok.2.1 xi2_ok.2.2
    (by decide) cor_hyp (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (l2 := true) (ainf := true) (by decide) (by decide) modelQ5 (by rw [lam_xi2]; rfl)
    (idx2_of_cyclic (1 : Fin 6) cyc6) (1 : Fin 6)
    (s1 := true) (s2 := true) (c1 := false) (c2 := false) (s1' := false) (s2' := true) (h := true) (h' := false)
    (by rw [lam_xi2]; decide) (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩)
    ⟨fun _ => by rw [twice6]; decide, fun _ => rfl⟩
    ⟨fun h => absurd h (by decide), fun h => absurd ⟨2, by decide⟩ h⟩

/-- the halves differ in `[H ∉ 2E]` (1 and 0) and in one prime, and `Φ_q` is the same -/
theorem halves_differ5 : (decide (¬ (1 : Fin 6).val % 2 = 0)) ≠ (decide (¬ (4 : Fin 6).val % 2 = 0)) := by decide

/-- no flip of `[H ∉ 2E]`: `Φ_q` changes -/
theorem mutant_noflip : xor (xor false true) (true && true) ≠ xor (xor true true) (true && true) := by decide

/-- no prime exchanged: `Φ_q` changes -/
theorem mutant_noexch : xor (xor true true) (true && false) ≠ xor (xor true true) (true && true) := by decide

/-- both primes exchanged: `Φ_q` changes -/
theorem mutant_both : xor (xor false false) (true && false) ≠ xor (xor true true) (true && true) := by decide

/-- at `q = 7` flipping the bit as at `q ≡ 1 (mod 4)` changes `Φ_q` -/
theorem mutant_flip7 : xor (xor true false) (true && false) ≠ xor (xor true false) (true && true) := by decide

theorem twiceFF : ∀ x : Fin 2 × Fin 2, Twice x ↔ x = (0, 0) := by
  rintro ⟨a, b⟩
  constructor
  · rintro ⟨⟨c, d⟩, h⟩
    revert a b c d; decide
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨(0, 0), rfl⟩

/-- `(ℤ/2)²` is not cyclic: `T = (1, 0)`, `H = (0, 1)`, and `H`, `H + T` are both non-squares -/
theorem mutant_idx2 : ¬ Twice ((1, 0) : Fin 2 × Fin 2) ∧ ¬ Twice ((0, 1) : Fin 2 × Fin 2) ∧
    ¬ Twice (AGrp.add ((0, 1) : Fin 2 × Fin 2) (1, 0)) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [twiceFF] <;> decide

end Models

end ThetaLaws.Ternary.InertBaseBoth

#print axioms ThetaLaws.Ternary.InertBaseBoth.idx2_of_cyclic
#print axioms ThetaLaws.Ternary.InertBaseBoth.half_flip
#print axioms ThetaLaws.Ternary.InertBaseBoth.h_flip
#print axioms ThetaLaws.Ternary.InertBaseBoth.phi_q_same
#print axioms ThetaLaws.Ternary.InertBaseBoth.phi_q_half
#print axioms ThetaLaws.Ternary.InertBaseBoth.kappa_both_halves
#print axioms ThetaLaws.Ternary.InertBaseBoth.join_model5
#print axioms ThetaLaws.Ternary.InertBaseBoth.join_model7
#print axioms ThetaLaws.Ternary.InertBaseBoth.kappa_model5
#print axioms ThetaLaws.Ternary.InertBaseBoth.mutant_noflip
#print axioms ThetaLaws.Ternary.InertBaseBoth.mutant_noexch
#print axioms ThetaLaws.Ternary.InertBaseBoth.mutant_both
#print axioms ThetaLaws.Ternary.InertBaseBoth.mutant_flip7
#print axioms ThetaLaws.Ternary.InertBaseBoth.mutant_idx2
