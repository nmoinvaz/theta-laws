import ThetaLaws.Ternary.InertBaseHalves

/-!
# Lemma Q of `inert-base.md` (Step 4)

`proofs/inert-base.md`, Lemma Q: for `q ∈ T` inert in `K` with `P_E ∈ 2E(𝔽_q)`, `D` of the family (`v_q(D) = 1`) and
`ξ' ∈ G_T`, `(D, ξ')_{𝔮₁} = (D, ξ')_{𝔮₂}`, and this is `-1` exactly where `λ_q(ξ') = 1` and `q ≡ 1 (mod 4)`.

Groups are the additive abelian groups `AGrp` of `InertBaseHalves.lean` (the group law is the multiplication of the
field), `Twice x` is "`x` is a square".

* Part (i). `four_dvd_cyc`: a map `σ` with `σ⁴ = id` and no fixed point of `σ` or `σ²` on a nodup list closed under
  it splits the list into orbits of four. `four_dvd_of_twice`: if `g + g = e ≠ 0` and `e + e = 0` then `4 ∣ #A`.
  `e_mem_two_iff`: for a finite abelian `A` with exactly one element `e` of order 2, `e ∈ 2A` exactly when `4 ∣ #A`
  (`InertBaseHalves.e_mem_two` is the other direction).
* Part (ii). `QHyp` holds the hypotheses of the page, with the field names of the proof:
  - `A = E(𝔽_q)` of order `q + 1` with one element `T₁` of order 2 (`LA_len`, `T1_only`, from `a_q = 0` and the Frobenius
    being a transposition on `E[2]`);
  - the descent class of `T₁`: units `fT = f'(θ₁) ∈ ℚ_q^×` and `bT = θ₁ - θ₂ ∈ ℚ_{q²}^×` with `fT = N bT`, and `desc`,
    "`T₁ ∈ 2E(𝔽_q)` exactly when the class `(f'(θ₁), θ₁ - θ₂)` is trivial in `𝔽_q^×/□ × 𝔽_{q²}^×/□`" (the 2-descent
    map is injective on `E(k)/2` and kills `2E(k)`);
  - the norm lemma `normlem`: a norm from `𝔽_{q²}^×` is a square exactly when its argument is;
  - the Hilbert symbol `hs = (D, ·)_q`, a character, with `hilb`: `(D, a)_q = (a/q)` for a unit `a`; `proj`: the symbol
    at `𝔮₂` is `(D, y)_{ℚ_{q²}} = (D, N y)_q`; `nm_emb`: `N x = x²` on `ℚ_q`;
  - `cls`: a class of `G_T` at `q` is 0 or the class of `T₁^{(D)} = (f'(θ₁), Dβ)`, where `lam = λ_q(ξ')`.
* `lemmaQ_T1`: `T₁ ∈ 2E(𝔽_q)` exactly when `q ≡ 3 (mod 4)`. `lemmaQ_sq`: `f'(θ₁)` is a square mod `q` exactly when
  `q ≡ 3 (mod 4)`. `lemmaQ_eq`: `(D, ξ')_{𝔮₁} = (D, ξ')_{𝔮₂}`. `lemmaQ_val`: equal to `-1` exactly where `lam = 1` and
  `q ≡ 1 (mod 4)`.

`modelQ5` (`q = 5`, `E(𝔽₅) = ℤ/6`, `𝔽₅^× = ℤ/4`, `𝔽₂₅^× = ℤ/24`) and `modelQ7` (`q = 7`, `ℤ/8`, `ℤ/6`, `ℤ/48`) meet
every hypothesis, with `lam = 1` and `lam = 0`; the symbol is `-1` at `q = 5` and `+1` at `q = 7`. The `mutant_*`
theorems break one hypothesis each (`(D, a)_q` flipped, the norm lemma, `N x = x` on `ℚ_q`, the order `q + 1`, the
uniqueness of `T₁`) and the conclusion fails. Not proved: the hypotheses themselves.
-/

namespace ThetaLaws.Ternary.InertBaseQ

open ThetaLaws.Ternary.InertBaseHalves
open AGrp

/-! ## Part (i): `e ∈ 2A` exactly when `4 ∣ #A` -/

theorem four_dvd_cyc {α : Type} [DecidableEq α] (σ : α → α) (h4 : ∀ x, σ (σ (σ (σ x))) = x)
    (hfree : ∀ x, σ x ≠ x ∧ σ (σ x) ≠ x) :
    ∀ (n : Nat) (F : List α), F.length ≤ n → F.Nodup → (∀ x ∈ F, σ x ∈ F) → 4 ∣ F.length := by
  intro n
  induction n with
  | zero =>
    intro F hlen _ _
    have : F = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst this; exact ⟨0, rfl⟩
  | succ n ih =>
    intro F hlen hnd hcl
    by_cases hemp : F = []
    · subst hemp; exact ⟨0, rfl⟩
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil F hemp
      obtain ⟨f1, f2⟩ := hfree x
      let O : List α := [x, σ x, σ (σ x), σ (σ (σ x))]
      have d01 : x ≠ σ x := fun h => f1 h.symm
      have d02 : x ≠ σ (σ x) := fun h => f2 h.symm
      have d03 : x ≠ σ (σ (σ x)) := fun h => f1 (by
        have := congrArg σ h
        rw [h4] at this
        exact this.symm)
      have d12 : σ x ≠ σ (σ x) := fun h => (hfree (σ x)).1 h.symm
      have d13 : σ x ≠ σ (σ (σ x)) := fun h => f2 (by
        have := congrArg (fun y => σ (σ (σ y))) h
        simp only at this
        rw [h4 x, h4 (σ (σ x))] at this
        exact this.symm)
      have d23 : σ (σ x) ≠ σ (σ (σ x)) := fun h => (hfree (σ (σ x))).1 h.symm
      have hOnd : O.Nodup := by
        simp only [O, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨⟨d01, d02, d03⟩, ⟨d12, d13⟩, d23, by simp⟩
      have hOσ : ∀ y ∈ O, σ y ∈ O := by
        intro y hy
        simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
        rcases hy with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · rw [h4]; exact Or.inl rfl
      have hOF : ∀ y ∈ O, y ∈ F := by
        intro y hy
        simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact hx
        · exact hcl _ hx
        · exact hcl _ (hcl _ hx)
        · exact hcl _ (hcl _ (hcl _ hx))
      let R : List α := F.filter fun y => !decide (y ∈ O)
      let S : List α := F.filter fun y => decide (y ∈ O)
      have hSO : S.Perm O := by
        rw [List.perm_ext_iff_of_nodup (List.Nodup.sublist (List.filter_sublist) hnd) hOnd]
        intro y
        simp only [S, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hOF y h, h⟩⟩
      have hperm : (S ++ R).Perm F := List.filter_append_perm (fun y => decide (y ∈ O)) F
      have hlen4 : F.length = 4 + R.length := by
        rw [← hperm.length_eq, List.length_append, hSO.length_eq]
        rfl
      have hRlt : R.length ≤ n := by omega
      have hRnd : R.Nodup := List.Nodup.sublist (List.filter_sublist) hnd
      have hRmem : ∀ y, y ∈ R ↔ y ∈ F ∧ y ∉ O := by
        intro y
        simp only [R, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      have hRcl : ∀ y ∈ R, σ y ∈ R := by
        intro y hy
        obtain ⟨hyF, hyO⟩ := (hRmem y).mp hy
        refine (hRmem _).mpr ⟨hcl y hyF, fun h => hyO ?_⟩
        have := hOσ _ (hOσ _ (hOσ _ h))
        rwa [h4] at this
      have := ih R hRlt hRnd hRcl
      rw [hlen4]
      exact Nat.dvd_add (Nat.dvd_refl 4) this

variable {A : Type} [AGrp A] [DecidableEq A]

/-- if `e ≠ 0` has order 2 and `e = g + g`, then `4 ∣ #A` -/
theorem four_dvd_of_twice (L : List A) (hnd : L.Nodup) (hall : ∀ x, x ∈ L) (e : A) (he0 : e ≠ zero)
    (hee : add e e = zero) (g : A) (hg : add g g = e) : 4 ∣ L.length := by
  have hσ2 : ∀ x : A, add (add x g) g = add x e := fun x => by rw [add_assoc, hg]
  have h4 : ∀ x : A, add (add (add (add x g) g) g) g = x := fun x => by
    rw [hσ2, hσ2, add_assoc, hee, add_zero]
  have hfree : ∀ x : A, add x g ≠ x ∧ add (add x g) g ≠ x := by
    intro x
    refine ⟨fun h => he0 ?_, fun h => he0 ?_⟩
    · have hg0 : g = zero := add_left_cancel (a := x) (by rw [add_zero]; exact h)
      rw [← hg, hg0, add_zero]
    · rw [hσ2] at h
      exact add_left_cancel (a := x) (by rw [add_zero]; exact h)
  exact four_dvd_cyc (fun x => add x g) h4 hfree L.length L (Nat.le_refl _) hnd (fun x _ => hall _)

/-- Lemma Q (i): `e ∈ 2A` exactly when `4 ∣ #A` -/
theorem e_mem_two_iff (L : List A) (hnd : L.Nodup) (hall : ∀ x, x ∈ L) (e : A) (he0 : e ≠ zero)
    (hee : add e e = zero) (h2 : ∀ x, add x x = zero → x = zero ∨ x = e) :
    Twice e ↔ 4 ∣ L.length :=
  ⟨fun ⟨g, hg⟩ => four_dvd_of_twice L hnd hall e he0 hee g hg, fun h4 => e_mem_two L hnd hall h4 e he0 hee h2⟩

/-! ## Part (ii): the symbol -/

/-- `x` and `x'` are equal up to a square -/
def SqEq {K : Type} [AGrp K] (x x' : K) : Prop := ∃ y, x = add x' (add y y)

structure QHyp (K1 K2 L1 L2 A : Type) [AGrp K1] [AGrp K2] [AGrp L1] [AGrp L2] [AGrp A] [DecidableEq A]
    (q : Nat) where
  LA : List A
  LA_nodup : LA.Nodup
  LA_all : ∀ x, x ∈ LA
  LA_len : LA.length = q + 1
  T1 : A
  T1_ne : T1 ≠ zero
  T1_two : add T1 T1 = zero
  T1_only : ∀ x : A, add x x = zero → x = zero ∨ x = T1
  q_odd : q % 2 = 1
  D : L1
  nm : L2 → L1
  nm_add : ∀ x y, nm (add x y) = add (nm x) (nm y)
  emb : L1 → L2
  nm_emb : ∀ x, nm (emb x) = add x x
  hs : L1 → Bool
  hs_add : ∀ x y, hs (add x y) = xor (hs x) (hs y)
  hs2 : L2 → Bool
  proj : ∀ y, hs2 y = hs (nm y)
  un1 : L1 → Prop
  un2 : L2 → Prop
  rd1 : L1 → K1
  rd2 : L2 → K2
  nK : K2 → K1
  rd_nm : ∀ y, un2 y → rd1 (nm y) = nK (rd2 y)
  normlem : ∀ x : K2, Twice (nK x) ↔ Twice x
  hilb : ∀ a, un1 a → (hs a = true ↔ ¬ Twice (rd1 a))
  fT : L1
  bT : L2
  fT_un : un1 fT
  bT_un : un2 bT
  fT_nm : fT = nm bT
  desc : Twice T1 ↔ Twice (rd1 fT) ∧ Twice (rd2 bT)
  ξ1 : L1
  ξ2 : L2
  lam : Bool
  cls : (lam = true ∧ SqEq ξ1 fT ∧ SqEq ξ2 (add (emb D) bT)) ∨ (lam = false ∧ SqEq ξ1 zero ∧ SqEq ξ2 zero)

namespace QHyp
variable {K1 K2 L1 L2 : Type} [AGrp K1] [AGrp K2] [AGrp L1] [AGrp L2] {q : Nat}

theorem hs_zero (H : QHyp K1 K2 L1 L2 A q) : H.hs zero = false := by
  have h := H.hs_add zero zero
  rw [zero_add] at h
  cases hz : H.hs zero <;> rw [hz] at h <;> simp at h

theorem hs_dbl (H : QHyp K1 K2 L1 L2 A q) (y : L1) : H.hs (add y y) = false := by
  rw [H.hs_add]; cases H.hs y <;> rfl

theorem hs_sqeq (H : QHyp K1 K2 L1 L2 A q) {x x' : L1} (h : SqEq x x') : H.hs x = H.hs x' := by
  obtain ⟨y, rfl⟩ := h
  rw [H.hs_add, H.hs_dbl]; cases H.hs x' <;> rfl

/-- the symbol at `𝔮₂` of the class of `T₁^{(D)}` is `(D, N(D β))_q = (D, D² f'(θ₁))_q = (D, f'(θ₁))_q` -/
theorem hs2_lam (H : QHyp K1 K2 L1 L2 A q) : H.hs2 (add (H.emb H.D) H.bT) = H.hs H.fT := by
  rw [H.proj, H.nm_add, H.nm_emb, H.hs_add, H.hs_dbl, H.fT_nm]
  cases H.hs (H.nm H.bT) <;> rfl

theorem hs2_sqeq (H : QHyp K1 K2 L1 L2 A q) {x x' : L2} (h : SqEq x x') : H.hs2 x = H.hs2 x' := by
  obtain ⟨y, rfl⟩ := h
  rw [H.proj, H.proj, H.nm_add, H.nm_add, H.hs_add, H.hs_add, H.hs_dbl]
  cases H.hs (H.nm x') <;> rfl

/-- `(D, ξ')_{𝔮₁} = (D, ξ')_{𝔮₂}` -/
theorem lemmaQ_eq (H : QHyp K1 K2 L1 L2 A q) : H.hs H.ξ1 = H.hs2 H.ξ2 := by
  rcases H.cls with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
  · rw [H.hs_sqeq h1, H.hs2_sqeq h2, H.hs2_lam]
  · rw [H.hs_sqeq h1, H.hs2_sqeq h2, H.hs_zero]
    have : H.hs2 zero = false := by
      have := H.hs2_sqeq (x := (zero : L2)) (x' := zero) ⟨zero, rfl⟩
      rw [H.proj]
      have h3 := H.hs_add (H.nm zero) (H.nm zero)
      rw [← H.nm_add, zero_add] at h3
      cases hz : H.hs (H.nm zero) <;> rw [hz] at h3 <;> simp at h3 <;> exact hz
    exact this.symm

/-- `T₁ ∈ 2E(𝔽_q)` exactly when `q ≡ 3 (mod 4)` -/
theorem lemmaQ_T1 (H : QHyp K1 K2 L1 L2 A q) : Twice H.T1 ↔ q % 4 = 3 := by
  have h := e_mem_two_iff H.LA H.LA_nodup H.LA_all H.T1 H.T1_ne H.T1_two H.T1_only
  rw [H.LA_len] at h
  have hq := H.q_odd
  rw [h]
  omega

/-- `f'(θ₁)` is a square mod `q` exactly when `q ≡ 3 (mod 4)` -/
theorem lemmaQ_sq (H : QHyp K1 K2 L1 L2 A q) : Twice (H.rd1 H.fT) ↔ q % 4 = 3 := by
  have h1 : H.rd1 H.fT = H.nK (H.rd2 H.bT) := by rw [H.fT_nm]; exact H.rd_nm _ H.bT_un
  have h2 : Twice (H.rd1 H.fT) ↔ Twice (H.rd2 H.bT) := by rw [h1]; exact H.normlem _
  rw [← H.lemmaQ_T1, H.desc]
  constructor
  · intro h; exact ⟨h, h2.mp h⟩
  · intro h; exact h.1

/-- Lemma Q: the symbol is `-1` exactly where `λ_q(ξ') = 1` and `q ≡ 1 (mod 4)` -/
theorem lemmaQ_val (H : QHyp K1 K2 L1 L2 A q) : H.hs H.ξ1 = true ↔ (H.lam = true ∧ q % 4 = 1) := by
  have hq := H.q_odd
  have hf : H.hs H.fT = true ↔ q % 4 = 1 := by
    rw [H.hilb _ H.fT_un, H.lemmaQ_sq]
    omega
  rcases H.cls with ⟨hl, h1, _⟩ | ⟨hl, h1, _⟩
  · rw [H.hs_sqeq h1, hf, hl]
    simp
  · rw [H.hs_sqeq h1, H.hs_zero, hl]
    simp

theorem lemmaQ_val2 (H : QHyp K1 K2 L1 L2 A q) : H.hs2 H.ξ2 = true ↔ (H.lam = true ∧ q % 4 = 1) := by
  rw [← H.lemmaQ_eq]; exact H.lemmaQ_val

end QHyp

/-! ## Models -/

section Models

instance instAGrpProd {α β : Type} [AGrp α] [AGrp β] : AGrp (α × β) where
  zero := (AGrp.zero, AGrp.zero)
  add a b := (AGrp.add a.1 b.1, AGrp.add a.2 b.2)
  neg a := (AGrp.neg a.1, AGrp.neg a.2)
  add_assoc a b c := Prod.ext (AGrp.add_assoc _ _ _) (AGrp.add_assoc _ _ _)
  add_comm a b := Prod.ext (AGrp.add_comm _ _) (AGrp.add_comm _ _)
  zero_add a := Prod.ext (AGrp.zero_add _) (AGrp.zero_add _)
  neg_add_cancel a := Prod.ext (AGrp.neg_add_cancel _) (AGrp.neg_add_cancel _)

instance instFin8 : AGrp (Fin 8) := ⟨0, (· + ·), (- ·), by decide, by decide, by decide, by decide⟩
instance instFin24 : AGrp (Fin 24) :=
  ⟨0, (· + ·), (- ·), by decide +kernel, by decide +kernel, by decide, by decide⟩
instance instFin48 : AGrp (Fin 48) :=
  ⟨0, (· + ·), (- ·), by decide +kernel, by decide +kernel, by decide, by decide⟩

theorem twice4 : ∀ k : Fin 4, Twice k ↔ k.val % 2 = 0 := by
  unfold Twice; decide
theorem twice6 : ∀ k : Fin 6, Twice k ↔ k.val % 2 = 0 := by
  unfold Twice; decide
theorem twice8 : ∀ k : Fin 8, Twice k ↔ k.val % 2 = 0 := by
  unfold Twice; decide
theorem twice24 : ∀ k : Fin 24, Twice k ↔ k.val % 2 = 0 := by
  unfold Twice; decide
theorem twice48 : ∀ k : Fin 48, Twice k ↔ k.val % 2 = 0 := by
  unfold Twice; decide

end Models

end ThetaLaws.Ternary.InertBaseQ
