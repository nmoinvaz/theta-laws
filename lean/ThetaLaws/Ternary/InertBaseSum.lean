/-!
# The base matrix from local data: Theorems 0 and 2, Corollary 4 and Theorem 1

`proofs/inert-base.md`. Everything is mod 2 (`Bool`, `^^` is the sum), and a finite set of places is a list `U`.
`ssum U f` is the sum of `f v` over `v ∈ U`. A place is `Pl`: `two`, `inf`, `q i` (a prime of `T`), `d`, `p i` (a prime
of `n`) or `o i` (any other).

* `theorem0`: if the local invariants `inv v` of a 2-cocycle add to 0 over `U` (reciprocity) and vanish outside `S ∪ {∞}`
  (the restriction is inflated from the unramified quotient, where `H² = 0`), they add to 0 over `S ∪ {∞}`; `a_d_formula`:
  with `S ∪ {∞} = B ∪ {d}`, `a_d` is the sum of the `a_v` over `B`.
* `theorem2`: from reciprocity `Σ inv_v M_v = 0`, the PS formula `t = Σ T_v`, `T_v = inv_v M_v` where `ψ_v = 0` (and
  `ψ_d = 0`), `T_p = 0` and `inv_p M_p = N_p` at `p ∣ n`, and both 0 outside `S'`, `t = Σ_{p ∣ n} N_p + Σ_{v ∈ B} Φ_v`,
  `Φ_v = T_v + inv_v M_v`, `B = {2, ∞} ∪ T`, over any finite `U`. `theorem2_places` splits `B` into the terms at 2, at
  `∞` and at the primes of `T`.
* `corollary4`: at `k = 1` (one prime `q`, `n = 1`), from the terms of Theorem 3 and `κ = t`,
  `κ = ℓ₂ + a_∞ + s₁ + s₂ + h`, with `s₁, s₂` the two Hilbert symbols at `q` and `h = [H ∉ 2E(𝔽_q)]`;
  `λ_q(ξ') = 1` is a hypothesis; `Inert257Join.lean` proves it from (257).
* `theorem1`: for classes `(x₁, x₂)` and `(¬x₁, x₂)` at 2, equal classes at every `q`, and the identity of Step 1 of
  `inert-262.md`, the affine coefficient `b₁` is `Φ₂(c₀, c)`; `theorem1_B2`: with `Φ₂(1, ·) = ℓ₂ + ε`, `ℓ₂` and `ε`
  homomorphisms and `ε(5) = 0`, `b₁ = ℓ₂(-1) + ε₋₁`.
* `model`, `cor_hyp`: every hypothesis of `theorem2` holds, with nonzero values at each kind of place (`model_hyp`; each of the
  four terms of the conclusion is 1), and those of `corollary4` with all five terms 1 (`cor_model`). The `mutant_*`
  theorems drop one hypothesis (`noRecip`, `noPS`, `noTp`, `noNp`, `noOut`, `noPsi`, `bothPB`, `noQ`), one term of the
  conclusion, one term of `five`, or change `theorem1` (the shift by 5, `Φq(y, y) ≠ 0`, `ε` dropped), and each fails on its model.

The group-theory remark of Corollary 4 is in `InertBaseHalves.lean`. Not proved: the hypotheses themselves (Poonen–Stoll's
formula, reciprocity for `H²(ℚ, μ₂)`, Steps 3 to 5 of the page).
-/

namespace ThetaLaws.Ternary.InertBaseSum

inductive Pl
  | two | inf | q (i : Nat) | d | p (i : Nat) | o (i : Nat)
  deriving DecidableEq

def ssum {ι : Type} : List ι → (ι → Bool) → Bool
  | [], _ => false
  | v :: U, f => xor (f v) (ssum U f)

section Sums
variable {ι : Type}

@[simp] theorem ssum_nil (f : ι → Bool) : ssum [] f = false := rfl

@[simp] theorem ssum_cons (v : ι) (U : List ι) (f : ι → Bool) : ssum (v :: U) f = xor (f v) (ssum U f) := rfl

theorem ssum_congr {U : List ι} {f g : ι → Bool} (h : ∀ v ∈ U, f v = g v) : ssum U f = ssum U g := by
  induction U with
  | nil => rfl
  | cons v U ih =>
    rw [ssum_cons, ssum_cons, h v (List.mem_cons_self), ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]

theorem ssum_xor (U : List ι) (f g : ι → Bool) :
    ssum U (fun v => xor (f v) (g v)) = xor (ssum U f) (ssum U g) := by
  induction U with
  | nil => rfl
  | cons v U ih =>
    rw [ssum_cons, ssum_cons, ssum_cons, ih]
    cases f v <;> cases g v <;> cases ssum U f <;> cases ssum U g <;> rfl

theorem ssum_false (U : List ι) : ssum U (fun _ => false) = false := by
  induction U with
  | nil => rfl
  | cons v U ih => rw [ssum_cons, ih]; rfl

/-- a sum over a nodup list of an indicator of one place is the value there -/
theorem ssum_point [DecidableEq ι] (U : List ι) (hU : U.Nodup) (a : ι) (ha : a ∈ U) (f : ι → Bool) :
    ssum U (fun v => decide (v = a) && f v) = f a := by
  induction U with
  | nil => exact absurd ha (by simp)
  | cons w U ih =>
    have hw : w ∉ U := (List.nodup_cons.mp hU).1
    have hU' : U.Nodup := (List.nodup_cons.mp hU).2
    rw [ssum_cons]
    by_cases h : w = a
    · subst h
      have : ssum U (fun v => decide (v = w) && f v) = false := by
        rw [← ssum_false U]
        apply ssum_congr
        intro v hv
        have : v ≠ w := fun e => hw (e ▸ hv)
        simp [this]
      rw [this]; simp
    · have ha' : a ∈ U := by
        rcases List.mem_cons.mp ha with e | e
        · exact absurd e.symm h
        · exact e
      rw [ih hU' ha']
      simp [h]

theorem ssum_append (A B : List ι) (f : ι → Bool) : ssum (A ++ B) f = xor (ssum A f) (ssum B f) := by
  induction A with
  | nil => simp
  | cons v A ih =>
    rw [List.cons_append, ssum_cons, ssum_cons, ih]
    cases f v <;> cases ssum A f <;> cases ssum B f <;> rfl

/-- the sum is the parity of the number of places where `f` is true -/
theorem ssum_eq_parity (U : List ι) (f : ι → Bool) : ssum U f = decide ((U.filter f).length % 2 = 1) := by
  induction U with
  | nil => rfl
  | cons v U ih =>
    have key : ∀ n : Nat, xor true (decide (n % 2 = 1)) = decide ((n + 1) % 2 = 1) := by
      intro n
      by_cases h : n % 2 = 1
      · have : (n + 1) % 2 ≠ 1 := by omega
        simp [h, this]
      · have : (n + 1) % 2 = 1 := by omega
        simp [h, this]
    rw [ssum_cons, ih]
    cases hf : f v
    · simp [hf]
    · simp only [List.filter_cons, hf, ite_true, List.length_cons]
      exact key _

end Sums

/-! ## Theorem 0 -/

section Theorem0
variable {ι : Type}

/-- the sum of the local invariants over `S ∪ {∞}` is 0, given reciprocity over `U` and that the invariants vanish
outside `S ∪ {∞}` -/
theorem theorem0 (U : List ι) (inS : ι → Bool) (inv : ι → Bool) (recip : ssum U inv = false)
    (unram : ∀ v ∈ U, inS v = false → inv v = false) : ssum U (fun v => inS v && inv v) = false := by
  rw [← recip]
  apply ssum_congr
  intro v hv
  cases h : inS v
  · simp [unram v hv h]
  · simp

/-- `a_d` is the sum of the other `a_v`: `S ∪ {∞} = B ∪ {d}` with `d ∉ B` -/
theorem a_d_formula [DecidableEq ι] (U : List ι) (hU : U.Nodup) (isB inv : ι → Bool) (d : ι) (hd : d ∈ U)
    (hdB : isB d = false) (recip : ssum U inv = false)
    (unram : ∀ v ∈ U, isB v = false → v ≠ d → inv v = false) :
    inv d = ssum U (fun v => isB v && inv v) := by
  have h : ssum U (fun v => (isB v || decide (v = d)) && inv v) = false :=
    theorem0 U (fun v => isB v || decide (v = d)) inv recip (by
      intro v hv hS
      apply unram v hv
      · cases hb : isB v
        · rfl
        · simp [hb] at hS
      · intro e; simp [e] at hS)
  have h2 : ssum U (fun v => (isB v || decide (v = d)) && inv v) =
      xor (ssum U (fun v => isB v && inv v)) (ssum U (fun v => decide (v = d) && inv v)) := by
    rw [← ssum_xor]
    apply ssum_congr
    intro v hv
    by_cases e : v = d
    · subst e; simp [hdB]
    · cases hb : isB v <;> simp [e]
  rw [h2, ssum_point U hU d hd] at h
  cases a : inv d <;> cases b : ssum U (fun v => isB v && inv v) <;> simp_all

end Theorem0

/-! ## Theorem 2 -/

section Theorem2
variable {ι : Type} [DecidableEq ι]

/-- the hypotheses of Theorem 2 over the finite set of places `U`: `isP v` is `p ∣ n`, `isB v` is `v ∈ {2, ∞} ∪ T`,
`psi0 v` is `ψ_v = 0`, `d` is the prime `d`, `T v = T_v(D)`, `inv v = inv_v M_v`, `N v = N_p` -/
structure Hyp (U : List ι) (isP isB psi0 : ι → Bool) (d : ι) (T inv N : ι → Bool) (t : Bool) : Prop where
  recip : ssum U inv = false
  ps : t = ssum U T
  disj : ∀ v ∈ U, isP v = true → isB v = true → False
  psi_d : psi0 d = true
  hpsi : ∀ v ∈ U, psi0 v = true → T v = inv v
  hp : ∀ v ∈ U, isP v = true → T v = false ∧ inv v = N v
  hout : ∀ v ∈ U, isB v = false → isP v = false → v ≠ d → T v = false ∧ inv v = false

def Phi (T inv : ι → Bool) (v : ι) : Bool := xor (T v) (inv v)

/-- `t(D) = Σ_{p ∣ n} N_p + Σ_{v ∈ B} Φ_v`, over `U` -/
theorem theorem2 {U : List ι} {isP isB psi0 : ι → Bool} {d : ι} {T inv N : ι → Bool} {t : Bool}
    (H : Hyp U isP isB psi0 d T inv N t) :
    t = xor (ssum U (fun v => isP v && N v)) (ssum U (fun v => isB v && Phi T inv v)) := by
  have step : ∀ v ∈ U, T v = xor (xor (isP v && N v) (isB v && Phi T inv v)) (inv v) := by
    intro v hv
    unfold Phi
    cases hP : isP v
    · cases hB : isB v
      · by_cases e : v = d
        · subst e
          rw [H.hpsi v hv H.psi_d]; simp
        · obtain ⟨h1, h2⟩ := H.hout v hv hB hP e
          simp [h1, h2]
      · simp
    · cases hB : isB v
      · obtain ⟨h1, h2⟩ := H.hp v hv hP
        simp [h1, h2]
      · exact (H.disj v hv hP hB).elim
  rw [H.ps, ssum_congr step, ssum_xor, ssum_xor, H.recip]
  simp

/-- the places `{2, ∞} ∪ T`, `n`'s primes and the rest, by the shape of `Pl` -/
def isP : Pl → Bool
  | .p _ => true
  | _ => false

def isB : Pl → Bool
  | .two => true
  | .inf => true
  | .q _ => true
  | _ => false

def isTwo : Pl → Bool
  | .two => true
  | _ => false

def isInf : Pl → Bool
  | .inf => true
  | _ => false

def isQ : Pl → Bool
  | .q _ => true
  | _ => false

theorem isB_split (v : Pl) (f : Pl → Bool) :
    (isB v && f v) = xor (isTwo v && f v) (xor (isInf v && f v) (isQ v && f v)) := by
  cases v <;> simp [isB, isTwo, isInf, isQ]

/-- Theorem 2 with the terms at 2, at `∞` and at the primes of `T` apart -/
theorem theorem2_places {U : List Pl} {psi0 : Pl → Bool} {T inv N : Pl → Bool} {t : Bool}
    (H : Hyp U isP isB psi0 Pl.d T inv N t) :
    t = xor (ssum U (fun v => isP v && N v))
      (xor (ssum U (fun v => isTwo v && Phi T inv v))
        (xor (ssum U (fun v => isInf v && Phi T inv v)) (ssum U (fun v => isQ v && Phi T inv v)))) := by
  have h : ssum U (fun v => isB v && Phi T inv v) =
      xor (ssum U (fun v => isTwo v && Phi T inv v))
        (xor (ssum U (fun v => isInf v && Phi T inv v)) (ssum U (fun v => isQ v && Phi T inv v))) := by
    rw [← ssum_xor, ← ssum_xor]
    exact ssum_congr (fun v _ => isB_split v _)
  rw [theorem2 H, h]

end Theorem2

/-! ## Corollary 4 at `k = 1` -/

section Corollary4

theorem isTwo_eq (v : Pl) : isTwo v = decide (v = Pl.two) := by cases v <;> simp [isTwo]

theorem isInf_eq (v : Pl) : isInf v = decide (v = Pl.inf) := by cases v <;> simp [isInf]

/-- `κ(q)` is the sum of its five terms, from the terms of Theorem 3: `Φ_2 = ℓ₂`, `Φ_∞ = a_∞`,
`Φ_q = (s₁ + s₂) + λ h` with `s₁, s₂` the two symbols `[(D, α)_{𝔔ᵢ} = -1]` and `h = [H ∉ 2E(𝔽_q)]`, and `λ = λ_q(ξ') = 1`;
one prime `q`, `n = 1` (no place `p`), `κ = t(D₀)` -/
theorem corollary4 {U : List Pl} (hU : U.Nodup) {psi0 : Pl → Bool} {T inv N : Pl → Bool} {t : Bool}
    (H : Hyp U isP isB psi0 Pl.d T inv N t)
    (h2 : Pl.two ∈ U) (hinf : Pl.inf ∈ U) (hq : Pl.q 0 ∈ U)
    (honly : ∀ v ∈ U, isQ v = true → v = Pl.q 0) (hn : ∀ v ∈ U, isP v = false)
    {κ l2 ainf s1 s2 h lam : Bool} (hκ : κ = t)
    (t2 : Phi T inv Pl.two = l2) (tinf : Phi T inv Pl.inf = ainf)
    (tq : Phi T inv (Pl.q 0) = xor (xor s1 s2) (lam && h)) (hlam : lam = true) :
    κ = xor l2 (xor ainf (xor s1 (xor s2 h))) := by
  have e := theorem2_places H
  have hN : ssum U (fun v => isP v && N v) = false := by
    rw [← ssum_false U]
    exact ssum_congr (fun v hv => by simp [hn v hv])
  have hT : ssum U (fun v => isTwo v && Phi T inv v) = Phi T inv Pl.two := by
    rw [← ssum_point U hU Pl.two h2 (Phi T inv)]
    exact ssum_congr (fun v _ => by rw [isTwo_eq])
  have hI : ssum U (fun v => isInf v && Phi T inv v) = Phi T inv Pl.inf := by
    rw [← ssum_point U hU Pl.inf hinf (Phi T inv)]
    exact ssum_congr (fun v _ => by rw [isInf_eq])
  have hQ : ssum U (fun v => isQ v && Phi T inv v) = Phi T inv (Pl.q 0) := by
    rw [← ssum_point U hU (Pl.q 0) hq (Phi T inv)]
    apply ssum_congr
    intro v hv
    by_cases e : v = Pl.q 0
    · subst e; simp [isQ]
    · have : isQ v = false := by
        cases hh : isQ v
        · rfl
        · exact absurd (honly v hv hh) e
      simp [this, e]
  rw [hκ, e, hN, hT, hI, hQ, t2, tinf, tq, hlam]
  cases l2 <;> cases ainf <;> cases s1 <;> cases s2 <;> cases h <;> rfl

end Corollary4

/-! ## Theorem 1 -/

section Theorem1

/-- a class at 2: `(x₁, x₂)`, `x₁` for `-1` and `x₂` for `5` -/
abbrev Cls2 := Bool × Bool

def negone (c : Cls2) : Cls2 := (!c.1, c.2)

def cadd (a b : Cls2) : Cls2 := (xor a.1 b.1, xor a.2 b.2)

/-- from `t(D) + t(D₀) = Σ_{p ∣ D'} N_p + Φ`, `D' ~ n n₀` with `n, n₀` coprime, and `M = t + Σ_{p ∣ n} N_p`:
`M(D) + M(D₀) = Φ` -/
theorem step1_of_t {tD tD0 nn nn0 nD' phi mD mD0 : Bool} (hcop : nD' = xor nn nn0)
    (ht : xor tD tD0 = xor nD' phi) (hD : mD = xor tD nn) (hD0 : mD0 = xor tD0 nn0) :
    xor mD mD0 = phi := by
  subst hD hD0 hcop
  revert tD tD0 nn nn0 phi
  decide

/-- `b₁ = Φ₂(c₀, c)`: `M` is affine in the classes (`M(x₁, x₂, y) = A + b₁ x₁ + b₂ x₂ + L(y)`) and
`M(c, y) + M(c', y') = Φ₂(c, c') + Φq(y, y')` with `Φq(y, y) = 0` (equal classes at every `q`) -/
theorem theorem1 {Q : Type} (M : Cls2 → Q → Bool) (A b1 b2 : Bool) (L : Q → Bool)
    (affine : ∀ x1 x2 y, M (x1, x2) y = xor (xor A (xor (b1 && x1) (b2 && x2))) (L y))
    (Phi2 : Cls2 → Cls2 → Bool) (Phiq : Q → Q → Bool) (hq : ∀ y, Phiq y y = false)
    (step1 : ∀ c c' y y', xor (M c y) (M c' y') = xor (Phi2 c c') (Phiq y y')) (c : Cls2) (y : Q) :
    b1 = Phi2 c (negone c) := by
  have h := step1 c (negone c) y y
  rw [hq] at h
  obtain ⟨x1, x2⟩ := c
  simp only [negone] at h ⊢
  rw [affine, affine] at h
  revert h
  cases x1 <;> cases x2 <;> cases b1 <;> cases b2 <;> cases A <;> cases L y <;> cases Phi2 (_, _) (_, _) <;> simp

/-- type B2: `Φ₂` is a cocycle (`Φ₂(c₀, c₂) = Φ₂(c₀, c₁) + Φ₂(c₁, c₂)`, `Φ₂(c, c) = 0`) and `Φ₂(1, c) = ℓ₂(c) + ε(c)`
with `ℓ₂`, `ε` homomorphisms: `Φ₂(c₀, -c₀) = ℓ₂(-1) + ε₋₁` -/
theorem theorem1_B2 (Phi2 : Cls2 → Cls2 → Bool) (l eps : Cls2 → Bool)
    (cocycle : ∀ c0 c1 c2, Phi2 c0 c2 = xor (Phi2 c0 c1) (Phi2 c1 c2))
    (hl : ∀ a b, l (cadd a b) = xor (l a) (l b)) (he : ∀ a b, eps (cadd a b) = xor (eps a) (eps b))
    (hphi : ∀ c, Phi2 (false, false) c = xor (l c) (eps c)) (c : Cls2) :
    Phi2 c (negone c) = xor (l (true, false)) (eps (true, false)) := by
  have h1 := cocycle (false, false) c (negone c)
  have h2 := hphi c
  have h3 := hphi (negone c)
  have hs : cadd c (negone c) = (true, false) := by
    obtain ⟨a, b⟩ := c; cases a <;> cases b <;> rfl
  have h4 := hl c (negone c)
  have h5 := he c (negone c)
  rw [hs] at h4 h5
  rw [h4, h5]
  rw [h2, h3] at h1
  revert h1
  cases Phi2 c (negone c) <;> cases l c <;> cases l (negone c) <;> cases eps c <;> cases eps (negone c) <;> simp

end Theorem1

/-! ## A model, and the mutants -/

section Model

/-- a data set at the places of `Pl`, with each hypothesis of `Hyp` as a decidable proposition -/
structure Dat where
  U : List Pl
  isP : Pl → Bool
  isB : Pl → Bool
  psi0 : Pl → Bool
  T : Pl → Bool
  inv : Pl → Bool
  N : Pl → Bool
  t : Bool

namespace Dat

abbrev recip (D : Dat) : Prop := ssum D.U D.inv = false
abbrev ps (D : Dat) : Prop := D.t = ssum D.U D.T
abbrev disj (D : Dat) : Prop := ∀ v ∈ D.U, D.isP v = true → D.isB v = true → False
abbrev psiD (D : Dat) : Prop := D.psi0 Pl.d = true
abbrev hpsi (D : Dat) : Prop := ∀ v ∈ D.U, D.psi0 v = true → D.T v = D.inv v
abbrev hp (D : Dat) : Prop := ∀ v ∈ D.U, D.isP v = true → D.T v = false ∧ D.inv v = D.N v
abbrev hout (D : Dat) : Prop :=
  ∀ v ∈ D.U, D.isB v = false → D.isP v = false → v ≠ Pl.d → D.T v = false ∧ D.inv v = false

/-- the conclusion of Theorem 2 -/
abbrev concl (D : Dat) : Prop :=
  D.t = xor (ssum D.U fun v => D.isP v && D.N v) (ssum D.U fun v => D.isB v && Phi D.T D.inv v)

/-- the four terms of the conclusion: `Σ N_p`, `Φ_2`, `Φ_∞`, `Σ_q Φ_q` -/
def terms (D : Dat) : Bool × Bool × Bool × Bool :=
  (ssum D.U fun v => D.isP v && D.N v, ssum D.U fun v => isTwo v && Phi D.T D.inv v,
    ssum D.U fun v => isInf v && Phi D.T D.inv v, ssum D.U fun v => isQ v && Phi D.T D.inv v)

theorem hyp (D : Dat) (h1 : D.recip) (h2 : D.ps) (h3 : D.disj) (h4 : D.psiD) (h5 : D.hpsi) (h6 : D.hp)
    (h7 : D.hout) : Hyp D.U D.isP D.isB D.psi0 Pl.d D.T D.inv D.N D.t :=
  ⟨h1, h2, h3, h4, h5, h6, h7⟩

end Dat

def U0 : List Pl := [.two, .inf, .q 0, .d, .p 0, .o 0]

def T0 : Pl → Bool
  | .two => true
  | .d => true
  | _ => false

def inv0 : Pl → Bool
  | .inf => true
  | .q _ => true
  | .d => true
  | .p _ => true
  | _ => false

def N0 : Pl → Bool
  | .p _ => true
  | _ => false

def psi0' : Pl → Bool
  | .d => true
  | _ => false

/-- `T_2 = 1, inv_2 = 0`; `T_∞ = 0, inv_∞ = 1`; `T_q = 0, inv_q = 1`; `T_d = inv_d = 1`; `T_p = 0, inv_p = N_p = 1`.
Reciprocity holds, `t = Σ T = 0`, and each of the four terms of the conclusion is 1 -/
def model : Dat := ⟨U0, isP, isB, psi0', T0, inv0, N0, ssum U0 T0⟩

theorem model_recip : model.recip := by decide
theorem model_ps : model.ps := rfl
theorem model_disj : model.disj := by decide
theorem model_psiD : model.psiD := by decide
theorem model_hpsi : model.hpsi := by decide
theorem model_hp : model.hp := by decide
theorem model_hout : model.hout := by decide

/-- **the hypotheses hold together** -/
theorem model_hyp : Hyp U0 isP isB psi0' Pl.d T0 inv0 N0 (ssum U0 T0) :=
  Dat.hyp model model_recip model_ps model_disj model_psiD model_hpsi model_hp model_hout

theorem model_concl : model.concl := theorem2 model_hyp

theorem model_terms : model.terms = (true, true, true, true) := by decide

theorem model_t : model.t = false := by decide

/-- dropping any one term of the conclusion fails on `model`, where `t = 0` and every term is 1 -/
theorem mutant_drop_N : model.t ≠ xor model.terms.2.1 (xor model.terms.2.2.1 model.terms.2.2.2) := by decide
theorem mutant_drop_two : model.t ≠ xor model.terms.1 (xor model.terms.2.2.1 model.terms.2.2.2) := by decide
theorem mutant_drop_inf : model.t ≠ xor model.terms.1 (xor model.terms.2.1 model.terms.2.2.2) := by decide
theorem mutant_drop_q : model.t ≠ xor model.terms.1 (xor model.terms.2.1 model.terms.2.2.1) := by decide

/-- no reciprocity: `inv_q = 0`. The other hypotheses hold and the conclusion fails -/
def noRecip : Dat := { model with inv := fun v => if v = Pl.q 0 then false else inv0 v }

theorem mutant_recip : noRecip.ps ∧ noRecip.disj ∧ noRecip.psiD ∧ noRecip.hpsi ∧ noRecip.hp ∧ noRecip.hout ∧
    ¬ noRecip.recip ∧ ¬ noRecip.concl := by decide

/-- no PS formula: `t = 1` -/
def noPS : Dat := { model with t := true }

theorem mutant_ps : noPS.recip ∧ noPS.disj ∧ noPS.psiD ∧ noPS.hpsi ∧ noPS.hp ∧ noPS.hout ∧
    ¬ noPS.ps ∧ ¬ noPS.concl := by decide

/-- `T_p ≠ 0` at the prime `p` -/
def noTp : Dat := { model with T := fun v => if v = Pl.p 0 then true else T0 v, t := !model.t }

theorem mutant_Tp : noTp.recip ∧ noTp.ps ∧ noTp.disj ∧ noTp.psiD ∧ noTp.hpsi ∧ noTp.hout ∧
    ¬ noTp.hp ∧ ¬ noTp.concl := by decide

/-- `inv_p M_p ≠ N_p`: `N_p = 0` -/
def noNp : Dat := { model with N := fun _ => false }

theorem mutant_Np : noNp.recip ∧ noNp.ps ∧ noNp.disj ∧ noNp.psiD ∧ noNp.hpsi ∧ noNp.hout ∧
    ¬ noNp.hp ∧ ¬ noNp.concl := by decide

/-- a term outside `S'`: `T = 1` at the other place -/
def noOut : Dat := { model with T := fun v => if v = Pl.o 0 then true else T0 v, t := !model.t }

theorem mutant_out : noOut.recip ∧ noOut.ps ∧ noOut.disj ∧ noOut.psiD ∧ noOut.hpsi ∧ noOut.hp ∧
    ¬ noOut.hout ∧ ¬ noOut.concl := by decide

/-- `T_d ≠ inv_d` although `ψ_d = 0` -/
def noPsi : Dat := { model with T := fun v => if v = Pl.d then false else T0 v, t := !model.t }

theorem mutant_psi : noPsi.recip ∧ noPsi.ps ∧ noPsi.disj ∧ noPsi.psiD ∧ noPsi.hp ∧ noPsi.hout ∧
    ¬ noPsi.hpsi ∧ ¬ noPsi.concl := by decide

/-- `p ∣ n` also in `B` -/
def bothPB : Dat := { model with isB := fun v => isB v || decide (v = Pl.p 0) }

theorem mutant_disj : bothPB.recip ∧ bothPB.ps ∧ bothPB.psiD ∧ bothPB.hpsi ∧ bothPB.hp ∧ bothPB.hout ∧
    ¬ bothPB.disj ∧ ¬ bothPB.concl := by decide

/-- the place `q` left out of `B`: the hypothesis outside `S'` fails and so does the conclusion -/
def noQ : Dat := { model with isB := fun v => isTwo v || isInf v }

theorem mutant_noQ : noQ.recip ∧ noQ.ps ∧ noQ.disj ∧ noQ.psiD ∧ noQ.hpsi ∧ noQ.hp ∧ ¬ noQ.hout ∧ ¬ noQ.concl := by
  decide

end Model

/-! ## Corollary 4 on a model, and its mutants -/

section Cor4Model

/-- all five terms are 1 and `κ = t = 1` -/
def U1 : List Pl := [.two, .inf, .q 0, .d]

def T1 : Pl → Bool
  | .two => true
  | _ => false

def inv1 : Pl → Bool
  | .inf => true
  | .q _ => true
  | _ => false

def psi1 : Pl → Bool
  | .d => true
  | _ => false

/-- the five terms in the order of the page -/
def five (l2 ainf s1 s2 h : Bool) : Bool := xor l2 (xor ainf (xor s1 (xor s2 h)))

theorem cor_hyp : Hyp U1 isP isB psi1 Pl.d T1 inv1 (fun _ => false) (ssum U1 T1) where
  recip := by decide
  ps := rfl
  disj := by decide
  psi_d := by decide
  hpsi := by decide
  hp := by decide
  hout := by decide

theorem cor_model : (ssum U1 T1) = five true true true true true :=
  corollary4 (by decide) cor_hyp (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (l2 := true) (ainf := true) (s1 := true) (s2 := true) (h := true) (lam := true)
    (by decide) (by decide) (by decide) rfl

/-- each of the five terms dropped gives the wrong value on that model -/
theorem mutant_cor_two : ssum U1 T1 ≠ five false true true true true := by decide
theorem mutant_cor_inf : ssum U1 T1 ≠ five true false true true true := by decide
theorem mutant_cor_s1 : ssum U1 T1 ≠ five true true false true true := by decide
theorem mutant_cor_s2 : ssum U1 T1 ≠ five true true true false true := by decide
theorem mutant_cor_h : ssum U1 T1 ≠ five true true true true false := by decide

end Cor4Model

/-! ## Theorem 1 on models, and its mutants -/

section Theorem1Model

/-- `M = x₁`, so `b₁ = 1`, with `Φ₂(c, c') = x₁ + x₁'` and no term at `q` -/
def M1 : Cls2 → Unit → Bool := fun c _ => c.1

def Phi2a : Cls2 → Cls2 → Bool := fun c c' => xor c.1 c'.1

theorem model_theorem1 : ∀ a b : Bool, true = Phi2a (a, b) (negone (a, b)) := by decide

/-- `theorem1` applies to `M1`, with `A = b₂ = 0`, `b₁ = 1` -/
theorem model_theorem1' (c : Cls2) : true = Phi2a c (negone c) :=
  theorem1 M1 false true false (fun _ => false) (fun x1 x2 y => by cases x1 <;> cases x2 <;> rfl) Phi2a
    (fun _ _ => false) (fun _ => rfl) (fun c c' y y' => by simp [M1, Phi2a]) c ()

/-- the shift by 5 (flip `x₂`) in place of `-1` gives `Φ₂ = 0 ≠ b₁` -/
theorem mutant_five : ∀ a b : Bool, Phi2a (a, b) (a, !b) ≠ true := by decide

/-- `Φq(y, y) = 1` at a place with equal classes: `Φ₂' = Φ₂ + 1` satisfies the identity and `b₁ ≠ Φ₂'(c, -c)` -/
theorem mutant_Phiq : ∀ a b : Bool, xor (M1 (a, b) ()) (M1 (negone (a, b)) ()) =
    xor (xor (Phi2a (a, b) (negone (a, b))) true) true ∧ true ≠ xor (Phi2a (a, b) (negone (a, b))) true := by
  decide

/-- type B2 with `ℓ₂ = 0` and `ε(c) = x₁`: `Φ₂(c, -c) = ε₋₁ = 1`, not `ℓ₂(-1) = 0` -/
theorem mutant_eps : ∀ a b : Bool, xor (Phi2a (a, b) (negone (a, b))) false ≠ false := by decide

end Theorem1Model

/-! ## Theorem 0 on a model -/

/-- `a_d = a_2 + a_q + a_∞` on a model, and not without reciprocity -/
theorem a_d_model : inv1 Pl.d = ssum U1 (fun v => isB v && inv1 v) := by decide

def inv1' : Pl → Bool
  | .inf => true
  | _ => false

/-- without reciprocity `a_d` is not the sum of the others -/
theorem mutant_a_d : ssum U1 inv1' ≠ false ∧ inv1' Pl.d ≠ ssum U1 (fun v => isB v && inv1' v) := by decide

end ThetaLaws.Ternary.InertBaseSum

#print axioms ThetaLaws.Ternary.InertBaseSum.theorem0
#print axioms ThetaLaws.Ternary.InertBaseSum.a_d_formula
#print axioms ThetaLaws.Ternary.InertBaseSum.theorem2
#print axioms ThetaLaws.Ternary.InertBaseSum.theorem2_places
#print axioms ThetaLaws.Ternary.InertBaseSum.corollary4
#print axioms ThetaLaws.Ternary.InertBaseSum.theorem1
#print axioms ThetaLaws.Ternary.InertBaseSum.theorem1_B2
#print axioms ThetaLaws.Ternary.InertBaseSum.step1_of_t
#print axioms ThetaLaws.Ternary.InertBaseSum.model_hyp
#print axioms ThetaLaws.Ternary.InertBaseSum.model_concl
#print axioms ThetaLaws.Ternary.InertBaseSum.cor_model
#print axioms ThetaLaws.Ternary.InertBaseSum.a_d_model
#print axioms ThetaLaws.Ternary.InertBaseSum.mutant_recip
#print axioms ThetaLaws.Ternary.InertBaseSum.mutant_noQ
