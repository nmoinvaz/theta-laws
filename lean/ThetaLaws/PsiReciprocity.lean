import ThetaLaws.PsiClasses
import ThetaLaws.Ternary.InertBaseSum

/-!
# Law (232), Steps 1, 2 and 4 of `psi-reciprocity.md`

Everything mod 2: a Hilbert symbol or a Legendre symbol is a `Bool` (`true` is `-1`) and `xor` is the product. `ssum U f`
is the product of `f v` over the places `v ∈ U` (from `Ternary/InertBaseSum.lean`).

**Step 1.** `Loc` is the data of the places of `K`: the Hilbert symbols `hs v x y`, valuations `val`, the residue symbols
`res v x = (x / v)`, the odd places `odd`, and the list `two` of the places over 2. `LocHyp` states what Step 1 uses: the
symbols are symmetric, the product formula over every nodup list that holds all the places where the symbol is `-1`
(`K` has no real place), at an odd place `(x, y)_v = (x / v)` for `x` a unit and `y` a uniformizer, and `(x, y)_v = 1` for two
units. `Pair` is the setting: `(α) = 𝔭`, `(β) = 𝔮`, `(s) = (√-d)` as the places `P, Q, Dp`, all odd and distinct, and `α, β` squares
mod `√-d`.

* `two_ind`: for `x, y` of valuation 1 at odd `A ≠ B` and 0 elsewhere, `∏_{v ∣ 2} (x, y)_v = (x / B)(y / A)`.
* `step1`: with `H(α, β) = ∏_{v ∣ 2} (α, β)_v`, `S(x) = ∏_{v ∣ 2} (√-d, x)_v` and `(Nα, Nβ)_{ℚ₂} = χ(α) χ(β)`,
  (232), `(α/𝔮)(β/𝔭) = (-1)^{(p-1)(q-1)/4} (√-d/𝔭)^{χ(β)} (√-d/𝔮)^{χ(α)}`, holds exactly when
  `H(α, β) = (Nα, Nβ)_{ℚ₂} S(α)^{χ(β)} S(β)^{χ(α)}`, that is `Dform = 0`.

**Step 2.** On the 2-adic units `U` (`mul`), `BiF` is bimultiplicativity. `D2` is the ratio of the two sides, from the
symbols `hs2` at the places over 2, the symbol `nh` of `ℚ₂` on norms, the character `S2 = (√-d, ·)` and the character `chiU`.
`D2_bi`: `D2` is bimultiplicative. `D2_sq_left`, `D2_sq_right`: it depends only on the classes mod squares, as
`x y = t²` gives the same value at `x` and `y`. `Link` ties the global symbols at the places over 2 to those of `U`, and `dform_eq`
gives `Dform α β = D2 (ι α) (ι β)`.

**Step 4 and the conclusion.** `psi232`: if the classes `reps` cover the units of `U` (`cover`) and each pair of classes
holds a pair of generators with (232) (`chk`, the script), then (232) holds at every pair `(α, β)` of the setting.
`psi232_of_triv` has the symbols trivial on `Sq` as a hypothesis in place of squares of `U`; `psi232_d7` and `psi232_inert` take
`U = ℤ × ℤ` with the 16 classes of `v7Reps` and `U = W` with the 8 classes of `reps` of `PsiClasses.lean`, whose covering
theorems close `cover`.

**Models and mutants.** `Model` is a place set `Fin 4`, valuation vectors `Bool⁴`, with the odd symbols
`(x_v ∧ res_v y) ⊕ (y_v ∧ res_v x) ⊕ (x_v ∧ y_v ∧ m_v)` and the symbol at the even place a form `B` built so that the product
formula holds; `modelRich` has `χ ≠ 0` and `S(α) = 1`, `modelPlain` has trivial 2-adic part and every hypothesis of
`psi232`. The `mutant_*` theorems: no product formula, units with symbol `-1`, `α` not a square mod `√-d`, `D2` not
bimultiplicative, and the classes not covered.

Not proved: Hilbert's reciprocity law, the local values, the bimultiplicativity of the symbols and the check of
`psi_reciprocity.py` (the hypotheses `LocHyp`, `Hyp2`, `Link`, `chk`).
-/

namespace ThetaLaws.PsiReciprocity

open ThetaLaws.Ternary.InertBaseSum (ssum ssum_cons ssum_nil ssum_xor ssum_congr ssum_false)

/-! ## Sums over lists -/

section Sums
variable {ι : Type}

theorem ssum_append (A B : List ι) (f : ι → Bool) : ssum (A ++ B) f = xor (ssum A f) (ssum B f) := by
  induction A with
  | nil => simp
  | cons v A ih =>
    rw [List.cons_append, ssum_cons, ssum_cons, ih]
    cases f v <;> cases ssum A f <;> cases ssum B f <;> rfl

/-- the sum over a nodup list is the parity of the number of places where `f` is true -/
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

/-- two nodup lists that both hold every place where `f` is true have the same sum -/
theorem ssum_cover {U V : List ι} {f : ι → Bool} (hU : U.Nodup) (hV : V.Nodup)
    (hUc : ∀ v, f v = true → v ∈ U) (hVc : ∀ v, f v = true → v ∈ V) : ssum U f = ssum V f := by
  rw [ssum_eq_parity, ssum_eq_parity]
  have h : (U.filter f).Perm (V.filter f) := by
    rw [List.perm_ext_iff_of_nodup (List.Nodup.sublist List.filter_sublist hU)
      (List.Nodup.sublist List.filter_sublist hV)]
    intro a
    simp only [List.mem_filter]
    constructor
    · intro ⟨_, ha⟩; exact ⟨hVc a ha, ha⟩
    · intro ⟨_, ha⟩; exact ⟨hUc a ha, ha⟩
  rw [h.length_eq]

end Sums

/-! ## Step 1 -/

section Step1
variable {Pl X : Type} [DecidableEq Pl]

/-- the places of `K`: Hilbert symbols, valuations, residue symbols, the odd places, the places over 2 -/
structure Loc (Pl X : Type) where
  hs : Pl → X → X → Bool
  val : Pl → X → Int
  res : Pl → X → Bool
  odd : Pl → Bool
  two : List Pl

structure LocHyp (L : Loc Pl X) : Prop where
  symm : ∀ v x y, L.hs v x y = L.hs v y x
  two_nodup : L.two.Nodup
  two_iff : ∀ v, v ∈ L.two ↔ L.odd v = false
  unit_unif : ∀ v x y, L.odd v = true → L.val v x = 0 → L.val v y = 1 → L.hs v x y = L.res v x
  units : ∀ v x y, L.odd v = true → L.val v x = 0 → L.val v y = 0 → L.hs v x y = false
  product : ∀ x y (U : List Pl), U.Nodup → (∀ v, L.hs v x y = true → v ∈ U) → ssum U (fun v => L.hs v x y) = false

/-- `∏_{v ∣ 2} (x, y)_v` -/
def Loc.H (L : Loc Pl X) (x y : X) : Bool := ssum L.two (fun v => L.hs v x y)

theorem two_ind {L : Loc Pl X} (hL : LocHyp L) (x y : X) (A B : Pl)
    (vx : ∀ v, L.val v x = if v = A then 1 else 0) (vy : ∀ v, L.val v y = if v = B then 1 else 0)
    (oA : L.odd A = true) (oB : L.odd B = true) (hAB : A ≠ B) :
    L.H x y = xor (L.res B x) (L.res A y) := by
  have nA : A ∉ L.two := fun h => by have := (hL.two_iff A).mp h; rw [oA] at this; cases this
  have nB : B ∉ L.two := fun h => by have := (hL.two_iff B).mp h; rw [oB] at this; cases this
  have hnd : (L.two ++ [A, B]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hL.two_nodup, by simp [hAB], ?_⟩
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> intro h <;> subst h <;> contradiction
  have hcov : ∀ v, L.hs v x y = true → v ∈ L.two ++ [A, B] := by
    intro v hv
    by_cases h2 : v ∈ L.two
    · exact List.mem_append_left _ h2
    · have hodd : L.odd v = true := by
        cases ho : L.odd v
        · exact absurd ((hL.two_iff v).mpr ho) h2
        · rfl
      by_cases hA : v = A
      · subst hA; simp
      · by_cases hB : v = B
        · subst hB; simp
        · have := hL.units v x y hodd (by rw [vx v]; simp [hA]) (by rw [vy v]; simp [hB])
          rw [this] at hv; cases hv
  have hp := hL.product x y _ hnd hcov
  rw [ssum_append, ssum_cons, ssum_cons, ssum_nil] at hp
  have hA : L.hs A x y = L.res A y := by
    rw [hL.symm]
    exact hL.unit_unif A y x oA (by rw [vy A]; simp [hAB]) (by rw [vx A]; simp)
  have hB : L.hs B x y = L.res B x :=
    hL.unit_unif B x y oB (by rw [vx B]; simp [hAB.symm]) (by rw [vy B]; simp)
  rw [hA, hB] at hp
  unfold Loc.H
  revert hp
  cases ssum L.two (fun v => L.hs v x y) <;> cases L.res A y <;> cases L.res B x <;> simp

/-- the setting of Step 1: `(α) = 𝔭`, `(β) = 𝔮`, `(s) = (√-d)`, `α` and `β` squares mod `√-d` -/
structure Pair (L : Loc Pl X) (α β : X) (P Q : Pl) (s : X) (Dp : Pl) : Prop where
  vα : ∀ v, L.val v α = if v = P then 1 else 0
  vβ : ∀ v, L.val v β = if v = Q then 1 else 0
  vs : ∀ v, L.val v s = if v = Dp then 1 else 0
  oddP : L.odd P = true
  oddQ : L.odd Q = true
  oddD : L.odd Dp = true
  PQ : P ≠ Q
  PD : P ≠ Dp
  QD : Q ≠ Dp
  sqα : L.res Dp α = false
  sqβ : L.res Dp β = false

/-- (232) in bits: `chi x` is `[N x ≡ 3 mod 4]`, the exponent `(N x - 1)/2` mod 2 -/
def Eq232 (L : Loc Pl X) (chi : X → Bool) (s α β : X) (P Q : Pl) : Prop :=
  xor (L.res Q α) (L.res P β) = xor (xor (chi α && chi β) (L.res P s && chi β)) (L.res Q s && chi α)

instance (L : Loc Pl X) (chi : X → Bool) (s α β : X) (P Q : Pl) : Decidable (Eq232 L chi s α β P Q) := by
  unfold Eq232; infer_instance

/-- the difference of the two sides of `H(α, β) = (Nα, Nβ)_{ℚ₂} S(α)^{χ(β)} S(β)^{χ(α)}` -/
def Dform (L : Loc Pl X) (n2 : X → X → Bool) (chi : X → Bool) (s α β : X) : Bool :=
  xor (xor (L.H α β) (n2 α β)) (xor (L.H s α && chi β) (L.H s β && chi α))

/-- **Step 1**: (232) is the identity at 2, `Dform = 0` -/
theorem step1 {L : Loc Pl X} (hL : LocHyp L) {α β s : X} {P Q Dp : Pl} (hP : Pair L α β P Q s Dp)
    (n2 : X → X → Bool) (chi : X → Bool) (hn2 : n2 α β = (chi α && chi β)) :
    Eq232 L chi s α β P Q ↔ Dform L n2 chi s α β = false := by
  have h1 : L.H α β = xor (L.res Q α) (L.res P β) :=
    two_ind hL α β P Q hP.vα hP.vβ hP.oddP hP.oddQ hP.PQ
  have h2 : L.H s α = L.res P s := by
    have := two_ind hL s α Dp P hP.vs hP.vα hP.oddD hP.oddP hP.PD.symm
    rw [this, hP.sqα]; simp
  have h3 : L.H s β = L.res Q s := by
    have := two_ind hL s β Dp Q hP.vs hP.vβ hP.oddD hP.oddQ hP.QD.symm
    rw [this, hP.sqβ]; simp
  unfold Eq232 Dform
  rw [h1, h2, h3, hn2]
  cases L.res Q α <;> cases L.res P β <;> cases L.res P s <;> cases L.res Q s <;> cases chi α <;> cases chi β <;>
    simp

end Step1

/-! ## Step 2 -/

section Step2
variable {Pl U : Type}

/-- bimultiplicative -/
def BiF (mul : U → U → U) (f : U → U → Bool) : Prop :=
  (∀ x y z, f (mul x y) z = xor (f x z) (f y z)) ∧ (∀ x y z, f z (mul x y) = xor (f z x) (f z y))

def Chr (mul : U → U → U) (c : U → Bool) : Prop := ∀ x y, c (mul x y) = xor (c x) (c y)

theorem BiF.xor {mul : U → U → U} {f g : U → U → Bool} (hf : BiF mul f) (hg : BiF mul g) :
    BiF mul (fun x y => Bool.xor (f x y) (g x y)) := by
  refine ⟨fun x y z => ?_, fun x y z => ?_⟩
  · simp only [hf.1, hg.1]
    cases f x z <;> cases f y z <;> cases g x z <;> cases g y z <;> rfl
  · simp only [hf.2, hg.2]
    cases f z x <;> cases f z y <;> cases g z x <;> cases g z y <;> rfl

theorem BiF.and {mul : U → U → U} {c d : U → Bool} (hc : Chr mul c) (hd : Chr mul d) :
    BiF mul (fun x y => c x && d y) := by
  refine ⟨fun x y z => ?_, fun x y z => ?_⟩
  · simp only [hc x y]
    cases c x <;> cases c y <;> cases d z <;> rfl
  · simp only [hd x y]
    cases c z <;> cases d x <;> cases d y <;> rfl

theorem BiF.sum {mul : U → U → U} (two : List Pl) {f : Pl → U → U → Bool} (hf : ∀ v, BiF mul (f v)) :
    BiF mul (fun x y => ssum two (fun v => f v x y)) := by
  refine ⟨fun x y z => ?_, fun x y z => ?_⟩
  · show ssum two (fun v => f v (mul x y) z) = _
    rw [ssum_congr (fun v _ => (hf v).1 x y z), ssum_xor]
  · show ssum two (fun v => f v z (mul x y)) = _
    rw [ssum_congr (fun v _ => (hf v).2 x y z), ssum_xor]

theorem BiF.swap {mul : U → U → U} {f : U → U → Bool} (hf : BiF mul f) : BiF mul (fun x y => f y x) :=
  ⟨hf.2, hf.1⟩

theorem BiF.chr_right {mul : U → U → U} {f : U → U → Bool} (hf : BiF mul f) (s : U) : Chr mul (fun x => f s x) :=
  fun x y => hf.2 x y s

theorem BiF.sq_left {mul : U → U → U} {f : U → U → Bool} (hf : BiF mul f) {x y t : U}
    (h : mul x y = mul t t) (z : U) : f x z = f y z := by
  have := hf.1 x y z
  rw [h, hf.1 t t z] at this
  revert this
  cases f t z <;> cases f x z <;> cases f y z <;> simp

theorem BiF.sq_right {mul : U → U → U} {f : U → U → Bool} (hf : BiF mul f) {x y t : U}
    (h : mul x y = mul t t) (z : U) : f z x = f z y :=
  hf.swap.sq_left h z

/-- the 2-adic data: `hs2 v` the symbols at the places `two` over 2 on the units `U`, `nh` the symbol of `ℚ₂` on norms,
`chiU` the character `χ`, `sU` the class of `√-d` -/
structure Loc2 (Pl U : Type) where
  hs2 : Pl → U → U → Bool
  nh : U → U → Bool
  chiU : U → Bool
  sU : U
  two : List Pl

def Loc2.S2 (M : Loc2 Pl U) (u : U) : Bool := ssum M.two (fun v => M.hs2 v M.sU u)

/-- the ratio of the two sides of (232) on the classes -/
def Loc2.D2 (M : Loc2 Pl U) (u w : U) : Bool :=
  xor (xor (ssum M.two (fun v => M.hs2 v u w)) (M.nh u w)) (xor (M.S2 u && M.chiU w) (M.S2 w && M.chiU u))

structure Hyp2 (mul : U → U → U) (M : Loc2 Pl U) : Prop where
  bi_hs : ∀ v, BiF mul (M.hs2 v)
  bi_nh : BiF mul M.nh
  ch_chi : Chr mul M.chiU

theorem S2_chr {mul : U → U → U} {M : Loc2 Pl U} (h : Hyp2 mul M) : Chr mul M.S2 := by
  intro x y
  unfold Loc2.S2
  rw [ssum_congr (fun v _ => (h.bi_hs v).2 x y M.sU), ssum_xor]

/-- **`D2` is bimultiplicative** -/
theorem D2_bi {mul : U → U → U} {M : Loc2 Pl U} (h : Hyp2 mul M) : BiF mul M.D2 := by
  unfold Loc2.D2
  have h1 := BiF.sum (mul := mul) M.two h.bi_hs
  have h2 := BiF.xor h1 h.bi_nh
  have h3 := BiF.and (S2_chr h) h.ch_chi
  have h4 := (BiF.and (S2_chr h) h.ch_chi).swap
  exact BiF.xor h2 (BiF.xor h3 h4)

/-- **`D2` depends on the classes mod squares** -/
theorem D2_sq_left {mul : U → U → U} {M : Loc2 Pl U} (h : Hyp2 mul M) {x y t : U} (e : mul x y = mul t t) (z : U) :
    M.D2 x z = M.D2 y z := (D2_bi h).sq_left e z

theorem D2_sq_right {mul : U → U → U} {M : Loc2 Pl U} (h : Hyp2 mul M) {x y t : U} (e : mul x y = mul t t) (z : U) :
    M.D2 z x = M.D2 z y := (D2_bi h).sq_right e z

end Step2

/-! ## Step 4 and the conclusion -/

section Final
variable {Pl X U : Type} [DecidableEq Pl]

/-- the global symbols at the places over 2 are those of `U`, via `ι : X → U` -/
structure Link (L : Loc Pl X) (M : Loc2 Pl U) (ι : X → U) (n2 : X → X → Bool) (chi : X → Bool) (s : X) : Prop where
  hs_even : ∀ v x y, L.odd v = false → L.hs v x y = M.hs2 v (ι x) (ι y)
  two_eq : L.two = M.two
  n2_eq : ∀ x y, n2 x y = M.nh (ι x) (ι y)
  chi_eq : ∀ x, chi x = M.chiU (ι x)
  s_eq : ι s = M.sU

omit [DecidableEq Pl] in
theorem dform_eq {L : Loc Pl X} {M : Loc2 Pl U} {ι : X → U} {n2 : X → X → Bool} {chi : X → Bool} {s : X}
    (hL : LocHyp L) (lk : Link L M ι n2 chi s) (α β : X) :
    Dform L n2 chi s α β = M.D2 (ι α) (ι β) := by
  have hH : ∀ x y, L.H x y = ssum M.two (fun v => M.hs2 v (ι x) (ι y)) := by
    intro x y
    unfold Loc.H
    rw [lk.two_eq]
    apply ssum_congr
    intro v hv
    exact lk.hs_even v x y ((hL.two_iff v).mp (lk.two_eq ▸ hv))
  have hS : ∀ x, L.H s x = M.S2 (ι x) := by
    intro x
    rw [hH, lk.s_eq]; rfl
  unfold Dform Loc2.D2
  rw [hH, hS, hS, lk.n2_eq, lk.chi_eq, lk.chi_eq]

/-- **(232) at every pair of the setting**, given the classes of `V` and the script's check:
`Sq` is "`x y` is a square of `U`"; the symbols are trivial on it (`sq_triv`); `reps` hold a class of every unit
(`cover`); each pair of classes holds a pair of generators of the setting at which (232) holds (`chk`) -/
theorem psi232_of_triv {L : Loc Pl X} {M : Loc2 Pl U} {ι : X → U} {n2 : X → X → Bool}
    {chi : X → Bool} {s : X} {Dp : Pl} (hL : LocHyp L) (lk : Link L M ι n2 chi s)
    (hn2 : ∀ α β P Q, Pair L α β P Q s Dp → n2 α β = (chi α && chi β))
    (Sq : U → U → Prop) (sq_triv : ∀ x y z, Sq x y → M.D2 x z = M.D2 y z ∧ M.D2 z x = M.D2 z y)
    (isU : U → Prop) (reps : List U) (cover : ∀ u, isU u → ∃ r ∈ reps, Sq u r)
    (chk : ∀ r ∈ reps, ∀ r' ∈ reps, ∃ α' β' P' Q', Pair L α' β' P' Q' s Dp ∧ Sq (ι α') r ∧ Sq (ι β') r' ∧
      Eq232 L chi s α' β' P' Q') :
    ∀ α β P Q, Pair L α β P Q s Dp → isU (ι α) → isU (ι β) → Eq232 L chi s α β P Q := by
  intro α β P Q hP hα hβ
  obtain ⟨r, hr, hαr⟩ := cover _ hα
  obtain ⟨r', hr', hβr'⟩ := cover _ hβ
  obtain ⟨α', β', P', Q', hP', hα', hβ', hE'⟩ := chk r hr r' hr'
  have hD' : Dform L n2 chi s α' β' = false :=
    (step1 hL hP' n2 chi (hn2 α' β' P' Q' hP')).mp hE'
  rw [dform_eq hL lk] at hD'
  have e1 : M.D2 (ι α) (ι β) = M.D2 r r' := by
    rw [(sq_triv _ _ (ι β) hαr).1, (sq_triv _ _ r hβr').2]
  have e2 : M.D2 (ι α') (ι β') = M.D2 r r' := by
    rw [(sq_triv _ _ (ι β') hα').1, (sq_triv _ _ r hβ').2]
  have : Dform L n2 chi s α β = false := by
    rw [dform_eq hL lk, e1, ← e2, hD']
  exact (step1 hL hP n2 chi (hn2 α β P Q hP)).mpr this

/-- the same with `Sq x y` meaning `x y = t²` in `U`, so that the triviality of `D2` on it is proved from `Hyp2` -/
theorem psi232 {L : Loc Pl X} {M : Loc2 Pl U} {mul : U → U → U} {ι : X → U} {n2 : X → X → Bool}
    {chi : X → Bool} {s : X} {Dp : Pl} (hL : LocHyp L) (h2 : Hyp2 mul M) (lk : Link L M ι n2 chi s)
    (hn2 : ∀ α β P Q, Pair L α β P Q s Dp → n2 α β = (chi α && chi β))
    (Sq : U → U → Prop) (sq_dep : ∀ x y, Sq x y → ∃ t, mul x y = mul t t)
    (isU : U → Prop) (reps : List U) (cover : ∀ u, isU u → ∃ r ∈ reps, Sq u r)
    (chk : ∀ r ∈ reps, ∀ r' ∈ reps, ∃ α' β' P' Q', Pair L α' β' P' Q' s Dp ∧ Sq (ι α') r ∧ Sq (ι β') r' ∧
      Eq232 L chi s α' β' P' Q') :
    ∀ α β P Q, Pair L α β P Q s Dp → isU (ι α) → isU (ι β) → Eq232 L chi s α β P Q :=
  psi232_of_triv hL lk hn2 Sq
    (fun x y z hxy => by
      obtain ⟨t, ht⟩ := sq_dep x y hxy
      exact ⟨D2_sq_left h2 ht z, D2_sq_right h2 ht z⟩)
    isU reps cover chk

end Final

/-! ## The classes of `PsiClasses.lean` -/

section Classes
open ThetaLaws.PsiClasses

/-- `d = 7`: `U = ℤ × ℤ` (the two embeddings of `K_2 = ℚ₂ × ℚ₂`), `x y` a square in both -/
def SqD7 (u r : Int × Int) : Prop := IsSq (u.1 * r.1) ∧ IsSq (u.2 * r.2)

def IsUD7 (u : Int × Int) : Prop := u.1 % 2 = 1 ∧ u.2 % 2 = 1

theorem cover_d7 : ∀ u, IsUD7 u → ∃ r ∈ v7Reps, SqD7 u r := by
  intro u hu
  obtain ⟨p, hp, h1, h2⟩ := v7Reps_cover u.1 u.2 hu.1 hu.2
  exact ⟨p, hp, h1, h2⟩

theorem cover_inert : ∀ u : W, UnitW u → ∃ r ∈ PsiClasses.reps, IsSq (u * r) := fun u hu => reps_cover u hu

variable {Pl X : Type} [DecidableEq Pl]

/-- (232) at every pair of the setting, at `d = 7`, with `V` the 16 classes of `v7Reps` -/
theorem psi232_d7 {L : Loc Pl X} {M : Loc2 Pl (Int × Int)} {ι : X → Int × Int} {n2 : X → X → Bool}
    {chi : X → Bool} {s : X} {Dp : Pl} (hL : LocHyp L) (lk : Link L M ι n2 chi s)
    (hn2 : ∀ α β P Q, Pair L α β P Q s Dp → n2 α β = (chi α && chi β))
    (sq_triv : ∀ x y z, SqD7 x y → M.D2 x z = M.D2 y z ∧ M.D2 z x = M.D2 z y)
    (chk : ∀ r ∈ v7Reps, ∀ r' ∈ v7Reps, ∃ α' β' P' Q', Pair L α' β' P' Q' s Dp ∧ SqD7 (ι α') r ∧
      SqD7 (ι β') r' ∧ Eq232 L chi s α' β' P' Q') :
    ∀ α β P Q, Pair L α β P Q s Dp → IsUD7 (ι α) → IsUD7 (ι β) → Eq232 L chi s α β P Q :=
  psi232_of_triv hL lk hn2 SqD7 sq_triv IsUD7 v7Reps cover_d7 chk

/-- (232) at every pair of the setting where 2 is inert, with `V` the 8 classes of `reps` in `ℤ₂[ω]` -/
theorem psi232_inert {L : Loc Pl X} {M : Loc2 Pl W} {ι : X → W} {n2 : X → X → Bool}
    {chi : X → Bool} {s : X} {Dp : Pl} (hL : LocHyp L) (lk : Link L M ι n2 chi s)
    (hn2 : ∀ α β P Q, Pair L α β P Q s Dp → n2 α β = (chi α && chi β))
    (sq_triv : ∀ x y z, IsSq (x * y) → M.D2 x z = M.D2 y z ∧ M.D2 z x = M.D2 z y)
    (chk : ∀ r ∈ PsiClasses.reps, ∀ r' ∈ PsiClasses.reps, ∃ α' β' P' Q', Pair L α' β' P' Q' s Dp ∧
      IsSq (ι α' * r) ∧ IsSq (ι β' * r') ∧ Eq232 L chi s α' β' P' Q') :
    ∀ α β P Q, Pair L α β P Q s Dp → UnitW (ι α) → UnitW (ι β) → Eq232 L chi s α β P Q :=
  psi232_of_triv hL lk hn2 (fun x y => IsSq (x * y)) sq_triv UnitW PsiClasses.reps cover_inert chk

end Classes

/-! ## Models of the hypotheses, and mutants -/

section Model

/-- valuation vectors at the four places `0` (over 2), `1 = 𝔭`, `2 = 𝔮`, `3 = (√-d)` -/
abbrev X4 := Bool × Bool × Bool × Bool

def X4.get : Fin 4 → X4 → Bool
  | 0, x => x.1
  | 1, x => x.2.1
  | 2, x => x.2.2.1
  | 3, x => x.2.2.2

theorem all4 {P : X4 → Prop} (h : ∀ a b c d : Bool, P (a, b, c, d)) : ∀ x, P x := fun ⟨a, b, c, d⟩ => h a b c d

/-- `(z / v) = ⊕_w M v w ∧ z_w` -/
def resM (M : Fin 4 → Fin 4 → Bool) (v : Fin 4) (z : X4) : Bool :=
  xor (xor (M v 0 && z.get 0) (M v 1 && z.get 1)) (xor (M v 2 && z.get 2) (M v 3 && z.get 3))

/-- the symbol at an odd place `v`: `(x_v ∧ res_v y) ⊕ (y_v ∧ res_v x) ⊕ (x_v ∧ y_v ∧ m_v)`; at the place over 2, a form `B` -/
def hsM (M : Fin 4 → Fin 4 → Bool) (m : Fin 4 → Bool) (B : X4 → X4 → Bool) (v : Fin 4) (x y : X4) : Bool :=
  if v = 0 then B x y
  else xor (xor (x.get v && resM M v y) (y.get v && resM M v x)) (x.get v && y.get v && m v)

def locM (M : Fin 4 → Fin 4 → Bool) (m : Fin 4 → Bool) (B : X4 → X4 → Bool) : Loc (Fin 4) X4 where
  hs := hsM M m B
  val v x := if x.get v then 1 else 0
  res := resM M
  odd v := decide (v ≠ 0)
  two := [0]

theorem locM_hyp {M : Fin 4 → Fin 4 → Bool} {m : Fin 4 → Bool} {B : X4 → X4 → Bool}
    (hB : ∀ x y, B x y = B y x) (hprod : ∀ x y, ssum [0, 1, 2, 3] (fun v => hsM M m B v x y) = false) :
    LocHyp (locM M m B) where
  symm := by
    intro v x y
    show hsM M m B v x y = hsM M m B v y x
    unfold hsM
    by_cases h : v = 0
    · simp [h, hB x y]
    · simp only [h, ite_false]
      cases x.get v <;> cases y.get v <;> cases resM M v x <;> cases resM M v y <;> cases m v <;> rfl
  two_nodup := by
    show ([0] : List (Fin 4)).Nodup
    decide
  two_iff := by
    show ∀ v : Fin 4, v ∈ ([0] : List (Fin 4)) ↔ decide (v ≠ 0) = false
    decide
  unit_unif := by
    intro v x y ho hx hy
    have hv : v ≠ 0 := by simpa [locM] using ho
    have hx' : x.get v = false := by
      revert hx; show (if x.get v = true then (1 : Int) else 0) = 0 → _
      cases x.get v <;> simp
    have hy' : y.get v = true := by
      revert hy; show (if y.get v = true then (1 : Int) else 0) = 1 → _
      cases y.get v <;> simp
    show hsM M m B v x y = resM M v x
    unfold hsM
    simp [hv, hx', hy']
  units := by
    intro v x y ho hx hy
    have hv : v ≠ 0 := by simpa [locM] using ho
    have hx' : x.get v = false := by
      revert hx; show (if x.get v = true then (1 : Int) else 0) = 0 → _
      cases x.get v <;> simp
    have hy' : y.get v = false := by
      revert hy; show (if y.get v = true then (1 : Int) else 0) = 0 → _
      cases y.get v <;> simp
    show hsM M m B v x y = false
    unfold hsM
    simp [hv, hx', hy']
  product := by
    intro x y U hU hc
    have : ssum U (fun v => hsM M m B v x y) = ssum [0, 1, 2, 3] (fun v => hsM M m B v x y) :=
      ssum_cover hU (by decide) hc (fun v _ => (by decide : ∀ w : Fin 4, w ∈ [0, 1, 2, 3]) v)
    exact this.trans (hprod x y)

def M0 : Fin 4 → Fin 4 → Bool := fun v w => decide (v = 1 ∧ w = 3)
def m0 : Fin 4 → Bool := fun v => decide (v ≠ 0)
def B0 : X4 → X4 → Bool := fun x y =>
  xor (xor (xor (x.get 1 && y.get 3) (x.get 3 && y.get 1)) (xor (x.get 1 && y.get 1) (x.get 2 && y.get 2)))
    (x.get 3 && y.get 3)

def richL : Loc (Fin 4) X4 := locM M0 m0 B0

def chiM (m : Fin 4 → Bool) (x : X4) : Bool :=
  xor (xor (x.get 0 && m 0) (x.get 1 && m 1)) (xor (x.get 2 && m 2) (x.get 3 && m 3))

def e1 : X4 := (false, true, false, false)
def e2 : X4 := (false, false, true, false)
def e3 : X4 := (false, false, false, true)

theorem rich_hyp : LocHyp richL :=
  locM_hyp (fun x y => by revert x y; apply all4; intro a b c d; apply all4; intro a' b' c' d'; revert a b c d a' b' c' d'; decide)
    (fun x y => by
      revert x y; apply all4; intro a b c d; apply all4; intro a' b' c' d'
      revert a b c d a' b' c' d'; decide)

theorem rich_pair : Pair richL e1 e2 1 2 e3 3 := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  all_goals (intro v; revert v; decide)

/-- (232) holds in the model, and `n₂ = χ χ`: `χ(α) = χ(β) = 1`, `S(α) = 1` -/
theorem rich_eq : Eq232 richL (chiM m0) e3 e1 e2 1 2 := by decide

theorem rich_D : Dform richL (fun x y => chiM m0 x && chiM m0 y) (chiM m0) e3 e1 e2 = false := by decide

theorem rich_nontrivial : chiM m0 e1 = true ∧ chiM m0 e2 = true ∧ richL.H e3 e1 = true ∧ richL.res 1 e3 = true := by decide

/-- the equivalence of `step1` in the model -/
theorem rich_step1 : Eq232 richL (chiM m0) e3 e1 e2 1 2 ↔
    Dform richL (fun x y => chiM m0 x && chiM m0 y) (chiM m0) e3 e1 e2 = false :=
  step1 rich_hyp rich_pair (fun x y => chiM m0 x && chiM m0 y) (chiM m0) rfl

/-! mutants of Step 1 -/

/-- no product formula: the form at 2 is dropped; the symbols `(α, β)` multiply to `-1` and `H` is not `(α/𝔮)(β/𝔭)` -/
def M1 : Fin 4 → Fin 4 → Bool := fun v w => decide (v = 1 ∧ w = 2)
def noProd : Loc (Fin 4) X4 := locM M1 m0 (fun _ _ => false)

theorem mutant_product : ssum [0, 1, 2, 3] (fun v => noProd.hs v e1 e2) = true ∧
    noProd.H e1 e2 ≠ xor (noProd.res 2 e1) (noProd.res 1 e2) := by decide

/-- two units with symbol `-1` at `(√-d)` (the product formula still holds): `H` is not `(α/𝔮)(β/𝔭)` -/
def badHs (v : Fin 4) (x y : X4) : Bool :=
  if v = 3 then xor (hsM M0 m0 B0 3 x y) (!x.get 3 && !y.get 3)
  else if v = 0 then xor (B0 x y) (!x.get 3 && !y.get 3)
  else hsM M0 m0 B0 v x y

def badUnits : Loc (Fin 4) X4 := { richL with hs := badHs }

theorem mutant_units : badUnits.hs 3 e1 e2 = true ∧ badUnits.val 3 e1 = 0 ∧ badUnits.val 3 e2 = 0 ∧
    badUnits.H e1 e2 ≠ xor (badUnits.res 2 e1) (badUnits.res 1 e2) := by decide

/-- the residue symbol at `𝔮` of a unit flipped: `(x, y)_v` is not `(x/v)` -/
def badRes : Loc (Fin 4) X4 := { richL with res := fun v z => xor (resM M0 v z) (decide (v = 2)) }

theorem mutant_unit_unif : badRes.hs 2 e1 e2 ≠ badRes.res 2 e1 ∧ badRes.val 2 e1 = 0 ∧ badRes.val 2 e2 = 1 ∧
    badRes.H e1 e2 ≠ xor (badRes.res 2 e1) (badRes.res 1 e2) := by decide

/-- `α` not a square mod `√-d`: `(α / √-d) = -1` and `S(α) ≠ (√-d / 𝔭)` -/
def M2 : Fin 4 → Fin 4 → Bool := fun v w => decide ((v = 1 ∧ w = 3) ∨ (v = 3 ∧ w = 1))
def B2 : X4 → X4 → Bool := fun x y =>
  xor (xor (x.get 1 && y.get 1) (x.get 2 && y.get 2)) (x.get 3 && y.get 3)
def noSq : Loc (Fin 4) X4 := locM M2 m0 B2

theorem mutant_sq : noSq.res 3 e1 = true ∧ noSq.H e3 e1 ≠ noSq.res 1 e3 := by decide

/-- without `(Nα, Nβ)_{ℚ₂} = χ(α) χ(β)`: with `n₂ = 0`, (232) holds in the model but `Dform ≠ 0` -/
theorem mutant_n2 : Eq232 richL (chiM m0) e3 e1 e2 1 2 ∧
    Dform richL (fun _ _ => false) (chiM m0) e3 e1 e2 = true := by decide

/-! the plain model: trivial 2-adic part, every hypothesis of `psi232` -/

def M3 : Fin 4 → Fin 4 → Bool := fun v w => decide ((v = 1 ∧ w = 2) ∨ (v = 2 ∧ w = 1))
def m3 : Fin 4 → Bool := fun _ => false
def B3 : X4 → X4 → Bool := fun _ _ => false

def plainL : Loc (Fin 4) X4 := locM M3 m3 B3

theorem plain_hyp : LocHyp plainL :=
  locM_hyp (fun _ _ => rfl) (fun x y => by
    revert x y; apply all4; intro a b c d; apply all4; intro a' b' c' d'
    revert a b c d a' b' c' d'; decide)

def plainM : Loc2 (Fin 4) Unit := ⟨fun _ _ _ => false, fun _ _ => false, fun _ => false, (), [0]⟩

def plainMul : Unit → Unit → Unit := fun _ _ => ()

theorem plain_h2 : Hyp2 plainMul plainM :=
  ⟨fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩

theorem plain_link : Link plainL plainM (fun _ => ()) (fun x y => chiM m3 x && chiM m3 y) (chiM m3) e3 where
  hs_even := by
    intro v x y hv
    have : v = 0 := by revert v; decide
    subst this; rfl
  two_eq := rfl
  n2_eq := by
    intro x y
    have : ∀ z, chiM m3 z = false := by
      apply all4; intro a b c d; revert a b c d; decide
    simp [this]; rfl
  chi_eq := by
    intro x
    have : ∀ z, chiM m3 z = false := by
      apply all4; intro a b c d; revert a b c d; decide
    exact this x
  s_eq := rfl

theorem plain_pair : Pair plainL e1 e2 1 2 e3 3 := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  all_goals (intro v; revert v; decide)

theorem plain_pair' : Pair plainL e2 e1 2 1 e3 3 := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  all_goals (intro v; revert v; decide)

/-- **every hypothesis of `psi232` holds in `plain`**, and its conclusion at both pairs -/
theorem plain_psi232 : ∀ α β P Q, Pair plainL α β P Q e3 3 → True → True → Eq232 plainL (chiM m3) e3 α β P Q :=
  psi232 plain_hyp plain_h2 plain_link (fun _ _ P Q _ => rfl) (fun _ _ => True) (fun _ _ _ => ⟨(), rfl⟩) (fun _ => True)
    [()] (fun u _ => ⟨(), by simp, trivial⟩)
    (fun r _ r' _ => ⟨e1, e2, 1, 2, plain_pair, trivial, trivial, by decide⟩)

theorem plain_concl : Eq232 plainL (chiM m3) e3 e2 e1 2 1 := plain_psi232 e2 e1 2 1 plain_pair' trivial trivial

/-! mutants of Step 2 and Step 4 -/

/-- not bimultiplicative: on `ℤ/3`, `hs2 u w = [u = 1]`, with every element a square: `D2` is not constant on classes -/
def badM : Loc2 (Fin 4) (Fin 3) := ⟨fun _ u _ => decide (u = 1), fun _ _ => false, fun _ => false, 0, [0]⟩

theorem mutant_bi : (∀ x y : Fin 3, ∃ t : Fin 3, x + y = t + t) ∧
    badM.hs2 0 ((2 : Fin 3) + 2) 0 ≠ xor (badM.hs2 0 2 0) (badM.hs2 0 2 0) ∧ badM.D2 0 0 ≠ badM.D2 1 0 := by decide

theorem mutant_bi' : ¬ BiF (· + · : Fin 3 → Fin 3 → Fin 3) (badM.hs2 0) :=
  fun h => mutant_bi.2.1 (h.1 2 2 0)

/-- the classes do not cover: `U = Bool` with `hs2 u w = u ∧ w`, `reps = [false]`: `D2` vanishes on the checked
class and not on the other -/
def covM : Loc2 (Fin 4) Bool := ⟨fun _ u w => u && w, fun _ _ => false, fun _ => false, true, [0]⟩

theorem mutant_cover : Hyp2 (fun a b : Bool => xor a b) covM ∧ covM.D2 false false = false ∧ covM.D2 true true = true := by
  have h1 : ∀ x y z : Bool, (xor x y && z) = xor (x && z) (y && z) := by decide
  have h2 : ∀ x y z : Bool, (z && xor x y) = xor (z && x) (z && y) := by decide
  exact ⟨⟨fun _ => ⟨fun x y z => h1 x y z, fun x y z => h2 x y z⟩, ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ => rfl⟩, by decide, by decide⟩

end Model

end ThetaLaws.PsiReciprocity

#print axioms ThetaLaws.PsiReciprocity.two_ind
#print axioms ThetaLaws.PsiReciprocity.step1
#print axioms ThetaLaws.PsiReciprocity.D2_bi
#print axioms ThetaLaws.PsiReciprocity.D2_sq_left
#print axioms ThetaLaws.PsiReciprocity.dform_eq
#print axioms ThetaLaws.PsiReciprocity.psi232
#print axioms ThetaLaws.PsiReciprocity.psi232_of_triv
#print axioms ThetaLaws.PsiReciprocity.psi232_d7
#print axioms ThetaLaws.PsiReciprocity.psi232_inert
#print axioms ThetaLaws.PsiReciprocity.cover_d7
#print axioms ThetaLaws.PsiReciprocity.cover_inert
#print axioms ThetaLaws.PsiReciprocity.rich_hyp
#print axioms ThetaLaws.PsiReciprocity.rich_step1
#print axioms ThetaLaws.PsiReciprocity.plain_psi232
#print axioms ThetaLaws.PsiReciprocity.plain_concl
#print axioms ThetaLaws.PsiReciprocity.mutant_product
#print axioms ThetaLaws.PsiReciprocity.mutant_units
#print axioms ThetaLaws.PsiReciprocity.mutant_unit_unif
#print axioms ThetaLaws.PsiReciprocity.mutant_sq
#print axioms ThetaLaws.PsiReciprocity.mutant_n2
#print axioms ThetaLaws.PsiReciprocity.mutant_bi
#print axioms ThetaLaws.PsiReciprocity.mutant_cover
