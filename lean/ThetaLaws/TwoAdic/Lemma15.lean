import ThetaLaws.TwoAdic.Psi11
import ThetaLaws.TwoAdic.Psi19
import ThetaLaws.TwoAdic.Psi43
import ThetaLaws.TwoAdic.Psi67
import ThetaLaws.TwoAdic.Psi163
import ThetaLaws.TwoAdic.Floor

/-!
# Lemma 15: the Selmer-rank laws at one split prime

`proofs/two-adic.md`, Lemma 15 and the proof of (69)–(71), (75), (76), (88)–(92), with `proofs/two_adic/inert2.py`.
At every inert field, with `u = 1`, `n = 1` and `𝔭_i` the prime split in `L`, `dim Sel₂` is the `Ψ` of Lemma 14,
which Lean has checked against `inert1.py` at all 16,384 cases of each field (`psi_tab11` … `psi_tab163`). For each
law Lean takes `ρ = Ψ/2` over the cases of its setting and checks the rule: a plain rule for (70), (88), (90) and the
second line of (71), and for the rest a sign `ν` on classes of `ϖ`, found by `solve` as in `inert2.py` and then checked
at every case and every one of the eight generators `εϖ`.
-/

namespace ThetaLaws.TwoAdic

namespace InertTables

variable (T : InertTables)

/-- the class at `𝔔` of `λ_i = ϖ σϖ σ²ϖ` -/
def ell (c : Nat) : Nat := c ^^^ T.sigma c ^^^ T.sigma (T.sigma c)

/-- 0 where `p_i ≡ 3 (mod 4)`, 1 where `λ_i³ ≡ 1`, 2 where `λ_i³ ≡ −1 (mod 4)`, read from the class of `λ_i` -/
def caseOf (c : Nat) : Nat :=
  let l := T.ell c
  if l == 0 || l == T.hK then 1 else if l == T.m1 || l == (T.m1 ^^^ T.hK) then 2 else 0

/-- the class at `𝔔` of `π_𝔫 = y/w`, `y = 1` or `1 + 4ω` by `τ` -/
def pic (w tau : Nat) : Nat := T.cW.getD w 0 ^^^ tau * T.hK

/-- `X' = X ^^^ twistX`: the `X` of (75) from the `X` of `Ψ`, by reciprocity in `K` -/
def twistX (c w tau : Nat) : Nat := if T.caseOf c == 0 then T.hil (T.ell c) (T.pic w tau ^^^ T.ell c) else 0

/-- `𝔫 = 𝔭_i`: `X = 0` and `π_𝔫 = λ_i` -/
def onePrime (c X w tau : Nat) : Bool := X == 0 && T.pic w tau == T.ell c

/-- `G_d` has four roots mod `p_i`: `(α₁α₂/𝔓) = (α₁α₃/𝔓) = 1`, as symbols at `𝔔` and at the `𝔇_k` -/
def four (c b : Nat) : Bool := (T.alq.zip T.alqV).all fun (a, v) => T.hil a c == par (vMask v &&& b)

/-- the key of the class of `ϖ` mod 4 (from `c` up to `1 + 4ω`) or mod `4√−d` (with `b`) -/
def key (mod4 : Bool) (c b : Nat) : Nat := if mod4 then min c (c ^^^ T.hK) / 2 else min c (c ^^^ T.hK) / 2 * 8 + b

end InertTables

open InertTables

/-- the setting of a law: a test on `(c, b, X', w, τ)`, with `X'` the `X` of (75) -/
abbrev Dom := InertTables → Nat → Nat → Nat → Nat → Nat → Bool

/-- A law with a sign: in its setting, `target ρ ⟺ s X' = ν(ϖ)` (`iff`), or `target ρ ⟸ s X' = ν(ϖ)`, with `ν` on
classes of `ϖ` mod 4 (`mod4`) or mod `4√−d`. -/
structure SignLaw where
  dom : Dom
  target : Nat → Bool
  iff : Bool
  mod4 : Bool

/-- the set of `t = s X'` with `target ρ`, as a 2-bit mask, at the case `(c, b, X', w, τ)` -/
def tmask (T : InertTables) (tab : List Nat) (tgt : Nat → Bool) (c b X w tau : Nat) : Nat :=
  let xp := X ^^^ T.twistX c w tau
  (tgt (psiAt tab c b X xp w tau / 2)).toNat + 2 * (tgt (psiAt tab c b (1 ^^^ X) xp w tau / 2)).toNat

/-- the cases of `(c, b)` in the setting, as their masks -/
def masksAt (T : InertTables) (tab : List Nat) (L : SignLaw) (c b : Nat) : List Nat :=
  [0, 1].flatMap fun X => [0, 1, 2, 3].flatMap fun w => [0, 1].filterMap fun tau =>
    if L.dom T c b X w tau then some (tmask T tab L.target c b X w tau) else none

/-- the state of `solve`: cases, failures, keys met, keys where `ν = 0` fails, keys where `ν = 1` fails -/
structure SolveState where
  ncase : Nat
  fail : Nat
  touched : Nat
  bad0 : Nat
  bad1 : Nat

/-- the swap of a 2-bit mask, where the spin of `εϖ` differs by `(σε, ϖ)_𝔔 = −1` -/
def swap2 (h g : Nat) : Nat := if h == 1 then ((g &&& 1) <<< 1) ||| (g >>> 1) else g

/-- what `(c, b)` adds: the set `g` of allowed `t` (one value at every case for `iff`), moved to each `εϖ` -/
def solveStep (T : InertTables) (tab : List Nat) (L : SignLaw) (st : SolveState) (c b : Nat) : SolveState :=
  match masksAt T tab L c b with
  | [] => st
  | m :: ms =>
    let n := st.ncase + 2 * (ms.length + 1)
    if L.iff && !(ms.all (· == m) && (m == 1 || m == 2)) then { st with ncase := n, fail := st.fail + 1 }
    else
      let g := ms.foldl (· &&& ·) m
      (List.range 8).foldl (fun st e =>
        let k := T.key L.mod4 (c ^^^ T.unitC.getD e 0) (b ^^^ T.unitB.getD e 0)
        let g' := swap2 (T.hil (T.unitS.getD e 0) c) g
        { st with touched := st.touched ||| (1 <<< k), bad0 := st.bad0 ||| ((1 - (g' &&& 1)) <<< k),
                  bad1 := st.bad1 ||| ((1 - (g' >>> 1)) <<< k) }) { st with ncase := n }

/-- `inert2.solve` over all `(c, b)` -/
def solveAll (T : InertTables) (tab : List Nat) (L : SignLaw) : SolveState :=
  unitClasses.foldl (fun st c => bClasses.foldl (fun st b => solveStep T tab L st c b) st) ⟨0, 0, 0, 0, 0⟩

/-- the number of 1 bits, below `2^n` -/
def popc : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (x &&& 1) + popc n (x >>> 1)

/-- `inert2.solve`'s result: cases, classes met, classes where `ν` is forced, failures -/
def solve (T : InertTables) (tab : List Nat) (L : SignLaw) : Nat × Nat × Nat × Nat :=
  let st := solveAll T tab L
  (st.ncase, popc 1100 st.touched, popc 1100 (st.touched &&& (st.bad0 ^^^ st.bad1)),
    st.fail + popc 1100 (st.touched &&& st.bad0 &&& st.bad1))

/-- the sign `solve` finds, as a bit mask on keys: 1 where `ν = 0` fails -/
def solveNu (T : InertTables) (tab : List Nat) (L : SignLaw) : Nat := (solveAll T tab L).bad0

/-- The sign law with `ν`, at every case and every generator `εϖ`, with `X` the `X` of `Ψ` and `X' = X ^^^ twistX`.
The generator `εϖ` has classes `c ^^^ c(ε)`, `b ^^^ b(ε)` and spin `s ^^^ (σε, ϖ)_𝔔`. -/
def signHolds (T : InertTables) (tab : List Nat) (L : SignLaw) (nu : Nat) : Bool :=
  allCases unitClasses fun c b s X w tau =>
    let xl := X ^^^ T.twistX c w tau
    !L.dom T c b xl w tau ||
      let r := L.target (psiAt tab c b s X w tau / 2)
      (List.range 8).all fun e =>
        let t := s ^^^ xl ^^^ T.hil (T.unitS.getD e 0) c
        let v := bit nu (T.key L.mod4 (c ^^^ T.unitC.getD e 0) (b ^^^ T.unitB.getD e 0))
        if L.iff then r == (t == v) else t != v || r

/-- `inert2.frobenius`: the cases of a setting (`X` the `X` of `Ψ`), and those against a plain rule -/
def frobCount (T : InertTables) (tab : List Nat) (dom : Dom) (rule : InertTables → Nat → Nat → Nat → Bool) :
    Nat × Nat :=
  unitClasses.foldl (fun acc c => bClasses.foldl (fun acc b => [0, 1].foldl (fun acc s => [0, 1].foldl (fun acc X =>
    [0, 1, 2, 3].foldl (fun acc w => [0, 1].foldl (fun acc tau =>
      if dom T c b X w tau then
        (acc.1 + 1, acc.2 + (!rule T (psiAt tab c b s X w tau / 2) c b).toNat)
      else acc) acc) acc) acc) acc) acc) (0, 0)

/-- a plain rule at every case of a setting, `X` the `X` of `Ψ` -/
def ruleHolds (T : InertTables) (tab : List Nat) (dom : Dom) (rule : InertTables → Nat → Nat → Nat → Bool) : Bool :=
  allCases unitClasses fun c b s X w tau => !dom T c b X w tau || rule T (psiAt tab c b s X w tau / 2) c b

/-- `Ψ` is even at every case -/
def psiEven (tab : List Nat) : Bool := allCases unitClasses fun c b s X w tau => psiAt tab c b s X w tau % 2 == 0

/-! ## The laws, as `inert2.laws` -/

/-- `ρ = 0 ⟺ G_d` has no root -/
def ruleNoRoot (T : InertTables) (r c b : Nat) : Bool := (r == 0) == !T.four c b

/-- `ρ ≥ 2` -/
def ruleTwo (_ : InertTables) (r _ _ : Nat) : Bool := 2 ≤ r

/-- (70): one prime, `w = 1` -/
def dom70 : Dom := fun T c _ X w tau => T.onePrime c X w tau && w == 0
/-- (88): `w = 1` -/
def dom88 : Dom := fun _ _ _ _ w _ => w == 0
/-- (69) with the first line of (89): `w = −1`, `λ_i³ ≡ −1 (mod 4)` -/
def law69 : SignLaw := ⟨fun T c _ _ w _ => w == 1 && T.caseOf c == 2, (· == 0), true, false⟩
/-- (89), second line: `w = −1`, `λ_i³ ≡ 1 (mod 4)` -/
def law89b : SignLaw := ⟨fun T c _ _ w _ => w == 1 && T.caseOf c == 1, (· == 0), true, false⟩
/-- (89), third line: `w = −1`, `p_i ≡ 3 (mod 4)` -/
def law89c : SignLaw := ⟨fun T c _ _ w _ => w == 1 && T.caseOf c == 0, (· == 0), true, false⟩
/-- (75), first line, with (65): `k₃` odd, `p_i ≡ 3 (mod 4)` -/
def law75a : SignLaw := ⟨fun T c _ _ w _ => 2 ≤ w && T.caseOf c == 0, (· == 0), true, true⟩
/-- (75), second line: `k₃` odd, `p_i ≡ 1 (mod 4)` -/
def law75b : SignLaw := ⟨fun T c _ _ w _ => 2 ≤ w && T.caseOf c != 0, (· == 0), true, true⟩
/-- (91): one prime, `w = 1`, `G_d` with four roots; `ρ ≥ 2` -/
def law91 : SignLaw := ⟨fun T c b X w tau => T.onePrime c X w tau && w == 0 && T.four c b, (2 ≤ ·), false, true⟩

/-- (71), first line: one prime, `w = 1`, `g` with roots; `ρ ≥ 2` -/
def law71a : SignLaw := ⟨fun T c _ X w tau => T.onePrime c X w tau && w == 0 && !T.noRoot c, (2 ≤ ·), false, false⟩
/-- (71), second line: one prime, `w = −1`, `g` with roots, `G_d` with four -/
def dom71b : Dom := fun T c b X w tau => T.onePrime c X w tau && w == 1 && !T.noRoot c && T.four c b
/-- (90): `w = −1`, `g` with roots, `G_d` with four -/
def dom90 : Dom := fun T c b _ w _ => w == 1 && !T.noRoot c && T.four c b
/-- (76), first line, with (66): `k₃` odd, `g` with roots, `p_i ≡ 3 (mod 4)`; `ρ ≥ 2` -/
def law76a : SignLaw := ⟨fun T c _ _ w _ => 2 ≤ w && !T.noRoot c && T.caseOf c == 0, (2 ≤ ·), false, true⟩
/-- (76), second line: `k₃` odd, `g` with roots, `p_i ≡ 1 (mod 4)`; `ρ ≥ 2` -/
def law76b : SignLaw := ⟨fun T c _ _ w _ => 2 ≤ w && !T.noRoot c && T.caseOf c != 0, (2 ≤ ·), false, true⟩
/-- (92): one prime, `w = −1`, `g` with roots, `G_d` with four; `ρ ≥ 3` -/
def law92 : SignLaw :=
  ⟨fun T c b X w tau => T.onePrime c X w tau && w == 1 && !T.noRoot c && T.four c b, (3 ≤ ·), false, true⟩

/-! ## The checks at each field

For a sign law, `solve` gives `inert2.py`'s line (cases, classes, classes where `ν` is forced, failures) and its `ν`
holds at every case and generator. For a plain rule, `frobCount` gives the cases and those against, and `ruleHolds`
the rule. All are kernel `decide`.
-/

/-- a sign law's check: `solve`'s line as printed, and `ν` at every case and generator -/
def signCheck (T : InertTables) (tab : List Nat) (L : SignLaw) (line : Nat × Nat × Nat × Nat) : Bool :=
  solve T tab L == line && signHolds T tab L (solveNu T tab L)

/-- a plain rule's check: `frobenius`'s line as printed, and the rule at every case -/
def ruleCheck (T : InertTables) (tab : List Nat) (dom : Dom) (rule : InertTables → Nat → Nat → Nat → Bool)
    (line : Nat × Nat) : Bool :=
  frobCount T tab dom rule == line && ruleHolds T tab dom rule

/-! ## What the checks say -/

/-- the `X` of (75) is a bit -/
theorem twistX_lt (T : InertTables) {X : Nat} (c w tau : Nat) (hX : X < 2) : X ^^^ T.twistX c w tau < 2 := by
  have ht : T.twistX c w tau < 2 := by
    unfold InertTables.twistX
    split
    · exact Nat.and_lt_two_pow _ (n := 1) (by decide)
    · decide
  exact Nat.xor_lt_two_pow (n := 1) hX ht

/-- A sign law holds with `ν`: at every case of its setting and every generator `εϖ` of `𝔓` (`e` indexes the eight
units of `L` mod squares), `target ρ ⟺` (or `⟸`) `s(εϖ) X' = ν(εϖ)`, with `X'` the `X` of (75) and
`s(εϖ) = s (σε, ϖ)_𝔔` (Lemma 15, last line). -/
def SignLawHolds (T : InertTables) (L : SignLaw) (ν : Nat → Bool) : Prop :=
  ∀ c b s X w tau e, c ∈ unitClasses → b ∈ bClasses → s < 2 → X < 2 → w < 4 → tau < 2 → e < 8 →
    L.dom T c b (X ^^^ T.twistX c w tau) w tau = true →
    if L.iff then
      (L.target (psi T c b s X w tau / 2) = true ↔
        (s ^^^ (X ^^^ T.twistX c w tau) ^^^ T.hil (T.unitS.getD e 0) c == 1) =
          ν (T.key L.mod4 (c ^^^ T.unitC.getD e 0) (b ^^^ T.unitB.getD e 0)))
    else
      ((s ^^^ (X ^^^ T.twistX c w tau) ^^^ T.hil (T.unitS.getD e 0) c == 1) =
          ν (T.key L.mod4 (c ^^^ T.unitC.getD e 0) (b ^^^ T.unitB.getD e 0)) →
        L.target (psi T c b s X w tau / 2) = true)

/-- a plain rule holds at every case of its setting -/
def RuleHolds (T : InertTables) (dom : Dom) (rule : InertTables → Nat → Nat → Nat → Bool) : Prop :=
  ∀ c b s X w tau, c ∈ unitClasses → b ∈ bClasses → s < 2 → X < 2 → w < 4 → tau < 2 →
    dom T c b X w tau = true → rule T (psi T c b s X w tau / 2) c b = true

theorem bit_iff (x y : Nat) (hx : x < 2) (hy : y < 2) : x = y ↔ (x == 1) = (y == 1) := by
  have : x = 0 ∨ x = 1 := by omega
  have : y = 0 ∨ y = 1 := by omega
  rcases ‹x = 0 ∨ x = 1› with rfl | rfl <;> rcases ‹y = 0 ∨ y = 1› with rfl | rfl <;> decide

theorem bit_lt (nu k : Nat) : bit nu k < 2 := Nat.and_lt_two_pow _ (n := 1) (by decide)

theorem hil_lt (T : InertTables) (a b : Nat) : T.hil a b < 2 := Nat.and_lt_two_pow _ (n := 1) (by decide)

/-- **The sign check gives the law**: `signHolds` with the table that matches `Ψ` is `SignLawHolds` with
`ν k = [bit k of the mask]`. -/
theorem signLawHolds_of {T : InertTables} {tab : List Nat} {L : SignLaw} {line : Nat × Nat × Nat × Nat}
    (hm : psiMatches T tab unitClasses = true) (h : signCheck T tab L line = true) :
    solve T tab L = line ∧ SignLawHolds T L (fun k => bit (solveNu T tab L) k == 1) := by
  simp only [signCheck, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  intro c b s X w tau e hc hb hs hX hw htau he hd
  have hX' := twistX_lt T c w tau hX (X := X)
  have r := allCases_spec h.2 hc hb hs hX hw htau
  simp only [hd, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at r
  have r := r e he
  rw [psi_eq_of_matches hm hc hb hs hX hw htau]
  have hl : s ^^^ (X ^^^ T.twistX c w tau) ^^^ T.hil (T.unitS.getD e 0) c < 2 :=
    Nat.xor_lt_two_pow (n := 1) (Nat.xor_lt_two_pow (n := 1) hs hX') (hil_lt _ _ _)
  have hb2 := bit_lt (solveNu T tab L) (T.key L.mod4 (c ^^^ T.unitC.getD e 0) (b ^^^ T.unitB.getD e 0))
  rw [← bit_iff _ _ hl hb2]
  cases hi : L.iff <;> simp only [hi, ↓reduceIte, Bool.false_eq_true] at r ⊢
  · intro ht
    rw [ht] at r
    simpa using r
  · simp only [beq_iff_eq] at r
    rw [r]
    simp

/-- **The rule check gives the rule** -/
theorem ruleHolds_of {T : InertTables} {tab : List Nat} {dom : Dom} {rule : InertTables → Nat → Nat → Nat → Bool}
    {line : Nat × Nat} (hm : psiMatches T tab unitClasses = true) (h : ruleCheck T tab dom rule line = true) :
    frobCount T tab dom rule = line ∧ RuleHolds T dom rule := by
  simp only [ruleCheck, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  intro c b s X w tau hc hb hs hX hw htau hd
  have r := allCases_spec h.2 hc hb hs hX hw htau
  simp only [hd, Bool.not_true, Bool.false_or] at r
  rw [psi_eq_of_matches hm hc hb hs hX hw htau]
  exact r

/-- `Ψ` even at every case -/
theorem psi_even_of {T : InertTables} {tab : List Nat} (hm : psiMatches T tab unitClasses = true)
    (h : psiEven tab = true) {c b s X w tau : Nat} (hc : c ∈ unitClasses) (hb : b ∈ bClasses) (hs : s < 2)
    (hX : X < 2) (hw : w < 4) (htau : tau < 2) : psi T c b s X w tau % 2 = 0 := by
  have r := allCases_spec h hc hb hs hX hw htau
  rw [psi_eq_of_matches hm hc hb hs hX hw htau]
  simpa using r

/-! ## Lemma 15 and the laws -/

/-- One modulus `𝔫` of Lemma 15 at an inert field, with `u = 1`, `n = 1` and `𝔭_i` the prime split in `L`, and what
the proof takes from outside Lean. The data are those of `Lemma14Setting`. -/
structure Lemma15Setting (T : InertTables) where
  /-- the data of Lemma 14: `ϖ` with classes `c`, `b` and spin `s`, `X = (∏_{j≠i} λ_j/𝔭_i)`, `w`, `τ` -/
  c : Nat
  b : Nat
  s : Nat
  X : Nat
  w : Nat
  tau : Nat
  hc : c ∈ unitClasses
  hb : b ∈ bClasses
  hs : s < 2
  hX : X < 2
  hw : w < 4
  htau : tau < 2
  /-- `dim Sel₂(E_D/K)` -/
  selDim : Nat
  /-- the true local data of the field -/
  loc : InertTables
  /-- **PARI**: as in `Lemma14Setting.pari`, with `alq`, `alqV` from `inert2.Psi2.quartic` and the units of `L` from
  `inert2.units` -/
  pari : loc = T
  /-- **Schaefer**, as in `Lemma14Setting.schaefer`: Lemma 15's first sentence, that the proof of Lemma 14 uses
  nothing of 43 and 163 outside the roots of `g`, so `dim Sel₂ = Ψ` at every inert field -/
  schaefer : selDim = psi loc c b s X w tau
  /-- `G_d` has four roots mod `p_i` (else none) -/
  fourRoots : Prop
  /-- **Lemma 15, first line**: Dedekind–Kummer at `𝔓` (`p_i` is prime to the index of `G_d`) and reciprocity turn
  the symbols `(α₁α₂/𝔓)`, `(α₁α₃/𝔓)` into symbols at `𝔔` and the `𝔇_k` -/
  rootRule : fourRoots ↔ loc.four c b = true
  /-- `g` of (64) has no root mod `p_i` (d = 43, 163) -/
  gNoRoot : Prop
  /-- **Lemma 14**, `reciprocity` with `frob_ok_43`, `frob_ok_163` -/
  gRule : gNoRoot ↔ loc.noRoot c = true
  /-- 0 where `p_i ≡ 3 (mod 4)`, 1 where `λ_i³ ≡ 1`, 2 where `λ_i³ ≡ −1 (mod 4)` -/
  lamCase : Nat
  /-- **Lemma 15, second line**: `λ_i = ϖ σϖ σ²ϖ`, and its class at 2 gives `p_i` and `λ_i³ mod 4` -/
  caseRule : lamCase = loc.caseOf c
  /-- the `X` of (75), `X' = ∏_{j≠i} (λ_i/𝔭_j)` -/
  lawX : Nat
  /-- **Lemma 15, third line**: quadratic reciprocity in `K`, `X' = X (λ_i, π_𝔫/λ_i)₂` at `p_i ≡ 3 (mod 4)` -/
  twistRule : lawX = X ^^^ loc.twistX c w tau
  /-- `𝔫 = 𝔭_i` -/
  onePrime : Prop
  /-- at one prime, `X = 0` and `π_𝔫 = λ_i` -/
  oneRule : onePrime → loc.onePrime c X w tau = true

namespace Lemma15Setting

variable {T : InertTables} (x : Lemma15Setting T)

/-- `ρ = Ψ/2`, by Lemma 3 -/
theorem rho_eq (t : Twist) (lemma3 : x.selDim = 2 * t.rho) : t.rho = psi T x.c x.b x.s x.X x.w x.tau / 2 := by
  have := x.schaefer
  rw [x.pari] at this
  omega

/-- **A sign law at `𝔫`** (Lemma 15 with the checks): in the law's setting, for every generator `εϖ`,
`target ρ ⟺` (or `⟸`) `s(εϖ) X' = ν(εϖ)` -/
theorem sign {L : SignLaw} {ν : Nat → Bool} (hL : SignLawHolds T L ν) (t : Twist) (lemma3 : x.selDim = 2 * t.rho)
    (hd : L.dom T x.c x.b x.lawX x.w x.tau = true) {e : Nat} (he : e < 8) :
    if L.iff then
      (L.target t.rho = true ↔ (x.s ^^^ x.lawX ^^^ T.hil (T.unitS.getD e 0) x.c == 1) =
        ν (T.key L.mod4 (x.c ^^^ T.unitC.getD e 0) (x.b ^^^ T.unitB.getD e 0)))
    else
      ((x.s ^^^ x.lawX ^^^ T.hil (T.unitS.getD e 0) x.c == 1) =
        ν (T.key L.mod4 (x.c ^^^ T.unitC.getD e 0) (x.b ^^^ T.unitB.getD e 0)) → L.target t.rho = true) := by
  have hx := x.twistRule
  rw [x.pari] at hx
  rw [hx] at hd ⊢
  rw [x.rho_eq t lemma3]
  exact hL x.c x.b x.s x.X x.w x.tau e x.hc x.hb x.hs x.hX x.hw x.htau he hd

/-- **A plain rule at `𝔫`** -/
theorem rule {dom : Dom} {r : InertTables → Nat → Nat → Nat → Bool} (hR : RuleHolds T dom r) (t : Twist)
    (lemma3 : x.selDim = 2 * t.rho) (hd : dom T x.c x.b x.X x.w x.tau = true) : r T t.rho x.c x.b = true := by
  rw [x.rho_eq t lemma3]
  exact hR x.c x.b x.s x.X x.w x.tau x.hc x.hb x.hs x.hX x.hw x.htau hd

end Lemma15Setting

/-- **(70), (88)** (d = 11, 19, 67), from the rule: at `w = 1`, `v₂(V) = f` exactly where `G_d` has no root mod
`p_i`; elsewhere the value vanishes or is past `f`. (70) is the case of one prime. -/
theorem law88_of {T : InertTables} (hR : RuleHolds T dom88 ruleNoRoot) (x : Lemma15Setting T) (t : Twist) {f : Int}
    (lemma3 : x.selDim = 2 * t.rho) (h : Cited t f) (hw : x.w = 0) :
    ((¬ t.Lzero ∧ t.v2V = f) ↔ ¬ x.fourRoots) ∧ (x.fourRoots → t.Lzero ∨ f + 1 ≤ t.v2V) := by
  have r := x.rule hR t lemma3 (by simp [dom88, hw])
  have hf := x.rootRule
  rw [x.pari] at hf
  have hr : t.rho = 0 ↔ ¬ x.fourRoots := by
    rw [hf]; simp only [ruleNoRoot] at r; revert r; cases T.four x.c x.b <;> simp
  have ⟨a, b⟩ := at_floor_iff h
  exact ⟨a.trans hr, fun h4 => b fun h0 => hr.mp h0 h4⟩

/-- **A sign law with `ρ = 0`** ((69), (75), (89)): in the setting, `v₂(V) = f` exactly where
`s(εϖ) X' = ν(εϖ)`, at every generator. -/
theorem lawSignZero_of {T : InertTables} {L : SignLaw} {ν : Nat → Bool} (hL : SignLawHolds T L ν)
    (hi : L.iff = true) (ht : L.target = (· == 0)) (x : Lemma15Setting T) (t : Twist) {f : Int}
    (lemma3 : x.selDim = 2 * t.rho) (h : Cited t f) (hd : L.dom T x.c x.b x.lawX x.w x.tau = true) {e : Nat}
    (he : e < 8) :
    (¬ t.Lzero ∧ t.v2V = f) ↔ (x.s ^^^ x.lawX ^^^ T.hil (T.unitS.getD e 0) x.c == 1) =
      ν (T.key L.mod4 (x.c ^^^ T.unitC.getD e 0) (x.b ^^^ T.unitB.getD e 0)) := by
  have r := x.sign hL t lemma3 hd he
  simp only [hi, ↓reduceIte, ht, beq_iff_eq] at r
  exact (at_floor_iff h).1.trans r

/-- **A sign law with `ρ ≥ k`** ((71), (76), (91), (92)): in the setting, where `s(εϖ) X' = ν(εϖ)` the value
vanishes or `v₂(V) ≥ f + k`. -/
theorem lawSignPast_of {T : InertTables} {L : SignLaw} {ν : Nat → Bool} {k : Nat} (hL : SignLawHolds T L ν)
    (hi : L.iff = false) (ht : L.target = (k ≤ ·)) (x : Lemma15Setting T) (t : Twist) {f : Int}
    (lemma3 : x.selDim = 2 * t.rho) (h : Cited t f) (hd : L.dom T x.c x.b x.lawX x.w x.tau = true) {e : Nat}
    (he : e < 8)
    (hs : (x.s ^^^ x.lawX ^^^ T.hil (T.unitS.getD e 0) x.c == 1) =
      ν (T.key L.mod4 (x.c ^^^ T.unitC.getD e 0) (x.b ^^^ T.unitB.getD e 0))) :
    t.Lzero ∨ f + k ≤ t.v2V := by
  have r := x.sign hL t lemma3 hd he
  simp only [hi, ht, Bool.false_eq_true, ↓reduceIte] at r
  exact past_floor h (by simpa using r hs)

/-- **(71), second line, (90)** (d = 43, 163): at `w = −1` where `g` has roots and `G_d` four, the value vanishes or
`v₂(V) ≥ f + 2` -/
theorem law90_of {T : InertTables} (hR : RuleHolds T dom90 ruleTwo) (x : Lemma15Setting T) (t : Twist) {f : Int}
    (lemma3 : x.selDim = 2 * t.rho) (h : Cited t f) (hw : x.w = 1) (hg : ¬ x.gNoRoot) (h4 : x.fourRoots) :
    t.Lzero ∨ f + 2 ≤ t.v2V := by
  have hg' := x.gRule
  have hf := x.rootRule
  rw [x.pari] at hg' hf
  have hn : T.noRoot x.c = false := by
    cases e : T.noRoot x.c
    · rfl
    · exact absurd (hg'.mpr e) hg
  have r := x.rule hR t lemma3 (by simp [dom90, hw, hn, hf.mp h4])
  exact past_floor h (by simpa [ruleTwo] using r)

end ThetaLaws.TwoAdic
