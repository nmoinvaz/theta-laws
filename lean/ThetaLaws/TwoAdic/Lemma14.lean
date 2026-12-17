import ThetaLaws.TwoAdic.Psi43
import ThetaLaws.TwoAdic.Psi163
import ThetaLaws.TwoAdic.Floor

/-!
# Lemma 14, and (64) and (74) where one `𝔭_i` splits in `L`

`proofs/two-adic.md`, Lemma 14 and the proofs of (64) and (74), with `proofs/two_adic/inert1.py`. At `d = 43, 163`,
`u = 1` and `n = 1`, `dim Sel₂(E_D/K) = Ψ(c, b, s, X, w, τ)`, and `inert1.py` evaluates `Ψ` at every case. Lean
checks that `Ψ` against its own (`Psi43.lean`, `Psi163.lean`), and here the claim at every case: `ρ = 0` exactly where
`g` has no root mod `p_i` and, at `k₃` even, `w = 1`.
-/

namespace ThetaLaws.TwoAdic

/-! ## The roots of `g` -/

/-- the four roots `±√υ₁ ± √υ₂ ± √υ₃` of sign product 1, each as the mask of its minus signs -/
def rootSigns : List Nat := [0, 3, 5, 6]

/-- `g` is the quartic of these roots: with `abc = 1` for `a, b, c` the square roots of the conjugates of `υ`, its
coefficients are those of the conjugates. -/
theorem quartic_of_roots (a b c x : Int) :
    (x - (a + b + c)) * (x - (a - b - c)) * (x - (-a + b - c)) * (x - (-a - b + c)) =
      x ^ 4 - 2 * (a ^ 2 + b ^ 2 + c ^ 2) * x ^ 2 - 8 * (a * b * c) * x +
        ((a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - 4 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2)) := by
  grind

/-- **The Galois step of Lemma 14.** An element of `Gal(L(√υ₁, √υ₂, √υ₃)/L)` changes the signs of a mask `e`, and
`e` has an even number of bits, as `√υ₁√υ₂√υ₃ = ±1` lies in `L`. It permutes the four roots, and fixes one exactly
when `e = 0`, when it fixes all four. -/
theorem galois_on_roots :
    ∀ e ∈ rootSigns, ∀ ε ∈ rootSigns, (ε ^^^ e) ∈ rootSigns ∧ ((ε ^^^ e) = ε ↔ e = 0) := by
  decide

/-- the Frobenius at `𝔓 = 𝔓₁` as a sign mask: bit `j` is `[(σ^j υ/𝔓) = −1]`, which reciprocity makes
`[(σ^j υ, ϖ)_𝔔 = −1]` -/
def frob (T : InertTables) (c : Nat) : Nat :=
  T.hil (T.ups.getD 0 0) c + 2 * T.hil (T.ups.getD 1 0) c + 4 * T.hil (T.ups.getD 2 0) c

/-- the Frobenius has sign product 1 at every unit class, and it is not 1 exactly where `noRoot` holds -/
def frobOK (T : InertTables) : Bool :=
  unitClasses.all fun c => rootSigns.contains (frob T c) && (T.noRoot c == (frob T c != 0))

theorem frob_ok_43 : frobOK tables43 = true := by decide +kernel
theorem frob_ok_163 : frobOK tables163 = true := by decide +kernel

/-! ## The exhaustive check -/

/-- Lemma 14's claim at one case, read from the table of `Ψ`: `Ψ` is even, the image at `𝔭_i` has order 4, and
`Ψ = 0` exactly where `g` has no root and, at `k₃` even (`w = ±1`), `w = 1` -/
def rule14 (T : InertTables) (tab : List Nat) (c b s X w tau : Nat) : Bool :=
  let dim := psiAt tab c b s X w tau
  torOK T c b s X w && dim % 2 == 0 && ((dim == 0) == (T.noRoot c && (w == 0 || 2 ≤ w)))

theorem rule14_43 : allCases unitClasses (rule14 tables43 psiTab43) = true := by decide +kernel
theorem rule14_163 : allCases unitClasses (rule14 tables163 psiTab163) = true := by decide +kernel

theorem rule14_spec {T : InertTables} {tab : List Nat} (hm : psiMatches T tab unitClasses = true)
    (hr : allCases unitClasses (rule14 T tab) = true) {c b s X w tau : Nat} (hc : c ∈ unitClasses)
    (hb : b ∈ bClasses) (hs : s < 2) (hX : X < 2) (hw : w < 4) (htau : tau < 2) :
    (psi T c b s X w tau = 0 ↔ T.noRoot c = true ∧ (w = 0 ∨ 2 ≤ w)) ∧ psi T c b s X w tau % 2 = 0 ∧
      torOK T c b s X w = true := by
  have e := psi_eq_of_matches hm hc hb hs hX hw htau
  have r := allCases_spec hr hc hb hs hX hw htau
  rw [e]
  simp only [rule14, Bool.and_eq_true] at r
  obtain ⟨⟨ht, hp⟩, hz⟩ := r
  refine ⟨?_, by simpa using hp, ht⟩
  have key : (psiAt tab c b s X w tau == 0) = (T.noRoot c && (w == 0 || decide (2 ≤ w))) := by
    simpa using hz
  have e1 : psiAt tab c b s X w tau = 0 ↔ (psiAt tab c b s X w tau == 0) = true := by simp
  rw [e1, key]
  simp

/-- **Lemma 14, the cases** (`inert1.py`, d = 43). At every one of the 16,384 cases, `Ψ` is even, the image at
`𝔭_i` has order 4, and `Ψ = 0` exactly where `g` has no root mod `p_i` and, at `k₃` even, `w = 1`. -/
theorem lemma14_cases_43 {c b s X w tau : Nat} (hc : c ∈ unitClasses) (hb : b ∈ bClasses) (hs : s < 2)
    (hX : X < 2) (hw : w < 4) (htau : tau < 2) :
    (psi tables43 c b s X w tau = 0 ↔ tables43.noRoot c = true ∧ (w = 0 ∨ 2 ≤ w)) ∧
      psi tables43 c b s X w tau % 2 = 0 ∧ torOK tables43 c b s X w = true :=
  rule14_spec psi_tab43 rule14_43 hc hb hs hX hw htau

/-- **Lemma 14, the cases**, at d = 163 -/
theorem lemma14_cases_163 {c b s X w tau : Nat} (hc : c ∈ unitClasses) (hb : b ∈ bClasses) (hs : s < 2)
    (hX : X < 2) (hw : w < 4) (htau : tau < 2) :
    (psi tables163 c b s X w tau = 0 ↔ tables163.noRoot c = true ∧ (w = 0 ∨ 2 ≤ w)) ∧
      psi tables163 c b s X w tau % 2 = 0 ∧ torOK tables163 c b s X w = true :=
  rule14_spec psi_tab163 rule14_163 hc hb hs hX hw htau

/-- the key of `(w, g has no root, ρ)` in a mask of the values met -/
def rhoKey (w : Nat) (nr : Bool) (r : Nat) : Nat := 1 <<< ((w * 2 + (!nr).toNat) * 4 + r)

/-- the mask of the values `(w, no root, ρ = Ψ/2)` met at the cases of `c`; case `i` has `w = (i/2) % 4` -/
def rhoMaskC (T : InertTables) (tab : List Nat) (c : Nat) : Nat :=
  let code := tab.getD (c / 2) 0
  let nr := T.noRoot c
  (List.range 128).foldl (fun acc i => acc ||| rhoKey ((i / 2) % 4) nr (((code >>> (4 * i)) &&& 15) / 2)) 0

/-- the mask of the values met at every case -/
def rhoMask (T : InertTables) (tab : List Nat) : Nat := unitClasses.foldl (fun acc c => acc ||| rhoMaskC T tab c) 0

/-- the values of `inert1.py`'s printed ranges: at `k₃` even, `w = 1`: `ρ = 0` with no root, `ρ ∈ {1, 2}` with four;
`w = −1`: `ρ = 1` with no root, `ρ ∈ {1, 2, 3}` with four; at `k₃` odd, `w = ±√−d`: `ρ = 0` with no root,
`ρ ∈ {1, 2}` with four -/
def rhoPrinted : Nat :=
  [(0, true, 0), (0, false, 1), (0, false, 2), (1, true, 1), (1, false, 1), (1, false, 2), (1, false, 3),
   (2, true, 0), (2, false, 1), (2, false, 2), (3, true, 0), (3, false, 1), (3, false, 2)].foldl
    (fun acc (w, nr, r) => acc ||| rhoKey w nr r) 0

/-- the values met at d = 43 are exactly those `inert1.py` prints -/
theorem rho_values_43 : rhoMask tables43 psiTab43 = rhoPrinted := by decide +kernel

/-- and at d = 163 -/
theorem rho_values_163 : rhoMask tables163 psiTab163 = rhoPrinted := by decide +kernel

/-! ## Lemma 14 -/

/-- One modulus `𝔫` of Lemma 14: `d = 43` or 163, `u = 1`, and exactly one `𝔭_i` split in `L`; its local data, and
what the proof takes from outside Lean. `loc` is the true local data of the field (the Hilbert symbol at `𝔔`, the
action of `σ`, the classes of the generators, the local images); Lean knows it only through `pari`. -/
structure Lemma14Setting (T : InertTables) where
  /-- the class of `ϖ` at `𝔔`, its residues at the `𝔇_k`, the spin `s = (σϖ/𝔓₁)`, `X = (∏_{j≠i} λ_j/𝔭_i)`, the twist
  unit `w` (0, 1, 2, 3 for `1, −1, √−d, −√−d`) and the class `τ` of `wπ_𝔫` at 2 (0 for 1, 1 for `1 + 4ω`) -/
  c : Nat
  b : Nat
  s : Nat
  X : Nat
  w : Nat
  tau : Nat
  /-- `ϖ` generates a prime over an odd `p_i`, so it is a unit at `𝔔` -/
  hc : c ∈ unitClasses
  /-- the residues of `ϖ` at the `𝔇_k` sum to `(λ_i/√−d) = 1` -/
  hb : b ∈ bClasses
  hs : s < 2
  hX : X < 2
  hw : w < 4
  htau : tau < 2
  /-- `dim Sel₂(E_D/K)` -/
  selDim : Nat
  /-- `g` has no root mod `p_i` -/
  gNoRoot : Prop
  /-- the number `k₃` of `p_j ≡ 3 (mod 4)` is odd -/
  k3odd : Prop
  /-- the true local data of the field -/
  loc : InertTables
  /-- **PARI**: the local data are the tables PARI computes in the `Descent` of `laws/heegner35.py` and the classes of
  `proofs/two_adic/inert1.py` (`Psi.__init__`), which `lean/scripts/two_adic_tables.py` exports to
  `InertData.lean`: the Hilbert symbol at `𝔔` by `nfhilbert`, classes by `ideallog`, and the images at 2 and `√−d` by a
  search for points. -/
  pari : loc = T
  /-- **Schaefer**, [arXiv:1507.08324](https://arxiv.org/abs/1507.08324), Lemma 3.8, with the descent of
  `heegner35.py` and the reciprocity of Lemma 14. `Sel₂(E_D/K)` is the group of `{2, √−d, 𝔫}`-units of `L` mod
  squares with square norm, in the local images; the `𝔭_j` inert in `L` drop out (Lemma 7); the images at 2 and
  `√−d` found by the search are whole, as Schaefer's formula gives their order 4; and every symbol at `𝔓_m` is a
  symbol at `𝔔` by Hilbert reciprocity, but `s`, `X` and `b`. So `dim Sel₂ = Ψ`. -/
  schaefer : selDim = psi loc c b s X w tau
  /-- **Reciprocity at `𝔓`**: `g` has no root mod `p_i` exactly where the Frobenius at `𝔓` in
  `Gal(L(√υ₁, √υ₂, √υ₃)/L)` is not 1 (Dedekind–Kummer, as `p_i` is prime to the index of `g`, with
  `galois_on_roots`), and `(σ^j υ/𝔓) = (σ^j υ, ϖ)_𝔔` by Hilbert reciprocity, as `υ` is a unit. -/
  reciprocity : gNoRoot ↔ frob loc c ≠ 0
  /-- `w = ±1` where `k₃` is even and `w = ±√−d` where it is odd (Section 1) -/
  wParity : k3odd ↔ 2 ≤ w

/-- the claim of the cases, at a field whose tables pass `rule14` and `frobOK` -/
theorem lemma14_of {T : InertTables} (x : Lemma14Setting T)
    (hcase : (psi T x.c x.b x.s x.X x.w x.tau = 0 ↔ T.noRoot x.c = true ∧ (x.w = 0 ∨ 2 ≤ x.w)) ∧
      psi T x.c x.b x.s x.X x.w x.tau % 2 = 0)
    (hf : frobOK T = true) :
    (x.selDim = 0 ↔ x.gNoRoot ∧ (x.k3odd ∨ x.w = 0)) ∧ x.selDim % 2 = 0 := by
  have hs := x.schaefer
  have hr := x.reciprocity
  rw [x.pari] at hs hr
  have hfc : (T.noRoot x.c == (frob T x.c != 0)) = true := by
    have := List.all_eq_true.mp hf x.c x.hc
    simp only [Bool.and_eq_true] at this
    exact this.2
  have hnr : T.noRoot x.c = true ↔ frob T x.c ≠ 0 := by
    revert hfc; cases T.noRoot x.c <;> simp
  rw [hs]
  refine ⟨?_, hcase.2⟩
  rw [hcase.1, hnr, ← hr, x.wParity]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, Or.inr h2⟩
    · exact ⟨h1, Or.inl h2⟩
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, Or.inr h2⟩
    · exact ⟨h1, Or.inl h2⟩

/-- **Lemma 14** (d = 43). `ρ = 0` exactly where `g` has no root mod `p_i` and, at `k₃` even, `w = 1`; and
`dim Sel₂` is even.

Formalized with the hypotheses `pari`, `schaefer`, `reciprocity` and `wParity` of `Lemma14Setting`. Weaker than the
written lemma: Lean proves the reduction to `Ψ` only through those hypotheses, and checks `Ψ` and the claim at the
16,384 cases of the data, not the descent behind them. -/
theorem lemma14_43 (x : Lemma14Setting tables43) :
    (x.selDim = 0 ↔ x.gNoRoot ∧ (x.k3odd ∨ x.w = 0)) ∧ x.selDim % 2 = 0 :=
  lemma14_of x (let h := lemma14_cases_43 x.hc x.hb x.hs x.hX x.hw x.htau; ⟨h.1, h.2.1⟩) frob_ok_43

/-- **Lemma 14** (d = 163), as `lemma14_43` -/
theorem lemma14_163 (x : Lemma14Setting tables163) :
    (x.selDim = 0 ↔ x.gNoRoot ∧ (x.k3odd ∨ x.w = 0)) ∧ x.selDim % 2 = 0 :=
  lemma14_of x (let h := lemma14_cases_163 x.hc x.hb x.hs x.hX x.hw x.htau; ⟨h.1, h.2.1⟩) frob_ok_163

/-! ## (74) and (64) at `n = 1` -/

/-- From Lemma 14 and the floor law: at `n = 1` the floor is `f = 1 + [k₃ even] + 1`, 2 for `U` and 3 for `W`, and
the value is at the floor exactly where `g` has no root and, at `k₃` even, `w = 1`; elsewhere it vanishes or is past
the floor. -/
theorem law74_of {T : InertTables} (x : Lemma14Setting T) (t : Twist) {f : Int}
    (hL : (x.selDim = 0 ↔ x.gNoRoot ∧ (x.k3odd ∨ x.w = 0)) ∧ x.selDim % 2 = 0)
    (lemma3 : x.selDim = 2 * t.rho) (h : Cited t f) :
    ((¬ t.Lzero ∧ t.v2V = f) ↔ x.gNoRoot ∧ (x.k3odd ∨ x.w = 0)) ∧
      (¬ (x.gNoRoot ∧ (x.k3odd ∨ x.w = 0)) → t.Lzero ∨ f + 1 ≤ t.v2V) := by
  have ⟨a, b⟩ := at_floor_iff h
  have hr : t.rho = 0 ↔ x.gNoRoot ∧ (x.k3odd ∨ x.w = 0) := by
    rw [← hL.1, lemma3]; omega
  exact ⟨a.trans hr, fun hn => b (fun h0 => hn (hr.mp h0))⟩

/-- **(74) and (64) where one `𝔭_i` splits in `L`** (d = 43). With `f = 2` for `U` (`k₃` odd) and `f = 3` for `W`
(`k₃` even): `U ≡ 4 (mod 8)` exactly where `g` has no root mod `p_i`, `8 ∣ U` where it has four; `W ≡ 8 (mod 16)`
exactly where `g` has no root and `π_𝔫³ ≡ 1 (mod 4)` (`w = 1`), and `16 ∣ W` elsewhere. At `k = 1` this is (64) where
`g` has no root or four.

Formalized with the hypotheses of `Lemma14Setting`, `Cited` (Burungale–Flach, Cassels, Burungale–Tian) and
`lemma3`, which stands for Lemma 3 (`E_D(K)[2] = 0` at the inert fields, so `dim Sel₂ = 2ρ`). -/
theorem law74_one_split_43 (x : Lemma14Setting tables43) (t : Twist) {f : Int}
    (lemma3 : x.selDim = 2 * t.rho) (h : Cited t f) :
    ((¬ t.Lzero ∧ t.v2V = f) ↔ x.gNoRoot ∧ (x.k3odd ∨ x.w = 0)) ∧
      (¬ (x.gNoRoot ∧ (x.k3odd ∨ x.w = 0)) → t.Lzero ∨ f + 1 ≤ t.v2V) :=
  law74_of x t (lemma14_43 x) lemma3 h

/-- **(74) and (64) where one `𝔭_i` splits in `L`** (d = 163), as `law74_one_split_43` -/
theorem law74_one_split_163 (x : Lemma14Setting tables163) (t : Twist) {f : Int}
    (lemma3 : x.selDim = 2 * t.rho) (h : Cited t f) :
    ((¬ t.Lzero ∧ t.v2V = f) ↔ x.gNoRoot ∧ (x.k3odd ∨ x.w = 0)) ∧
      (¬ (x.gNoRoot ∧ (x.k3odd ∨ x.w = 0)) → t.Lzero ∨ f + 1 ≤ t.v2V) :=
  law74_of x t (lemma14_163 x) lemma3 h

end ThetaLaws.TwoAdic
