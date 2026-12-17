import ThetaLaws.TwoAdic.Lemma15Cases

/-!
# (69)–(71), (75), (76), (88)–(92)

`proofs/two-adic.md`, the proof of (69)–(71), (75), (76), (88)–(92): by (125) the value is at the floor exactly where
`ρ = 0`, and elsewhere it vanishes or is at least the floor plus `ρ`; with Lemma 15 that is each law. Each theorem here
joins a check of `Lemma15Cases` with `Lemma15Setting` and `Cited`. For a sign law the sign `ν` is one function on
classes of `ϖ`, for every `𝔫` of the field; the generator `εϖ` (`e < 8`) has classes `c ^^^ c(ε)`, `b ^^^ b(ε)` and
spin `s ^^^ (σε, ϖ)_𝔔`.
-/

namespace ThetaLaws.TwoAdic

/-- A sign law with `ρ = 0`, with one `ν` for every `𝔫` of the field: in the law's setting, at every generator `εϖ`,
`v₂(V) = f ⟺ s(εϖ) X' = ν(εϖ)` -/
def SignZeroLaw (T : InertTables) (L : SignLaw) : Prop :=
  ∃ ν : Nat → Bool, ∀ (x : Lemma15Setting T) (t : Twist) (f : Int), x.selDim = 2 * t.rho → Cited t f →
    L.dom T x.c x.b x.lawX x.w x.tau = true → ∀ e < 8,
      ((¬ t.Lzero ∧ t.v2V = f) ↔ (x.s ^^^ x.lawX ^^^ T.hil (T.unitS.getD e 0) x.c == 1) =
        ν (T.key L.mod4 (x.c ^^^ T.unitC.getD e 0) (x.b ^^^ T.unitB.getD e 0)))

/-- A sign law with `ρ ≥ k`, with one `ν` for every `𝔫` of the field: in the law's setting, at every generator `εϖ`
with `s(εϖ) X' = ν(εϖ)`, the value vanishes or `v₂(V) ≥ f + k` -/
def SignPastLaw (T : InertTables) (L : SignLaw) (k : Nat) : Prop :=
  ∃ ν : Nat → Bool, ∀ (x : Lemma15Setting T) (t : Twist) (f : Int), x.selDim = 2 * t.rho → Cited t f →
    L.dom T x.c x.b x.lawX x.w x.tau = true → ∀ e < 8,
      (x.s ^^^ x.lawX ^^^ T.hil (T.unitS.getD e 0) x.c == 1) =
        ν (T.key L.mod4 (x.c ^^^ T.unitC.getD e 0) (x.b ^^^ T.unitB.getD e 0)) → t.Lzero ∨ f + k ≤ t.v2V

theorem signZeroLaw {T : InertTables} {tab : List Nat} {L : SignLaw} {line : Nat × Nat × Nat × Nat}
    (hm : psiMatches T tab unitClasses = true) (hc : signCheck T tab L line = true) (hi : L.iff = true)
    (ht : L.target = (· == 0)) : SignZeroLaw T L :=
  ⟨fun k => bit (solveNu T tab L) k == 1,
    fun x t _ l3 h hd _ he => lawSignZero_of (signLawHolds_of hm hc).2 hi ht x t l3 h hd he⟩

theorem signPastLaw {T : InertTables} {tab : List Nat} {L : SignLaw} {line : Nat × Nat × Nat × Nat} {k : Nat}
    (hm : psiMatches T tab unitClasses = true) (hc : signCheck T tab L line = true) (hi : L.iff = false)
    (ht : L.target = (k ≤ ·)) : SignPastLaw T L k :=
  ⟨fun k => bit (solveNu T tab L) k == 1,
    fun x t _ l3 h hd _ he hs => lawSignPast_of (signLawHolds_of hm hc).2 hi ht x t l3 h hd he hs⟩

/-- **(69) and the first line of (89)** (d = 11): `w = −1`, `λ_i³ ≡ −1 (mod 4)`, `ν` mod `4√−d`. Formalized with the hypotheses of
`Lemma15Setting`, `Cited` and `lemma3`. -/
theorem law69_law_11 : SignZeroLaw tables11 law69 :=
  signZeroLaw psi_tab11 law69_11 rfl rfl

/-- **(89), second line** (d = 11): `w = −1`, `λ_i³ ≡ 1 (mod 4)`, `ν` mod `4√−d`. Formalized with the hypotheses of
`Lemma15Setting`, `Cited` and `lemma3`. -/
theorem law89b_law_11 : SignZeroLaw tables11 law89b :=
  signZeroLaw psi_tab11 law89b_11 rfl rfl

/-- **(89), third line** (d = 11): `w = −1`, `p_i ≡ 3 (mod 4)`, `ν` mod `4√−d`. Formalized with the hypotheses of
`Lemma15Setting`, `Cited` and `lemma3`. -/
theorem law89c_law_11 : SignZeroLaw tables11 law89c :=
  signZeroLaw psi_tab11 law89c_11 rfl rfl

/-- **(75), first line, and (65) at one prime** (d = 11): `k₃` odd, `p_i ≡ 3 (mod 4)`, `ν` mod 4. Formalized with the hypotheses of
`Lemma15Setting`, `Cited` and `lemma3`. -/
theorem law75a_law_11 : SignZeroLaw tables11 law75a :=
  signZeroLaw psi_tab11 law75a_11 rfl rfl

/-- **(75), second line** (d = 11): `k₃` odd, `p_i ≡ 1 (mod 4)`, `ν` mod 4. Formalized with the hypotheses of
`Lemma15Setting`, `Cited` and `lemma3`. -/
theorem law75b_law_11 : SignZeroLaw tables11 law75b :=
  signZeroLaw psi_tab11 law75b_11 rfl rfl

/-- **(91)** (d = 11): one prime, `w = 1`, `G_d` with four roots; `v₂ ≥ f + 2` where `s = ν`, `ν` mod 4. Formalized with the hypotheses of `Lemma15Setting`, `Cited` and
`lemma3`. -/
theorem law91_law_11 : SignPastLaw tables11 law91 2 :=
  signPastLaw psi_tab11 law91_11 rfl rfl

/-- **(88), and (70) at one prime** (d = 11): at `w = 1`, `v₂(V) = f` exactly where `G_d` has no root mod `p_i`.
Formalized with the hypotheses of `Lemma15Setting`, `Cited` and `lemma3`. -/
theorem law88_11 (x : Lemma15Setting tables11) (t : Twist) {f : Int} (lemma3 : x.selDim = 2 * t.rho)
    (h : Cited t f) (hw : x.w = 0) :
    ((¬ t.Lzero ∧ t.v2V = f) ↔ ¬ x.fourRoots) ∧ (x.fourRoots → t.Lzero ∨ f + 1 ≤ t.v2V) :=
  law88_of (ruleHolds_of psi_tab11 dom88_11).2 x t lemma3 h hw

/-- **(69) and the first line of (89)** (d = 19): `w = −1`, `λ_i³ ≡ −1 (mod 4)`, `ν` mod `4√−d`. Formalized with the hypotheses of
`Lemma15Setting`, `Cited` and `lemma3`. -/
theorem law69_law_19 : SignZeroLaw tables19 law69 :=
  signZeroLaw psi_tab19 law69_19 rfl rfl

/-- **(89), second line** (d = 19): `w = −1`, `λ_i³ ≡ 1 (mod 4)`, `ν` mod `4√−d`. Formalized with the hypotheses of
`Lemma15Setting`, `Cited` and `lemma3`. -/
theorem law89b_law_19 : SignZeroLaw tables19 law89b :=
  signZeroLaw psi_tab19 law89b_19 rfl rfl

/-- **(89), third line** (d = 19): `w = −1`, `p_i ≡ 3 (mod 4)`, `ν` mod `4√−d`. Formalized with the hypotheses of
`Lemma15Setting`, `Cited` and `lemma3`. -/
theorem law89c_law_19 : SignZeroLaw tables19 law89c :=
  signZeroLaw psi_tab19 law89c_19 rfl rfl

/-- **(75), first line, and (65) at one prime** (d = 19): `k₃` odd, `p_i ≡ 3 (mod 4)`, `ν` mod 4. Formalized with the hypotheses of
`Lemma15Setting`, `Cited` and `lemma3`. -/
theorem law75a_law_19 : SignZeroLaw tables19 law75a :=
  signZeroLaw psi_tab19 law75a_19 rfl rfl

/-- **(75), second line** (d = 19): `k₃` odd, `p_i ≡ 1 (mod 4)`, `ν` mod 4. Formalized with the hypotheses of
`Lemma15Setting`, `Cited` and `lemma3`. -/
theorem law75b_law_19 : SignZeroLaw tables19 law75b :=
  signZeroLaw psi_tab19 law75b_19 rfl rfl

/-- **(91)** (d = 19): one prime, `w = 1`, `G_d` with four roots; `v₂ ≥ f + 2` where `s = ν`, `ν` mod 4. Formalized with the hypotheses of `Lemma15Setting`, `Cited` and
`lemma3`. -/
theorem law91_law_19 : SignPastLaw tables19 law91 2 :=
  signPastLaw psi_tab19 law91_19 rfl rfl

/-- **(88), and (70) at one prime** (d = 19): at `w = 1`, `v₂(V) = f` exactly where `G_d` has no root mod `p_i`.
Formalized with the hypotheses of `Lemma15Setting`, `Cited` and `lemma3`. -/
theorem law88_19 (x : Lemma15Setting tables19) (t : Twist) {f : Int} (lemma3 : x.selDim = 2 * t.rho)
    (h : Cited t f) (hw : x.w = 0) :
    ((¬ t.Lzero ∧ t.v2V = f) ↔ ¬ x.fourRoots) ∧ (x.fourRoots → t.Lzero ∨ f + 1 ≤ t.v2V) :=
  law88_of (ruleHolds_of psi_tab19 dom88_19).2 x t lemma3 h hw

/-- **(69) and the first line of (89)** (d = 67): `w = −1`, `λ_i³ ≡ −1 (mod 4)`, `ν` mod `4√−d`. Formalized with the hypotheses of
`Lemma15Setting`, `Cited` and `lemma3`. -/
theorem law69_law_67 : SignZeroLaw tables67 law69 :=
  signZeroLaw psi_tab67 law69_67 rfl rfl

/-- **(89), second line** (d = 67): `w = −1`, `λ_i³ ≡ 1 (mod 4)`, `ν` mod `4√−d`. Formalized with the hypotheses of
`Lemma15Setting`, `Cited` and `lemma3`. -/
theorem law89b_law_67 : SignZeroLaw tables67 law89b :=
  signZeroLaw psi_tab67 law89b_67 rfl rfl

/-- **(89), third line** (d = 67): `w = −1`, `p_i ≡ 3 (mod 4)`, `ν` mod `4√−d`. Formalized with the hypotheses of
`Lemma15Setting`, `Cited` and `lemma3`. -/
theorem law89c_law_67 : SignZeroLaw tables67 law89c :=
  signZeroLaw psi_tab67 law89c_67 rfl rfl

/-- **(75), first line, and (65) at one prime** (d = 67): `k₃` odd, `p_i ≡ 3 (mod 4)`, `ν` mod 4. Formalized with the hypotheses of
`Lemma15Setting`, `Cited` and `lemma3`. -/
theorem law75a_law_67 : SignZeroLaw tables67 law75a :=
  signZeroLaw psi_tab67 law75a_67 rfl rfl

/-- **(75), second line** (d = 67): `k₃` odd, `p_i ≡ 1 (mod 4)`, `ν` mod 4. Formalized with the hypotheses of
`Lemma15Setting`, `Cited` and `lemma3`. -/
theorem law75b_law_67 : SignZeroLaw tables67 law75b :=
  signZeroLaw psi_tab67 law75b_67 rfl rfl

/-- **(91)** (d = 67): one prime, `w = 1`, `G_d` with four roots; `v₂ ≥ f + 2` where `s = ν`, `ν` mod 4. Formalized with the hypotheses of `Lemma15Setting`, `Cited` and
`lemma3`. -/
theorem law91_law_67 : SignPastLaw tables67 law91 2 :=
  signPastLaw psi_tab67 law91_67 rfl rfl

/-- **(88), and (70) at one prime** (d = 67): at `w = 1`, `v₂(V) = f` exactly where `G_d` has no root mod `p_i`.
Formalized with the hypotheses of `Lemma15Setting`, `Cited` and `lemma3`. -/
theorem law88_67 (x : Lemma15Setting tables67) (t : Twist) {f : Int} (lemma3 : x.selDim = 2 * t.rho)
    (h : Cited t f) (hw : x.w = 0) :
    ((¬ t.Lzero ∧ t.v2V = f) ↔ ¬ x.fourRoots) ∧ (x.fourRoots → t.Lzero ∨ f + 1 ≤ t.v2V) :=
  law88_of (ruleHolds_of psi_tab67 dom88_67).2 x t lemma3 h hw

/-- **(71), first line** (d = 43): one prime, `w = 1`, `g` with roots; `v₂ ≥ f + 2` where `s = ν`, `ν` mod `4√−d`. Formalized with the hypotheses of `Lemma15Setting`,
`Cited` and `lemma3`. -/
theorem law71a_law_43 : SignPastLaw tables43 law71a 2 :=
  signPastLaw psi_tab43 law71a_43 rfl rfl

/-- **(76), first line, and (66) at one prime** (d = 43): `k₃` odd, `g` with roots, `p_i ≡ 3 (mod 4)`; `v₂ ≥ f + 2` where `s X' = ν`, `ν` mod 4. Formalized with the hypotheses of `Lemma15Setting`,
`Cited` and `lemma3`. -/
theorem law76a_law_43 : SignPastLaw tables43 law76a 2 :=
  signPastLaw psi_tab43 law76a_43 rfl rfl

/-- **(76), second line** (d = 43): `k₃` odd, `g` with roots, `p_i ≡ 1 (mod 4)`; `v₂ ≥ f + 2` where `s X' = ν`, `ν` mod 4. Formalized with the hypotheses of `Lemma15Setting`,
`Cited` and `lemma3`. -/
theorem law76b_law_43 : SignPastLaw tables43 law76b 2 :=
  signPastLaw psi_tab43 law76b_43 rfl rfl

/-- **(92)** (d = 43): one prime, `w = −1`, `g` with roots, `G_d` with four; `v₂ ≥ f + 3` where `s = ν`, `ν` mod 4. Formalized with the hypotheses of `Lemma15Setting`,
`Cited` and `lemma3`. -/
theorem law92_law_43 : SignPastLaw tables43 law92 3 :=
  signPastLaw psi_tab43 law92_43 rfl rfl

/-- **(90), and the second line of (71) at one prime** (d = 43): at `w = −1` where `g` has roots and `G_d` four,
the value vanishes or `v₂(V) ≥ f + 2`. Formalized with the hypotheses of `Lemma15Setting`, `Cited` and `lemma3`. -/
theorem law90_43 (x : Lemma15Setting tables43) (t : Twist) {f : Int} (lemma3 : x.selDim = 2 * t.rho)
    (h : Cited t f) (hw : x.w = 1) (hg : ¬ x.gNoRoot) (h4 : x.fourRoots) : t.Lzero ∨ f + 2 ≤ t.v2V :=
  law90_of (ruleHolds_of psi_tab43 dom90_43).2 x t lemma3 h hw hg h4

/-- **(71), first line** (d = 163): one prime, `w = 1`, `g` with roots; `v₂ ≥ f + 2` where `s = ν`, `ν` mod `4√−d`. Formalized with the hypotheses of `Lemma15Setting`,
`Cited` and `lemma3`. -/
theorem law71a_law_163 : SignPastLaw tables163 law71a 2 :=
  signPastLaw psi_tab163 law71a_163 rfl rfl

/-- **(76), first line, and (66) at one prime** (d = 163): `k₃` odd, `g` with roots, `p_i ≡ 3 (mod 4)`; `v₂ ≥ f + 2` where `s X' = ν`, `ν` mod 4. Formalized with the hypotheses of `Lemma15Setting`,
`Cited` and `lemma3`. -/
theorem law76a_law_163 : SignPastLaw tables163 law76a 2 :=
  signPastLaw psi_tab163 law76a_163 rfl rfl

/-- **(76), second line** (d = 163): `k₃` odd, `g` with roots, `p_i ≡ 1 (mod 4)`; `v₂ ≥ f + 2` where `s X' = ν`, `ν` mod 4. Formalized with the hypotheses of `Lemma15Setting`,
`Cited` and `lemma3`. -/
theorem law76b_law_163 : SignPastLaw tables163 law76b 2 :=
  signPastLaw psi_tab163 law76b_163 rfl rfl

/-- **(92)** (d = 163): one prime, `w = −1`, `g` with roots, `G_d` with four; `v₂ ≥ f + 3` where `s = ν`, `ν` mod 4. Formalized with the hypotheses of `Lemma15Setting`,
`Cited` and `lemma3`. -/
theorem law92_law_163 : SignPastLaw tables163 law92 3 :=
  signPastLaw psi_tab163 law92_163 rfl rfl

/-- **(90), and the second line of (71) at one prime** (d = 163): at `w = −1` where `g` has roots and `G_d` four,
the value vanishes or `v₂(V) ≥ f + 2`. Formalized with the hypotheses of `Lemma15Setting`, `Cited` and `lemma3`. -/
theorem law90_163 (x : Lemma15Setting tables163) (t : Twist) {f : Int} (lemma3 : x.selDim = 2 * t.rho)
    (h : Cited t f) (hw : x.w = 1) (hg : ¬ x.gNoRoot) (h4 : x.fourRoots) : t.Lzero ∨ f + 2 ≤ t.v2V :=
  law90_of (ruleHolds_of psi_tab163 dom90_163).2 x t lemma3 h hw hg h4

end ThetaLaws.TwoAdic
