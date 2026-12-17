import ThetaLaws.TwoAdic.Lemma11Dual
import ThetaLaws.TwoAdic.Lemma11Sign
import ThetaLaws.TwoAdic.RankBridge
import ThetaLaws.TwoAdic.Floor

/-!
# Lemma 11 and (83), (84), (85), (93)–(102), (118) at `d = 7`

`Lemma11Setting` is one `𝔫`: the line and side of `cases7` and its class of the sums, the bits and symbols `β`, and
the dimensions of `Sel_(z₇)`, `Sel_(z̄₇)` and `Sel₂`, with two named hypotheses: the splitting of `Sel₂` as an
`𝒪`-module and the identification of each Selmer group with the kernel of its matrix (Schaefer, reciprocity and the
point search). `lemma11` proves `dim Sel_(z₇) = dim Sel_(z̄₇)` and `dim Sel_(z₇) + δ = 1 + k + q − rank R`, with the
rank of `F2.lean`, so `dim Sel_(z₇) = 1 + corank R`. `redei7_law` joins it with `Cited` and Lemma 3 (as
`dim Sel₂ = 2 + 2ρ`): `ρ = corank R`, the value is at the floor exactly where `rank R = k + q − δ`, and elsewhere it
vanishes or is at least the floor plus `ρ`. That is (93)–(102) at `u` and `ū`, (83) and (84) at `u = 1` (`t = 0`,
no border, `R = M`), and (85) and (118) at `d = 7` from the last part.
-/

namespace ThetaLaws.TwoAdic

/-- the realized page matrix's rank -/
def Case7.rankR (c : Case7) (β : Bits7) : Nat := rankF c.page (c.real β)

theorem Case7.iso_lt (c : Case7) : c.iso < 2 := by unfold Case7.iso; split <;> decide

theorem Case7.page_pq (c : Case7) : c.page.p = c.page.q := by
  simp [Case7.page, page7, mk7, Form.p, Form.q]

/-- the facts of `cases7` the assembly uses: `δ ≤ 1`, and both `iso` of the case's class among the dual cases -/
def Case7.facts (c : Case7) : Bool :=
  c.dl ≤ 1 && [0, 1].all fun iso =>
    duals7.any fun d => d.law == c.law && d.u == c.u && d.k3odd == c.k3odd && d.S == c.S && d.iso == iso

theorem cases7_facts : ∀ c ∈ cases7, c.facts = true := by
  have : cases7.all Case7.facts = true := by decide +kernel
  exact fun c hc => List.all_eq_true.mp this c hc

theorem dual_of_case {c : Case7} (hc : c ∈ cases7) {iso : Nat} (hi : iso < 2) :
    ∃ d ∈ duals7, d.u = c.u ∧ d.k3odd = c.k3odd ∧ d.S = c.S ∧ d.iso = iso := by
  have h := cases7_facts c hc
  simp only [Case7.facts, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  have hm : iso ∈ [0, 1] := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h0 | h1
    · simp [Nat.lt_one_iff.mp h0]
    · simp [h1]
  obtain ⟨d, hd, ⟨⟨⟨⟨_, hu⟩, hk⟩, hS⟩, hi'⟩⟩ := h.2 iso hm
  exact ⟨d, hd, hu, hk, hS, hi'⟩

theorem pow2_inj {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hab; omega
  · exact hab
  · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hab; omega

/-- One `𝔫` of Lemma 11: the line, side and class of the sums, the bits and symbols, and the Selmer dimensions. -/
structure Lemma11Setting where
  c : Case7
  hc : c ∈ cases7
  β : Bits7
  hS : β.sums = c.S
  /-- `dim Sel_(z₇)` at `iso = 0` and `dim Sel_(z̄₇)` at `iso = 1` -/
  sel : Nat → Nat
  /-- `dim Sel₂(E_D/K)` -/
  selDim : Nat
  /-- **`𝒪`-modules**: `E[2] = E[z₇] ⊕ E[z̄₇]` and `E/2E = E/z₇E ⊕ E/z̄₇E`, so `Sel₂ = Sel_(z₇) ⊕ Sel_(z̄₇)` -/
  split : selDim = sel 0 + sel 1
  /-- **Schaefer and reciprocity**: the proof of Lemma 11, that `Sel_(z₇)` (`iso = 0`) and `Sel_(z̄₇)` (`iso = 1`)
  are the kernels of the matrices of `redei7.selmer_form` at the line's sign choice `t`, realized with their own
  row sums.
  It stands for the image `⟨δ⟩` at each `𝔭_i`, the symbols of `−1, z₇, z̄₇, √−7` by Hilbert reciprocity, and the
  images at 2 and 7, of orders 4, 2, 2 and 2, 4, 2 by Schaefer's Lemma 3.8
  ([arXiv:1507.08324](https://arxiv.org/abs/1507.08324)), found by `heegner33.py`'s point search and exported in
  `Redei7Data.lean`. `lemma11_sign` gives the same kernels at `t = a, a'`. -/
  schaefer : ∀ iso, iso < 2 →
    2 ^ sel iso = kerN (selmer7 c.u c.k3odd c.t c.S iso) (β.real (vec7 c.t) (selmer7 c.u c.k3odd c.t c.S iso).s)

/-- **Lemma 11**: `dim Sel_(z₇) = dim Sel_(z̄₇)`, `dim Sel₂ = 2 dim Sel_(z₇)`, and
`dim Sel_(z₇) + δ = 1 + k + q − rank R`, so `dim Sel₂ = 2 + 2 corank R` -/
theorem lemma11 (x : Lemma11Setting) :
    x.sel 0 = x.sel 1 ∧ x.selDim = 2 * x.sel 0 ∧
      x.sel 0 + x.c.dl = 1 + (x.β.k + x.c.page.q - x.c.rankR x.β) ∧ x.c.rankR x.β ≤ x.β.k + x.c.page.q := by
  obtain ⟨c, hc, β, hS, sel, selDim, split, schaeferT⟩ := x
  simp only
  -- the kernels at `t = a, a'` are those at the line's `t`
  have schaefer : ∀ t ∈ [c.t, "a0", "a1"], ∀ iso, iso < 2 →
      2 ^ sel iso = kerN (selmer7 c.u c.k3odd t c.S iso) (β.real (vec7 t) (selmer7 c.u c.k3odd t c.S iso).s) := by
    intro t ht iso hi
    rw [lemma11_sign c hc β hS ht hi, ← lemma11_sign c hc β hS (t := c.t) (by simp) hi]
    exact schaeferT iso hi
  have hdl : c.dl ≤ 1 := by
    have h := cases7_facts c hc
    simp only [Case7.facts, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  have hiso := c.iso_lt
  -- the line's Selmer matrix against the page
  have hchk := lemma11_cases c hc
  simp only [Case7.check, Bool.and_eq_true, beq_iff_eq] at hchk
  have e1 := schaefer c.t (by simp) c.iso hiso
  have hsel : selmer7 c.u c.k3odd c.t c.S c.iso = c.selmer c.iso := rfl
  rw [hsel, hchk.1] at e1
  have e2 := lemma11_count c hc β hS
  unfold Case7.real at e2
  rw [← e1] at e2
  obtain ⟨hk, hr⟩ := kerN_rank c.page (c.real β)
  unfold Case7.real at hk hr
  rw [hk, ← Nat.pow_add, c.page_pq] at e2
  have hz := pow2_inj e2
  have hkk : (β.real (vec7 c.t) c.page.s).k = β.k := rfl
  rw [hkk] at hz hr
  -- the dual: the other `iso` has the same dimension
  have hsame : ∀ iso, iso < 2 → sel iso = sel (1 - iso) := by
    intro iso hi
    obtain ⟨d, hd, hu, hk3, hdS, hdi⟩ := dual_of_case hc hi
    have ed := lemma11_dual d hd β (by rw [hS, hdS])
    have l := schaefer "a0" (by simp) iso hi
    have r := schaefer "a1" (by simp) (1 - iso) (by omega)
    have hl : d.left = selmer7 c.u c.k3odd "a0" c.S iso := by simp [Dual7.left, hu, hk3, hdS, hdi]
    have hr' : d.right = selmer7 c.u c.k3odd "a1" c.S (1 - iso) := by simp [Dual7.right, hu, hk3, hdS, hdi]
    rw [hl, hr', ← l, ← r] at ed
    exact pow2_inj ed
  have h01 : sel 0 = sel 1 := hsame 0 (by decide)
  have hc' : sel c.iso = sel 0 := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hiso with h0 | h1
    · rw [Nat.lt_one_iff.mp h0]
    · rw [h1, h01]
  refine ⟨h01, by rw [split, h01]; omega, ?_, ?_⟩
  · unfold Case7.rankR Case7.real
    rw [← hc', hz]
    omega
  · unfold Case7.rankR Case7.real
    rw [← c.page_pq]
    exact hr

/-- **(93)–(102) at `u` and `ū`, (83), (84), (85), and (118) at `d = 7`**: with `dim Sel₂ = 2 + 2ρ` (Lemma 3 and the
definition of `ρ`) and the cited theorems at the floor `f` of the line, `ρ = corank R = k + q − δ − rank R`; the
value is at the floor exactly where `rank R = k + q − δ`; and where `L ≠ 0`, `v₂ ≥ f + corank R`. Formalized with the
hypotheses of `Lemma11Setting` and `Cited`. -/
theorem redei7_law (x : Lemma11Setting) (t : Twist) {f : Int} (lemma3 : x.selDim = 2 + 2 * t.rho) (h : Cited t f) :
    t.rho = x.β.k + x.c.page.q - x.c.dl - x.c.rankR x.β ∧
      ((¬ t.Lzero ∧ t.v2V = f) ↔ x.c.rankR x.β = x.β.k + x.c.page.q - x.c.dl) ∧
      (t.Lzero ∨ f + (x.β.k + x.c.page.q - x.c.dl - x.c.rankR x.β : Nat) ≤ t.v2V) := by
  obtain ⟨_, hdbl, hcount, hle⟩ := lemma11 x
  have hdl : x.c.dl ≤ 1 := by
    have h := cases7_facts x.c x.hc
    simp only [Case7.facts, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  have hrho : t.rho = x.β.k + x.c.page.q - x.c.dl - x.c.rankR x.β := by omega
  refine ⟨hrho, ?_, ?_⟩
  · rw [(at_floor_iff h).1]
    omega
  · rw [← hrho]
    exact past_floor h (Nat.le_refl _)

/-- the lines of `cases7`: both sides of (93)–(95), (97)–(99), (101), (102), one side of (83), (84), (96), (100) -/
theorem cases7_laws : (cases7.map (·.law)).eraseDups = [83, 84, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] := by
  decide +kernel

end ThetaLaws.TwoAdic
