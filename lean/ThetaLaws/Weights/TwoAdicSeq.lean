import ThetaLaws.Weights.Dv

/-!
# The class `𝒞` of `proofs/weights-2-adic.md`, Section 7

Sequences `ℕ → α` in a commutative ring `α`, standing for `𝔇`, with `∇f_j = f_{j+1} - f_j`. `InD a f` says
`v(∇^i f_j) ≥ a + i` for every `i`, `j`; `InC f` is the page's `𝒞`: `v(∇^i f) ≥ i`, and `≥ i + 1` at `i ≥ 2`.
-/

namespace ThetaLaws.Weights.TwoAdicSeq

open Lean.Grind ThetaLaws.Weights

variable {α : Type} [CommRing α]

/-- `∇f_j = f_{j+1} - f_j` -/
def nabla (f : Nat → α) (j : Nat) : α := f (j + 1) - f j

/-- `∇^i f` -/
def nab : Nat → (Nat → α) → (Nat → α)
  | 0, f => f
  | i + 1, f => nab i (nabla f)

theorem nab_succ' (i : Nat) (f : Nat → α) : nab (i + 1) f = nabla (nab i f) := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih => show nab (i + 1) (nabla f) = _; rw [ih]; rfl

theorem nab_add (i : Nat) (f g : Nat → α) : nab i (fun j => f j + g j) = fun j => nab i f j + nab i g j := by
  induction i generalizing f g with
  | zero => rfl
  | succ i ih =>
    show nab i (nabla _) = fun j => nab i (nabla f) j + nab i (nabla g) j
    rw [← ih]; congr 1; funext j; simp only [nabla]; grind

theorem nab_const_mul (i : Nat) (c : α) (f : Nat → α) : nab i (fun j => c * f j) = fun j => c * nab i f j := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih =>
    show nab i (nabla _) = fun j => c * nab i (nabla f) j
    rw [← ih]; congr 1; funext j; simp only [nabla]; grind

theorem nab_add_apply (i : Nat) (f g : Nat → α) (j : Nat) :
    nab i (fun j => f j + g j) j = nab i f j + nab i g j := by rw [nab_add]

theorem nab_const_mul_apply (i : Nat) (c : α) (f : Nat → α) (j : Nat) :
    nab i (fun j => c * f j) j = c * nab i f j := by rw [nab_const_mul]

theorem nab_shift (i : Nat) (f : Nat → α) : nab i (fun j => f (j + 1)) = fun j => nab i f (j + 1) := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih => show nab i (nabla _) = fun j => nab i (nabla f) (j + 1); rw [← ih]; rfl

theorem nab_const (i : Nat) (c : α) (j : Nat) : nab (i + 1) (fun _ => c) j = 0 := by
  rw [show nab (i + 1) (fun _ => c) = nab i (fun _ => (0 : α)) by
    show nab i (nabla _) = _; congr 1; funext j; simp only [nabla]; grind]
  rw [show (fun _ => (0 : α)) = fun j => (0 : α) * (fun _ => (0 : α)) j by funext j; grind, nab_const_mul]
  grind

/-- `∇^i (a ρ^j) = a ρ^j (ρ - 1)^i` -/
theorem nab_geom (i : Nat) (a ρ : α) (j : Nat) : nab i (fun j => a * ρ ^ j) j = a * ρ ^ j * (ρ - 1) ^ i := by
  induction i generalizing a with
  | zero => rw [Semiring.pow_zero]; grind [nab]
  | succ i ih =>
    show nab i (nabla _) j = _
    rw [show nabla (fun j => a * ρ ^ j) = fun j => (a * (ρ - 1)) * ρ ^ j by
      funext j; simp only [nabla]; rw [Semiring.pow_succ]; grind, ih, Semiring.pow_succ]
    grind

/-! ## The classes -/

/-- `v(∇^i f_j) ≥ a + i` for every `i`, `j` -/
def InD (a : Nat) (f : Nat → α) : Prop := ∀ i j, Dv (2 : α) (a + i) (nab i f j)

/-- the page's `𝒞`: `v(∇^i f) ≥ i` for every `i`, and `v(∇^i f) ≥ i + 1` for every `i ≥ 2` -/
def InC (f : Nat → α) : Prop := ∀ i j, Dv (2 : α) (i + if 2 ≤ i then 1 else 0) (nab i f j)

theorem InD.add {a : Nat} {f g : Nat → α} (hf : InD a f) (hg : InD a g) : InD a (fun j => f j + g j) := by
  intro i j; rw [nab_add]; exact Dv.add (hf i j) (hg i j)

theorem InD.const_mul {a : Nat} (c : α) {f : Nat → α} (hf : InD a f) : InD a (fun j => c * f j) := by
  intro i j; rw [nab_const_mul]; exact Dv.mul_left c (hf i j)

theorem InD.two_mul {a : Nat} {f : Nat → α} (hf : InD a f) : InD (a + 1) (fun j => 2 * f j) := by
  intro i j; rw [nab_const_mul]
  have := Dv.mul (Dv.pow_self (b := (2 : α)) 1) (hf i j)
  rw [Semiring.pow_one] at this
  exact Dv.mono (by omega) this

theorem InD.mono {a b : Nat} (h : b ≤ a) {f : Nat → α} (hf : InD a f) : InD b f :=
  fun i j => Dv.mono (by omega) (hf i j)

theorem InD.shift {a : Nat} {f : Nat → α} (hf : InD a f) : InD a (fun j => f (j + 1)) := by
  intro i j; rw [nab_shift]; exact hf i (j + 1)

theorem InD.diff {a : Nat} {f : Nat → α} (hf : InD a f) : InD (a + 1) (nabla f) := by
  intro i j; have := hf (i + 1) j; rw [show a + (i + 1) = a + 1 + i by omega] at this; exact this

theorem InD.congr {a : Nat} {f g : Nat → α} (h : ∀ j, f j = g j) (hf : InD a f) : InD a g := by
  rw [show g = f from funext fun j => (h j).symm]; exact hf

/-- the product rule `∇(fg)_j = f_{j+1} ∇g_j + ∇f_j g_j` -/
theorem nabla_mul (f g : Nat → α) (j : Nat) :
    nabla (fun j => f j * g j) j = f (j + 1) * nabla g j + nabla f j * g j := by
  simp only [nabla]; grind

/-- `InD a ⋅ InD b ⊆ InD (a + b)` -/
theorem InD.mul : ∀ (i : Nat) {a b : Nat} {f g : Nat → α}, InD a f → InD b g →
    ∀ j, Dv (2 : α) (a + b + i) (nab i (fun j => f j * g j) j)
  | 0, a, b, f, g, hf, hg, j => by
    have h := Dv.mul (m := a) (n := b) (hf 0 j) (hg 0 j)
    exact h
  | i + 1, a, b, f, g, hf, hg, j => by
    show Dv _ _ (nab i (nabla _) j)
    rw [show nabla (fun j => f j * g j) =
      fun j => (fun j => f (j + 1)) j * (nabla g) j + (nabla f) j * g j from funext (nabla_mul f g), nab_add]
    refine Dv.add ?_ ?_
    · have := InD.mul i hf.shift hg.diff j; rwa [show a + (b + 1) + i = a + b + (i + 1) by omega] at this
    · have := InD.mul i hf.diff hg j; rwa [show a + 1 + b + i = a + b + (i + 1) by omega] at this

theorem InD.mul' {a b : Nat} {f g : Nat → α} (hf : InD a f) (hg : InD b g) : InD (a + b) (fun j => f j * g j) :=
  fun i j => InD.mul i hf hg j

theorem inC_iff (f : Nat → α) : InC f ↔ InD 0 f ∧ InD 3 (nab 2 f) := by
  constructor
  · intro h
    refine ⟨fun i j => Dv.mono (by omega) (h i j), fun i j => ?_⟩
    have := h (i + 2) j
    have e : nab i (nab 2 f) = nab (i + 2) f := by
      clear h this
      induction i generalizing f with
      | zero => rfl
      | succ i ih => show nab i (nabla (nab 2 f)) = nab (i + 2) (nabla f); rw [← ih, nab_succ']; rfl
    rw [e]; simp only [show 2 ≤ i + 2 from by omega, ↓reduceIte] at this
    exact Dv.mono (by omega) this
  · intro ⟨h0, h3⟩ i j
    match i with
    | 0 => simpa using h0 0 j
    | 1 => simpa using h0 1 j
    | i + 2 =>
      have := h3 i j
      have e : nab i (nab 2 f) = nab (i + 2) f := by
        clear h0 h3 this
        induction i generalizing f with
        | zero => rfl
        | succ i ih => show nab i (nabla (nab 2 f)) = nab (i + 2) (nabla f); rw [← ih, nab_succ']; rfl
      rw [e] at this
      simp only [show 2 ≤ i + 2 from by omega, ↓reduceIte]
      exact Dv.mono (by omega) this

/-- `∇²(fg)_j = f_{j+2} ∇²g_j + 2 ∇f_{j+1} ∇g_j + ∇²f_j g_j` -/
theorem nab2_mul (f g : Nat → α) (j : Nat) :
    nab 2 (fun j => f j * g j) j =
      f (j + 2) * nab 2 g j + 2 * (nabla f (j + 1) * nabla g j) + nab 2 f j * g j := by
  show nabla (nabla _) j = f (j + 2) * nabla (nabla g) j + _ + nabla (nabla f) j * g j
  simp only [nabla]; grind

/-! ## Lemma 5 -/

/-- **Lemma 5**, closure under products: `𝒞 ⋅ 𝒞 ⊆ 𝒞`. The page uses Leibniz; here `∇²(fg)` is split as in
`nab2_mul`, and `InD a ⋅ InD b ⊆ InD (a + b)` is proved by induction on the order of the difference. -/
theorem InC.mul {f g : Nat → α} (hf : InC f) (hg : InC g) : InC (fun j => f j * g j) := by
  rw [inC_iff] at hf hg ⊢
  refine ⟨InD.mul' hf.1 hg.1, ?_⟩
  refine InD.congr (fun j => (nab2_mul f g j).symm) ?_
  refine InD.add (InD.add ?_ ?_) ?_
  · have h1 : InD 0 (fun j => f (j + 2)) := hf.1.shift.shift
    exact InD.mul' h1 hg.2
  · have h1 : InD 1 (fun j => nabla f (j + 1)) := hf.1.diff.shift
    have h2 : InD 1 (nabla g) := hg.1.diff
    exact (InD.mul' h1 h2).two_mul
  · exact InD.mul' hf.2 hg.1

/-- **Lemma 5**, closure under sums -/
theorem InC.add {f g : Nat → α} (hf : InC f) (hg : InC g) : InC (fun j => f j + g j) := by
  intro i j; rw [nab_add]; exact Dv.add (hf i j) (hg i j)

theorem InC.const_mul (c : α) {f : Nat → α} (hf : InC f) : InC (fun j => c * f j) := by
  intro i j; rw [nab_const_mul]; exact Dv.mul_left c (hf i j)

theorem InC.congr {f g : Nat → α} (h : ∀ j, f j = g j) (hf : InC f) : InC g := by
  rw [show g = f from funext fun j => (h j).symm]; exact hf

/-- **Lemma 5**, constants lie in `𝒞` -/
theorem InC.const (c : α) : InC (fun _ => c) := by
  intro i j
  match i with
  | 0 => exact Dv.zero_exp _
  | i + 1 => rw [nab_const]; exact Dv.zero _

/-- a sequence with `v(∇^i f) ≥ 2i` lies in `𝒞`; the moments `∫ f ρ̂^j dν` of a `𝔇`-valued measure with
`ρ̂ ≡ 1 (mod 4)` are such, as `∇^i = ∫ f ρ̂^j (ρ̂ - 1)^i dν` -/
theorem InC.of_two_mul {f : Nat → α} (h : ∀ i j, Dv (2 : α) (2 * i) (nab i f j)) : InC f := by
  intro i j; exact Dv.mono (by split <;> omega) (h i j)

/-- **Lemma 5**, `j ↦ a ρ^j` with `ρ = 1 + 4r` lies in `𝒞`: a measure of one atom -/
theorem InC.geom (a r : α) : InC (fun j => a * (1 + 4 * r) ^ j) := by
  apply InC.of_two_mul
  intro i j
  rw [nab_geom, show (1 + 4 * r - 1) = (2 : α) ^ 2 * r by rw [Semiring.pow_two]; grind]
  have : Dv (2 : α) (2 * i) (((2 : α) ^ 2 * r) ^ i) := by
    clear j
    induction i with
    | zero => exact Dv.zero_exp _
    | succ i ih =>
      rw [Semiring.pow_succ]
      have := Dv.mul ih (Dv.self_mul (b := (2 : α)) 2 r)
      rwa [show 2 * i + 2 = 2 * (i + 1) by omega] at this
  exact Dv.mul_left _ this

/-- `G_j = (1 - ρ^j)/2` for `ρ = 1 + 4r`, by `G_0 = 0`, `G_{j+1} = G_j - 2rρ^j` -/
def halfOneSub (r : α) : Nat → α
  | 0 => 0
  | j + 1 => halfOneSub r j - 2 * r * (1 + 4 * r) ^ j

theorem two_halfOneSub (r : α) (j : Nat) : 2 * halfOneSub r j = 1 - (1 + 4 * r) ^ j := by
  induction j with
  | zero => rw [Semiring.pow_zero]; simp only [halfOneSub]; grind
  | succ j ih => simp only [halfOneSub]; rw [Semiring.pow_succ]; grind

/-- `q_j = (1 - κρ^j)/2` for `κ = 1 + 2t`, `ρ = 1 + 4r` -/
def halfSeq (t r : α) (j : Nat) : α := halfOneSub r j - t * (1 + 4 * r) ^ j

/-- `2 q_j = 1 - κρ^j`, so `halfSeq t r` is the page's `(1 - κρ^j)/2` in `𝔇` -/
theorem two_halfSeq (t r : α) (j : Nat) : 2 * halfSeq t r j = 1 - (1 + 2 * t) * (1 + 4 * r) ^ j := by
  simp only [halfSeq]
  have := two_halfOneSub r j
  grind

/-- **Lemma 5**, `j ↦ (1 - cρ^j)/2` lies in `𝒞` for `c ≡ 1 (mod 2)` and `ρ ≡ 1 (mod 4)` -/
theorem InC.halfSeq (t r : α) : InC (halfSeq t r) := by
  have hG : InC (halfOneSub r) := by
    intro i j
    match i with
    | 0 => exact Dv.zero_exp _
    | i + 1 =>
      show Dv _ _ (nab i (nabla _) j)
      rw [show nabla (halfOneSub r) = fun j => (-(2 * r)) * (1 + 4 * r) ^ j by
        funext j; simp only [nabla, halfOneSub]; grind]
      rw [nab_geom, show (1 + 4 * r - 1) = (2 : α) ^ 2 * r by rw [Semiring.pow_two]; grind]
      have h4 : Dv (2 : α) (2 * i) (((2 : α) ^ 2 * r) ^ i) := by
        clear j
        induction i with
        | zero => exact Dv.zero_exp _
        | succ i ih =>
          rw [Semiring.pow_succ]
          have := Dv.mul ih (Dv.self_mul (b := (2 : α)) 2 r)
          rwa [show 2 * i + 2 = 2 * (i + 1) by omega] at this
      have h2 : Dv (2 : α) 1 (-(2 * r)) := ⟨-r, by rw [Semiring.pow_one]; grind⟩
      have := Dv.mul (Dv.mul_right ((1 + 4 * r) ^ j) h2) h4
      exact Dv.mono (by split <;> omega) this
  refine InC.congr (fun j => ?_) (InC.add hG (InC.geom (-t) r))
  simp only [TwoAdicSeq.halfSeq]; grind

/-! ## `(-1)^j` and the operator `T = 2 + ∇` -/

/-- `(-1)^j` -/
def sgn (j : Nat) : α := if j % 2 = 0 then 1 else -1

theorem sgn_succ (j : Nat) : (sgn (j + 1) : α) = -sgn j := by
  simp only [sgn]
  by_cases h : j % 2 = 0
  · rw [if_neg (by omega), if_pos h]
  · rw [if_pos (by omega), if_neg h]; grind

theorem sgn_mul_self (j : Nat) : (sgn j : α) * sgn j = 1 := by
  simp only [sgn]; split <;> grind

theorem sgn_even {j : Nat} (h : j % 2 = 0) : (sgn j : α) = 1 := by simp only [sgn, if_pos h]

theorem sgn_odd {j : Nat} (h : j % 2 = 1) : (sgn j : α) = -1 := by simp only [sgn, if_neg (by omega : ¬ j % 2 = 0)]

/-- `T f = 2f + ∇f`, so `T f_j = f_{j+1} + f_j` -/
def T (f : Nat → α) (j : Nat) : α := 2 * f j + nabla f j

/-- `T^ℓ` -/
def Tpow : Nat → (Nat → α) → (Nat → α)
  | 0, f => f
  | i + 1, f => Tpow i (T f)

theorem Tpow_succ' (i : Nat) (f : Nat → α) : Tpow (i + 1) f = T (Tpow i f) := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih => show Tpow (i + 1) (T f) = _; rw [ih]; rfl

/-- `∇((-1)^j f) = -(-1)^j T f` -/
theorem nabla_sgn (f : Nat → α) (j : Nat) :
    nabla (fun j => sgn j * f j) j = (-1) * (sgn j * T f j) := by
  simp only [nabla, T]; rw [sgn_succ]; grind

/-- `∇^ℓ((-1)^j f) = (-1)^ℓ (-1)^j T^ℓ f` -/
theorem nab_sgn (i : Nat) (f : Nat → α) (j : Nat) :
    nab i (fun j => sgn j * f j) j = sgn i * (sgn j * Tpow i f j) := by
  induction i generalizing f with
  | zero => show sgn j * f j = sgn 0 * (sgn j * f j); rw [sgn_even (by decide : 0 % 2 = 0)]; grind
  | succ i ih =>
    have e : nabla (fun j => sgn j * f j) = fun j => (-1) * (sgn j * T f j) := funext fun j => nabla_sgn f j
    show nab i (nabla _) j = _
    rw [e, nab_const_mul_apply, ih, sgn_succ]
    show _ = _ * (_ * Tpow i (T f) j); grind

theorem InD.tOp {a : Nat} {f : Nat → α} (hf : InD a f) : InD (a + 1) (T f) := by
  refine InD.congr (fun j => ?_) (InD.add hf.two_mul hf.diff); rfl

theorem InD.sgn_mul {a : Nat} {f : Nat → α} (hf : InD a f) : InD a (fun j => sgn j * f j) := by
  intro i j
  induction i generalizing a f with
  | zero => exact Dv.mul_left _ (hf 0 j)
  | succ i ih =>
    have e : TwoAdicSeq.nabla (fun j => sgn j * f j) = fun j => (-1) * (sgn j * TwoAdicSeq.T f j) :=
      funext fun j => nabla_sgn f j
    show Dv _ _ (nab i (TwoAdicSeq.nabla _) j)
    rw [e, nab_const_mul_apply]
    have := ih hf.tOp
    rw [show a + 1 + i = a + (i + 1) by omega] at this
    exact Dv.mul_left _ this

theorem InD.zero_seq (a : Nat) {f : Nat → α} (h : ∀ j, f j = 0) : InD a f := by
  have e : f = fun j => (0 : α) * f j := funext fun j => by rw [h j]; grind
  intro i j; rw [e, nab_const_mul_apply, show (0 : α) * nab i f j = 0 by grind]; exact Dv.zero _

theorem InD.sub {a : Nat} {f g : Nat → α} (hf : InD a f) (hg : InD a g) : InD a (fun j => f j - g j) :=
  InD.congr (fun j => by grind) (hf.add (hg.const_mul (-1)))

theorem InD.dv_mul {m a : Nat} {c : α} (hc : Dv (2 : α) m c) {f : Nat → α} (hf : InD a f) :
    InD (m + a) (fun j => c * f j) := by
  intro i j; rw [nab_const_mul]; have := Dv.mul hc (hf i j); rwa [← Nat.add_assoc] at this

/-! ## Theorem 2 -/

/-- `lin ℓ = ℓ 2^{ℓ-1}`, the coefficient of `∇f` in `T^ℓ f = (2 + ∇)^ℓ f` -/
def lin : Nat → α
  | 0 => 0
  | l + 1 => 2 * lin l + 2 ^ l

theorem lin_dv : ∀ l : Nat, Dv (2 : α) (l - 1) (lin l)
  | 0 => Dv.zero _
  | l + 1 => by
    show Dv _ _ (2 * lin l + 2 ^ l)
    refine Dv.add ?_ (Dv.mono (by omega) (Dv.pow_self l))
    match l with
    | 0 => simp only [lin]; rw [show (2 : α) * 0 = 0 by grind]; exact Dv.zero _
    | k + 1 =>
      have := Dv.mul (Dv.pow_self (b := (2 : α)) 1) (lin_dv (k + 1))
      rw [Semiring.pow_one] at this; exact Dv.mono (by omega) this

/-- at even `ℓ`, `v(ℓ 2^{ℓ-1}) ≥ ℓ` -/
theorem lin_even (k : Nat) : Dv (2 : α) (2 * k) (lin (2 * k)) := by
  induction k with
  | zero => exact Dv.zero _
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    show Dv _ _ (2 * (2 * lin (2 * k) + 2 ^ (2 * k)) + 2 ^ (2 * k + 1))
    have e1 : (2 : α) ^ (2 * k + 1) = 2 ^ (2 * k) * 2 := Semiring.pow_succ _ _
    have e2 : (2 : α) ^ (2 * k + 1 + 1) = 2 ^ (2 * k) * 2 * 2 := by rw [Semiring.pow_succ, Semiring.pow_succ]
    have e3 : (2 : α) ^ 2 = 2 * 2 := Semiring.pow_two _
    rw [show (2 : α) * (2 * lin (2 * k) + 2 ^ (2 * k)) + 2 ^ (2 * k + 1) =
      2 ^ 2 * lin (2 * k) + 2 ^ (2 * k + 1 + 1) by rw [e2, e1, e3]; grind]
    refine Dv.add ?_ (Dv.pow_self _)
    have := Dv.mul (Dv.pow_self (b := (2 : α)) 2) ih
    rwa [show 2 + 2 * k = 2 * k + 1 + 1 by omega] at this

/-- at odd `ℓ`, `v(ℓ 2^{ℓ-1} - 2^{ℓ-1}) ≥ ℓ` -/
theorem lin_odd (k : Nat) : Dv (2 : α) (2 * k + 1) (lin (2 * k + 1) - 2 ^ (2 * k)) := by
  show Dv _ _ (2 * lin (2 * k) + 2 ^ (2 * k) - 2 ^ (2 * k))
  rw [show (2 : α) * lin (2 * k) + 2 ^ (2 * k) - 2 ^ (2 * k) = 2 * lin (2 * k) by grind]
  have := Dv.mul (Dv.pow_self (b := (2 : α)) 1) (lin_even (α := α) k)
  rw [Semiring.pow_one] at this; exact Dv.mono (by omega) this

/-- for `h ∈ 𝒞`, `T^ℓ h ≡ 2^ℓ h + ℓ 2^{ℓ-1} ∇h` with every difference of the remainder in `2^{ℓ+1+i} 𝔇` -/
theorem Tpow_expand {h : Nat → α} (hh : InC h) :
    ∀ l, InD (l + 1) (fun j => Tpow l h j - 2 ^ l * h j - lin l * nabla h j) := by
  rw [inC_iff] at hh
  intro l
  induction l with
  | zero =>
    refine InD.zero_seq _ (fun j => ?_)
    show h j - 2 ^ 0 * h j - 0 * nabla h j = 0; rw [Semiring.pow_zero]; grind
  | succ l ih =>
    have h2 : InD (l + 2) (fun j => lin l * nab 2 h j) := by
      match l with
      | 0 => exact InD.zero_seq _ (fun j => by show (0 : α) * _ = 0; grind)
      | k + 1 => have := InD.dv_mul (lin_dv (α := α) (k + 1)) hh.2; exact this.mono (by omega)
    refine InD.congr (fun j => ?_) (InD.add ih.tOp h2)
    rw [Tpow_succ']
    simp only [T, nabla, lin]
    show _ = 2 * Tpow l h j + (Tpow l h (j + 1) - Tpow l h j) - 2 ^ (l + 1) * h j -
      (2 * lin l + 2 ^ l) * (h (j + 1) - h j)
    simp only [nab, nabla]
    rw [Semiring.pow_succ]; grind

/-- the values of (152): `Z_j = C₀ P_j` at even `j` and `Z_j = C₁ ρ^j P_j` at odd `j`, with `C₁ = κ C₀`,
`κ = 1 + 2t` and `ρ = 1 + 4r`, as in the proof of Theorem 2 -/
def Zseq (C0 t r : α) (P : Nat → α) (j : Nat) : α :=
  if j % 2 = 0 then C0 * P j else (C0 * (1 + 2 * t)) * (1 + 4 * r) ^ j * P j

/-- `Z_j/C₀ = A_j P_j + (-1)^j q_j P_j`, with `q = halfSeq t r` and `A = 1 - q` -/
theorem Zseq_eq (C0 t r : α) (P : Nat → α) (j : Nat) :
    Zseq C0 t r P j = C0 * ((1 - halfSeq t r j) * P j + sgn j * (halfSeq t r j * P j)) := by
  have h2 := two_halfSeq t r j
  simp only [Zseq, sgn]
  split <;> grind

/-- the structure that Theorem 2 uses: `Z_j = C₀ (A_j + (-1)^j B_j)` with `A`, `B ∈ 𝒞` -/
theorem nab_split {C0 : α} {A B : Nat → α} (l j : Nat) :
    nab l (fun j => C0 * (A j + sgn j * B j)) j = C0 * (nab l A j + sgn l * (sgn j * Tpow l B j)) := by
  rw [nab_const_mul_apply, nab_add_apply, nab_sgn]

/-- **Theorem 2 (a)**: `v(∇^ℓ Z_j) ≥ ℓ` at every `ℓ` and `j`, so (152) holds at every even `ℓ` -/
theorem theorem2a {C0 : α} {A B : Nat → α} (hA : InC A) (hB : InC B) (l j : Nat) :
    Dv (2 : α) l (nab l (fun j => C0 * (A j + sgn j * B j)) j) := by
  rw [inC_iff] at hA hB
  have := (InD.const_mul C0 (InD.add hA.1 hB.1.sgn_mul)) l j
  simpa using this

/-- **Theorem 2**, the residue: at `ℓ ≥ 2`,
`∇^ℓ Z_j ≡ (-1)^{ℓ+j} C₀ (2^ℓ B_j + ℓ 2^{ℓ-1} ∇B_j) (mod 2^{ℓ+1})` -/
theorem theorem2_residue {C0 : α} {A B : Nat → α} (hA : InC A) (hB : InC B) {l : Nat} (hl : 2 ≤ l) (j : Nat) :
    Dv (2 : α) (l + 1) (nab l (fun j => C0 * (A j + sgn j * B j)) j -
      C0 * (sgn l * (sgn j * (2 ^ l * B j + lin l * nabla B j)))) := by
  rw [nab_split]
  have h1 : Dv (2 : α) (l + 1) (nab l A j) := by
    have := hA l j; simp only [hl, ↓reduceIte] at this; exact this
  have h2 := (Tpow_expand hB l) 0 j
  simp only [nab, Nat.add_zero] at h2
  have := Dv.mul_left C0 (Dv.add h1 (Dv.mul_left (sgn l * sgn j) h2))
  rw [show C0 * (nab l A j + sgn l * sgn j * (Tpow l B j - 2 ^ l * B j - lin l * nabla B j)) =
    C0 * (nab l A j + sgn l * (sgn j * Tpow l B j)) - C0 * (sgn l * (sgn j * (2 ^ l * B j + lin l * nabla B j)))
    by grind] at this
  exact this

/-- **Theorem 2**, even `ℓ ≥ 2`: `∇^ℓ Z_j ≡ (-1)^j C₀ 2^ℓ B_j (mod 2^{ℓ+1})` -/
theorem theorem2_even {C0 : α} {A B : Nat → α} (hA : InC A) (hB : InC B) (k : Nat) (hk : 1 ≤ k) (j : Nat) :
    Dv (2 : α) (2 * k + 1) (nab (2 * k) (fun j => C0 * (A j + sgn j * B j)) j -
      C0 * (sgn j * (2 ^ (2 * k) * B j))) := by
  have h := theorem2_residue (C0 := C0) hA hB (l := 2 * k) (by omega) j
  rw [sgn_even (by omega)] at h
  have h1 : Dv (2 : α) 1 (nabla B j) := by
    have := hB 1 j; simp only [show ¬ (2 ≤ 1) from by omega, ↓reduceIte] at this; exact this
  have h2 := Dv.mul_left (C0 * sgn j) (Dv.mul (lin_even (α := α) k) h1)
  have := Dv.add h h2
  rw [show nab (2 * k) (fun j => C0 * (A j + sgn j * B j)) j -
      C0 * (1 * (sgn j * (2 ^ (2 * k) * B j + lin (2 * k) * nabla B j))) +
      C0 * sgn j * (lin (2 * k) * nabla B j) =
    nab (2 * k) (fun j => C0 * (A j + sgn j * B j)) j - C0 * (sgn j * (2 ^ (2 * k) * B j)) by grind] at this
  exact this

/-- **Theorem 2**, odd `ℓ ≥ 3`: `∇^ℓ Z_j ≡ -(-1)^j C₀ 2^{ℓ-1} (B_{j+1} + B_j) (mod 2^{ℓ+1})` -/
theorem theorem2_odd {C0 : α} {A B : Nat → α} (hA : InC A) (hB : InC B) (k : Nat) (hk : 1 ≤ k) (j : Nat) :
    Dv (2 : α) (2 * k + 2) (nab (2 * k + 1) (fun j => C0 * (A j + sgn j * B j)) j +
      C0 * (sgn j * (2 ^ (2 * k) * (B (j + 1) + B j)))) := by
  have h := theorem2_residue (C0 := C0) hA hB (l := 2 * k + 1) (by omega) j
  rw [sgn_odd (by omega)] at h
  have h1 : Dv (2 : α) 1 (nabla B j) := by
    have := hB 1 j; simp only [show ¬ (2 ≤ 1) from by omega, ↓reduceIte] at this; exact this
  have h2 := Dv.mul_left (C0 * sgn j) (Dv.mul (lin_odd (α := α) k) h1)
  have := Dv.sub h h2
  rw [show nab (2 * k + 1) (fun j => C0 * (A j + sgn j * B j)) j -
      C0 * (-1 * (sgn j * (2 ^ (2 * k + 1) * B j + lin (2 * k + 1) * nabla B j))) -
      C0 * sgn j * ((lin (2 * k + 1) - 2 ^ (2 * k)) * nabla B j) =
    nab (2 * k + 1) (fun j => C0 * (A j + sgn j * B j)) j + C0 * (sgn j * (2 ^ (2 * k) * (B (j + 1) + B j)))
    by simp only [nabla]; rw [Semiring.pow_succ]; grind] at this
  exact this

end ThetaLaws.Weights.TwoAdicSeq
