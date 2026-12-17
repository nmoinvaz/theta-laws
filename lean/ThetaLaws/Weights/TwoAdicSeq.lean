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
  · simp only [show ¬ ((j + 1) % 2 = 0) from by omega, h, ↓reduceIte]
  · simp only [show (j + 1) % 2 = 0 from by omega, h, ↓reduceIte]; grind

theorem sgn_mul_self (j : Nat) : (sgn j : α) * sgn j = 1 := by
  simp only [sgn]; split <;> grind

theorem sgn_even {j : Nat} (h : j % 2 = 0) : (sgn j : α) = 1 := by simp only [sgn, h, ↓reduceIte]

theorem sgn_odd {j : Nat} (h : j % 2 = 1) : (sgn j : α) = -1 := by
  simp only [sgn, show ¬ (j % 2 = 0) from by omega, ↓reduceIte]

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

/-! ## `M ∈ 𝒞` from the measure -/

theorem InC.list_sum {β : Type} (F : β → Nat → α) :
    ∀ L : List β, (∀ x ∈ L, InC (F x)) → InC (fun j => (L.map (fun x => F x j)).sum)
  | [], _ => InC.congr (fun j => by simp) (InC.const 0)
  | x :: L, h => InC.congr (fun j => by simp) (InC.add (h x (by simp)) (InC.list_sum F L (fun y hy => h y (by simp [hy]))))

theorem InC.list_prod {β : Type} (F : β → Nat → α) :
    ∀ L : List β, (∀ x ∈ L, InC (F x)) → InC (fun j => (L.map (fun x => F x j)).prod)
  | [], _ => InC.congr (fun j => by simp) (InC.const 1)
  | x :: L, h => InC.congr (fun j => by simp) (InC.mul (h x (by simp)) (InC.list_prod F L (fun y hy => h y (by simp [hy]))))

/-- **Hypothesis**, standing for Hida–Tilouine, *Anti-cyclotomic Katz p-adic L-functions and congruence modules*,
Ann. Sci. ÉNS 26 (1993), Theorem 5.1 and (5.6a) at `p = 2`
([numdam](https://www.numdam.org/article/ASENS_1993_4_26_2_189_0.pdf)), with Lemmas 0 and 1 of
`proofs/weights-2-adic.md`: the inclusion–exclusion of Lemma 2 for all `λ_{u,0} ψ^j` at once. `M l` is
`j ↦ Y(λ ψ^j)/2^{|S|}`. `mom l` is `j ↦ ±∫ λ̂_∅ ψ̂^j ∏_t (1 - η̂_t)/2 dμ`, whose `i`-th difference
`∫ ⋯ ψ̂^j (ψ̂ - 1)^i dμ` has `v ≥ 2i` as `μ` is `𝔇`-valued and `ψ̂ ≡ 1 (mod 4)`. Each term `(s, F, T)` is
`s ∏_{(t, r) ∈ F} (1 - (1 + 2t)(1 + 4r)^j)/2 ⋅ M_T(j)`, with `c_t = 1 + 2t` and `ψ(t) = 1 + 4r`. -/
structure HidaTilouineSeqIE (α Λ : Type) [CommRing α] where
  size : Λ → Nat
  M : Λ → Nat → α
  mom : Λ → Nat → α
  mom_dv : ∀ l i j, Dv (2 : α) (2 * i) (nab i (mom l) j)
  terms : Λ → List (α × List (α × α) × Λ)
  term_size : ∀ l, ∀ x ∈ terms l, size x.2.2 < size l
  eq : ∀ l j, M l j = mom l j +
    ((terms l).map (fun x => x.1 * ((x.2.1.map (fun pr => halfSeq pr.1 pr.2 j)).prod * M x.2.2 j))).sum

/-- **Lemma 5**, `(M_j) ∈ 𝒞`, by induction on `|S|` -/
theorem HidaTilouineSeqIE.inC {Λ : Type} (H : HidaTilouineSeqIE α Λ) : ∀ l, InC (H.M l) := by
  intro l
  induction hs : H.size l using Nat.strongRecOn generalizing l with
  | ind s ih =>
    refine InC.congr (fun j => (H.eq l j).symm) (InC.add (InC.of_two_mul (H.mom_dv l)) ?_)
    refine InC.list_sum (fun x j => x.1 * ((x.2.1.map (fun pr => halfSeq pr.1 pr.2 j)).prod * H.M x.2.2 j))
      (H.terms l) (fun x hx => ?_)
    refine InC.const_mul _ (InC.mul ?_ (ih _ (hs ▸ H.term_size l x hx) x.2.2 rfl))
    exact InC.list_prod (fun pr j => halfSeq pr.1 pr.2 j) x.2.1 (fun pr _ => InC.halfSeq pr.1 pr.2)

/-- `P_j = M_j w₀^{-j}` with `w₀^{-1} = 1 + 4r'` lies in `𝒞` -/
theorem InC.twist {M : Nat → α} (hM : InC M) (r' : α) : InC (fun j => M j * (1 + 4 * r') ^ j) :=
  InC.mul hM (InC.congr (fun j => by grind) (InC.geom 1 r'))

/-! ## Theorem 2 (b) and (c) -/

/-- **Hypothesis**, standing for the standard fact that `𝔇`, the integers of the completed maximal unramified
extension of `ℚ₂`, is a discrete valuation ring with uniformizer 2: `2` is prime and not a zero divisor -/
structure TwoDVR (α : Type) [CommRing α] : Prop where
  prime : ∀ x y : α, Dv (2 : α) 1 (x * y) → Dv (2 : α) 1 x ∨ Dv (2 : α) 1 y
  cancel : ∀ x : α, 2 * x = 0 → x = 0

theorem TwoDVR.cancel_pow (D : TwoDVR α) : ∀ (m : Nat) (x : α), 2 ^ m * x = 0 → x = 0
  | 0, x, h => by rw [Semiring.pow_zero] at h; grind
  | m + 1, x, h => D.cancel_pow m x (D.cancel _ (by rw [Semiring.pow_succ] at h; grind))

theorem TwoDVR.dv_pow_mul_iff (D : TwoDVR α) (m n : Nat) (x : α) :
    Dv (2 : α) (m + n) (2 ^ m * x) ↔ Dv (2 : α) n x := by
  constructor
  · intro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    have := D.cancel_pow m (x - 2 ^ n * y) (by rw [Semiring.pow_add] at hy; grind)
    grind
  · intro h; exact Dv.mul (Dv.pow_self m) h

theorem Dv.unit_mul_iff {c u : α} (hc : c * u = 1) (n : Nat) (x : α) : Dv (2 : α) n (u * x) ↔ Dv (2 : α) n x := by
  constructor
  · intro h; have := Dv.mul_left c h; rwa [show c * (u * x) = x by grind] at this
  · exact Dv.mul_left u

theorem Dv.sub_iff {n : Nat} {x y : α} (h : Dv (2 : α) n (x - y)) : Dv (2 : α) n x ↔ Dv (2 : α) n y :=
  Dv.agree h (Nat.le_refl n)

theorem TwoDVR.odd_mul_iff (D : TwoDVR α) {p : α} (hp : ¬ Dv (2 : α) 1 p) (y : α) :
    Dv (2 : α) 1 (p * y) ↔ Dv (2 : α) 1 y := by
  constructor
  · intro h; rcases D.prime _ _ h with h | h
    · exact absurd h hp
    · exact h
  · exact Dv.mul_left p

/-- a sequence in `𝒞` is constant mod 2 -/
theorem InC.mod_two {f : Nat → α} (hf : InC f) (j : Nat) : Dv (2 : α) 1 (f j - f 0) := by
  induction j with
  | zero => exact ⟨0, by grind⟩
  | succ j ih =>
    have h1 : Dv (2 : α) 1 (nabla f j) := by
      have := hf 1 j; simp only [show ¬ (2 ≤ 1) from by omega, ↓reduceIte] at this; exact this
    have := Dv.add h1 ih; simp only [nabla] at this
    rwa [show f (j + 1) - f j + (f j - f 0) = f (j + 1) - f 0 by grind] at this

theorem odd_of_odd_zero {f : Nat → α} (hf : InC f) (h0 : ¬ Dv (2 : α) 1 (f 0)) (j : Nat) :
    ¬ Dv (2 : α) 1 (f j) := by
  intro h; exact h0 (by have := Dv.sub h (hf.mod_two j); rwa [show f j - (f j - f 0) = f 0 by grind] at this)

theorem Zseq_fun (C0 t r : α) (P : Nat → α) : Zseq C0 t r P =
    fun j => C0 * ((fun j => (1 - halfSeq t r j) * P j) j + sgn j * (fun j => halfSeq t r j * P j) j) :=
  funext (Zseq_eq C0 t r P)

theorem Zseq_zero (C0 t r : α) (P : Nat → α) : Zseq C0 t r P 0 = C0 * P 0 := by simp [Zseq]

/-- **Theorem 2 (b)**: at every even `ℓ ≥ 2` and every `j`, `v(∇^ℓ Z_j) ≥ ℓ + 1` exactly where `q_0` is even,
so either `v(∇^ℓ Z_j) = ℓ` at all of them or at none -/
theorem theorem2b (D : TwoDVR α) {C0 c t r : α} (hc : c * C0 = 1) {P : Nat → α} (hP : InC P)
    (hZ0 : ¬ Dv (2 : α) 1 (Zseq C0 t r P 0)) (k : Nat) (hk : 1 ≤ k) (j : Nat) :
    Dv (2 : α) (2 * k + 1) (nab (2 * k) (Zseq C0 t r P) j) ↔ Dv (2 : α) 1 (halfSeq t r 0) := by
  have hq := InC.halfSeq t r
  have hA : InC (fun j => (1 - halfSeq t r j) * P j) :=
    InC.mul (InC.congr (fun j => by grind) (InC.add (InC.const 1) (InC.const_mul (-1) hq))) hP
  have hB : InC (fun j => halfSeq t r j * P j) := InC.mul hq hP
  have hP0 : ¬ Dv (2 : α) 1 (P 0) := fun h => hZ0 (by rw [Zseq_zero]; exact Dv.mul_left _ h)
  rw [Zseq_fun, Dv.sub_iff (theorem2_even hA hB k hk j)]
  have hs := sgn_mul_self (α := α) j
  rw [Dv.unit_mul_iff hc, Dv.unit_mul_iff hs, show 2 * k + 1 = 2 * k + 1 from rfl, D.dv_pow_mul_iff,
    show halfSeq t r j * P j = P j * halfSeq t r j by grind, D.odd_mul_iff (odd_of_odd_zero hP hP0 j)]
  exact Dv.sub_iff (hq.mod_two j)

/-- **Theorem 2 (b)**, read at `(ℓ, j) = (2, 0)`: `v(∇^ℓ Z_j) ≥ ℓ + 1` at an even `ℓ ≥ 2` exactly where
`∇² Z_0 ≡ 0 (mod 8)` -/
theorem theorem2b' (D : TwoDVR α) {C0 c t r : α} (hc : c * C0 = 1) {P : Nat → α} (hP : InC P)
    (hZ0 : ¬ Dv (2 : α) 1 (Zseq C0 t r P 0)) (k : Nat) (hk : 1 ≤ k) (j : Nat) :
    Dv (2 : α) (2 * k + 1) (nab (2 * k) (Zseq C0 t r P) j) ↔ Dv (2 : α) 3 (nab 2 (Zseq C0 t r P) 0) := by
  rw [theorem2b D hc hP hZ0 k hk j, ← theorem2b D hc hP hZ0 1 (Nat.le_refl 1) 0]

theorem halfSeq_succ (t r : α) (j : Nat) :
    halfSeq t r (j + 1) = halfSeq t r j - 2 * r * ((1 + 2 * t) * (1 + 4 * r) ^ j) := by
  simp only [halfSeq, halfOneSub]; rw [Semiring.pow_succ]; grind

theorem geom_sub_one (r : α) (j : Nat) : ∃ y, (1 + 4 * r) ^ j = 1 + 4 * y := by
  induction j with
  | zero => exact ⟨0, by rw [Semiring.pow_zero]; grind⟩
  | succ j ih => obtain ⟨y, hy⟩ := ih; exact ⟨y + r + 4 * r * y, by rw [Semiring.pow_succ, hy]; grind⟩

theorem sgn_cases (j : Nat) : (sgn j : α) = 1 ∨ (sgn j : α) = -1 := by
  simp only [sgn]; split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem Dv.add_iff {n : Nat} {x w : α} (h : Dv (2 : α) n (x + w)) : Dv (2 : α) n x ↔ Dv (2 : α) n w := by
  refine (Dv.sub_iff (y := -w) (by rwa [show x - -w = x + w by grind])).trans ⟨fun h => ?_, fun h => h.neg⟩
  have := h.neg; rwa [show - -w = w by grind] at this

/-- the residue computation in the proof of Theorem 2 (c), read in `𝔇/2`: from `p' = βp`, given at `ℓ = 1`,
the residue at odd `ℓ` is `(αβ + α') p`, and `αβ + α' ≡ (ρ - κ²)/4` -/
theorem c_core (D : TwoDVR α) {p p1 d q q1 r t y s E : α} (hp : ¬ Dv (2 : α) 1 p) (hs : s = 1 ∨ s = -1)
    (h2q : 2 * q = 1 - (1 + 2 * t) * (1 + 4 * y)) (hp1 : p1 = p + 2 * d)
    (hq1 : q1 = q - 2 * r * ((1 + 2 * t) * (1 + 4 * y)))
    (h1 : Dv (2 : α) 2 E) (hE : E = (1 - q1) * p1 - (1 - q) * p + (-1) * (s * (2 * (q * p) + (q1 * p1 - q * p)))) :
    Dv (2 : α) 2 (q1 * p1 + q * p) ↔ Dv (2 : α) 3 ((1 + 4 * r) - (1 + 2 * t) * (1 + 2 * t)) := by
  subst hp1 hq1 hE
  generalize hx : (1 + 2 * t) * (1 + 4 * y) = x at h2q h1 ⊢
  have hdq : Dv (2 : α) 1 (d - q * p) := by
    have h4 : ∃ W, (1 - (q - 2 * r * x)) * (p + 2 * d) - (1 - q) * p + (-1) * (s * (2 * (q * p) +
        ((q - 2 * r * x) * (p + 2 * d) - q * p))) = 2 ^ 1 * (d - q * p) + 2 ^ 2 * W := by
      rcases hs with rfl | rfl
      · exact ⟨-(q * d) + r * x * p + 2 * (r * x * d), by rw [Semiring.pow_two, Semiring.pow_one]; grind⟩
      · exact ⟨q * p, by rw [Semiring.pow_two, Semiring.pow_one]; grind⟩
    obtain ⟨W, hW⟩ := h4
    rw [hW] at h1
    have := (Dv.add_iff h1).2 (Dv.self_mul 2 W)
    exact (D.dv_pow_mul_iff 1 1 _).1 this
  obtain ⟨e, he⟩ := hdq
  rw [Semiring.pow_one] at he
  have hd : d = q * p + 2 * e := by grind
  subst hd
  rw [show (q - 2 * r * x) * (p + 2 * (q * p + 2 * e)) + q * p =
    2 ^ 1 * (p * (q + q * q - r * x) + 2 ^ 1 * (q * e - r * x * q * p - 2 * r * x * e)) by
      rw [Semiring.pow_one]; grind]
  have i1 := D.dv_pow_mul_iff 1 1 (p * (q + q * q - r * x) + 2 ^ 1 * (q * e - r * x * q * p - 2 * r * x * e))
  have i2 : Dv (2 : α) 1 (p * (q + q * q - r * x) + 2 ^ 1 * (q * e - r * x * q * p - 2 * r * x * e)) ↔
      Dv (2 : α) 1 (p * (q + q * q - r * x)) :=
    Dv.sub_iff ⟨q * e - r * x * q * p - 2 * r * x * e, by rw [Semiring.pow_one]; grind⟩
  have i3 := D.odd_mul_iff hp (q + q * q - r * x)
  have i4 : Dv (2 : α) 1 (q + q * q - r * x) ↔ Dv (2 : α) 1 (q - q * q + r * x) :=
    Dv.sub_iff ⟨q * q - r * x, by rw [Semiring.pow_one]; grind⟩
  have i5 := D.dv_pow_mul_iff 2 1 (q - q * q + r * x)
  rw [show (2 : α) ^ 2 * (q - q * q + r * x) = 1 - x * x + 4 * r * x by rw [Semiring.pow_two]; grind] at i5
  have i6 : Dv (2 : α) 3 (1 - x * x + 4 * r * x) ↔ Dv (2 : α) 3 ((1 + 4 * r) - (1 + 2 * t) * (1 + 2 * t)) :=
    Dv.sub_iff ⟨-((1 + 2 * t) * (1 + 2 * t) * y) - 2 * ((1 + 2 * t) * (1 + 2 * t) * y * y) + r * t +
      2 * (r * (1 + 2 * t) * y), by
        rw [← hx, show (2 : α) ^ 3 = 2 * 2 * 2 by rw [Semiring.pow_succ, Semiring.pow_two]]; grind⟩
  exact i1.trans (i2.trans (i3.trans (i4.trans (i5.symm.trans i6))))

/-- **Theorem 2 (c)**: with `Z_j ≡ Z_{j+1} (mod 4)`, the sign convention of (152), at every odd `ℓ ≥ 3`,
`v(∇^ℓ Z_j) ≥ ℓ + 1` exactly where `κ² ≡ ρ (mod 8)`, with `κ = 1 + 2t` and `ρ = 1 + 4r` -/
theorem theorem2c (D : TwoDVR α) {C0 c t r : α} (hc : c * C0 = 1) {P : Nat → α} (hP : InC P)
    (hZ0 : ¬ Dv (2 : α) 1 (Zseq C0 t r P 0)) (k : Nat) (hk : 1 ≤ k) (j : Nat)
    (h1 : Dv (2 : α) 2 (nabla (Zseq C0 t r P) j)) :
    Dv (2 : α) (2 * k + 2) (nab (2 * k + 1) (Zseq C0 t r P) j) ↔
      Dv (2 : α) 3 ((1 + 4 * r) - (1 + 2 * t) * (1 + 2 * t)) := by
  have hq := InC.halfSeq t r
  have hA : InC (fun j => (1 - halfSeq t r j) * P j) :=
    InC.mul (InC.congr (fun j => by grind) (InC.add (InC.const 1) (InC.const_mul (-1) hq))) hP
  have hB : InC (fun j => halfSeq t r j * P j) := InC.mul hq hP
  have hP0 : ¬ Dv (2 : α) 1 (P 0) := fun h => hZ0 (by rw [Zseq_zero]; exact Dv.mul_left _ h)
  have hp := odd_of_odd_zero hP hP0 j
  have hs := sgn_mul_self (α := α) j
  have hodd := theorem2_odd (C0 := C0) hA hB k hk j
  rw [Zseq_fun]
  refine (Dv.add_iff hodd).trans ?_
  refine (Dv.unit_mul_iff hc _ _).trans ?_
  refine (Dv.unit_mul_iff hs _ _).trans ?_
  refine (D.dv_pow_mul_iff (2 * k) 2 _).trans ?_
  rw [Zseq_fun] at h1
  have h1' : Dv (2 : α) 2 (nab 1 (fun j => C0 * ((fun j => (1 - halfSeq t r j) * P j) j +
      sgn j * (fun j => halfSeq t r j * P j) j)) j) := h1
  rw [nab_split, Dv.unit_mul_iff hc, sgn_odd (by decide : 1 % 2 = 1)] at h1'
  have hd : Dv (2 : α) 1 (nabla P j) := by
    have := hP 1 j; simp only [show ¬ (2 ≤ 1) from by omega, ↓reduceIte] at this; exact this
  obtain ⟨d, hd⟩ := hd
  obtain ⟨y, hy⟩ := geom_sub_one r j
  have hq1 := halfSeq_succ t r j
  rw [hy] at hq1
  have h2q := two_halfSeq t r j
  rw [hy] at h2q
  refine c_core D hp (sgn_cases j) h2q (d := d) (by simp only [nabla, Semiring.pow_one] at hd; grind) hq1 h1' ?_
  simp only [nab, nabla, Tpow, T]

/-- **(152)** in a run with `Z_0` odd: `v(∇^ℓ Z_j) ≥ 2⌈ℓ/2⌉` at every `ℓ ≥ 1` and `j`, given the sign convention
`Z_j ≡ Z_{j+1} (mod 4)` and `∇³ Z_0 ≡ 0 (mod 16)`, the one value per class that steps.py checks; Lemma 6 carries
that value across a class -/
theorem law152 (D : TwoDVR α) {C0 c t r : α} (hc : c * C0 = 1) {P : Nat → α} (hP : InC P)
    (hZ0 : ¬ Dv (2 : α) 1 (Zseq C0 t r P 0)) (h1 : ∀ j, Dv (2 : α) 2 (nabla (Zseq C0 t r P) j))
    (h3 : Dv (2 : α) 4 (nab 3 (Zseq C0 t r P) 0)) (l j : Nat) (hl : 1 ≤ l) :
    Dv (2 : α) (2 * ((l + 1) / 2)) (nab l (Zseq C0 t r P) j) := by
  have hq := InC.halfSeq t r
  have hA : InC (fun j => (1 - halfSeq t r j) * P j) :=
    InC.mul (InC.congr (fun j => by grind) (InC.add (InC.const 1) (InC.const_mul (-1) hq))) hP
  have hB : InC (fun j => halfSeq t r j * P j) := InC.mul hq hP
  obtain ⟨k, hk⟩ : ∃ k, l = 2 * k ∨ l = 2 * k + 1 := ⟨l / 2, by omega⟩
  rcases hk with rfl | rfl
  · rw [show 2 * ((2 * k + 1) / 2) = 2 * k by omega, Zseq_fun]
    exact theorem2a hA hB (2 * k) j
  · rcases Nat.lt_or_ge k 1 with hk | hk
    · obtain rfl : k = 0 := by omega
      exact h1 j
    · rw [show 2 * ((2 * k + 1 + 1) / 2) = 2 * k + 2 by omega]
      have h30 := (theorem2c D hc hP hZ0 1 (Nat.le_refl 1) 0 (h1 0)).1 h3
      exact (theorem2c D hc hP hZ0 k hk j (h1 j)).2 h30

end ThetaLaws.Weights.TwoAdicSeq
