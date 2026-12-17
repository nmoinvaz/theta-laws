import ThetaLaws.Weights.TwoAdicSeq

/-!
# The bound of (152) is reached at every `ℓ`

`proofs/weights-2-adic.md`, Section 7, Proposition S. `InG a f` says `v(∇^i f_j) ≥ 2i + a` for every `i`, `j`: the
growth of the moments `∫ f ρ̂^j dν` of a `𝔇`-valued measure with `ρ̂ ≡ 1 (mod 4)`. Sums and products keep it,
with `a` adding up, and `2 q_j = 1 - κρ^j` has it at `a = 0`. So Lemma 2's inclusion–exclusion puts
`2^{|S|} M` in `InG 0`, and with `c = |S| + 1` both `2^c A` and `2^c B` of Theorem 2.

`T = 2 + ∇` raises `a` by 1, and `V_n = T^{2^n} - 2^{2^n}` by `2^n + n + 1`. So for `2^c B ∈ InG 0` and
`P = 2^{c+1}`, `T^{ℓ+P} B_0 ≡ 2^P T^ℓ B_0 (mod 2^{ℓ+P+2})`. As `∇^ℓ Z_0 = ±C₀ T^ℓ B_0 + C₀ ∇^ℓ A_0` with
`v(∇^ℓ A_0) ≥ 2ℓ - c`, from `ℓ = c + 2` on `v(∇^ℓ Z_0) = ℓ + 1` holds at `ℓ` exactly where it holds at `ℓ + P`.
`reach_odd` turns it into every odd `ℓ ≥ 3` from the odd `ℓ < c + 2 + P`, and `reached` adds even `ℓ` by
Theorem 2 (b) and `ℓ = 1`.
-/

namespace ThetaLaws.Weights.Reach152

open Lean.Grind ThetaLaws.Weights ThetaLaws.Weights.TwoAdicSeq

variable {α : Type} [CommRing α]

/-! ## The class `InG` -/

/-- `v(∇^i f_j) ≥ 2i + a` for every `i`, `j` -/
def InG (a : Nat) (f : Nat → α) : Prop := ∀ i j, Dv (2 : α) (2 * i + a) (nab i f j)

theorem InG.congr {a : Nat} {f g : Nat → α} (h : ∀ j, f j = g j) (hf : InG a f) : InG a g := by
  rw [show g = f from funext fun j => (h j).symm]; exact hf

theorem InG.mono {a b : Nat} (h : b ≤ a) {f : Nat → α} (hf : InG a f) : InG b f :=
  fun i j => Dv.mono (by omega) (hf i j)

theorem InG.add {a : Nat} {f g : Nat → α} (hf : InG a f) (hg : InG a g) : InG a (fun j => f j + g j) := by
  intro i j; rw [nab_add_apply]; exact Dv.add (hf i j) (hg i j)

theorem InG.const_mul {a : Nat} (c : α) {f : Nat → α} (hf : InG a f) : InG a (fun j => c * f j) := by
  intro i j; rw [nab_const_mul_apply]; exact Dv.mul_left c (hf i j)

theorem InG.dv_mul {m a : Nat} {c : α} (hc : Dv (2 : α) m c) {f : Nat → α} (hf : InG a f) :
    InG (a + m) (fun j => c * f j) := by
  intro i j; rw [nab_const_mul_apply]
  have := Dv.mul hc (hf i j); rwa [show m + (2 * i + a) = 2 * i + (a + m) by omega] at this

theorem InG.shift {a : Nat} {f : Nat → α} (hf : InG a f) : InG a (fun j => f (j + 1)) := by
  intro i j; rw [nab_shift]; exact hf i (j + 1)

theorem InG.diff {a : Nat} {f : Nat → α} (hf : InG a f) : InG (a + 2) (nabla f) := by
  intro i j
  have := hf (i + 1) j
  rw [show 2 * (i + 1) + a = 2 * i + (a + 2) by omega] at this
  exact this

theorem InG.two_mul {a : Nat} {f : Nat → α} (hf : InG a f) : InG (a + 1) (fun j => 2 * f j) := by
  have := InG.dv_mul (Dv.pow_self (b := (2 : α)) 1) hf
  rw [Semiring.pow_one] at this; exact this

theorem InG.tOp {a : Nat} {f : Nat → α} (hf : InG a f) : InG (a + 1) (T f) :=
  InG.congr (fun _ => rfl) (InG.add hf.two_mul (hf.diff.mono (by omega)))

theorem InG.tpow {a : Nat} {f : Nat → α} (hf : InG a f) : ∀ l, InG (a + l) (Tpow l f)
  | 0 => hf
  | l + 1 => by rw [Tpow_succ']; exact (hf.tpow l).tOp

/-- `InG a ⋅ InG b ⊆ InG (a + b)`, by Leibniz -/
theorem InG.mul : ∀ (i : Nat) {a b : Nat} {f g : Nat → α}, InG a f → InG b g →
    ∀ j, Dv (2 : α) (2 * i + (a + b)) (nab i (fun j => f j * g j) j)
  | 0, a, b, f, g, hf, hg, j => by
    have h := Dv.mul (hf 0 j) (hg 0 j)
    rw [show 2 * 0 + a + (2 * 0 + b) = 2 * 0 + (a + b) by omega] at h
    exact h
  | i + 1, a, b, f, g, hf, hg, j => by
    show Dv _ _ (nab i (nabla _) j)
    rw [show nabla (fun j => f j * g j) =
      fun j => (fun j => f (j + 1)) j * (nabla g) j + (nabla f) j * g j from funext (nabla_mul f g), nab_add]
    refine Dv.add ?_ ?_
    · have := InG.mul i hf.shift hg.diff j
      rwa [show 2 * i + (a + (b + 2)) = 2 * (i + 1) + (a + b) by omega] at this
    · have := InG.mul i hf.diff hg j
      rwa [show 2 * i + (a + 2 + b) = 2 * (i + 1) + (a + b) by omega] at this

theorem InG.mul' {a b : Nat} {f g : Nat → α} (hf : InG a f) (hg : InG b g) :
    InG (a + b) (fun j => f j * g j) :=
  fun i j => InG.mul i hf hg j

theorem InG.zero {a : Nat} : InG a (fun _ => (0 : α)) := by
  intro i j
  match i with
  | 0 => exact Dv.zero _
  | i + 1 => rw [nab_const]; exact Dv.zero _

theorem InG.const (c : α) : InG 0 (fun _ => c) := by
  intro i j
  match i with
  | 0 => exact Dv.zero_exp _
  | i + 1 => rw [nab_const]; exact Dv.zero _

/-- `j ↦ a ρ^j` with `ρ = 1 + 4r`: a measure of one atom -/
theorem InG.geom (a r : α) : InG 0 (fun j => a * (1 + 4 * r) ^ j) := by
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

/-- `2 q_j = 1 - κρ^j` -/
theorem InG.two_halfSeq (t r : α) : InG 0 (fun j => 2 * halfSeq t r j) :=
  InG.congr (fun j => by rw [TwoAdicSeq.two_halfSeq]; grind) (InG.add (InG.const 1) (InG.geom (-(1 + 2 * t)) r))

theorem InG.list_sum {β : Type} {a : Nat} (F : β → Nat → α) :
    ∀ L : List β, (∀ x ∈ L, InG a (F x)) → InG a (fun j => (L.map (fun x => F x j)).sum)
  | [], _ => InG.congr (fun j => by simp) InG.zero
  | x :: L, h => InG.congr (fun j => by simp)
      (InG.add (h x (by simp)) (InG.list_sum F L (fun y hy => h y (by simp [hy]))))

theorem InG.list_prod {β : Type} (F : β → Nat → α) :
    ∀ L : List β, (∀ x ∈ L, InG 0 (F x)) → InG 0 (fun j => (L.map (fun x => F x j)).prod)
  | [], _ => InG.congr (fun j => by simp) (InG.const 1)
  | x :: L, h => InG.congr (fun j => by simp)
      (InG.mul' (h x (by simp)) (InG.list_prod F L (fun y hy => h y (by simp [hy]))))

/-! ## Lemma 2's inclusion–exclusion in `InG` -/

theorem mul_list_sum {β : Type} (c : α) (F : β → α) :
    ∀ L : List β, c * (L.map F).sum = (L.map (fun x => c * F x)).sum
  | [] => by simp; grind
  | x :: L => by simp only [List.map_cons, List.sum_cons]; rw [← mul_list_sum c F L]; grind

theorem list_prod_two_mul {β : Type} (F : β → α) :
    ∀ L : List β, (L.map (fun x => 2 * F x)).prod = 2 ^ L.length * (L.map F).prod
  | [] => by simp; rw [Semiring.pow_zero]; grind
  | x :: L => by
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [list_prod_two_mul F L, Semiring.pow_succ]; grind

/-- **Lemma 2**, the inclusion–exclusion read in `InG`: where each term `(s, F, T)` has
`|F| + |T| ≤ |S|`, as `F` lists the primes of `S` outside `T`, `2^{|S|} M ∈ InG 0` -/
theorem inG_M {Λ : Type} (H : HidaTilouineSeqIE α Λ)
    (hsz : ∀ l, ∀ x ∈ H.terms l, x.2.1.length + H.size x.2.2 ≤ H.size l) :
    ∀ l, InG 0 (fun j => 2 ^ H.size l * H.M l j) := by
  intro l
  induction hs : H.size l using Nat.strongRecOn generalizing l with
  | ind s ih =>
    have hmom : InG 0 (fun j => 2 ^ s * H.mom l j) :=
      InG.const_mul _ (fun i j => by have := H.mom_dv l i j; rwa [Nat.add_zero])
    have hterm : ∀ x ∈ H.terms l, InG 0 (fun j => 2 ^ s *
        (x.1 * ((x.2.1.map (fun pr => halfSeq pr.1 pr.2 j)).prod * H.M x.2.2 j))) := by
      intro x hx
      have hle := hsz l x hx
      rw [hs] at hle
      have hT : H.size x.2.2 < s := hs ▸ H.term_size l x hx
      have hM := ih _ hT x.2.2 rfl
      have hprod : InG 0 (fun j => (x.2.1.map (fun pr => 2 * halfSeq pr.1 pr.2 j)).prod) :=
        InG.list_prod (fun pr j => 2 * halfSeq pr.1 pr.2 j) x.2.1 (fun pr _ => InG.two_halfSeq pr.1 pr.2)
      refine InG.congr (fun j => ?_)
        (InG.const_mul (2 ^ (s - x.2.1.length - H.size x.2.2) * x.1) (InG.mul' hprod hM))
      have hp := list_prod_two_mul (fun pr : α × α => halfSeq pr.1 pr.2 j) x.2.1
      rw [hp]
      have e : (2 : α) ^ s =
          2 ^ (s - x.2.1.length - H.size x.2.2) * 2 ^ x.2.1.length * 2 ^ H.size x.2.2 := by
        rw [← Semiring.pow_add, ← Semiring.pow_add]; congr 1; omega
      rw [e]; grind
    refine InG.congr (fun j => ?_) (InG.add hmom (InG.list_sum _ (H.terms l) hterm))
    rw [H.eq l j]
    have hs' := mul_list_sum (2 ^ s : α)
      (fun x : α × List (α × α) × Λ => x.1 * ((x.2.1.map (fun pr => halfSeq pr.1 pr.2 j)).prod * H.M x.2.2 j))
      (H.terms l)
    rw [Semiring.left_distrib, hs']

/-! ## `T^ℓ` -/

theorem T_add (f g : Nat → α) : T (fun j => f j + g j) = fun j => T f j + T g j := by
  funext j; simp only [T, nabla]; grind

theorem T_const_mul (c : α) (f : Nat → α) : T (fun j => c * f j) = fun j => c * T f j := by
  funext j; simp only [T, nabla]; grind

theorem Tpow_add_fun (l : Nat) (f g : Nat → α) :
    Tpow l (fun j => f j + g j) = fun j => Tpow l f j + Tpow l g j := by
  induction l generalizing f g with
  | zero => rfl
  | succ l ih => show Tpow l (T _) = fun j => Tpow l (T f) j + Tpow l (T g) j; rw [T_add, ih]

theorem Tpow_const_mul (l : Nat) (c : α) (f : Nat → α) :
    Tpow l (fun j => c * f j) = fun j => c * Tpow l f j := by
  induction l generalizing f with
  | zero => rfl
  | succ l ih => show Tpow l (T _) = fun j => c * Tpow l (T f) j; rw [T_const_mul, ih]

theorem Tpow_comp (a : Nat) : ∀ (b : Nat) (f : Nat → α), Tpow a (Tpow b f) = Tpow (a + b) f
  | 0, _ => rfl
  | b + 1, f => by show Tpow a (Tpow b (T f)) = Tpow (a + b) (T f); exact Tpow_comp a b (T f)

/-- `V_n g = T^{2^n} g - 2^{2^n} g` -/
def V (n : Nat) (g : Nat → α) : Nat → α := fun j => Tpow (2 ^ n) g j - 2 ^ (2 ^ n) * g j

/-- `V_{n+1} = V_n V_n + 2^{2^n + 1} V_n` -/
theorem V_succ (n : Nat) (g : Nat → α) (j : Nat) :
    V (n + 1) g j = V n (V n g) j + 2 ^ (2 ^ n + 1) * V n g j := by
  have hQ : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
  have hT : Tpow (2 ^ n) (V n g) = fun j => Tpow (2 ^ n) (Tpow (2 ^ n) g) j - 2 ^ (2 ^ n) * Tpow (2 ^ n) g j := by
    rw [show V n g = fun j => Tpow (2 ^ n) g j + (-(2 : α) ^ (2 ^ n)) * g j by funext j; simp only [V]; grind,
      Tpow_add_fun, Tpow_const_mul]
    funext j; grind
  simp only [V]
  rw [hT, Tpow_comp, ← hQ, hQ, Semiring.pow_add, Semiring.pow_succ]
  grind

/-- `V_n` raises `a` by `2^n + n + 1` -/
theorem InG.vOp {a : Nat} {g : Nat → α} (hg : InG a g) : ∀ n, InG (a + (2 ^ n + n + 1)) (V n g)
  | 0 => by
    refine InG.congr (fun j => ?_) hg.diff
    simp only [V, Nat.pow_zero, Tpow, T, Semiring.pow_one]; grind
  | n + 1 => by
    have h1 := hg.vOp n
    have h2 := h1.vOp n
    have h3 := h1.dv_mul (Dv.pow_self (b := (2 : α)) (2 ^ n + 1))
    have hQ : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    refine InG.congr (fun j => (V_succ n g j).symm) (InG.add (h2.mono ?_) (h3.mono ?_)) <;> omega

/-- with `2^c B ∈ InG 0` and `P = 2^{c+1}`, `T^{ℓ+P} B_0 ≡ 2^P T^ℓ B_0 (mod 2^{ℓ+P+2})` -/
theorem tpow_period (D : TwoDVR α) {c : Nat} {B : Nat → α} (hB : InG 0 (fun j => 2 ^ c * B j)) (l : Nat) :
    Dv (2 : α) (l + 2 ^ (c + 1) + 2) (Tpow (l + 2 ^ (c + 1)) B 0 - 2 ^ (2 ^ (c + 1)) * Tpow l B 0) := by
  have h := (hB.vOp (c + 1)).tpow l 0 0
  have e : nab 0 (Tpow l (V (c + 1) (fun j => 2 ^ c * B j))) 0 =
      2 ^ c * (Tpow (l + 2 ^ (c + 1)) B 0 - 2 ^ (2 ^ (c + 1)) * Tpow l B 0) := by
    show Tpow l (V (c + 1) (fun j => 2 ^ c * B j)) 0 = _
    rw [show V (c + 1) (fun j => 2 ^ c * B j) =
        fun j => Tpow (2 ^ (c + 1)) (fun j => 2 ^ c * B j) j + (-(2 : α) ^ (2 ^ (c + 1))) * (2 ^ c * B j) by
          funext j; simp only [V]; grind]
    simp only [Tpow_add_fun, Tpow_const_mul, Tpow_comp]
    grind
  rw [e, show 2 * 0 + (0 + (2 ^ (c + 1) + (c + 1) + 1) + l) = c + (l + 2 ^ (c + 1) + 2) by omega] at h
  exact (D.dv_pow_mul_iff c _ _).1 h

/-! ## The period of the exact level at odd `ℓ` -/

theorem Dv.add_left_iff {n : Nat} {x w : α} (hx : Dv (2 : α) n x) : Dv (2 : α) n (x + w) ↔ Dv (2 : α) n w := by
  constructor
  · intro h; have := Dv.sub h hx; rwa [show x + w - x = w by grind] at this
  · exact Dv.add hx

/-- from `ℓ = c + 2` on, `v(∇^ℓ Z_0) ≥ ℓ + k ⟺ v(T^ℓ B_0) ≥ ℓ + k` at `k ≤ 2` -/
theorem exact_iff_T (D : TwoDVR α) {C0 c0 : α} (hc : c0 * C0 = 1) {c : Nat} {A B : Nat → α}
    (hA : InG 0 (fun j => 2 ^ c * A j)) {l k : Nat} (hl : c + 2 ≤ l) (hk : k ≤ 2) :
    Dv (2 : α) (l + k) (nab l (fun j => C0 * (A j + sgn j * B j)) 0) ↔ Dv (2 : α) (l + k) (Tpow l B 0) := by
  rw [nab_split, Dv.unit_mul_iff hc]
  have hA' : Dv (2 : α) (l + k) (nab l A 0) := by
    have h := hA l 0
    rw [nab_const_mul_apply, show 2 * l + 0 = c + (2 * l - c) by omega, D.dv_pow_mul_iff] at h
    exact Dv.mono (by omega) h
  rw [Dv.add_left_iff hA', Dv.unit_mul_iff (sgn_mul_self l), sgn_even (by decide : 0 % 2 = 0),
    show (1 : α) * Tpow l B 0 = Tpow l B 0 by grind]

/-- **The period**: from `ℓ = c + 2` on, `v(∇^ℓ Z_0) ≥ ℓ + k` at `ℓ` exactly where `v(∇^{ℓ+P} Z_0) ≥ ℓ + P + k`
at `ℓ + P`, for `k ≤ 2` and `P = 2^{c+1}` -/
theorem period (D : TwoDVR α) {C0 c0 : α} (hc : c0 * C0 = 1) {c : Nat} {A B : Nat → α}
    (hA : InG 0 (fun j => 2 ^ c * A j)) (hB : InG 0 (fun j => 2 ^ c * B j)) {l k : Nat} (hl : c + 2 ≤ l)
    (hk : k ≤ 2) :
    Dv (2 : α) (l + 2 ^ (c + 1) + k) (nab (l + 2 ^ (c + 1)) (fun j => C0 * (A j + sgn j * B j)) 0) ↔
      Dv (2 : α) (l + k) (nab l (fun j => C0 * (A j + sgn j * B j)) 0) := by
  rw [exact_iff_T D hc hA (Nat.le_trans hl (Nat.le_add_right l _)) hk, exact_iff_T D hc hA hl hk,
    Dv.agree (tpow_period D hB l) (by omega),
    show l + 2 ^ (c + 1) + k = 2 ^ (c + 1) + (l + k) by omega, D.dv_pow_mul_iff]

/-- **Proposition S**, odd `ℓ`: if `v(∇^ℓ Z_0) < ℓ + 2` at every odd `ℓ` with `3 ≤ ℓ < c + 2 + 2^{c+1}`, then at
every odd `ℓ ≥ 3` -/
theorem reach_odd (D : TwoDVR α) {C0 c0 : α} (hc : c0 * C0 = 1) {c : Nat} {A B : Nat → α}
    (hA : InG 0 (fun j => 2 ^ c * A j)) (hB : InG 0 (fun j => 2 ^ c * B j))
    (hdata : ∀ l, l % 2 = 1 → 3 ≤ l → l < c + 2 + 2 ^ (c + 1) →
      ¬ Dv (2 : α) (l + 2) (nab l (fun j => C0 * (A j + sgn j * B j)) 0)) :
    ∀ l, l % 2 = 1 → 3 ≤ l → ¬ Dv (2 : α) (l + 2) (nab l (fun j => C0 * (A j + sgn j * B j)) 0) := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro hodd h3
    have hP : 2 ≤ 2 ^ (c + 1) := by
      rw [Nat.pow_succ]; have := Nat.two_pow_pos c; omega
    have hPe : 2 ^ (c + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
    rcases Nat.lt_or_ge l (c + 2 + 2 ^ (c + 1)) with hlt | hge
    · exact hdata l hodd h3 hlt
    · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 2 ^ (c + 1) := ⟨l - 2 ^ (c + 1), by omega⟩
      rw [show l' + 2 ^ (c + 1) + 2 = l' + 2 ^ (c + 1) + 2 from rfl, period D hc hA hB (by omega) (Nat.le_refl 2)]
      exact ih l' (by omega) (by omega) (by omega)

/-! ## In a run -/

/-- with `P_j = M_j (1 + 4r')^j`, `2^{|S|+1} A` and `2^{|S|+1} B` of Theorem 2 lie in `InG 0` -/
theorem inG_AB {Λ : Type} (H : HidaTilouineSeqIE α Λ)
    (hsz : ∀ l, ∀ x ∈ H.terms l, x.2.1.length + H.size x.2.2 ≤ H.size l) (lab : Λ) (t r r' : α) :
    InG 0 (fun j => 2 ^ (H.size lab + 1) * ((1 - halfSeq t r j) * (H.M lab j * (1 + 4 * r') ^ j))) ∧
      InG 0 (fun j => 2 ^ (H.size lab + 1) * (halfSeq t r j * (H.M lab j * (1 + 4 * r') ^ j))) := by
  have hP : InG 0 (fun j => (2 ^ H.size lab * H.M lab j) * (1 * (1 + 4 * r') ^ j)) :=
    InG.mul' (inG_M H hsz lab) (InG.geom 1 r')
  have hq := InG.two_halfSeq t r
  have hA2 : InG 0 (fun j => 2 + (-1) * (2 * halfSeq t r j)) := InG.add (InG.const 2) (hq.const_mul (-1))
  constructor
  · refine InG.congr (fun j => ?_) (InG.mul' hA2 hP)
    rw [Semiring.pow_succ]; grind
  · refine InG.congr (fun j => ?_) (InG.mul' hq hP)
    rw [Semiring.pow_succ]; grind

/-- **Proposition S**, odd `ℓ`, in a run with `Z_0` odd and `|S| = s`: (152) gives `v(∇^ℓ Z_0) ≥ ℓ + 1`, and
`v(∇^ℓ Z_0) < ℓ + 2` at the odd `ℓ < s + 3 + 2^{s+2}` gives it at every odd `ℓ ≥ 3` -/
theorem reach_odd_run (D : TwoDVR α) {Λ : Type} (H : HidaTilouineSeqIE α Λ)
    (hsz : ∀ l, ∀ x ∈ H.terms l, x.2.1.length + H.size x.2.2 ≤ H.size l) (lab : Λ) {C0 c0 t r r' : α}
    (hc : c0 * C0 = 1)
    (hZ0 : ¬ Dv (2 : α) 1 (Zseq C0 t r (fun j => H.M lab j * (1 + 4 * r') ^ j) 0))
    (h1 : ∀ j, Dv (2 : α) 2 (nabla (Zseq C0 t r (fun j => H.M lab j * (1 + 4 * r') ^ j)) j))
    (h3 : Dv (2 : α) 4 (nab 3 (Zseq C0 t r (fun j => H.M lab j * (1 + 4 * r') ^ j)) 0))
    (hdata : ∀ l, l % 2 = 1 → 3 ≤ l → l < H.size lab + 3 + 2 ^ (H.size lab + 2) →
      ¬ Dv (2 : α) (l + 2) (nab l (Zseq C0 t r (fun j => H.M lab j * (1 + 4 * r') ^ j)) 0))
    (l : Nat) (hodd : l % 2 = 1) (hl : 3 ≤ l) :
    Dv (2 : α) (l + 1) (nab l (Zseq C0 t r (fun j => H.M lab j * (1 + 4 * r') ^ j)) 0) ∧
      ¬ Dv (2 : α) (l + 2) (nab l (Zseq C0 t r (fun j => H.M lab j * (1 + 4 * r') ^ j)) 0) := by
  have hP : InC (fun j => H.M lab j * (1 + 4 * r') ^ j) := InC.twist (H.inC lab) r'
  refine ⟨?_, ?_⟩
  · have := law152 D hc hP hZ0 h1 h3 l 0 (by omega)
    rwa [show 2 * ((l + 1) / 2) = l + 1 by omega] at this
  · obtain ⟨hA, hB⟩ := inG_AB H hsz lab t r r'
    rw [Zseq_fun] at hdata ⊢
    exact reach_odd D hc hA hB (fun l h1 h2 h3 => hdata l h1 h2 (by omega)) l hodd hl

/-- **Proposition S**, even `ℓ`, Theorem 2 (b): in a run with `Z_0` odd and `v(∇² Z_0) = 2`,
`v(∇^ℓ Z_j) = ℓ` at every even `ℓ ≥ 2` and every `j` -/
theorem reach_even_run (D : TwoDVR α) {C0 c t r : α} (hc : c * C0 = 1) {P : Nat → α} (hP : InC P)
    (hZ0 : ¬ Dv (2 : α) 1 (Zseq C0 t r P 0)) (h2 : ¬ Dv (2 : α) 3 (nab 2 (Zseq C0 t r P) 0))
    (k : Nat) (hk : 1 ≤ k) (j : Nat) :
    Dv (2 : α) (2 * k) (nab (2 * k) (Zseq C0 t r P) j) ∧
      ¬ Dv (2 : α) (2 * k + 1) (nab (2 * k) (Zseq C0 t r P) j) := by
  refine ⟨?_, fun h => h2 ((theorem2b' D hc hP hZ0 k hk j).1 h)⟩
  have hq := InC.halfSeq t r
  have hA : InC (fun j => (1 - halfSeq t r j) * P j) :=
    InC.mul (InC.congr (fun j => by grind) (InC.add (InC.const 1) (InC.const_mul (-1) hq))) hP
  have hB : InC (fun j => halfSeq t r j * P j) := InC.mul hq hP
  rw [Zseq_fun]; exact theorem2a hA hB (2 * k) j

/-! ## Valuations from integer residues -/

attribute [local instance] Lean.Grind.Ring.intCast

/-- `∇^ℓ` commutes with `ℤ → α` -/
theorem nab_intCast (l : Nat) (z : Nat → Int) (j : Nat) :
    nab l (fun j => (Int.cast (z j) : α)) j = Int.cast (nab l z j) := by
  induction l generalizing z with
  | zero => rfl
  | succ l ih =>
    show nab l (nabla _) j = Int.cast (nab l (nabla z) j)
    rw [show nabla (fun j => (Int.cast (z j) : α)) = fun j => (Int.cast (nabla z j) : α) by
      funext i; simp only [nabla]; rw [Ring.intCast_sub]]
    exact ih (nabla z)

/-- sequences that agree mod `2^K` on `[j, j + ℓ]` have `∇^ℓ` that agree mod `2^K` at `j` -/
theorem nab_agree {K : Nat} : ∀ (l : Nat) {Z W : Nat → α} (j : Nat),
    (∀ i, i ≤ l → Dv (2 : α) K (Z (j + i) - W (j + i))) → Dv (2 : α) K (nab l Z j - nab l W j)
  | 0, _, _, _, h => h 0 (Nat.le_refl 0)
  | l + 1, Z, W, j, h => by
    show Dv _ _ (nab l (nabla Z) j - nab l (nabla W) j)
    refine nab_agree l j (fun i hi => ?_)
    have := Dv.sub (h (i + 1) (by omega)) (h i (by omega))
    rw [show j + (i + 1) = j + i + 1 by omega] at this
    simp only [nabla]
    rwa [show Z (j + i + 1) - W (j + i + 1) - (Z (j + i) - W (j + i)) =
      Z (j + i + 1) - Z (j + i) - (W (j + i + 1) - W (j + i)) by grind] at this

theorem intCast_two_pow (m : Nat) : (Int.cast ((2 : Int) ^ m) : α) = 2 ^ m := by
  rw [Ring.intCast_pow, show (Int.cast (2 : Int) : α) = 2 from Ring.intCast_ofNat 2]

/-- `v(X - n) ≥ K` and `2^m ∣ n` with `m ≤ K` give `v(X) ≥ m` -/
theorem dv_of_int {K m : Nat} {X : α} {n : Int} (h : Dv (2 : α) K (X - Int.cast n)) (hm : m ≤ K)
    (hn : n % 2 ^ m = 0) : Dv (2 : α) m X := by
  have e : n = 2 ^ m * (n / 2 ^ m) := by
    have := Int.emod_add_mul_ediv n (2 ^ m); rw [hn, Int.zero_add] at this; exact this.symm
  have hn' : Dv (2 : α) m (Int.cast n) := by
    refine ⟨Int.cast (n / 2 ^ m), ?_⟩
    rw [show (Int.cast n : α) = Int.cast (2 ^ m * (n / 2 ^ m)) from congrArg _ e, Ring.intCast_mul,
      intCast_two_pow]
  have := Dv.add (Dv.mono hm h) hn'
  rwa [show X - Int.cast n + Int.cast n = X by grind] at this

/-- `v(X - n) ≥ K` and `n ≡ 2^m (mod 2^{m+1})` with `m < K` give `v(X) = m`, where 2 is not a unit -/
theorem not_dv_of_int (D : TwoDVR α) (hone : ¬ Dv (2 : α) 1 1) {K m : Nat} {X : α} {n : Int}
    (h : Dv (2 : α) K (X - Int.cast n)) (hm : m + 1 ≤ K) (hn : n % 2 ^ (m + 1) = 2 ^ m) :
    ¬ Dv (2 : α) (m + 1) X := by
  intro hX
  have e : n - 2 ^ (m + 1) * (n / 2 ^ (m + 1)) = 2 ^ m := by
    have := Int.emod_add_mul_ediv n (2 ^ (m + 1)); rw [hn] at this; grind
  have h1 : Dv (2 : α) (m + 1) (Int.cast n) := by
    have := Dv.sub hX (Dv.mono hm h); rwa [show X - (X - Int.cast n) = Int.cast n by grind] at this
  have hq : Dv (2 : α) (m + 1) (Int.cast (2 ^ (m + 1) * (n / 2 ^ (m + 1)))) :=
    ⟨Int.cast (n / 2 ^ (m + 1)), by rw [Ring.intCast_mul, intCast_two_pow]⟩
  have h2 := Dv.sub h1 hq
  rw [← Ring.intCast_sub, e, intCast_two_pow] at h2
  obtain ⟨y, hy⟩ := h2
  have h0 : (2 : α) ^ m * (1 - 2 * y) = 0 := by rw [Semiring.pow_succ] at hy; grind
  have h3 := D.cancel_pow m _ h0
  exact hone ⟨y, by rw [Semiring.pow_one]; grind⟩

/-- the residues `zs` of a run: `Z_j ≡ zs_j (mod 2^K)` for `j` below the length gives the same at `∇^ℓ Z_0` -/
theorem nab_data {K : Nat} {Z : Nat → α} {zs : List Int}
    (hz : ∀ j, j < zs.length → Dv (2 : α) K (Z j - Int.cast (zs.getD j 0))) (l : Nat) (hl : l < zs.length) :
    Dv (2 : α) K (nab l Z 0 - Int.cast (nab l (fun j => zs.getD j 0) 0)) := by
  rw [← nab_intCast]
  exact nab_agree l 0 (fun i hi => by rw [Nat.zero_add]; exact hz i (by omega))

/-! ## The witness run -/

/-- `Z_0, …, Z_11` of (152) mod `2^48` at `𝔫 = (λ)` over 11, `u = 2`, `k₃` odd, from `reach152.py`;
there `|S| = 1` -/
def zs11 : List Int :=
  [1, 281474976710629, 281474976708973, 47913, 281474975156409, 344498445, 36913165029, 279806021044369,
    188810927822065, 193159127601333, 261954572575709, 38479076778105]

/-- the residues read as a sequence -/
def zf (j : Nat) : Int := zs11.getD j 0

/-- the level `2⌈ℓ/2⌉` of (152) is exact at `ℓ = 1, 2` and at the odd `ℓ` from 3 to 11, and
`∇³ Z_0 ≡ 0 (mod 16)` -/
theorem zf_levels :
    zf 0 % 2 ^ (0 + 1) = 2 ^ 0 ∧ nab 1 zf 0 % 2 ^ (2 + 1) = 2 ^ 2 ∧ nab 2 zf 0 % 2 ^ (2 + 1) = 2 ^ 2 ∧
      nab 3 zf 0 % 2 ^ 4 = 0 ∧ nab 3 zf 0 % 2 ^ (4 + 1) = 2 ^ 4 ∧ nab 5 zf 0 % 2 ^ (6 + 1) = 2 ^ 6 ∧
      nab 7 zf 0 % 2 ^ (8 + 1) = 2 ^ 8 ∧ nab 9 zf 0 % 2 ^ (10 + 1) = 2 ^ 10 ∧
      nab 11 zf 0 % 2 ^ (12 + 1) = 2 ^ 12 := by
  decide +kernel

/-- **Proposition S**: in the run of `zs11`, `v(∇^ℓ Z_0) = 2⌈ℓ/2⌉` at every `ℓ ≥ 1`, so the bound of (152) is
reached at every `ℓ`. The hypotheses are the cited ones of `law152` and `reach_odd_run`, that 2 is not a unit,
`|S| = 1`, and `Z_j ≡ zs11_j (mod 2^48)` for `j ≤ 11`, the computation of `heegner49.py` -/
theorem reached (D : TwoDVR α) (hone : ¬ Dv (2 : α) 1 1) {Λ : Type} (H : HidaTilouineSeqIE α Λ)
    (hsz : ∀ l, ∀ x ∈ H.terms l, x.2.1.length + H.size x.2.2 ≤ H.size l) (lab : Λ) (hs : H.size lab = 1)
    {C0 c0 t r r' : α} (hc : c0 * C0 = 1)
    (h1 : ∀ j, Dv (2 : α) 2 (nabla (Zseq C0 t r (fun j => H.M lab j * (1 + 4 * r') ^ j)) j))
    (hz : ∀ j, j < zs11.length →
      Dv (2 : α) 48 (Zseq C0 t r (fun j => H.M lab j * (1 + 4 * r') ^ j) j - Int.cast (zs11.getD j 0)))
    (l : Nat) (hl : 1 ≤ l) :
    Dv (2 : α) (2 * ((l + 1) / 2)) (nab l (Zseq C0 t r (fun j => H.M lab j * (1 + 4 * r') ^ j)) 0) ∧
      ¬ Dv (2 : α) (2 * ((l + 1) / 2) + 1) (nab l (Zseq C0 t r (fun j => H.M lab j * (1 + 4 * r') ^ j)) 0) := by
  obtain ⟨d0, d1, d2, d3, d3', d5, d7, d9, d11⟩ := zf_levels
  have hN : ∀ l, l < 12 → Dv (2 : α) 48
      (nab l (Zseq C0 t r (fun j => H.M lab j * (1 + 4 * r') ^ j)) 0 - Int.cast (nab l zf 0)) :=
    fun l hl => nab_data hz l hl
  have hZ0 := not_dv_of_int D hone (hN 0 (by decide)) (by decide) d0
  have h3 := dv_of_int (hN 3 (by decide)) (by decide) d3
  have hP : InC (fun j => H.M lab j * (1 + 4 * r') ^ j) := InC.twist (H.inC lab) r'
  obtain ⟨k, rfl | rfl⟩ : ∃ k, l = 2 * k ∨ l = 2 * k + 1 := ⟨l / 2, by omega⟩
  · rw [show 2 * ((2 * k + 1) / 2) = 2 * k by omega]
    exact reach_even_run D hc hP hZ0 (not_dv_of_int D hone (hN 2 (by decide)) (by decide) d2) k (by omega) 0
  · rw [show 2 * ((2 * k + 1 + 1) / 2) = 2 * k + 2 by omega]
    rcases Nat.lt_or_ge k 1 with hk | hk
    · obtain rfl : k = 0 := by omega
      exact ⟨h1 0, not_dv_of_int D hone (hN 1 (by decide)) (by decide) d1⟩
    · have hdata : ∀ l, l % 2 = 1 → 3 ≤ l → l < H.size lab + 3 + 2 ^ (H.size lab + 2) →
          ¬ Dv (2 : α) (l + 2) (nab l (Zseq C0 t r (fun j => H.M lab j * (1 + 4 * r') ^ j)) 0) := by
        intro l hodd h3l hlt
        rw [hs, show 1 + 3 + 2 ^ (1 + 2) = 12 by decide] at hlt
        obtain rfl | rfl | rfl | rfl | rfl : l = 3 ∨ l = 5 ∨ l = 7 ∨ l = 9 ∨ l = 11 := by omega
        · exact not_dv_of_int D hone (hN 3 (by decide)) (by decide) d3'
        · exact not_dv_of_int D hone (hN 5 (by decide)) (by decide) d5
        · exact not_dv_of_int D hone (hN 7 (by decide)) (by decide) d7
        · exact not_dv_of_int D hone (hN 9 (by decide)) (by decide) d9
        · exact not_dv_of_int D hone (hN 11 (by decide)) (by decide) d11
      have := reach_odd_run D H hsz lab hc hZ0 h1 h3 hdata (2 * k + 1) (by omega) (by omega)
      rwa [show 2 * k + 1 + 1 = 2 * k + 2 by omega, show 2 * k + 1 + 2 = 2 * k + 2 + 1 by omega] at this

end ThetaLaws.Weights.Reach152
