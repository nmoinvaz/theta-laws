import ThetaLaws.TwoAdic.Laws11

/-!
# (68): `two-adic.md`, Section 8

Each line of (68) is (83) or (84) at two primes, where `redei7_law` gives the value at the floor exactly where
`rank R = 2`. With no border, `R` is the `2 × 2` matrix `M` of (83) and (84), with `M_ii = τ_i + c_ij` and
`M_ij = c_ij`, and `τ = m` for `U` and `τ = a` for `W`. Then `det M = τ₁τ₂ + τ₁c₂₁ + τ₂c₁₂`, and Hilbert reciprocity,
the field `recip` of `Bits7`, gives `c₁₂ + c₂₁ = a₁a₂ + a'₁a'₂`.

* `rank_two_iff`: at `k = 2`, `rank R = 2` exactly where `det M = 1`, at every case of (83) and (84).
* `law68_first`, `law68_second`, `law68_third`, `law68_fourth`: the four lines.

The bits stand for `m_i = [p_i ≡ 3 (mod 4)]`, the symbol of `−1` at `𝔭_i`, and `a_i`, `a'_i` for `λ_i ≡ −1` at the two
places over 2. So `π_𝔫 ≡ −1 (mod 4)` is `a₁ + a₂ = a'₁ + a'₂ = 1`, `π_𝔫 ≡ 1` is `a₁ + a₂ = a'₁ + a'₂ = 0`, and at
`p_i ≡ 1 (mod 4)` `λ_i ≡ −1 (mod 4)` is `a_i = 1`. That reading is not formalized.
-/

namespace ThetaLaws.TwoAdic

/-- the kernel size of a core with no border -/
def ker0 (ρ : Real Bool) : Nat :=
  (allVecs ρ.k).countP fun z => (List.range ρ.k).all fun i => sumN ρ.k (fun l => ρ.A i l * getK z l) == 0

theorem kerN_ker0 (F : Form Bool) (ρ : Real Bool) (hp : F.p = 0) (hq : F.q = 0) : kerN F ρ = ker0 ρ := by
  unfold kerN ker0 kerB
  rw [hp, hq, Nat.add_zero]
  congr 1
  funext z
  simp only [primeEv, sumN, add_zero', List.range_zero, List.all_nil, Bool.and_true]

theorem ker0_congr {ρ ρ' : Real Bool} (hk : ρ.k = ρ'.k) (hA : ∀ i l, i < ρ.k → l < ρ.k → ρ.A i l = ρ'.A i l) :
    ker0 ρ = ker0 ρ' := by
  unfold ker0
  rw [← hk]
  congr 1
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i hi
    rw [← h i hi]
    exact congrArg (· == 0) (sumN_congr fun l hl => by rw [hA i l hi hl]).symm
  · intro h i hi
    rw [← h i hi]
    exact congrArg (· == 0) (sumN_congr fun l hl => by rw [hA i l hi hl])

/-- the core `M` at two primes: off the diagonal `c₀₁`, `c₁₀`, row sums `τ₀`, `τ₁` -/
def real2 (c01 c10 s0 s1 : Bool) : Real Bool :=
  { k := 2, e := fun _ _ => false, A := coreA 2 (fun i _ => if i = 0 then c01 else c10) (fun i => if i = 0 then s0 else s1) }

/-- `M` is invertible exactly where `det M = τ₀τ₁ + τ₀c₁₀ + τ₁c₀₁ = 1` -/
theorem ker0_real2 : ∀ c01 c10 s0 s1 : Bool,
    (ker0 (real2 c01 c10 s0 s1) = 1 ↔ ((s0 && s1) ^^ (s0 && c10) ^^ (s1 && c01)) = true) := by
  decide

/-- the cases of (83) and (84): no border, `t = 0`, `δ = 0`, and `s = m` or `s = a` -/
theorem cases_83_84 : ∀ c ∈ cases7, c.law = 83 ∨ c.law = 84 →
    c.bd = [] ∧ c.t = "zero" ∧ c.dl = 0 ∧ (c.law = 83 → c.s = "m") ∧ (c.law = 84 → c.s = "a0") := by
  decide +kernel

theorem ev_zero_vec (β : Bits7) (i : Nat) : β.ev (vec7 "zero") i = false := by
  rw [show vec7 "zero" = [false, false, false, false] from rfl, Bits7.ev_four]
  cases β.e 0 i <;> cases β.e 1 i <;> cases β.e 2 i <;> cases β.e 3 i <;> rfl

/-- `τ`, the row sums of `M`: `m` in (83), `a` in (84) -/
def tau (x : Lemma11Setting) (i : Nat) : Bool := x.β.ev (vec7 x.c.s) i

/-- at `k = 2`, `rank R = 2` exactly where `det M = 1` -/
theorem rank_two_iff (x : Lemma11Setting) (hl : x.c.law = 83 ∨ x.c.law = 84) (hk : x.β.k = 2) :
    x.c.rankR x.β = 2 ↔ ((tau x 0 && tau x 1) ^^ (tau x 0 && x.β.c 1 0) ^^ (tau x 1 && x.β.c 0 1)) = true := by
  obtain ⟨hbd, ht, -, -, -⟩ := cases_83_84 x.c x.hc hl
  have hs : x.c.page.s = vec7 x.c.s := by simp [Case7.page, page7, mk7, hbd]
  have hp : x.c.page.p = 0 := by simp [Case7.page, page7, mk7, Form.p, hbd]
  have hq : x.c.page.q = 0 := by simp [Case7.page, page7, mk7, Form.q, hbd]
  have hrk : (x.c.real x.β).k = 2 := hk
  obtain ⟨hker, hle⟩ := kerN_rank x.c.page (x.c.real x.β)
  rw [kerN_ker0 _ _ hp hq, hp, hrk] at hker
  rw [hp, hrk] at hle
  have hA : ker0 (x.c.real x.β) = ker0 (real2 (x.β.c 0 1) (x.β.c 1 0) (tau x 0) (tau x 1)) := by
    apply ker0_congr hrk
    intro i l hi hl'
    rw [hrk] at hi hl'
    show coreA x.β.k (x.β.off (vec7 x.c.t)) (x.β.ev x.c.page.s) i l = _
    rw [hk, hs, ht]
    have off : ∀ i j, x.β.off (vec7 "zero") i j = x.β.c i j := fun i j => by
      unfold Bits7.off; rw [ev_zero_vec]; cases x.β.c i j <;> cases x.β.ev (vec7 "m") i <;> rfl
    have e2 : ∀ i j, i < 2 → j < 2 → ((x.β.off (vec7 "zero") i j) = if i = 0 then x.β.c 0 1 else x.β.c 1 0) ∨ i = j :=
      fun i j hi hj => by
        rw [off]
        rcases (show (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) by omega) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    rcases (show (i = 0 ∧ l = 0) ∨ (i = 0 ∧ l = 1) ∨ (i = 1 ∧ l = 0) ∨ (i = 1 ∧ l = 1) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [coreA, real2, sumN, off, tau]
  rw [hA, Nat.add_zero] at hker
  rw [Nat.add_zero] at hle
  show rankF x.c.page (x.c.real x.β) = 2 ↔ _
  constructor
  · intro h
    rw [h, Nat.sub_self, Nat.pow_zero] at hker
    exact (ker0_real2 _ _ _ _).mp hker
  · intro h
    have h1 := (ker0_real2 _ _ _ _).mpr h
    rw [h1] at hker
    have : 2 - rankF x.c.page (x.c.real x.β) = 0 := by
      cases hr : 2 - rankF x.c.page (x.c.real x.β) with
      | zero => rfl
      | succ r => rw [hr, Nat.pow_succ] at hker; omega
    omega

/-- the value of `redei7_law` at a case of (83) or (84) with two primes -/
theorem law_two (x : Lemma11Setting) (hl : x.c.law = 83 ∨ x.c.law = 84) (hk : x.β.k = 2) (t : Twist) {f : Int}
    (lemma3 : x.selDim = 2 + 2 * t.rho) (h : Cited t f) :
    ((¬ t.Lzero ∧ t.v2V = f) ↔ ((tau x 0 && tau x 1) ^^ (tau x 0 && x.β.c 1 0) ^^ (tau x 1 && x.β.c 0 1)) = true) ∧
      (((tau x 0 && tau x 1) ^^ (tau x 0 && x.β.c 1 0) ^^ (tau x 1 && x.β.c 0 1)) = false →
        t.Lzero ∨ f + 1 ≤ t.v2V) := by
  obtain ⟨hbd, -, hdl, -, -⟩ := cases_83_84 x.c x.hc hl
  have hq : x.c.page.q = 0 := by simp [Case7.page, page7, mk7, Form.q, hbd]
  obtain ⟨-, hfloor, hpast⟩ := redei7_law x t lemma3 h
  rw [hk, hq, hdl] at hfloor hpast
  have hr := rank_two_iff x hl hk
  have hle := (lemma11 x).2.2.2
  rw [hk, hq] at hle
  refine ⟨by rw [hfloor, ← hr], fun hd => ?_⟩
  have : x.c.rankR x.β ≠ 2 := fun h2 => by rw [hr.mp h2] at hd; exact Bool.noConfusion hd
  rcases hpast with h0 | h1
  · exact Or.inl h0
  · right; omega

theorem ev_m (β : Bits7) (i : Nat) : β.ev (vec7 "m") i = (β.e 0 i ^^ β.e 2 i) := by
  rw [show vec7 "m" = [true, false, true, false] from rfl, Bits7.ev_four]
  cases β.e 0 i <;> cases β.e 1 i <;> cases β.e 2 i <;> cases β.e 3 i <;> rfl

theorem ev_a (β : Bits7) (i : Nat) : β.ev (vec7 "a0") i = β.e 0 i := by
  rw [show vec7 "a0" = [true, false, false, false] from rfl, Bits7.ev_four]
  cases β.e 0 i <;> cases β.e 1 i <;> cases β.e 2 i <;> cases β.e 3 i <;> rfl

theorem det_first : ∀ c01 c10 : Bool, ((true && false) ^^ (true && c10) ^^ (false && c01)) = c10 := by decide

theorem det_second : ∀ a0 a1 b0 b1 c01 c10 : Bool, (a0 ^^ a1) = true → (b0 ^^ b1) = true →
    (c01 ^^ c10) = ((a0 && a1) ^^ (b0 && b1)) → ((a0 && a1) ^^ (a0 && c10) ^^ (a1 && c01)) = c10 ∧ c01 = c10 := by
  decide

theorem det_third : ∀ a0 a1 b0 b1 c01 c10 : Bool, (a0 ^^ b0) = true → (a1 ^^ b1) = true → (a0 ^^ a1) = false →
    (b0 ^^ b1) = false → (c01 ^^ c10) = ((a0 && a1) ^^ (b0 && b1)) → ((a0 && a1) ^^ (a0 && c10) ^^ (a1 && c01)) = false := by
  decide

theorem det_fourth : ∀ a0 a1 b0 b1 c01 c10 : Bool, (a0 ^^ b0) = false → (a1 ^^ b1) = false → (a0 ^^ a1) = false →
    (c01 ^^ c10) = ((a0 && a1) ^^ (b0 && b1)) → ((a0 && a1) ^^ (a0 && c10) ^^ (a1 && c01)) = a0 := by
  decide

/-- **(68), first line**: `p ≡ 3`, `q ≡ 1 (mod 4)`. `U(𝔭𝔮) ≡ 2 (mod 4)` exactly where `(λ_p/𝔮) = −1`, else `4 ∣ U`. -/
theorem law68_first (x : Lemma11Setting) (hl : x.c.law = 83) (hk : x.β.k = 2) (hp : x.β.ev (vec7 "m") 0 = true)
    (hq : x.β.ev (vec7 "m") 1 = false) (t : Twist) {f : Int} (lemma3 : x.selDim = 2 + 2 * t.rho) (h : Cited t f) :
    ((¬ t.Lzero ∧ t.v2V = f) ↔ x.β.c 1 0 = true) ∧ (x.β.c 1 0 = false → t.Lzero ∨ f + 1 ≤ t.v2V) := by
  obtain ⟨-, -, -, hs, -⟩ := cases_83_84 x.c x.hc (Or.inl hl)
  have h0 : tau x 0 = true := by unfold tau; rw [hs hl]; exact hp
  have h1 : tau x 1 = false := by unfold tau; rw [hs hl]; exact hq
  have := law_two x (Or.inl hl) hk t lemma3 h
  rw [h0, h1, det_first] at this
  exact this

/-- **(68), second line**: `p ≡ q (mod 4)` and `π_𝔫 ≡ −1 (mod 4)`, so one `λ_i ≡ −1` at each place over 2.
`W(𝔭𝔮) ≡ 4 (mod 8)` exactly where `(λ_p/𝔮) = −1`, else `8 ∣ W`; and `(λ_p/𝔮) = (λ_q/𝔭)`. -/
theorem law68_second (x : Lemma11Setting) (hl : x.c.law = 84) (hk : x.β.k = 2)
    (ha : (x.β.e 0 0 ^^ x.β.e 0 1) = true) (ha' : (x.β.e 2 0 ^^ x.β.e 2 1) = true) (t : Twist) {f : Int}
    (lemma3 : x.selDim = 2 + 2 * t.rho) (h : Cited t f) :
    ((¬ t.Lzero ∧ t.v2V = f) ↔ x.β.c 1 0 = true) ∧ (x.β.c 1 0 = false → t.Lzero ∨ f + 1 ≤ t.v2V) ∧
      x.β.c 0 1 = x.β.c 1 0 := by
  obtain ⟨-, -, -, -, hs⟩ := cases_83_84 x.c x.hc (Or.inr hl)
  have h0 : tau x 0 = x.β.e 0 0 := by unfold tau; rw [hs hl, ev_a]
  have h1 : tau x 1 = x.β.e 0 1 := by unfold tau; rw [hs hl, ev_a]
  have hr := x.β.recip 0 1 (by omega) (by omega) (by omega)
  obtain ⟨hd, hc⟩ := det_second _ _ _ _ _ _ ha ha' hr
  have := law_two x (Or.inr hl) hk t lemma3 h
  rw [h0, h1, hd] at this
  exact ⟨this.1, this.2, hc⟩

/-- **(68), third line**: `p ≡ q ≡ 3 (mod 4)` and `π_𝔫 ≡ 1 (mod 4)`. `8 ∣ W(𝔭𝔮)`. -/
theorem law68_third (x : Lemma11Setting) (hl : x.c.law = 84) (hk : x.β.k = 2) (hp : x.β.ev (vec7 "m") 0 = true)
    (hq : x.β.ev (vec7 "m") 1 = true) (ha : (x.β.e 0 0 ^^ x.β.e 0 1) = false)
    (ha' : (x.β.e 2 0 ^^ x.β.e 2 1) = false) (t : Twist) {f : Int} (lemma3 : x.selDim = 2 + 2 * t.rho)
    (h : Cited t f) : t.Lzero ∨ f + 1 ≤ t.v2V := by
  obtain ⟨-, -, -, -, hs⟩ := cases_83_84 x.c x.hc (Or.inr hl)
  have h0 : tau x 0 = x.β.e 0 0 := by unfold tau; rw [hs hl, ev_a]
  have h1 : tau x 1 = x.β.e 0 1 := by unfold tau; rw [hs hl, ev_a]
  rw [ev_m] at hp hq
  have hr := x.β.recip 0 1 (by omega) (by omega) (by omega)
  have hd := det_third _ _ _ _ _ _ hp hq ha ha' hr
  have := (law_two x (Or.inr hl) hk t lemma3 h).2
  rw [h0, h1] at this
  exact this hd

/-- **(68), fourth line**: `p ≡ q ≡ 1 (mod 4)` and `π_𝔫 ≡ 1 (mod 4)`, so `λ_p ≡ λ_q (mod 4)`.
`W(𝔭𝔮) ≡ 4 (mod 8)` exactly where `λ_p ≡ λ_q ≡ −1 (mod 4)`, else `8 ∣ W`. -/
theorem law68_fourth (x : Lemma11Setting) (hl : x.c.law = 84) (hk : x.β.k = 2) (hp : x.β.ev (vec7 "m") 0 = false)
    (hq : x.β.ev (vec7 "m") 1 = false) (ha : (x.β.e 0 0 ^^ x.β.e 0 1) = false) (t : Twist) {f : Int}
    (lemma3 : x.selDim = 2 + 2 * t.rho) (h : Cited t f) :
    ((¬ t.Lzero ∧ t.v2V = f) ↔ x.β.e 0 0 = true) ∧ (x.β.e 0 0 = false → t.Lzero ∨ f + 1 ≤ t.v2V) ∧
      x.β.e 0 0 = x.β.e 0 1 := by
  obtain ⟨-, -, -, -, hs⟩ := cases_83_84 x.c x.hc (Or.inr hl)
  have h0 : tau x 0 = x.β.e 0 0 := by unfold tau; rw [hs hl, ev_a]
  have h1 : tau x 1 = x.β.e 0 1 := by unfold tau; rw [hs hl, ev_a]
  rw [ev_m] at hp hq
  have hr := x.β.recip 0 1 (by omega) (by omega) (by omega)
  have hd := det_fourth _ _ _ _ _ _ hp hq ha hr
  have := law_two x (Or.inr hl) hk t lemma3 h
  rw [h0, h1, hd] at this
  refine ⟨this.1, this.2, ?_⟩
  revert ha; cases x.β.e 0 0 <;> cases x.β.e 0 1 <;> decide

end ThetaLaws.TwoAdic
