import ThetaLaws.Ternary.RvzCount

/-!
# Lemma B of `rvz-twists.md`: the theta side's lattice sum is `κ L`

Part 2 of `cases.py`. Let `S(W)` be the lattice sum `Σ_{α ≠ 0} W(α) ε_K(α) ᾱ^{2p+1} / |α|^{2p+2+2s}` at `s = 0`,
continued by Hecke, for weights `W` periodic mod 8. Lemma B says `S(W_θ) = κ S(W_L)`, with `W_θ` the weight of
`S_θ` and `W_L` that of `L(ψ^{2k-1} ⊗ χ, k)`, both with `ε_K` taken out (the 2-adic parts of `cases.py`).

What is taken from analysis is `HeckeSum`: `S` is linear, and the substitutions `α = πβ` and `α = uβ` give
`S([π ∣ ·] W) = z S(W(π ·))` and `S(W) = φ_u S(W(u ·))`, with `z = ε_K(π) f_0(π)` and `φ_u = ε_K(u) f_0(u)`.
These hold for the absolutely convergent sums at `s > 1/2`, and so for their continuations at `s = 0`.

The argument replaces Lemma C (value) by a certificate. Let `D = c₁ W_θ - c₂ W_L` and
`Y = (1 - z) Σ_{e < E} z^e D(π^e ·) + z^E D(0)`, with `π^E ∈ 8 O_K`. Then `z Y(π β) = Y(β) - (1 - z) D(β)`, so
`S(Y) = S([π ∤ ·] Y) + S(Y) - (1 - z) S(D)`. If the unit average of `[π ∤ ·] Y` vanishes, then `S(D) = 0`.
Both facts are checked on the residues mod 8, in `O_K` scaled to integers, by `decide +kernel`. Over `ℚ(√-7)`
no unit average is needed, `π = 2` and `z = 1/2`; this is `cases.py`'s comparison at each `e = i - j`, with the
sum over `n` folded into `Y`.
-/

namespace ThetaLaws.Ternary.Rvz

open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

/-! ## More arithmetic in `O_K` -/

def pw (F : Fld) (x : Pt) : Nat → Pt
  | 0 => (1, 0)
  | n + 1 => mulK F (pw F x n) x

def addP (u v : Pt) : Pt := (u.1 + v.1, u.2 + v.2)
def smulP (c : Int) (u : Pt) : Pt := (c * u.1, c * u.2)
def sumP (L : List Pt) : Pt := L.foldr addP (0, 0)

theorem normK_mod8 (F : Fld) (x y a b : Int) : normK F (x + 8 * a, y + 8 * b) % 8 = normK F (x, y) % 8 := by
  have e : normK F (x + 8 * a, y + 8 * b) = normK F (x, y) +
      8 * (2 * x * a + 8 * a * a + F.dl * (x * b + a * y + 8 * a * b) + F.c0 * (2 * y * b + 8 * b * b)) := by
    simp only [normK, qf]; grind
  rw [e, Int.add_mul_emod_self_left]

/-! ## The weights -/

def chi1 (n : Int) : Int := if n % 2 = 1 then 1 else 0
def chim4 (n : Int) : Int := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
def chi8 (n : Int) : Int := if n % 8 = 1 ∨ n % 8 = 7 then 1 else if n % 8 = 3 ∨ n % 8 = 5 then -1 else 0
def chim8 (n : Int) : Int := if n % 8 = 1 ∨ n % 8 = 3 then 1 else if n % 8 = 5 ∨ n % 8 = 7 then -1 else 0

/-- `χ(n)` depends on `n mod 8` -/
def Chi8 (χ : Int → Int) : Prop := ∀ n m : Int, n % 8 = m % 8 → χ n = χ m

theorem chi8_chi1 : Chi8 chi1 := fun n m h => by unfold chi1; rw [show n % 2 = m % 2 by omega]
theorem chi8_chim4 : Chi8 chim4 := fun n m h => by unfold chim4; rw [show n % 4 = m % 4 by omega]
theorem chi8_chi8 : Chi8 chi8 := fun n m h => by unfold chi8; rw [h]
theorem chi8_chim8 : Chi8 chim8 := fun n m h => by unfold chim8; rw [h]

/-- `W_θ = Σ_t a_t M_t ε(M_t) [α ∈ Λ_t]`, scaled to integers: `α = (a + b√-D)/2` lies in
`Λ_t = M_t (ℤ + (t/2s)√-D ℤ)` when `2M_t ∣ a` and `b_t ∣ b`. Each entry is `(c, 2M_t, b_t)`. -/
def thetaW (F : Fld) (L : List (Int × Int × Int)) (a : Pt) : Int :=
  (L.map fun c => if (2 * a.1 + F.dl * a.2) % c.2.1 = 0 ∧ a.2 % c.2.2 = 0 then c.1 else 0).sum

/-- at `D = 4`, `ε(Re α / M_t) = χ_{-4}(Re α)`, as every `M_t = 1` -/
def thetaW4 (L : List (Int × Int × Int)) (a : Pt) : Int :=
  (L.map fun c => if (2 * a.1) % c.2.1 = 0 ∧ a.2 % c.2.2 = 0 then c.1 * chim4 a.1 else 0).sum

/-- `w W_L = χ(N α)` at odd `α` over `ℚ(√-7)`, where `ψ_f(α) = ε_K(α)` -/
def LW7 (χ : Int → Int) (a : Pt) : Pt := if normK F7 a % 2 = 1 then (χ (normK F7 a), 0) else (0, 0)

/-- the root of unity `u ∈ U` with `u α ≡ 1 mod c` -/
def unitFor (F : Fld) (U : List Pt) (c a : Pt) : Pt :=
  (U.find? fun u => decide (dvdK F c ((mulK F u a).1 - 1, (mulK F u a).2))).getD (1, 0)

/-- `w W_L = χ(N α) ū^{2p+1}` at odd `α` over `ℚ(i)` and `ℚ(√-3)`, where `ψ_f(α) = ε_K(α) u` -/
def LWu (F : Fld) (U : List Pt) (c : Pt) (χ : Int → Int) (p : Nat) (a : Pt) : Pt :=
  if normK F a % 2 = 1 then smulP (χ (normK F a)) (pw F (conjK F (unitFor F U c a)) (2 * p + 1)) else (0, 0)

/-- the cube roots of 1 in `ℤ[(1 + √-3)/2]` -/
def cube3 : List Pt := [(1, 0), (-1, 1), (0, -1)]

/-- `Y = (1 - z) Σ_{e < E} z^e D(π^e ·) + z^E D(0)`, times `2^E`, with `z = zr/2` -/
def certY (F : Fld) (π zr : Pt) (E : Nat) (D : Pt → Pt) (b : Pt) : Pt :=
  addP (mulK F (2 - zr.1, -zr.2) (sumP ((List.range E).map fun e =>
      mulK F (pw F zr e) (smulP (2 ^ (E - 1 - e)) (D (mulK F (pw F π e) b))))))
    (mulK F (pw F zr E) (D (0, 0)))

/-! ## Periodicity -/

theorem per_thetaW (F : Fld) (L : List (Int × Int × Int)) (hL : ∀ c ∈ L, c.2.1 ∣ 8 ∧ c.2.2 ∣ 8) :
    Per 8 (thetaW F L) := by
  intro x y a b
  unfold thetaW
  congr 1
  apply List.map_congr_left
  intro c hc
  obtain ⟨⟨k1, h1⟩, ⟨k2, h2⟩⟩ := hL c hc
  have e1 : 2 * (x + 8 * a) + F.dl * (y + 8 * b) = (2 * x + F.dl * y) + c.2.1 * (k1 * (2 * a + F.dl * b)) := by
    rw [← Int.mul_assoc, ← h1]; grind
  have e2 : y + 8 * b = y + c.2.2 * (k2 * b) := by rw [← Int.mul_assoc, ← h2]
  simp only
  rw [e1, e2, Int.add_mul_emod_self_left, Int.add_mul_emod_self_left]

theorem per_thetaW4 (L : List (Int × Int × Int)) (hL : ∀ c ∈ L, c.2.1 ∣ 8 ∧ c.2.2 ∣ 8) :
    Per 8 (thetaW4 L) := by
  intro x y a b
  unfold thetaW4
  congr 1
  apply List.map_congr_left
  intro c hc
  obtain ⟨⟨k1, h1⟩, ⟨k2, h2⟩⟩ := hL c hc
  have e1 : 2 * (x + 8 * a) = 2 * x + c.2.1 * (k1 * (2 * a)) := by rw [← Int.mul_assoc, ← h1]; grind
  have e2 : y + 8 * b = y + c.2.2 * (k2 * b) := by rw [← Int.mul_assoc, ← h2]
  have e3 : chim4 (x + 8 * a) = chim4 x := by unfold chim4; rw [show (x + 8 * a) % 4 = x % 4 by omega]
  simp only
  rw [e1, e2, Int.add_mul_emod_self_left, Int.add_mul_emod_self_left, e3]

theorem per_LW7 {χ : Int → Int} (hχ : Chi8 χ) : Per 8 (LW7 χ) := by
  intro x y a b
  unfold LW7
  have h := normK_mod8 F7 x y a b
  rw [hχ _ _ h, show normK F7 (x + 8 * a, y + 8 * b) % 2 = normK F7 (x, y) % 2 by omega]

theorem per_unitFor (F : Fld) (U : List Pt) (c : Pt)
    (hc : ∀ a b : Int, normK F c ∣ 8 * (mulK F (a, b) (conjK F c)).1 ∧ normK F c ∣ 8 * (mulK F (a, b) (conjK F c)).2) :
    Per 8 (unitFor F U c) := by
  intro x y a b
  have hp := Per.dvd (M := 8) F c hc
  have key : ∀ u : Pt, dvdK F c ((mulK F u (x + 8 * a, y + 8 * b)).1 - 1, (mulK F u (x + 8 * a, y + 8 * b)).2) ↔
      dvdK F c ((mulK F u (x, y)).1 - 1, (mulK F u (x, y)).2) := by
    intro u
    have e : mulK F u (x + 8 * a, y + 8 * b) = ((mulK F u (x, y)).1 + 8 * (mulK F u (a, b)).1,
        (mulK F u (x, y)).2 + 8 * (mulK F u (a, b)).2) := mul_add_scale F u x y a b 8
    have := hp ((mulK F u (x, y)).1 - 1) (mulK F u (x, y)).2 (mulK F u (a, b)).1 (mulK F u (a, b)).2
    simp only [ind] at this
    rw [e, show (mulK F u (x, y)).1 + 8 * (mulK F u (a, b)).1 - 1 =
      (mulK F u (x, y)).1 - 1 + 8 * (mulK F u (a, b)).1 by omega]
    by_cases h : dvdK F c ((mulK F u (x, y)).1 - 1, (mulK F u (x, y)).2)
    · simp only [h, iff_true]
      by_cases hn : dvdK F c ((mulK F u (x, y)).1 - 1 + 8 * (mulK F u (a, b)).1,
          (mulK F u (x, y)).2 + 8 * (mulK F u (a, b)).2)
      · exact hn
      · simp only [hn, h, ↓reduceIte] at this; omega
    · simp only [h, iff_false]; intro hn; simp only [hn, h, ↓reduceIte] at this; omega
  have hf : (fun u => decide (dvdK F c ((mulK F u (x + 8 * a, y + 8 * b)).1 - 1,
      (mulK F u (x + 8 * a, y + 8 * b)).2))) = fun u => decide (dvdK F c ((mulK F u (x, y)).1 - 1, (mulK F u (x, y)).2)) := by
    funext u; exact decide_eq_decide.2 (key u)
  unfold unitFor
  rw [hf]

theorem per_LWu (F : Fld) (U : List Pt) (c : Pt)
    (hc : ∀ a b : Int, normK F c ∣ 8 * (mulK F (a, b) (conjK F c)).1 ∧ normK F c ∣ 8 * (mulK F (a, b) (conjK F c)).2)
    {χ : Int → Int} (hχ : Chi8 χ) (p : Nat) : Per 8 (LWu F U c χ p) := by
  intro x y a b
  unfold LWu
  have h := normK_mod8 F x y a b
  rw [hχ _ _ h, show normK F (x + 8 * a, y + 8 * b) % 2 = normK F (x, y) % 2 by omega,
    per_unitFor F U c hc x y a b]

theorem Per.sub8 {D1 D2 : Pt → Pt} (h1 : Per 8 D1) (h2 : Per 8 D2) (c1 c2 : Int) :
    Per 8 fun a => addP (smulP c1 (D1 a)) (smulP (-c2) (D2 a)) := by
  intro x y a b; simp only [h1 x y a b, h2 x y a b]

theorem per_certY (F : Fld) (π zr : Pt) (E : Nat) {D : Pt → Pt} (hD : Per 8 D) : Per 8 (certY F π zr E D) := by
  intro x y a b
  unfold certY
  congr 3
  apply List.map_congr_left
  intro e _
  have := (hD.unit F (pw F π e)) x y a b
  simp only at this
  rw [this]

/-! ## The model of `K` in a field `V` -/

variable {V : Type} [Field V]

/-- `x + y ω` in `V`, where `ω² = dl ω - c0` -/
def iota (ω : V) (u : Pt) : V := Int.cast u.1 + Int.cast u.2 * ω

def Root (F : Fld) (ω : V) : Prop := ω * ω = Int.cast F.dl * ω - Int.cast F.c0

theorem iota_mul {F : Fld} {ω : V} (hω : Root F ω) (u v : Pt) :
    iota ω (mulK F u v) = iota ω u * iota ω v := by
  unfold Root at hω; simp only [iota, mulK]; grind

theorem iota_add (ω : V) (u v : Pt) : iota ω (addP u v) = iota ω u + iota ω v := by
  simp only [iota, addP]; grind

theorem iota_smul (ω : V) (c : Int) (u : Pt) : iota ω (smulP c u) = Int.cast c * iota ω u := by
  simp only [iota, smulP]; grind

theorem iota_zero (ω : V) : iota ω (0, 0) = 0 := by simp only [iota]; grind

theorem iota_one (ω : V) : iota ω (1, 0) = 1 := by simp only [iota]; grind

theorem iota_pw {F : Fld} {ω : V} (hω : Root F ω) (x : Pt) (n : Nat) : iota ω (pw F x n) = iota ω x ^ n := by
  induction n with
  | zero => rw [pw, iota_one, Semiring.pow_zero]
  | succ n ih => rw [pw, iota_mul hω, ih, Semiring.pow_succ]

theorem iota_sumP (ω : V) (L : List Pt) : iota ω (sumP L) = (L.map (iota ω)).sum := by
  induction L with
  | nil => exact iota_zero ω
  | cons u L ih => simp only [sumP, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢; rw [iota_add, ih]

theorem intCast_ne [IsCharP V 0] {n : Int} (hn : n ≠ 0) : (Int.cast n : V) ≠ 0 := by
  intro h
  have := (IsCharP.intCast_eq_zero_iff (α := V) (p := 0) n).1 h
  simp at this; exact hn this

theorem iota_ne [IsCharP V 0] {F : Fld} {ω : V} (hω : Root F ω) {c : Pt} (hc : normK F c ≠ 0) : iota ω c ≠ 0 := by
  intro h
  have e : iota ω c * iota ω (conjK F c) = Int.cast (normK F c) := by
    rw [← iota_mul hω]
    have : mulK F c (conjK F c) = (normK F c, 0) := by
      simp only [mulK, conjK, normK, qf, Prod.mk.injEq]; constructor <;> grind
    rw [this]; simp only [iota]; grind
  rw [h] at e
  exact intCast_ne (V := V) hc (by rw [← e]; grind)

theorem sum_constV {α : Type} (U : List α) (c : V) : (U.map fun _ => c).sum = Int.cast (U.length : Int) * c := by
  induction U with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil]; grind
  | cons u U ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; push_cast; grind

theorem Per.vsmul {M : Int} {W : Pt → V} (h : Per M W) (c : V) : Per M fun a => c * W a := by
  intro x y a b; simp only [h x y a b]

/-! ## Hecke's lattice sum -/

/-- **Hecke's lattice sum (named hypothesis).** `S(W)` stands for the continuation to `s = 0` of
`Σ_{α ≠ 0} W(α) ε_K(α) ᾱ^{2p+1} / |α|^{2p+2+2s}` on weights periodic mod 8. It is linear, and the substitutions
`α = πβ` and `α = uβ` give `S([π ∣ ·] W) = z S(W(π ·))` and `S(W) = φ_u S(W(u ·))`. -/
structure HeckeSum (F : Fld) (S : (Pt → V) → V) (π : Pt) (z : V) (U : List (Pt × V)) : Prop where
  add : ∀ W W' : Pt → V, Per 8 W → Per 8 W' → S (fun a => W a + W' a) = S W + S W'
  smul : ∀ (c : V) (W : Pt → V), Per 8 W → S (fun a => c * W a) = c * S W
  prime : ∀ W : Pt → V, Per 8 W → S (fun a => if dvdK F π a then W a else 0) = z * S (fun b => W (mulK F π b))
  unit : ∀ uφ ∈ U, ∀ W : Pt → V, Per 8 W → S W = uφ.2 * S (fun a => W (mulK F uφ.1 a))

theorem HeckeSum.zero {F : Fld} {S : (Pt → V) → V} {π : Pt} {z : V} {U : List (Pt × V)}
    (hS : HeckeSum F S π z U) : S (fun _ => 0) = 0 := by
  have := hS.smul 0 (fun _ => 0) (fun _ _ _ _ => rfl)
  simp only [Semiring.zero_mul] at this
  rw [this]

theorem HeckeSum.list {F : Fld} {S : (Pt → V) → V} {π : Pt} {z : V} {U : List (Pt × V)}
    (hS : HeckeSum F S π z U) (L : List (Pt → V)) (hL : ∀ W ∈ L, Per 8 W) :
    S (fun a => (L.map fun W => W a).sum) = (L.map S).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil]; exact hS.zero
  | cons W L ih =>
    simp only [List.map_cons, List.sum_cons]
    have hW := hL W (List.mem_cons_self ..)
    have hL' : ∀ W ∈ L, Per 8 W := fun W' h => hL W' (List.mem_cons_of_mem _ h)
    have hP : Per 8 fun a => (L.map fun W => W a).sum := by
      intro x y a b; simp only; congr 1; exact List.map_congr_left fun W' h => hL' W' h x y a b
    rw [hS.add W _ hW hP, ih hL']

/-- **The certificate.** If `z Y(πβ) = Y(β) - (1 - z) D(β)` and the unit average of `[π ∤ ·] Y` vanishes on
the residues mod 8, then `S(D) = 0`. Here `z = zr/2`, and `Y`, `D` are integral. -/
theorem certify [IsCharP V 0] {F : Fld} {ω : V} (hω : Root F ω) {S : (Pt → V) → V} {π zr : Pt} {E : Nat}
    {U : List (Pt × Pt)} (hS : HeckeSum F S π (iota ω zr / 2) (U.map fun uφ => (uφ.1, iota ω uφ.2)))
    (hπ : ∀ a b : Int, normK F π ∣ 8 * (mulK F (a, b) (conjK F π)).1 ∧ normK F π ∣ 8 * (mulK F (a, b) (conjK F π)).2)
    (hU : U ≠ []) (hz : normK F (2 - zr.1, -zr.2) ≠ 0)
    {D Y : Pt → Pt} (hD : Per 8 D) (hY : Per 8 Y)
    (C1 : ∀ a : Nat, a < 8 → ∀ b : Nat, b < 8 → mulK F zr (Y (mulK F π ((a : Int), (b : Int)))) =
      addP (smulP 2 (Y ((a : Int), (b : Int)))) (smulP (-(2 ^ E)) (mulK F (2 - zr.1, -zr.2) (D ((a : Int), (b : Int))))))
    (C2 : ∀ a : Nat, a < 8 → ∀ b : Nat, b < 8 → sumP (U.map fun uφ =>
      if dvdK F π (mulK F uφ.1 ((a : Int), (b : Int))) then (0, 0)
      else mulK F uφ.2 (Y (mulK F uφ.1 ((a : Int), (b : Int))))) = (0, 0)) :
    S (fun a => iota ω (D a)) = 0 := by
  have hpd : Per 8 fun a => ind (dvdK F π a) := Per.dvd F π hπ
  have hdvd : ∀ x y a b : Int, dvdK F π (x + 8 * a, y + 8 * b) ↔ dvdK F π (x, y) := by
    intro x y a b
    have := hpd x y a b
    simp only [ind] at this
    by_cases h : dvdK F π (x, y)
    · simp only [h, iff_true]
      by_cases hn : dvdK F π (x + 8 * a, y + 8 * b)
      · exact hn
      · simp only [hn, h, ↓reduceIte] at this; omega
    · simp only [h, iff_false]; intro hn; simp only [hn, h, ↓reduceIte] at this; omega
  -- the checks hold everywhere
  have C1' : ∀ w : Pt, mulK F zr (Y (mulK F π w)) =
      addP (smulP 2 (Y w)) (smulP (-(2 ^ E)) (mulK F (2 - zr.1, -zr.2) (D w))) := by
    refine per_check (M := 8) (by decide) (?_ : Per 8 _) (?_ : Per 8 _) C1
    · intro x y a b
      have := (hY.unit F π) x y a b
      simp only at this ⊢; rw [this]
    · intro x y a b; simp only; rw [hY x y a b, hD x y a b]
  have C2' : ∀ w : Pt, sumP (U.map fun uφ => if dvdK F π (mulK F uφ.1 w) then (0, 0)
      else mulK F uφ.2 (Y (mulK F uφ.1 w))) = (0, 0) := by
    refine per_check (M := 8) (R := fun _ => ((0 : Int), (0 : Int))) (by decide) (?_ : Per 8 _)
      (fun _ _ _ _ => rfl) C2
    intro x y a b
    simp only
    congr 1
    apply List.map_congr_left
    intro uφ _
    have := (hY.unit F uφ.1) x y a b
    simp only at this
    rw [this]
    simp only [mul_add_scale, hdvd]
  -- the pieces of `S(Y)`
  let Yv : Pt → V := fun a => iota ω (Y a)
  let Dv : Pt → V := fun a => iota ω (D a)
  have pY : Per 8 Yv := fun x y a b => by simp only [Yv, hY x y a b]
  have pD : Per 8 Dv := fun x y a b => by simp only [Dv, hD x y a b]
  let X : Pt → V := fun a => if dvdK F π a then 0 else Yv a
  let P : Pt → V := fun a => if dvdK F π a then Yv a else 0
  have pX : Per 8 X := fun x y a b => by simp only [X, hdvd, pY x y a b]
  have pP : Per 8 P := fun x y a b => by simp only [P, hdvd, pY x y a b]
  have split : S Yv = S X + S P := by
    rw [← hS.add X P pX pP]
    congr 1; funext a; simp only [X, P]; split <;> grind
  -- `2 S([π ∣ ·] Y) = 2 S(Y) - 2^E (2 - zr) S(D)`
  have pYπ : Per 8 fun b => Yv (mulK F π b) := pY.unit F π
  have hP : 2 * S P = 2 * S Yv + (-(Int.cast (2 ^ E : Int)) * iota ω (2 - zr.1, -zr.2)) * S Dv := by
    have h1 := hS.prime Yv pY
    have h2 := hS.smul (iota ω zr) _ pYπ
    have e : (fun b => iota ω zr * Yv (mulK F π b)) = fun b => 2 * Yv b +
        (-(Int.cast (2 ^ E : Int)) * iota ω (2 - zr.1, -zr.2)) * Dv b := by
      funext b
      have := congrArg (iota ω) (C1' b)
      rw [iota_mul hω, iota_add, iota_smul, iota_smul, iota_mul hω] at this
      simp only [Yv, Dv, this]; grind
    rw [e, hS.add _ _ (pY.vsmul 2) (pD.vsmul _), hS.smul 2 Yv pY, hS.smul _ Dv pD] at h2
    have : S P = iota ω zr / 2 * S fun b => Yv (mulK F π b) := h1
    rw [this]; grind
  -- `S([π ∤ ·] Y) = 0` by the unit average
  have hX : S X = 0 := by
    have each : ∀ uφ ∈ U, S X = S (fun a => iota ω uφ.2 * X (mulK F uφ.1 a)) := by
      intro uφ huφ
      rw [hS.unit (uφ.1, iota ω uφ.2) (List.mem_map.2 ⟨uφ, huφ, rfl⟩) X pX, hS.smul _ _ (pX.unit F uφ.1)]
    have tot := hS.list (U.map fun uφ => fun a => iota ω uφ.2 * X (mulK F uφ.1 a)) (by
      intro W hW; simp only [List.mem_map] at hW; obtain ⟨uφ, _, rfl⟩ := hW; exact (pX.unit F uφ.1).vsmul _)
    have zero : (fun a => ((U.map fun uφ => fun a => iota ω uφ.2 * X (mulK F uφ.1 a)).map fun W => W a).sum) =
        fun _ => (0 : V) := by
      funext a
      have := congrArg (iota ω) (C2' a)
      rw [iota_sumP, iota_zero] at this
      rw [← this, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro uφ _
      simp only [Function.comp_def, X]
      split
      · rw [iota_zero]; grind
      · rw [iota_mul hω]
    rw [zero, hS.zero, List.map_map] at tot
    have : (U.map (S ∘ fun uφ => fun a => iota ω uφ.2 * X (mulK F uφ.1 a))) = U.map fun _ => S X :=
      List.map_congr_left fun uφ h => (each uφ h).symm
    rw [this] at tot
    have hl : (U.map fun _ => S X).sum = Int.cast (U.length : Int) * S X := sum_constV U (S X)
    rw [hl] at tot
    have hn : (Int.cast (U.length : Int) : V) ≠ 0 :=
      intCast_ne (by have := List.length_pos_iff.2 hU; omega)
    grind
  have h2E : (Int.cast (2 ^ E : Int) : V) ≠ 0 := intCast_ne (Int.pow_ne_zero (by decide))
  have hzv := iota_ne hω hz
  rw [hX] at split
  have : (Int.cast (2 ^ E : Int) : V) * iota ω (2 - zr.1, -zr.2) * S Dv = 0 := by grind
  grind

/-! ## The three fields -/

/-- `ε_K` mod `√-7` and mod `√-3`, read from `α ≡ a/2`, `α = (a + b√-D)/2` -/
def eps7 (u : Pt) : Int :=
  if (2 * u.1 + u.2) * 4 % 7 = 1 ∨ (2 * u.1 + u.2) * 4 % 7 = 2 ∨ (2 * u.1 + u.2) * 4 % 7 = 4 then 1
  else if (2 * u.1 + u.2) * 4 % 7 = 0 then 0 else -1
def eps3 (u : Pt) : Int :=
  if (2 * u.1 + u.2) * 2 % 3 = 1 then 1 else if (2 * u.1 + u.2) * 2 % 3 = 2 then -1 else 0

/-- `ε_K(u) f_0(u) = ε_K(u) ū^{2p+1} / N(u)^{p+1}` -/
def zeta (F : Fld) (ω : V) (ε : Int) (u : Pt) (p : Nat) : V :=
  Int.cast ε * iota ω (conjK F u) ^ (2 * p + 1) / (Int.cast (normK F u)) ^ (p + 1)

/-- Hecke's lattice sum over `ℚ(√-7)` at `p`, with `π = 2` -/
def Hecke7 (ω : V) (S : (Pt → V) → V) (p : Nat) : Prop :=
  HeckeSum F7 S (2, 0) (zeta F7 ω (eps7 (2, 0)) (2, 0) p) []
/-- over `ℚ(√-3)`, with `π = 2` and the six units -/
def Hecke3 (ω : V) (S : (Pt → V) → V) (p : Nat) : Prop :=
  HeckeSum F3 S (2, 0) (zeta F3 ω (eps3 (2, 0)) (2, 0) p) (U3.map fun u => (u, zeta F3 ω (eps3 u) u p))
/-- over `ℚ(i)`, with `π = 1 + i` and the four units -/
def Hecke4 (ω : V) (S : (Pt → V) → V) (p : Nat) : Prop :=
  HeckeSum F4 S (1, 1) (zeta F4 ω 1 (1, 1) p) (U4.map fun u => (u, zeta F4 ω 1 u p))

theorem pow_ne {a : V} (ha : a ≠ 0) (n : Nat) : a ^ n ≠ 0 := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact fun h => Field.zero_ne_one h.symm
  | succ n ih => rw [Semiring.pow_succ]; intro h; grind

theorem pow_period {a : V} {T : Nat} (h : a ^ T = 1) (n q : Nat) : a ^ (n + T * q) = a ^ n := by
  induction q with
  | zero => simp
  | succ q ih => rw [show n + T * (q + 1) = (n + T * q) + T by grind, Semiring.pow_add, ih, h]; grind

theorem two_ne [IsCharP V 0] : (2 : V) ≠ 0 := by
  have := intCast_ne (V := V) (n := 2) (by decide)
  intro h; apply this; rw [← h]; grind

/-- `ι(2)^{2p+1} / 4^{p+1} = 1/2` -/
theorem zeta_two [IsCharP V 0] {F : Fld} (ω : V) (_hdl : F.dl * 0 = 0) (ε : Int) (hN : normK F (2, 0) = 4)
    (p : Nat) : zeta F ω ε (2, 0) p = iota ω (ε, 0) / 2 := by
  unfold zeta
  have hc : iota ω (conjK F (2, 0)) = 2 := by simp only [iota, conjK]; grind
  rw [hc, hN]
  have h4 : (Int.cast (4 : Int) : V) ^ (p + 1) = 2 * 2 ^ (2 * p + 1) := by
    induction p with
    | zero => simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
    | succ p ih =>
      rw [Semiring.pow_succ, ih, show 2 * (p + 1) + 1 = (2 * p + 1) + 1 + 1 by omega, Semiring.pow_succ,
        Semiring.pow_succ]; grind
  rw [h4]
  have := pow_ne (two_ne (V := V)) (2 * p + 1)
  have := two_ne (V := V)
  simp only [iota]; grind

theorem Hecke7.cert [IsCharP V 0] {ω : V} {S : (Pt → V) → V} {p : Nat} (hS : Hecke7 ω S p) :
    HeckeSum F7 S (2, 0) (iota ω (1, 0) / 2) ([((1, 0), (1, 0))].map fun uφ => (uφ.1, iota ω uφ.2)) := by
  unfold Hecke7 at hS
  rw [zeta_two ω (by decide) _ (by decide), show eps7 (2, 0) = 1 by decide] at hS
  refine ⟨hS.add, hS.smul, hS.prime, ?_⟩
  intro uφ huφ W _
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at huφ
  subst huφ
  simp only [iota_one, mulK_one]; grind

/-- the residue checks of `certify`, at `D` and `Y = certY D` -/
def Checks (F : Fld) (π zr : Pt) (E : Nat) (U : List (Pt × Pt)) (D : Pt → Pt) : Prop :=
  (∀ a : Nat, a < 8 → ∀ b : Nat, b < 8 → mulK F zr (certY F π zr E D (mulK F π ((a : Int), (b : Int)))) =
    addP (smulP 2 (certY F π zr E D ((a : Int), (b : Int))))
      (smulP (-(2 ^ E)) (mulK F (2 - zr.1, -zr.2) (D ((a : Int), (b : Int)))))) ∧
  (∀ a : Nat, a < 8 → ∀ b : Nat, b < 8 → sumP (U.map fun uφ =>
    if dvdK F π (mulK F uφ.1 ((a : Int), (b : Int))) then (0, 0)
    else mulK F uφ.2 (certY F π zr E D (mulK F uφ.1 ((a : Int), (b : Int))))) = (0, 0))

instance (F : Fld) (π zr : Pt) (E : Nat) (U : List (Pt × Pt)) (D : Pt → Pt) : Decidable (Checks F π zr E U D) := by
  unfold Checks; infer_instance

/-- `c₁ W_θ - c₂ W_L` -/
def comb (c1 c2 : Int) (Wt : Pt → Int) (Wl : Pt → Pt) (a : Pt) : Pt :=
  addP (smulP c1 (Wt a, 0)) (smulP (-c2) (Wl a))

theorem split_comb {F : Fld} {S : (Pt → V) → V} {π : Pt} {z : V} {U : List (Pt × V)} (hS : HeckeSum F S π z U)
    (ω : V) {c1 c2 : Int} {Wt : Pt → Int} {Wl : Pt → Pt} (ht : Per 8 Wt) (hl : Per 8 Wl)
    (h : S (fun a => iota ω (comb c1 c2 Wt Wl a)) = 0) :
    Int.cast c1 * S (fun a => Int.cast (Wt a)) = Int.cast c2 * S (fun a => iota ω (Wl a)) := by
  have pt : Per 8 fun a => (Int.cast (Wt a) : V) := fun x y a b => by simp only [ht x y a b]
  have pl : Per 8 fun a => iota ω (Wl a) := fun x y a b => by simp only [hl x y a b]
  have e : (fun a => iota ω (comb c1 c2 Wt Wl a)) = fun a => Int.cast c1 * (Int.cast (Wt a) : V) +
      Int.cast (-c2) * iota ω (Wl a) := by
    funext a; simp only [comb, iota_add, iota_smul]; simp only [iota]; grind
  rw [e, hS.add _ _ (pt.vsmul _) (pl.vsmul _), hS.smul _ _ pt, hS.smul _ _ pl] at h
  grind

theorem dvd8_two (F : Fld) (a b : Int) :
    normK F (2, 0) ∣ 8 * (mulK F (a, b) (conjK F (2, 0))).1 ∧ normK F (2, 0) ∣ 8 * (mulK F (a, b) (conjK F (2, 0))).2 := by
  have e1 : normK F (2, 0) = 4 := by simp only [normK, qf]; grind
  have e2 : mulK F (a, b) (conjK F (2, 0)) = (2 * a, 2 * b) := by
    simp only [mulK, conjK, Prod.mk.injEq]; constructor <;> grind
  rw [e1, e2]; constructor <;> omega

/-- **Lemma B over `ℚ(√-7)`**, from the checks: `c₁ S(W_θ) = c₂ S(w W_L)` at every `p`. -/
theorem lemmaB7 [IsCharP V 0] {ω : V} (hω : Root F7 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke7 ω S p)
    {c1 c2 : Int} {Wt : Pt → Int} {Wl : Pt → Pt} (ht : Per 8 Wt) (hl : Per 8 Wl)
    (hc : Checks F7 (2, 0) (1, 0) 3 [((1, 0), (1, 0))] (comb c1 c2 Wt Wl)) :
    Int.cast c1 * S (fun a => Int.cast (Wt a)) = Int.cast c2 * S (fun a => iota ω (Wl a)) := by
  have hD : Per 8 (comb c1 c2 Wt Wl) := fun x y a b => by simp only [comb, ht x y a b, hl x y a b]
  exact split_comb hS.cert ω ht hl (certify hω hS.cert (dvd8_two F7) (by simp) (by decide) hD (per_certY _ _ _ _ hD)
    hc.1 hc.2)

/-! ## The rows over `ℚ(√-7)`

`W_θ` lists `(a_t M_t ε(M_t), 2M_t, b_t)` for the `t` with `a_t ≠ 0`; `L = S(w W_L)/w` with `w = 2`. -/

def T_RVZ : List (Int × Int × Int) := [(-2, 4, 2), (4, 2, 2), (-2, 2, 4)]
def T41 : List (Int × Int × Int) := [(4, 8, 2), (-4, 4, 2), (2, 2, 2), (-4, 2, 4), (4, 2, 8)]
def T44a : List (Int × Int × Int) := [(-2, 4, 2), (2, 2, 4)]
def T44b : List (Int × Int × Int) := [(-4, 8, 2), (4, 4, 2), (-4, 2, 4), (4, 2, 8)]

/-- **Lemma B, RVZ** (`χ = 1`, `ψ` of conductor `√-7`, so `W_L = 1/2` at every `α`): `S_θ = 2L` at every `p`. -/
theorem lemmaB_RVZ [IsCharP V 0] {ω : V} (hω : Root F7 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke7 ω S p) :
    S (fun a => Int.cast (thetaW F7 T_RVZ a)) = 2 * (S (fun _ => iota ω (1, 0)) / 2) := by
  have := lemmaB7 hω hS (c1 := 1) (c2 := 1) (per_thetaW F7 T_RVZ (by decide)) (Wl := fun _ => (1, 0))
    (fun _ _ _ _ => rfl) (by decide +kernel)
  have h2 := two_ne (V := V)
  grind

/-- **Lemma B, (41)** (`χ = (8/·)`): `S_θ = 4L` at every `p`. -/
theorem lemmaB_41 [IsCharP V 0] {ω : V} (hω : Root F7 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke7 ω S p) :
    S (fun a => Int.cast (thetaW F7 T41 a)) = 4 * (S (fun a => iota ω (LW7 chi8 a)) / 2) := by
  have := lemmaB7 hω hS (c1 := 1) (c2 := 2) (per_thetaW F7 T41 (by decide)) (per_LW7 chi8_chi8)
    (by decide +kernel)
  have h2 := two_ne (V := V)
  grind

/-- **Lemma B, (44) first line** (`χ = (-4/·)`): `S_θ = 4L` at every `p`. -/
theorem lemmaB_44a [IsCharP V 0] {ω : V} (hω : Root F7 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke7 ω S p) :
    S (fun a => Int.cast (thetaW F7 T44a a)) = 4 * (S (fun a => iota ω (LW7 chim4 a)) / 2) := by
  have := lemmaB7 hω hS (c1 := 1) (c2 := 2) (per_thetaW F7 T44a (by decide)) (per_LW7 chi8_chim4)
    (by decide +kernel)
  have h2 := two_ne (V := V)
  grind

/-- **Lemma B, (44) second line** (`χ = (-8/·)`): `S_θ = 4L` at every `p`. -/
theorem lemmaB_44b [IsCharP V 0] {ω : V} (hω : Root F7 ω) {S : (Pt → V) → V} {p : Nat} (hS : Hecke7 ω S p) :
    S (fun a => Int.cast (thetaW F7 T44b a)) = 4 * (S (fun a => iota ω (LW7 chim8 a)) / 2) := by
  have := lemmaB7 hω hS (c1 := 1) (c2 := 2) (per_thetaW F7 T44b (by decide)) (per_LW7 chi8_chim8)
    (by decide +kernel)
  have h2 := two_ne (V := V)
  grind

/-! ## `ℚ(i)` and `ℚ(√-3)`: the dependence on `p` -/

theorem unitFor_mem (F : Fld) (U : List Pt) (c a : Pt) : unitFor F U c a ∈ (1, 0) :: U := by
  unfold unitFor
  cases h : U.find? (fun u => decide (dvdK F c ((mulK F u a).1 - 1, (mulK F u a).2))) with
  | none => simp
  | some u => simp [List.mem_of_find?_eq_some h]

theorem iota_pw_period {F : Fld} {ω : V} (hω : Root F ω) {x : Pt} {T : Nat} (hT : pw F x T = (1, 0)) (n q : Nat) :
    iota ω (pw F x (n + T * q)) = iota ω (pw F x n) := by
  rw [iota_pw hω, iota_pw hω]
  exact pow_period (by rw [← iota_pw hω, hT, iota_one]) n q

/-- `w W_L` at `p` and at `r ≡ p` agree, as `ū^T = 1` -/
theorem LWu_period {F : Fld} {ω : V} (hω : Root F ω) (U : List Pt) (c : Pt) (χ : Int → Int) {T : Nat}
    (hT : ∀ u ∈ (1, 0) :: U, pw F (conjK F u) (2 * T) = (1, 0)) {p r : Nat} (hr : p % T = r % T) (hrT : r < T) :
    (fun a => iota ω (LWu F U c χ p a)) = fun a => iota ω (LWu F U c χ r a) := by
  funext a
  unfold LWu
  split
  · rw [iota_smul, iota_smul]
    congr 1
    have hp : 2 * p + 1 = (2 * r + 1) + 2 * T * (p / T) := by
      have := Nat.mod_add_div p T; rw [Nat.mod_eq_of_lt hrT] at hr; rw [← hr] at *; grind
    rw [hp, iota_pw_period hω (hT _ (unitFor_mem F U c a))]
  · rfl

def zr4 (r : Nat) : Pt := if r = 0 then (1, -1) else if r = 1 then (-1, -1) else if r = 2 then (-1, 1) else (1, 1)

/-- `ι(1 - i)^{2p+1} = 2^p ι((-i)^p (1 - i))` -/
theorem pow_one_sub_i {ω : V} (hω : Root F4 ω) (p : Nat) :
    iota ω (1, -1) ^ (2 * p + 1) = 2 ^ p * iota ω (zr4 (p % 4)) := by
  induction p with
  | zero => simp only [Nat.mul_zero, Nat.zero_add, Nat.zero_mod, Semiring.pow_one, Semiring.pow_zero, zr4]; grind
  | succ p ih =>
    rw [show 2 * (p + 1) + 1 = (2 * p + 1) + 1 + 1 by omega, Semiring.pow_succ, Semiring.pow_succ, ih,
      Semiring.pow_succ]
    have step : ∀ r, r < 4 → mulK F4 (mulK F4 (zr4 r) (1, -1)) (1, -1) = smulP 2 (zr4 ((r + 1) % 4)) := by decide
    have e := congrArg (iota ω) (step (p % 4) (Nat.mod_lt _ (by decide)))
    rw [iota_mul hω, iota_mul hω, iota_smul] at e
    rw [show (p + 1) % 4 = (p % 4 + 1) % 4 by omega]
    have : (Int.cast (2 : Int) : V) = 2 := by grind
    rw [this] at e
    grind

theorem zeta_four [IsCharP V 0] {ω : V} (hω : Root F4 ω) (p : Nat) :
    zeta F4 ω 1 (1, 1) p = iota ω (zr4 (p % 4)) / 2 := by
  unfold zeta
  have hc : conjK F4 (1, 1) = (1, -1) := by decide
  have hn : normK F4 (1, 1) = 2 := by decide
  rw [hc, hn, pow_one_sub_i hω]
  have h2 := two_ne (V := V)
  have hp := pow_ne h2 p
  have : (Int.cast (2 : Int) : V) = 2 := by grind
  rw [this, Semiring.pow_succ]
  grind

theorem zeta_unit [IsCharP V 0] {F : Fld} {ω : V} (hω : Root F ω) {ε : Int} {u : Pt} (hu : normK F u = 1) {T : Nat}
    (hT : pw F (conjK F u) (2 * T) = (1, 0)) {p r : Nat} (hr : p % T = r % T) (hrT : r < T) :
    zeta F ω ε u p = iota ω (smulP ε (pw F (conjK F u) (2 * r + 1))) := by
  unfold zeta
  rw [hu, iota_smul]
  have hp : 2 * p + 1 = (2 * r + 1) + 2 * T * (p / T) := by
    have := Nat.mod_add_div p T; rw [Nat.mod_eq_of_lt hrT] at hr; rw [← hr] at *; grind
  rw [hp, ← iota_pw hω, iota_pw_period hω hT]
  have : (Int.cast (1 : Int) : V) ^ (p + 1) = 1 := by
    have : (Int.cast (1 : Int) : V) = 1 := by grind
    rw [this, Semiring.one_pow]
  rw [this]; grind

/-- the units with `φ_u = ε_K(u) ū^{2r+1}`, integral -/
def units3 (r : Nat) : List (Pt × Pt) := U3.map fun u => (u, smulP (eps3 u) (pw F3 (conjK F3 u) (2 * r + 1)))
def units4 (r : Nat) : List (Pt × Pt) := U4.map fun u => (u, smulP 1 (pw F4 (conjK F4 u) (2 * r + 1)))

theorem Hecke3.cert [IsCharP V 0] {ω : V} (hω : Root F3 ω) {S : (Pt → V) → V} {p r : Nat} (hS : Hecke3 ω S p)
    (hr : p % 3 = r) :
    HeckeSum F3 S (2, 0) (iota ω (-1, 0) / 2) ((units3 r).map fun uφ => (uφ.1, iota ω uφ.2)) := by
  unfold Hecke3 at hS
  rw [zeta_two ω (by decide) _ (by decide), show eps3 (2, 0) = -1 by decide] at hS
  have e : (U3.map fun u => (u, zeta F3 ω (eps3 u) u p)) = (units3 r).map fun uφ => (uφ.1, iota ω uφ.2) := by
    unfold units3
    rw [List.map_map]
    apply List.map_congr_left
    intro u hu
    simp only [Function.comp_def]
    have hn : normK F3 u = 1 := hU3 u hu
    have hT6 : ∀ v ∈ U3, pw F3 (conjK F3 v) (2 * 3) = (1, 0) := by decide
    rw [zeta_unit hω hn (hT6 u hu) (r := r) (by omega) (by omega)]
  rw [e] at hS
  exact hS

theorem Hecke4.cert [IsCharP V 0] {ω : V} (hω : Root F4 ω) {S : (Pt → V) → V} {p r : Nat} (hS : Hecke4 ω S p)
    (hr : p % 4 = r) :
    HeckeSum F4 S (1, 1) (iota ω (zr4 r) / 2) ((units4 r).map fun uφ => (uφ.1, iota ω uφ.2)) := by
  unfold Hecke4 at hS
  rw [zeta_four hω, hr] at hS
  have e : (U4.map fun u => (u, zeta F4 ω 1 u p)) = (units4 r).map fun uφ => (uφ.1, iota ω uφ.2) := by
    unfold units4
    rw [List.map_map]
    apply List.map_congr_left
    intro u hu
    simp only [Function.comp_def]
    have hn : normK F4 u = 1 := hU4 u hu
    have hT8 : ∀ v ∈ U4, pw F4 (conjK F4 v) (2 * 4) = (1, 0) := by decide
    rw [zeta_unit hω hn (hT8 u hu) (r := r) (by omega) (by omega)]
  rw [e] at hS
  exact hS

theorem dvd8_one_i (a b : Int) :
    normK F4 (1, 1) ∣ 8 * (mulK F4 (a, b) (conjK F4 (1, 1))).1 ∧ normK F4 (1, 1) ∣ 8 * (mulK F4 (a, b) (conjK F4 (1, 1))).2 := by
  simp [normK, qf, mulK, conjK, F4] <;> omega

theorem dvd8_c3 (a b : Int) :
    normK F3 (2, 0) ∣ 8 * (mulK F3 (a, b) (conjK F3 (2, 0))).1 ∧ normK F3 (2, 0) ∣ 8 * (mulK F3 (a, b) (conjK F3 (2, 0))).2 :=
  dvd8_two F3 a b

theorem dvd8_c4 (a b : Int) :
    normK F4 (-2, 2) ∣ 8 * (mulK F4 (a, b) (conjK F4 (-2, 2))).1 ∧ normK F4 (-2, 2) ∣ 8 * (mulK F4 (a, b) (conjK F4 (-2, 2))).2 := by
  simp [normK, qf, mulK, conjK, F4] <;> omega

/-- **Lemma B over `ℚ(√-3)`**, from the checks at `r = p mod 3`. -/
theorem lemmaB3 [IsCharP V 0] {ω : V} (hω : Root F3 ω) {S : (Pt → V) → V} {p r : Nat} (hS : Hecke3 ω S p)
    (hr : p % 3 = r) {c1 c2 : Int} {L : List (Int × Int × Int)} (hL : ∀ c ∈ L, c.2.1 ∣ 8 ∧ c.2.2 ∣ 8)
    {χ : Int → Int} (hχ : Chi8 χ)
    (hc : Checks F3 (2, 0) (-1, 0) 3 (units3 r) (comb c1 c2 (thetaW F3 L) (LWu F3 cube3 (2, 0) χ r))) :
    Int.cast c1 * S (fun a => Int.cast (thetaW F3 L a)) = Int.cast c2 * S (fun a => iota ω (LWu F3 cube3 (2, 0) χ p a)) := by
  have ht := per_thetaW F3 L hL
  have hl := per_LWu F3 cube3 (2, 0) dvd8_c3 hχ r
  have hD : Per 8 (comb c1 c2 (thetaW F3 L) (LWu F3 cube3 (2, 0) χ r)) :=
    fun x y a b => by simp only [comb, ht x y a b, hl x y a b]
  have hc' := hS.cert hω hr
  rw [LWu_period hω cube3 (2, 0) χ (T := 3) (by decide) (r := r) (by omega) (by omega)]
  exact split_comb hc' ω ht hl (certify hω hc' (dvd8_two F3) (by simp [units3, U3]) (by decide) hD
    (per_certY _ _ _ _ hD) hc.1 hc.2)

/-- **Lemma B over `ℚ(i)`**, from the checks at `r = p mod 4`. -/
theorem lemmaB4 [IsCharP V 0] {ω : V} (hω : Root F4 ω) {S : (Pt → V) → V} {p r : Nat} (hS : Hecke4 ω S p)
    (hr : p % 4 = r) {c1 c2 : Int} {L : List (Int × Int × Int)} (hL : ∀ c ∈ L, c.2.1 ∣ 8 ∧ c.2.2 ∣ 8)
    {χ : Int → Int} (hχ : Chi8 χ) (hz : normK F4 (2 - (zr4 r).1, -(zr4 r).2) ≠ 0)
    (hc : Checks F4 (1, 1) (zr4 r) 6 (units4 r) (comb c1 c2 (thetaW4 L) (LWu F4 U4 (-2, 2) χ r))) :
    Int.cast c1 * S (fun a => Int.cast (thetaW4 L a)) = Int.cast c2 * S (fun a => iota ω (LWu F4 U4 (-2, 2) χ p a)) := by
  have ht := per_thetaW4 L hL
  have hl := per_LWu F4 U4 (-2, 2) dvd8_c4 hχ r
  have hD : Per 8 (comb c1 c2 (thetaW4 L) (LWu F4 U4 (-2, 2) χ r)) :=
    fun x y a b => by simp only [comb, ht x y a b, hl x y a b]
  have hc' := hS.cert hω hr
  rw [LWu_period hω U4 (-2, 2) χ (T := 4) (by decide) (r := r) (by omega) (by omega)]
  exact split_comb hc' ω ht hl (certify hω hc' dvd8_one_i (by simp [units4, U4]) hz hD
    (per_certY _ _ _ _ hD) hc.1 hc.2)

end ThetaLaws.Ternary.Rvz
