import ThetaLaws.Ternary.Orbit

/-!
# `O_K` as `ℤ²`, and sums over it

For `K = ℚ(√-7)`, `ℚ(i)` and `ℚ(√-3)`, `O_K = ℤ[ω]` with `ω² = dl ω - c0`: `ω = (1 + √-7)/2`, `i` or
`(1 + √-3)/2`. An element `x + yω` is the pair `(x, y)`. Sums over the `α` of a given norm are sums over a list,
and a substitution `α ↦ φ(α)` that is injective, such as `β ↦ πβ`, moves a sum onto its image. This is how
`Θ_O(t w)` becomes a sum over an ideal of norm `t`.
-/

namespace ThetaLaws.Ternary.Rvz

abbrev Pt := Int × Int

/-- `O_K = ℤ[ω]` with `ω² = dl ω - c0` -/
structure Fld where
  dl : Int
  c0 : Int

/-- `ω = (1 + √-7)/2` -/
def F7 : Fld := ⟨1, 2⟩
/-- `ω = i` -/
def F4 : Fld := ⟨0, 1⟩
/-- `ω = (1 + √-3)/2` -/
def F3 : Fld := ⟨1, 1⟩

/-- the binary form `a x² + b x y + c y²` -/
def qf (a b c : Int) (v : Pt) : Int := a * (v.1 * v.1) + b * (v.1 * v.2) + c * (v.2 * v.2)

def mulK (F : Fld) (u v : Pt) : Pt :=
  (u.1 * v.1 - F.c0 * (u.2 * v.2), u.1 * v.2 + u.2 * v.1 + F.dl * (u.2 * v.2))

def conjK (F : Fld) (u : Pt) : Pt := (u.1 + F.dl * u.2, -u.2)

def normK (F : Fld) : Pt → Int := qf 1 F.dl F.c0

/-- `π ∣ α` in `O_K`: `N(π)` divides both coordinates of `α π̄` -/
def dvdK (F : Fld) (p a : Pt) : Prop :=
  normK F p ∣ (mulK F a (conjK F p)).1 ∧ normK F p ∣ (mulK F a (conjK F p)).2

instance (F : Fld) (p a : Pt) : Decidable (dvdK F p a) := by unfold dvdK; infer_instance

def ind (b : Prop) [Decidable b] : Int := if b then 1 else 0

/-! ## Algebra in the model -/

theorem normK_mul (F : Fld) (u v : Pt) : normK F (mulK F u v) = normK F u * normK F v := by
  simp only [normK, qf, mulK]; grind

theorem mul_conj_mul (F : Fld) (p b : Pt) :
    mulK F (mulK F p b) (conjK F p) = (normK F p * b.1, normK F p * b.2) := by
  simp only [mulK, conjK, normK, qf, Prod.mk.injEq]; constructor <;> grind

theorem conj_mul_mul (F : Fld) (p b : Pt) :
    mulK F (conjK F p) (mulK F p b) = (normK F p * b.1, normK F p * b.2) := by
  simp only [mulK, conjK, normK, qf, Prod.mk.injEq]; constructor <;> grind

theorem mul_scale (F : Fld) (p : Pt) (n k1 k2 : Int) :
    mulK F p (n * k1, n * k2) = (n * (mulK F p (k1, k2)).1, n * (mulK F p (k1, k2)).2) := by
  simp only [mulK, Prod.mk.injEq]; constructor <;> grind

theorem mul_add_scale (F : Fld) (p : Pt) (x y a b M : Int) :
    mulK F p (x + M * a, y + M * b) =
      ((mulK F p (x, y)).1 + M * (mulK F p (a, b)).1, (mulK F p (x, y)).2 + M * (mulK F p (a, b)).2) := by
  simp only [mulK, Prod.mk.injEq]; constructor <;> grind

theorem mulK_inj (F : Fld) {p : Pt} (hp : normK F p ≠ 0) {u v : Pt} (h : mulK F p u = mulK F p v) : u = v := by
  have h1 := conj_mul_mul F p u
  have h2 := conj_mul_mul F p v
  rw [h, h2, Prod.mk.injEq] at h1
  exact Prod.ext (Int.eq_of_mul_eq_mul_left hp h1.1.symm) (Int.eq_of_mul_eq_mul_left hp h1.2.symm)

theorem dvdK_iff (F : Fld) {p : Pt} (hp : normK F p ≠ 0) (a : Pt) : dvdK F p a ↔ ∃ b, mulK F p b = a := by
  constructor
  · rintro ⟨⟨k1, h1⟩, ⟨k2, h2⟩⟩
    refine ⟨(k1, k2), ?_⟩
    have e1 : mulK F p (mulK F a (conjK F p)) = (normK F p * a.1, normK F p * a.2) := by
      simp only [mulK, conjK, normK, qf, Prod.mk.injEq]; constructor <;> grind
    have e2 : mulK F a (conjK F p) = (normK F p * k1, normK F p * k2) := Prod.ext h1 h2
    rw [e2, mul_scale, Prod.mk.injEq] at e1
    exact Prod.ext (Int.eq_of_mul_eq_mul_left hp e1.1) (Int.eq_of_mul_eq_mul_left hp e1.2)
  · rintro ⟨b, rfl⟩
    unfold dvdK
    rw [mul_conj_mul]
    exact ⟨Int.dvd_mul_right _ _, Int.dvd_mul_right _ _⟩

/-! ## Lists of points -/

def intList (B : Nat) : List Int := (List.range (2 * B + 1)).map fun (i : Nat) => (i : Int) - B

theorem mem_intList {B : Nat} {x : Int} : x ∈ intList B ↔ -(B : Int) ≤ x ∧ x ≤ B := by
  simp only [intList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨(x + B).toNat, by omega, by omega⟩

theorem nodup_intList (B : Nat) : (intList B).Nodup :=
  List.Pairwise.map _ (fun (a b : Nat) (h : a ≠ b) (e : (a : Int) - B = (b : Int) - B) => h (by omega))
    List.nodup_range

def box (B : Nat) : List Pt := (intList B).flatMap fun x => (intList B).map fun y => (x, y)

theorem mem_box {B : Nat} {v : Pt} :
    v ∈ box B ↔ (-(B : Int) ≤ v.1 ∧ v.1 ≤ B) ∧ (-(B : Int) ≤ v.2 ∧ v.2 ≤ B) := by
  simp only [box, List.mem_flatMap, List.mem_map, mem_intList]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨hx, hy⟩
  · intro h; exact ⟨v.1, h.1, v.2, h.2, rfl⟩

theorem nodup_box (B : Nat) : (box B).Nodup := by
  unfold box List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨fun x _ => List.Pairwise.map _ (fun a b h e => h (Prod.mk.inj e).2) (nodup_intList B), ?_⟩
  refine List.Pairwise.imp (fun h => ?_) (nodup_intList B)
  intro p hp q hq e
  simp only [List.mem_map] at hp hq
  obtain ⟨_, _, rfl⟩ := hp; obtain ⟨_, _, rfl⟩ := hq
  exact h (Prod.mk.inj e).1

/-- `Q` is positive definite with `x², y² ≤ 2 Q(x, y)` -/
def Bounded (Q : Pt → Int) : Prop := ∀ v : Pt, 0 ≤ Q v → v.1 * v.1 ≤ 2 * Q v ∧ v.2 * v.2 ≤ 2 * Q v

/-- the `v` with `Q(v) = N`, all of which lie in the box of side `2N` when `Q` is bounded -/
def reps (Q : Pt → Int) (N : Nat) : List Pt := (box (2 * N)).filter fun v => decide (Q v = N)

/-- `Σ_{Q(v) = N} W(v)` -/
def rsum (Q : Pt → Int) (W : Pt → Int) (N : Nat) : Int := ((reps Q N).map W).sum

theorem mem_reps {Q : Pt → Int} (hQ : Bounded Q) {N : Nat} {v : Pt} : v ∈ reps Q N ↔ Q v = N := by
  simp only [reps, List.mem_filter, decide_eq_true_eq, mem_box]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have b := hQ v (by omega)
    have a1 := natAbs_le_sq v.1
    have a2 := natAbs_le_sq v.2
    omega

theorem nodup_reps (Q : Pt → Int) (N : Nat) : (reps Q N).Nodup := (nodup_box _).filter _

theorem bounded_qf {a b c : Int} (ha : 0 < a) (hc : 0 < c) (h1 : 2 * a ≤ 4 * a * c - b * b)
    (h2 : 2 * c ≤ 4 * a * c - b * b) : Bounded (qf a b c) := by
  intro v hv
  have i1 : 4 * a * qf a b c v = (2 * a * v.1 + b * v.2) * (2 * a * v.1 + b * v.2) +
      (4 * a * c - b * b) * (v.2 * v.2) := by simp only [qf]; grind
  have i2 : 4 * c * qf a b c v = (2 * c * v.2 + b * v.1) * (2 * c * v.2 + b * v.1) +
      (4 * a * c - b * b) * (v.1 * v.1) := by simp only [qf]; grind
  have s1 := sq_nonneg (2 * a * v.1 + b * v.2)
  have s2 := sq_nonneg (2 * c * v.2 + b * v.1)
  have y2 := Int.mul_le_mul_of_nonneg_right h1 (sq_nonneg v.2)
  have x2 := Int.mul_le_mul_of_nonneg_right h2 (sq_nonneg v.1)
  constructor
  · have : (2 * c) * (v.1 * v.1) ≤ (2 * c) * (2 * qf a b c v) := by
      rw [Int.mul_comm (2 * c) (v.1 * v.1)]; grind
    exact Int.le_of_mul_le_mul_left this (by omega)
  · have : (2 * a) * (v.2 * v.2) ≤ (2 * a) * (2 * qf a b c v) := by
      rw [Int.mul_comm (2 * a) (v.2 * v.2)]; grind
    exact Int.le_of_mul_le_mul_left this (by omega)

theorem bounded_scale {Q : Pt → Int} (hQ : Bounded Q) {t : Int} (ht : 0 < t) : Bounded fun v => t * Q v := by
  intro v hv
  simp only at hv ⊢
  have h0 : 0 ≤ Q v := by
    by_cases h : 0 ≤ Q v
    · exact h
    · exact absurd hv (by have := Int.mul_lt_mul_of_pos_left (show Q v < 0 by omega) ht; omega)
  have b := hQ v h0
  have : Q v ≤ t * Q v := by
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ t by omega) h0; omega
  omega

/-! ## Sums under substitution -/

theorem perm_sum_int {l1 l2 : List Int} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sum_reindex {α β : Type} (l1 : List α) (l2 : List β) (φ : α → β) (g : β → Int)
    (hinj : ∀ a b, φ a = φ b → a = b) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hmem : ∀ y, y ∈ l2 ↔ ∃ x ∈ l1, φ x = y) :
    (l1.map fun x => g (φ x)).sum = (l2.map g).sum := by
  have hp : (l1.map φ).Perm l2 := by
    rw [List.perm_ext_iff_of_nodup (List.Pairwise.map _ (fun a b h e => h (hinj a b e)) h1) h2]
    intro y; rw [hmem y, List.mem_map]
  have := perm_sum_int (hp.map g)
  rw [List.map_map] at this
  exact this

theorem sum_ite_filter {α : Type} (l : List α) (I : α → Prop) [DecidablePred I] (W : α → Int) :
    (l.map fun w => if I w then W w else 0).sum = ((l.filter fun w => decide (I w)).map W).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : I a
    · simp [h, ih]
    · simp [h, ih]

/-- **Substitution.** If `φ` is injective with `Q₂ ∘ φ = Q₁` and image `I`, then
`Σ_{Q₁(v) = N} W(φ v) = Σ_{Q₂(w) = N, w ∈ I} W(w)`. -/
theorem rsum_sub {Q1 Q2 : Pt → Int} (h1 : Bounded Q1) (h2 : Bounded Q2) (φ : Pt → Pt)
    (hinj : ∀ a b, φ a = φ b → a = b) (hQ : ∀ v, Q2 (φ v) = Q1 v) (I : Pt → Prop) [DecidablePred I]
    (hI : ∀ w, I w ↔ ∃ v, φ v = w) (W : Pt → Int) (N : Nat) :
    rsum Q1 (fun v => W (φ v)) N = rsum Q2 (fun w => if I w then W w else 0) N := by
  unfold rsum
  rw [sum_ite_filter]
  apply sum_reindex _ _ φ W hinj (nodup_reps _ _) ((nodup_reps _ _).filter _)
  intro y
  simp only [List.mem_filter, mem_reps h2, mem_reps h1, decide_eq_true_eq, hI]
  constructor
  · rintro ⟨hy, v, rfl⟩; exact ⟨v, by rw [← hQ]; exact hy, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨by rw [hQ]; exact hv, v, rfl⟩

theorem rsum_congr {Q : Pt → Int} (hQ : Bounded Q) {W W' : Pt → Int} {N : Nat}
    (h : ∀ v, Q v = N → W v = W' v) : rsum Q W N = rsum Q W' N := by
  unfold rsum
  congr 1
  exact List.map_congr_left fun v hv => h v ((mem_reps hQ).1 hv)

theorem rsum_add (Q W W' : Pt → Int) (N : Nat) : rsum Q (fun v => W v + W' v) N = rsum Q W N + rsum Q W' N := by
  unfold rsum
  induction reps Q N with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem rsum_smul (Q W : Pt → Int) (c : Int) (N : Nat) : rsum Q (fun v => c * W v) N = c * rsum Q W N := by
  unfold rsum
  induction reps Q N with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem rsum_zero (Q : Pt → Int) (N : Nat) : rsum Q (fun _ => 0) N = 0 := by
  unfold rsum
  induction reps Q N with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- a list of terms `c · W` -/
theorem rsum_list (Q : Pt → Int) (L : List (Int × (Pt → Int))) (N : Nat) :
    rsum Q (fun v => (L.map fun cw => cw.1 * cw.2 v).sum) N = (L.map fun cw => cw.1 * rsum Q cw.2 N).sum := by
  induction L with
  | nil => exact rsum_zero Q N
  | cons cw L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [rsum_add, rsum_smul, ih]

/-! ## Theta series of `O_K` and of its ideals -/

/-- the coefficient of `q^N` in `Θ_O(t w) = Σ_{β ∈ O_K} q^{t N(β)}` -/
def thetaO (F : Fld) (t : Int) (N : Nat) : Int := rsum (fun v => t * normK F v) (fun _ => 1) N

/-- `Θ_O(t w)` is the theta series of the ideal `π O_K` for any `π` of norm `t`: the substitution `β ↦ πβ`. -/
theorem thetaO_ideal (F : Fld) (hF : Bounded (normK F)) {p : Pt} (hp : 0 < normK F p) (N : Nat) :
    thetaO F (normK F p) N = rsum (normK F) (fun a => ind (dvdK F p a)) N := by
  have := rsum_sub (bounded_scale hF hp) hF (mulK F p) (fun a b h => mulK_inj F (by omega) h)
    (fun v => normK_mul F p v) (dvdK F p) (dvdK_iff F (by omega)) (fun _ => 1) N
  unfold thetaO
  rw [this]
  rfl

/-- `α ↦ uα` for a unit `u` keeps every norm. -/
theorem rsum_unit (F : Fld) (hF : Bounded (normK F)) {u : Pt} (hu : normK F u = 1) (W : Pt → Int) (N : Nat) :
    rsum (normK F) (fun a => W (mulK F u a)) N = rsum (normK F) W N := by
  have := rsum_sub hF hF (mulK F u) (fun a b h => mulK_inj F (by omega) h)
    (fun v => by rw [normK_mul, hu, Int.one_mul]) (fun _ => True)
    (fun w => ⟨fun _ => ⟨mulK F (conjK F u) w, by
      simp only [mulK, conjK, normK, qf] at hu ⊢; ext <;> simp only <;> grind⟩, fun _ => trivial⟩) W N
  rw [this]
  exact rsum_congr hF fun v _ => by simp

/-! ## Weights that are periodic mod `M` -/

/-- `W` is periodic mod `M` in both coordinates -/
def Per {β : Type} (M : Int) (W : Pt → β) : Prop := ∀ x y a b : Int, W (x + M * a, y + M * b) = W (x, y)

theorem Per.red {β : Type} {M : Int} {W : Pt → β} (h : Per M W) (w : Pt) : W w = W (w.1 % M, w.2 % M) := by
  have := h (w.1 % M) (w.2 % M) (w.1 / M) (w.2 / M)
  rw [Int.emod_add_mul_ediv, Int.emod_add_mul_ediv] at this
  exact this

/-- a weight identity that holds on the residues `0 ≤ a, b < M` holds everywhere -/
theorem per_check {β : Type} {M : Nat} {L R : Pt → β} (hM : 0 < M) (hL : Per M L) (hR : Per M R)
    (h : ∀ a, a < M → ∀ b, b < M → L ((a : Int), (b : Int)) = R ((a : Int), (b : Int))) (w : Pt) : L w = R w := by
  rw [hL.red, hR.red]
  have e1 : w.1 % (M : Int) = ((w.1 % M).toNat : Int) := (Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))).symm
  have e2 : w.2 % (M : Int) = ((w.2 % M).toNat : Int) := (Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))).symm
  rw [e1, e2]
  exact h _ (by have := Int.emod_lt_of_pos w.1 (show (0 : Int) < M by omega); omega) _
    (by have := Int.emod_lt_of_pos w.2 (show (0 : Int) < M by omega); omega)

theorem Per.unit {β : Type} {M : Int} {W : Pt → β} (h : Per M W) (F : Fld) (u : Pt) :
    Per M fun a => W (mulK F u a) := by
  intro x y a b
  simp only
  rw [mul_add_scale, h]

theorem Per.add {M : Int} {W W' : Pt → Int} (h : Per M W) (h' : Per M W') : Per M fun a => W a + W' a := by
  intro x y a b; show W _ + W' _ = W _ + W' _; rw [h, h']

theorem Per.smul {M : Int} {W : Pt → Int} (h : Per M W) (c : Int) : Per M fun a => c * W a := by
  intro x y a b; show c * W _ = c * W _; rw [h]

theorem Per.list {M : Int} (L : List (Int × (Pt → Int))) (h : ∀ cw ∈ L, Per M cw.2) :
    Per M fun a => (L.map fun cw => cw.1 * cw.2 a).sum := by
  intro x y a b
  simp only
  congr 1
  exact List.map_congr_left fun c hc => by rw [h c hc]

/-- `π ∣ α` depends on `α mod M` when `N(π)` divides `M` times every coordinate of `β π̄` -/
theorem Per.dvd (F : Fld) (p : Pt) {M : Int} (hM : ∀ a b : Int, normK F p ∣ M * (mulK F (a, b) (conjK F p)).1 ∧
    normK F p ∣ M * (mulK F (a, b) (conjK F p)).2) : Per M fun a => ind (dvdK F p a) := by
  intro x y a b
  have e : mulK F (x + M * a, y + M * b) (conjK F p) =
      ((mulK F (x, y) (conjK F p)).1 + M * (mulK F (a, b) (conjK F p)).1,
       (mulK F (x, y) (conjK F p)).2 + M * (mulK F (a, b) (conjK F p)).2) := by
    simp only [mulK, conjK, Prod.mk.injEq]; constructor <;> grind
  obtain ⟨d1, d2⟩ := hM a b
  have key : dvdK F p (x + M * a, y + M * b) ↔ dvdK F p (x, y) := by
    unfold dvdK
    rw [e]
    simp only [Int.dvd_add_left d1, Int.dvd_add_left d2]
  show ind _ = ind _
  unfold ind
  by_cases hk : dvdK F p (x, y)
  · simp only [key.2 hk, hk, ↓reduceIte]
  · simp only [show ¬ dvdK F p (x + M * a, y + M * b) from fun h => hk (key.1 h), hk, ↓reduceIte]

end ThetaLaws.Ternary.Rvz
