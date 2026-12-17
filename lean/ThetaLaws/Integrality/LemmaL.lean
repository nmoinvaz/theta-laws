import ThetaLaws.Integrality.TheoremCstar

/-!
# Lemma L: the `√-d`-part of `Y_e` in (63)

`proofs/congruences-5.md`, Lemma L. What is formalized:

* the split formula: with `tP = t_d P_d + t_p P_p` and `ξ'_e(t) = χ_E(t_d) χ^e(t_p)`, both `E_1` terms of
  `E_1(u + v) = E_1(u) + E_1(v) + A(u, v)` cancel by the character sums, and so do the `a'_1/2` terms;
* the character filter, `Σ_{ζ ∈ μ_{d-1}} ζ^n` is `d - 1` when `(d - 1) ∣ n` and 0 otherwise;
* the coefficients of `[α]` in the Teichmüller coordinate vanish unless `i ≡ 1 (mod d - 1)`;
* the Newton-polygon step: `(d - 1) v(w(R)) = v(a_1)` at a nonzero root `w(R)` of `[α]` in the open disc;
* the sum `S(Q) = w_0^{(d-1)/2} G` with `G` integral, so `v_d(S(Q)) ≥ 1/4`, and `v_d(Y_e) ≥ 1/2`.

Valuations are scaled: `v(d) = 4u`, so `v(μ) = u` stands for `1/4` and `v(Y_e) ≥ 2u` for `1/2`. The cited facts are
hypotheses: [ST] for the good model, [AEC] for `E[α] ⊂ Ê` and for the expansions of `x'` and `y'`, Rubin 7.12
and 7.15 as in Lemma E, the Teichmüller coordinate `w([ζ]R) = ζ w(R)` with `t_d P_d = [τ(t_d)] P_d` and
`χ_E = τ^{(d-1)/2}`, and the Laurent expansion of the chord slope in `w`, truncated with an integral tail.
-/

namespace ThetaLaws.Integrality.LemmaL

open Lean.Grind ThetaLaws.Integrality ThetaLaws.Integrality.TheoremI
open ThetaLaws.Integrality.TheoremCstar (peval peval_zero)

variable {F : Type} [CommRing F]
attribute [local instance] Semiring.natCast Ring.intCast

/-! ## Finite sums -/

/-- `Σ_{x ∈ l} f(x)` -/
def lsum {α : Type} (l : List α) (f : α → F) : F := (l.map f).sum

/-- `Σ_{j<N} f(j)` -/
def rsum (N : Nat) (f : Nat → F) : F := lsum (List.range N) f

section sums

variable {α β : Type}

theorem lsum_nil (f : α → F) : lsum [] f = 0 := by simp [lsum]

theorem lsum_cons (x : α) (l : List α) (f : α → F) : lsum (x :: l) f = f x + lsum l f := by simp [lsum]

theorem lsum_append (l₁ l₂ : List α) (f : α → F) : lsum (l₁ ++ l₂) f = lsum l₁ f + lsum l₂ f := by
  induction l₁ with
  | nil => rw [List.nil_append, lsum_nil]; grind
  | cons x l ih => rw [List.cons_append, lsum_cons, lsum_cons, ih]; grind

theorem lsum_congr {l : List α} {f g : α → F} (h : ∀ x ∈ l, f x = g x) : lsum l f = lsum l g := by
  unfold lsum; rw [List.map_congr_left h]

theorem lsum_add (l : List α) (f g : α → F) : lsum l (fun x => f x + g x) = lsum l f + lsum l g := by
  induction l with
  | nil => rw [lsum_nil, lsum_nil, lsum_nil]; grind
  | cons x l ih => rw [lsum_cons, lsum_cons, lsum_cons, ih]; grind

theorem lsum_mul_left (c : F) (l : List α) (f : α → F) : lsum l (fun x => c * f x) = c * lsum l f := by
  induction l with
  | nil => rw [lsum_nil, lsum_nil]; grind
  | cons x l ih => rw [lsum_cons, lsum_cons, ih]; grind

theorem lsum_eq_zero {l : List α} {f : α → F} (h : ∀ x ∈ l, f x = 0) : lsum l f = 0 := by
  induction l with
  | nil => exact lsum_nil f
  | cons x l ih =>
    rw [lsum_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]; grind

theorem lsum_swap (l₁ : List α) (l₂ : List β) (f : α → β → F) :
    lsum l₁ (fun x => lsum l₂ (fun y => f x y)) = lsum l₂ (fun y => lsum l₁ (fun x => f x y)) := by
  induction l₁ with
  | nil => rw [lsum_nil]; exact (lsum_eq_zero (fun y _ => lsum_nil _)).symm
  | cons x l ih =>
    rw [lsum_cons, ih, ← lsum_add]; apply lsum_congr; intro y _; rw [lsum_cons]

theorem lsum_mem {O I : F → Prop} (hO : Order O I) {l : List α} {f : α → F} (h : ∀ x ∈ l, O (f x)) :
    O (lsum l f) := by
  induction l with
  | nil => rw [lsum_nil]; exact hO.zero
  | cons x l ih => rw [lsum_cons]; exact hO.add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

end sums

theorem rsum_succ (N : Nat) (f : Nat → F) : rsum (N + 1) f = rsum N f + f N := by
  unfold rsum; rw [List.range_succ, lsum_append, lsum_cons, lsum_nil]; grind

theorem rsum_congr {N : Nat} {f g : Nat → F} (h : ∀ j, j < N → f j = g j) : rsum N f = rsum N g :=
  lsum_congr (fun j hj => h j (List.mem_range.1 hj))

theorem rsum_one (N : Nat) : rsum N (fun _ => (1 : F)) = (N : F) := by
  induction N with
  | zero => unfold rsum; rw [List.range_zero, lsum_nil, Semiring.natCast_zero]
  | succ N ih => rw [rsum_succ, ih, Semiring.natCast_succ]

/-- the geometric sum: `(z - 1) Σ_{j<N} z^j = z^N - 1` -/
theorem geom (z : F) (N : Nat) : (z - 1) * rsum N (fun j => z ^ j) = z ^ N - 1 := by
  induction N with
  | zero => unfold rsum; rw [List.range_zero, lsum_nil, Semiring.pow_zero]; grind
  | succ N ih => rw [rsum_succ, Semiring.pow_succ]; grind

/-! ## Roots of unity -/

section roots

variable {ζ : F} {N : Nat}

theorem pow_mod (hζ : ζ ^ N = 1) (n : Nat) : ζ ^ n = ζ ^ (n % N) := by
  conv => lhs; rw [← Nat.div_add_mod n N]
  rw [Semiring.pow_add, pow_mul_nat, hζ, Semiring.one_pow]; grind

theorem mod_of_eq_one (hN : 0 < N) (hζ : ζ ^ N = 1) (prim : ∀ j, 0 < j → j < N → ζ ^ j ≠ 1) {n : Nat}
    (h : ζ ^ n = 1) : n % N = 0 := by
  rw [pow_mod hζ n] at h
  apply Classical.byContradiction; intro hne
  exact prim (n % N) (by omega) (Nat.mod_lt _ hN) h

/-- **The character filter**: `Σ_{ζ ∈ μ_N} ζ^n` is `N` when `N ∣ n`, and 0 otherwise. `μ_N` is `{ζ^j : j < N}`
for a primitive `N`-th root of unity `ζ` in a domain. -/
theorem char_filter (domain : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0) (hN : 0 < N) (hζ : ζ ^ N = 1)
    (prim : ∀ j, 0 < j → j < N → ζ ^ j ≠ 1) (n : Nat) :
    rsum N (fun j => (ζ ^ j) ^ n) = if n % N = 0 then (N : F) else 0 := by
  rw [rsum_congr (g := fun j => (ζ ^ n) ^ j) (fun j _ => pow_swap ζ j n)]
  by_cases hn : n % N = 0
  · rw [ite_eq_left hn]
    have h1 : ζ ^ n = 1 := by rw [pow_mod hζ n, hn, Semiring.pow_zero]
    rw [rsum_congr (g := fun _ => (1 : F)) (fun j _ => by rw [h1, Semiring.one_pow]), rsum_one]
  · rw [ite_eq_right hn]
    have h1 : ζ ^ n - 1 ≠ 0 := by
      intro h; apply hn; exact mod_of_eq_one hN hζ prim (by grind)
    have g := geom (ζ ^ n) N
    rw [← pow_swap ζ N n, hζ, Semiring.one_pow, show (1 : F) - 1 = 0 by grind] at g
    rcases domain _ _ g with h | h
    · exact absurd h h1
    · exact h

/-- **The coefficients of `[α]`.** In the Teichmüller coordinate `[ζ]` is `w ↦ ζ w`, so `[α] ∘ [ζ] = [ζ] ∘ [α]`
reads `a_i ζ^i = ζ a_i` (`commute`), and `a_i ≠ 0` forces `i ≡ 1 (mod N)`. -/
theorem coeff_filter (domain : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0) (hN : 2 ≤ N) (hζ : ζ ^ N = 1)
    (prim : ∀ j, 0 < j → j < N → ζ ^ j ≠ 1) {a : F} {i : Nat} (commute : a * ζ ^ i = ζ * a) (ha : a ≠ 0) :
    1 ≤ i ∧ (i - 1) % N = 0 := by
  have hz : ζ ^ i = ζ := by
    rcases domain a (ζ ^ i - ζ) (by grind) with h | h
    · exact absurd h ha
    · grind
  have hζ0 : ζ ≠ 0 := by
    intro h0; apply ha
    have h10 : (1 : F) = 0 := by
      rw [← hζ, h0, show N = (N - 1) + 1 by omega, Semiring.pow_succ]; grind
    calc a = a * 1 := by grind
      _ = 0 := by rw [h10]; grind
  cases i with
  | zero =>
    exfalso; rw [Semiring.pow_zero] at hz
    exact prim 1 (by omega) (by omega) (by rw [Semiring.pow_one]; exact hz.symm)
  | succ i =>
    refine ⟨by omega, ?_⟩
    rw [Nat.add_sub_cancel]
    apply mod_of_eq_one (by omega) hζ prim
    rw [Semiring.pow_succ] at hz
    rcases domain (ζ ^ i - 1) ζ (by grind) with h | h
    · grind
    · exact absurd h hζ0

end roots

/-! ## The Newton-polygon step -/

theorem peval_last (c : Nat → F) (L : Nat) (y : F) : peval c (L + 1) y = peval c L y + c L * y ^ L := by
  show lsum _ _ = lsum _ _ + _
  rw [List.range_succ, lsum_append, lsum_cons, lsum_nil]; grind

/-- `Σ_{i<L} c_i y^i` when only `c_1` and `c_{N+1}` may be nonzero -/
theorem peval_filter (c : Nat → F) (y : F) (N : Nat) (hN : 1 ≤ N) (L : Nat)
    (H : ∀ i, i < L → i ≠ 1 → i ≠ N + 1 → c i = 0) :
    peval c L y = (if 1 < L then c 1 * y else 0) + (if N + 1 < L then c (N + 1) * y ^ (N + 1) else 0) := by
  induction L with
  | zero => rw [peval_zero, ite_eq_right (by omega), ite_eq_right (by omega)]; grind
  | succ L ih =>
    rw [peval_last, ih (fun i hi => H i (by omega))]
    by_cases h1 : L = 1
    · subst h1
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), Semiring.pow_one]; grind
    by_cases h2 : L = N + 1
    · subst h2
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; grind
    rw [H L (by omega) h1 h2]
    have e1 : (1 < L + 1) = (1 < L) := propext (by omega)
    have e2 : (N + 1 < L + 1) = (N + 1 < L) := propext (by omega)
    simp only [e1, e2]; grind

theorem ipow_succ {O I : F → Prop} (hO : Order O I) {x : F} (hx : I x) (k : Nat) : I (x ^ (k + 1)) := by
  rw [Semiring.pow_succ]; exact hO.imul (hO.pow (hO.le hx) k) hx

/-- **The Newton-polygon step.** `[α](w) = Σ a_i w^i` over `O_L`, with `a_i ζ^i = ζ a_i` for a primitive
`N`-th root of unity `ζ`, `N = d - 1` (`alpha_commutes`), and `a_{N+1} = a_d` a unit (`weierstrass_degree`: the
Weierstrass degree of `[α]` is `d`). At a root `x = w(R) ≠ 0` in the open disc (`formal_group`: `E[α] ⊂ Ê`), with
`[α](x) = Σ_{i<2N+1} a_i x^i + x^{2N+1} T`, `T` integral (`alpha_root`: the tail of a series over `O_L` at `x` in
the disc), `a_1 ≠ 0` and `N v(x) = v(a_1)`: with `v(a_1) = 1/2`, `v(w(R)) = 1/(2(d - 1))`. -/
theorem newton {O I : F → Prop} (hO : Order O I) {v : F → Int} (hv : DVal O v)
    (domain : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0) {N : Nat} (hN : 2 ≤ N) {ζ : F} (hζ : ζ ^ N = 1)
    (prim : ∀ j, 0 < j → j < N → ζ ^ j ≠ 1) (a : Nat → F) (adi x T : F) (oa : ∀ i, O (a i)) (oadi : O adi)
    (weierstrass_degree : a (N + 1) * adi = 1) (alpha_commutes : ∀ i, a i * ζ ^ i = ζ * a i)
    (formal_group : I x) (hx0 : x ≠ 0) (oT : O T)
    (alpha_root : peval a (2 * N + 1) x + x ^ (2 * N + 1) * T = 0) :
    a 1 ≠ 0 ∧ (N : Int) * v x = v (a 1) := by
  -- only `a_1 x + a_{N+1} x^{N+1}` survive below degree `2N + 1`
  have H : ∀ i, i < 2 * N + 1 → i ≠ 1 → i ≠ N + 1 → a i = 0 := by
    intro i hi h1 h2
    apply Classical.byContradiction; intro ha
    obtain ⟨hi1, hmod⟩ := coeff_filter domain hN hζ prim (alpha_commutes i) ha
    have e := Nat.div_add_mod (i - 1) N
    rw [hmod, Nat.add_zero] at e
    generalize (i - 1) / N = k at e
    rcases k with _ | _ | k
    · rw [Nat.mul_zero] at e; omega
    · rw [Nat.mul_one] at e; omega
    · have : N * 2 ≤ N * (k + 1 + 1) := Nat.mul_le_mul_left N (by omega)
      omega
  rw [peval_filter a x N (by omega) _ H, ite_eq_left (by omega), ite_eq_left (by omega)] at alpha_root
  -- `x (a_1 + y (a_d + y T)) = 0` with `y = x^N`
  have hfac : x * (a 1 + x ^ N * (a (N + 1) + x ^ N * T)) = 0 := by
    rw [← alpha_root, show 2 * N + 1 = N + N + 1 by omega, Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_add]
    grind
  have hsum : a 1 = -(x ^ N * (a (N + 1) + x ^ N * T)) := by
    rcases domain _ _ hfac with h | h
    · exact absurd h hx0
    · grind
  -- `a_d + y T = a_d (1 + z)`, `z = a_d^{-1} T y ∈ p𝔇`, a unit
  have hy : I (x ^ N) := by
    have := ipow_succ hO formal_group (N - 1); rwa [Nat.sub_add_cancel (by omega)] at this
  have hz : I (adi * T * x ^ N) := hO.imul (hO.mul oadi oT) hy
  obtain ⟨ui, oui, hu⟩ := hO.unit hz
  have hunit : a (N + 1) + x ^ N * T = a (N + 1) * (1 + adi * T * x ^ N) := by
    have : a (N + 1) * (1 + adi * T * x ^ N) = a (N + 1) + (a (N + 1) * adi) * (T * x ^ N) := by grind
    rw [this, weierstrass_degree]; grind
  rw [hunit] at hsum
  have hy0 : x ^ N ≠ 0 := hv.pow_ne hx0 N
  have had0 : a (N + 1) ≠ 0 := hv.ne_zero_of_mul_eq_one weierstrass_degree
  have hu0 : 1 + adi * T * x ^ N ≠ 0 := hv.ne_zero_of_mul_eq_one hu
  have hprod0 : x ^ N * (a (N + 1) * (1 + adi * T * x ^ N)) ≠ 0 :=
    hv.ne_zero_mul hy0 (hv.ne_zero_mul had0 hu0)
  have ha10 : a 1 ≠ 0 := by
    rw [hsum]; intro h; apply hprod0; grind
  refine ⟨ha10, ?_⟩
  rw [hsum, hv.v_neg hprod0, hv.mul hy0 (hv.ne_zero_mul had0 hu0), hv.mul had0 hu0, hv.v_pow hx0,
    hv.v_unit (oa _) oadi weierstrass_degree, hv.v_unit (hO.add hO.one (hO.le hz)) oui hu]
  omega

/-! ## The sum `S(Q)` -/

/-- **The sum `S(Q)`.** Here `N = d - 1 = 2m`, and `w([ζ^j] P_d) = ζ^j w_0` (`teich_coord`: the Teichmüller
coordinate). `teich_char` is `Σ_{t_d} χ_E(t_d) λ'(t_d P_d, Q) = Σ_j ζ^{jm} λ'([ζ^j] P_d, Q)`, from
`t_d P_d = [τ(t_d)] P_d` and `χ_E = τ^m`. `chord_expansion` is the Laurent expansion
`λ'(R, Q) = Σ_{k ≥ -1} g_k w(R)^k`, cut at `k = m` with the tail `w(R)^m T_j`, `T_j` integral as the `g_k` are and
`w(R)` lies in the disc. The character filter removes the pole and every power below `m`:
`S(Q) = w_0^m Σ_j T_j`, as `2 ≤ m` (`d ≥ 5`; the page has `d ≥ 7`). -/
theorem sum_S (domain : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0) {N m : Nat} (hNm : N = 2 * m) (hm : 2 ≤ m)
    {ζ : F} (hζ : ζ ^ N = 1) (prim : ∀ j, 0 < j → j < N → ζ ^ j ≠ 1) (w0 gm1 S : F) (wR wRi lam T g : Nat → F)
    (teich_coord : ∀ j, wR j = ζ ^ j * w0) (hwR : ∀ j, wR j * wRi j = 1)
    (chord_expansion : ∀ j, lam j = gm1 * wRi j + rsum m (fun k => g k * wR j ^ k) + wR j ^ m * T j)
    (teich_char : S = rsum N (fun j => (ζ ^ j) ^ m * lam j)) :
    S = w0 ^ m * rsum N T := by
  have hN : 0 < N := by omega
  have hroot : ∀ j, (ζ ^ j) ^ N = 1 := fun j => by rw [pow_swap ζ j N, hζ, Semiring.one_pow]
  -- `1/w([ζ^j] P_d) = ζ^{j(N-1)}/w_0`
  have hinv : ∀ j, wRi j = (ζ ^ j) ^ (N - 1) * wRi 0 := by
    intro j
    have h0 := hwR 0
    rw [teich_coord 0, Semiring.pow_zero] at h0
    have hj := hwR j
    rw [teich_coord j] at hj
    have hz : (ζ ^ j) ^ (N - 1) * ζ ^ j = 1 := by
      rw [← Semiring.pow_succ, Nat.sub_add_cancel (by omega), hroot]
    calc wRi j = wRi j * ((ζ ^ j) ^ (N - 1) * ζ ^ j) * (1 * w0 * wRi 0) := by rw [hz, h0]; grind
      _ = (ζ ^ j * w0 * wRi j) * ((ζ ^ j) ^ (N - 1) * wRi 0) := by grind
      _ = (ζ ^ j) ^ (N - 1) * wRi 0 := by rw [hj]; grind
  -- each term, sorted by the power of `ζ^j`
  have key : ∀ j, j < N → (ζ ^ j) ^ m * lam j = (gm1 * wRi 0) * (ζ ^ j) ^ (N + (m - 1))
      + rsum m (fun k => (g k * w0 ^ k) * (ζ ^ j) ^ (m + k)) + w0 ^ m * T j := by
    intro j _
    rw [chord_expansion, hinv, teich_coord]
    have e1 : (ζ ^ j) ^ m * (gm1 * ((ζ ^ j) ^ (N - 1) * wRi 0)) = (gm1 * wRi 0) * (ζ ^ j) ^ (N + (m - 1)) := by
      rw [show N + (m - 1) = m + (N - 1) by omega, Semiring.pow_add]; grind
    have e2 : (ζ ^ j) ^ m * rsum m (fun k => g k * (ζ ^ j * w0) ^ k)
        = rsum m (fun k => (g k * w0 ^ k) * (ζ ^ j) ^ (m + k)) := by
      unfold rsum; rw [← lsum_mul_left]; apply lsum_congr; intro k _
      rw [CommSemiring.mul_pow, Semiring.pow_add]; grind
    have e3 : (ζ ^ j) ^ m * ((ζ ^ j * w0) ^ m * T j) = w0 ^ m * T j := by
      have : (ζ ^ j) ^ m * (ζ ^ j) ^ m = 1 := by rw [← Semiring.pow_add, show m + m = N by omega, hroot]
      rw [CommSemiring.mul_pow]
      calc (ζ ^ j) ^ m * ((ζ ^ j) ^ m * w0 ^ m * T j) = ((ζ ^ j) ^ m * (ζ ^ j) ^ m) * (w0 ^ m * T j) := by grind
        _ = w0 ^ m * T j := by rw [this]; grind
    rw [show (ζ ^ j) ^ m * (gm1 * ((ζ ^ j) ^ (N - 1) * wRi 0) + rsum m (fun k => g k * (ζ ^ j * w0) ^ k)
        + (ζ ^ j * w0) ^ m * T j) = (ζ ^ j) ^ m * (gm1 * ((ζ ^ j) ^ (N - 1) * wRi 0))
        + (ζ ^ j) ^ m * rsum m (fun k => g k * (ζ ^ j * w0) ^ k) + (ζ ^ j) ^ m * ((ζ ^ j * w0) ^ m * T j) by grind,
      e1, e2, e3]
  rw [teich_char, rsum_congr key]
  unfold rsum
  rw [lsum_add, lsum_add, lsum_mul_left, lsum_mul_left, lsum_swap]
  -- the pole: `N + (m - 1) ≢ 0 (mod N)`
  have hpole : lsum (List.range N) (fun j => (ζ ^ j) ^ (N + (m - 1))) = 0 := by
    have := char_filter domain hN hζ prim (N + (m - 1))
    unfold rsum at this
    rw [this, ite_eq_right]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
  -- the powers `k < m`: `m ≤ m + k < N`
  have hlow : lsum (List.range m) (fun k => lsum (List.range N) (fun j => (g k * w0 ^ k) * (ζ ^ j) ^ (m + k))) = 0 := by
    apply lsum_eq_zero; intro k hk
    have hk' := List.mem_range.1 hk
    rw [lsum_mul_left]
    have := char_filter domain hN hζ prim (m + k)
    unfold rsum at this
    rw [this, ite_eq_right (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]; grind
  rw [hpole, hlow]; grind

/-! ## The split formula -/

/-- **The split formula.** `t ↔ (t_d, t_p)` by the Chinese remainder theorem, `ξ'_e(t) = χ_E(t_d) χ^e(t_p)` and
`tP = t_d P_d + t_p P_p` (`rubin_7_15_crt`: Rubin 7.15 as in Lemma E). With
`E_1(u + v) = E_1(u) + E_1(v) + A(u, v)` (`rubin_7_12`), `E_1(t_d P_d)` cancels against `Σ_{t_p} χ^e(t_p) = 0`
and `E_1(t_p P_p)` against `Σ_{t_d} χ_E(t_d) = 0`. -/
theorem split_formula {Td Tp : Type} (tds : List Td) (tps : List Tp) (a : Td → F) (b : Tp → F)
    (Ed : Td → F) (Ep : Tp → F) (Eu A : Td → Tp → F) (Y h2 : F)
    (rubin_7_15_crt : Y = h2 * lsum tds (fun s => lsum tps (fun r => a s * b r * Eu s r)))
    (rubin_7_12 : ∀ s r, Eu s r = Ed s + Ep r + A s r)
    (sum_a : lsum tds a = 0) (sum_b : lsum tps b = 0) :
    Y = h2 * lsum tds (fun s => lsum tps (fun r => a s * b r * A s r)) := by
  rw [rubin_7_15_crt]
  congr 1
  have inner : ∀ s, lsum tps (fun r => a s * b r * Eu s r) = (a s * Ed s) * lsum tps b
      + a s * lsum tps (fun r => b r * Ep r) + lsum tps (fun r => a s * b r * A s r) := by
    intro s
    rw [← lsum_mul_left, ← lsum_mul_left, ← lsum_add, ← lsum_add]
    apply lsum_congr; intro r _; rw [rubin_7_12]; grind
  rw [lsum_congr (fun s _ => inner s), lsum_add, lsum_add, sum_b]
  have h1 : lsum tds (fun s => a s * Ed s * 0) = 0 := lsum_eq_zero (fun s _ => by grind)
  have h2' : lsum tds (fun s => a s * lsum tps (fun r => b r * Ep r)) = 0 := by
    rw [lsum_congr (g := fun s => lsum tps (fun r => b r * Ep r) * a s) (fun s _ => by grind), lsum_mul_left, sum_a]
    grind
  rw [h1, h2']; grind

/-- **The good model.** `A = μ (λ' + a'_1/2)` (`slope`: Lemma E for the model of `ω' = μ ω_E`), and the `a'_1/2`
terms cancel against `Σ_{t_d} χ_E(t_d) = 0`:
`Σ_{t_d, t_p} χ_E(t_d) χ^e(t_p) A = μ Σ_{t_p} χ^e(t_p) S(t_p P_p)`. -/
theorem good_model {Td Tp : Type} (tds : List Td) (tps : List Tp) (a : Td → F) (b : Tp → F)
    (A lam : Td → Tp → F) (μ c : F) (slope : ∀ s r, A s r = μ * (lam s r + c)) (sum_a : lsum tds a = 0) :
    lsum tds (fun s => lsum tps (fun r => a s * b r * A s r))
      = μ * lsum tps (fun r => b r * lsum tds (fun s => a s * lam s r)) := by
  rw [lsum_swap, ← lsum_mul_left]
  apply lsum_congr; intro r _
  have : lsum tds (fun s => a s * b r * A s r)
      = (b r * μ) * lsum tds (fun s => a s * lam s r) + (b r * μ * c) * lsum tds a := by
    rw [← lsum_mul_left, ← lsum_mul_left, ← lsum_add]
    apply lsum_congr; intro s _; rw [slope]; grind
  rw [this, sum_a]; grind

/-! ## Lemma L -/

/-- The data of Lemma L that do not depend on `e`, at `d` with `N = d - 1 = 2m`, over a finite extension `L` of
`K_𝔠` (`F` stands for `ℂ_d`, `O` for `𝔇`, `I` for its maximal ideal). `tds` runs over `𝔽_d^×` and `tps` over
`𝔽_p^×`. -/
structure Setting (O I : F → Prop) (v : F → Int) {Td Tp : Type} (tds : List Td) (tps : List Tp) where
  /-- `N = d - 1` -/
  N : Nat
  /-- `m = (d - 1)/2` -/
  m : Nat
  hNm : N = 2 * m
  /-- `d ≥ 5`; the page has `d ≥ 7` -/
  hm : 2 ≤ m
  /-- the scale: `v(d) = 4u` -/
  u : Int
  /-- `d` in `F` -/
  dd : F
  vd : v dd = 4 * u
  /-- `ω' = μ ω_E`, and `1/2` -/
  μ : F
  h2 : F
  hμ : μ ≠ 0
  oh2 : O h2
  h2_ : 2 * h2 = 1
  /-- `Δ_E`, and the discriminant `Δ'` of the good model, a unit -/
  Δ : F
  Δ' : F
  Δ'i : F
  oΔ' : O Δ'
  oΔ'i : O Δ'i
  hΔ' : Δ' * Δ'i = 1
  /-- [ST]: the model of `ω' = μ ω_E` has good reduction, `Δ_E = μ^{12} Δ'` -/
  serreTate : Δ = μ ^ 12 * Δ'
  /-- Lemma A: `Δ_E = ±d³` -/
  sgn : F
  hsgn : sgn ^ 2 = 1
  lemmaA_disc : Δ = sgn * dd ^ 3
  /-- a primitive `N`-th root of unity, `μ_{d-1} ⊂ ℤ_d^×` -/
  ζ : F
  hζ : ζ ^ N = 1
  prim : ∀ j, 0 < j → j < N → ζ ^ j ≠ 1
  /-- `[α](w) = Σ a_i w^i` in the Teichmüller coordinate `w`, `α = √-d` -/
  a : Nat → F
  adi : F
  oa : ∀ i, O (a i)
  oadi : O adi
  /-- [AEC III.8.6, II.2.11, III.4.10]: the Weierstrass degree of `[α]` is `d`, so `a_d` is a unit -/
  weierstrass_degree : a (N + 1) * adi = 1
  /-- `[α] ∘ [ζ] = [ζ] ∘ [α]`, coefficient by coefficient -/
  alpha_commutes : ∀ i, a i * ζ ^ i = ζ * a i
  /-- `α` acts on `ω'` by `±√-d` -/
  alpha_omega : a 1 ^ 2 = -dd
  /-- `w_0 = w(P_d)` -/
  w0 : F
  /-- [AEC II.4.2, VII.3.1, III.8.6]: `E[α]` lies in the formal group, so `w_0` is in the open disc -/
  formal_group : I w0
  /-- `P_d ≠ O` -/
  hw0 : w0 ≠ 0
  /-- the tail of `[α]` at `w_0` -/
  Tα : F
  oTα : O Tα
  /-- `[α](w_0) = 0`, as `P_d ∈ E[α]` -/
  alpha_root : peval a (2 * N + 1) w0 + w0 ^ (2 * N + 1) * Tα = 0
  /-- `χ_E` on `𝔽_d^×`, and `E_1(t_d P_d)`, `E_1(t_p P_p)`, `E_1(tP)`, `A(t_d P_d, t_p P_p)` and
  `λ'(t_d P_d, t_p P_p)` -/
  chiE : Td → F
  Ed : Td → F
  Ep : Tp → F
  Eu : Td → Tp → F
  A : Td → Tp → F
  lam : Td → Tp → F
  sum_chiE : lsum tds chiE = 0
  /-- Rubin 7.12, as in Lemma E -/
  rubin_7_12 : ∀ s r, Eu s r = Ed s + Ep r + A s r
  /-- `a'_1/2` -/
  a1h : F
  /-- Lemma E: `A = μ (λ' + a'_1/2)` -/
  slope : ∀ s r, A s r = μ * (lam s r + a1h)
  /-- `w([ζ^j] P_d)` and its inverse -/
  wR : Nat → F
  wRi : Nat → F
  teich_coord : ∀ j, wR j = ζ ^ j * w0
  hwR : ∀ j, wR j * wRi j = 1
  /-- `λ'([ζ^j] P_d, Q)` for `Q = t_p P_p`, its Laurent coefficients `g_{-1}`, `g_k`, and the tail -/
  lamQ : Tp → Nat → F
  gm1 : Tp → F
  g : Tp → Nat → F
  T : Tp → Nat → F
  oT : ∀ r j, O (T r j)
  /-- [AEC IV.1, VII.3.1]: `λ'(R, Q) = Σ_{k ≥ -1} g_k w(R)^k`, with the tail from `k = m` on -/
  chord_expansion : ∀ r j, lamQ r j = gm1 r * wRi j + rsum m (fun k => g r k * wR j ^ k) + wR j ^ m * T r j
  /-- `t_d P_d = [τ(t_d)] P_d` and `χ_E = τ^m` -/
  teich_char : ∀ r, lsum tds (fun s => chiE s * lam s r) = rsum N (fun j => (ζ ^ j) ^ m * lamQ r j)

/-- **The bound on `S(Q)`**: `v(S(Q)) ≥ u`, that is `v_d(S(Q)) ≥ 1/4`; and `v(w_0^m) = u`. -/
theorem bound_S {O I : F → Prop} (hO : Order O I) {v : F → Int} (hv : DVal O v)
    (domain : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0) {Td Tp : Type} {tds : List Td} {tps : List Tp}
    (L : Setting O I v tds tps) :
    v (L.w0 ^ L.m) = L.u ∧ ∀ r, ∃ G, O G ∧ lsum tds (fun s => L.chiE s * L.lam s r) = L.w0 ^ L.m * G := by
  have hN : 2 ≤ L.N := by have := L.hm; have := L.hNm; omega
  obtain ⟨ha10, hnewton⟩ := newton hO hv domain hN L.hζ L.prim L.a L.adi L.w0 L.Tα L.oa L.oadi
    L.weierstrass_degree L.alpha_commutes L.formal_group L.hw0 L.oTα L.alpha_root
  -- `2 v(a_1) = v(d) = 4u`
  have hdd0 : -L.dd ≠ 0 := by rw [← L.alpha_omega]; exact hv.pow_ne ha10 2
  have hdd0' : L.dd ≠ 0 := by intro h; apply hdd0; rw [h]; grind
  have va1 : 2 * v (L.a 1) = 4 * L.u := by
    have := hv.v_pow ha10 2
    rw [L.alpha_omega, hv.v_neg hdd0', L.vd] at this
    push_cast at this; omega
  refine ⟨?_, fun r => ⟨rsum L.N (L.T r), ?_, ?_⟩⟩
  · rw [hv.v_pow L.hw0]
    have e : (L.N : Int) * v L.w0 = 2 * ((L.m : Int) * v L.w0) := by
      rw [L.hNm]; push_cast; rw [Int.mul_assoc]
    omega
  · exact lsum_mem hO (fun j _ => L.oT r j)
  · exact sum_S domain L.hNm L.hm L.hζ L.prim L.w0 (L.gm1 r) _ L.wR L.wRi (L.lamQ r) (L.T r) (L.g r)
      L.teich_coord L.hwR (L.chord_expansion r) (L.teich_char r)

/-- **Lemma L.** For each `e`, with `χ^e` on `𝔽_p^×` (`b`, of sum 0, integral values) and
`Y_e = (1/2) Σ_{t_d, t_p} χ_E(t_d) χ^e(t_p) E_1(t_d P_d + t_p P_p)` (`rubin_7_15_crt`):
`Y_e = (1/2) Σ χ_E(t_d) χ^e(t_p) A(t_d P_d, t_p P_p)`, `2 Y_e = μ Σ_{t_p} χ^e(t_p) S(t_p P_p)`, and
`v(Y_e) ≥ 2u`, that is `v_d(Y_e) ≥ 1/2`. -/
theorem lemmaL {O I : F → Prop} (hO : Order O I) {v : F → Int} (hv : DVal O v)
    (domain : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0) {Td Tp : Type} {tds : List Td} {tps : List Tp}
    (L : Setting O I v tds tps) (b : Tp → F) (Y : F) (ob : ∀ r, O (b r)) (sum_b : lsum tps b = 0)
    (rubin_7_15_crt : Y = L.h2 * lsum tds (fun s => lsum tps (fun r => L.chiE s * b r * L.Eu s r))) :
    Y = L.h2 * lsum tds (fun s => lsum tps (fun r => L.chiE s * b r * L.A s r))
    ∧ 2 * Y = L.μ * lsum tps (fun r => b r * lsum tds (fun s => L.chiE s * L.lam s r))
    ∧ Ge v Y (2 * L.u) := by
  have hsplit := split_formula tds tps L.chiE b L.Ed L.Ep L.Eu L.A Y L.h2 rubin_7_15_crt L.rubin_7_12
    L.sum_chiE sum_b
  have hgood := good_model tds tps L.chiE b L.A L.lam L.μ L.a1h L.slope L.sum_chiE
  have h2Y : 2 * Y = L.μ * lsum tps (fun r => b r * lsum tds (fun s => L.chiE s * L.lam s r)) := by
    rw [hsplit, hgood, ← Semiring.mul_assoc, L.h2_]; grind
  refine ⟨hsplit, h2Y, ?_⟩
  obtain ⟨vw, hS⟩ := bound_S hO hv domain L
  -- `Σ_{t_p} χ^e(t_p) S(t_p P_p) = w_0^m G'`
  obtain ⟨Gf, hGf⟩ : ∃ Gf : Tp → F, ∀ r, O (Gf r) ∧ lsum tds (fun s => L.chiE s * L.lam s r) = L.w0 ^ L.m * Gf r :=
    ⟨fun r => Classical.choose (hS r), fun r => Classical.choose_spec (hS r)⟩
  have hG : ∃ G', O G' ∧ lsum tps (fun r => b r * lsum tds (fun s => L.chiE s * L.lam s r)) = L.w0 ^ L.m * G' := by
    refine ⟨lsum tps (fun r => b r * Gf r), ?_, ?_⟩
    · exact lsum_mem hO (fun r _ => hO.mul (ob r) (hGf r).1)
    · rw [← lsum_mul_left]; apply lsum_congr; intro r _
      rw [(hGf r).2]; grind
  obtain ⟨G', oG', hG'⟩ := hG
  -- `v(μ) = u`, from `12 v(μ) = v(Δ_E) = 3 v(d)`
  have vμ : v L.μ = L.u := by
    have h12 := v_mu hv L.μ L.Δ L.Δ' L.Δ'i L.hμ L.oΔ' L.oΔ'i L.hΔ' L.serreTate
    have hs : L.sgn * L.sgn = 1 := by rw [← L.hsgn]; grind
    have hs0 := hv.ne_zero_of_mul_eq_one hs
    have vs : v L.sgn = 0 := by have := hv.v_inv hs; omega
    have hΔ0 : L.Δ ≠ 0 := by
      rw [L.serreTate]; exact hv.ne_zero_mul (hv.pow_ne L.hμ 12) (hv.ne_zero_of_mul_eq_one L.hΔ')
    have hdd0 : L.dd ≠ 0 := by intro h; apply hΔ0; rw [L.lemmaA_disc, h]; grind
    rw [L.lemmaA_disc, hv.mul hs0 (hv.pow_ne hdd0 3), vs, hv.v_pow hdd0, L.vd] at h12
    push_cast at h12; omega
  have h20 : (2 : F) ≠ 0 := hv.ne_zero_of_mul_eq_one L.h2_
  have vh2 : v L.h2 = 0 := hv.v_unit L.oh2 (hO.ofNat 2) (by rw [CommSemiring.mul_comm]; exact L.h2_)
  have hY : Y = L.h2 * (L.μ * (L.w0 ^ L.m * G')) := by
    rw [← hG', ← h2Y, ← Semiring.mul_assoc, show L.h2 * 2 = 2 * L.h2 by grind, L.h2_]; grind
  rw [hY]
  have := hv.ge_mul (hv.ge_val (x := L.h2)) (hv.ge_mul (hv.ge_val (x := L.μ))
    (hv.ge_mul (hv.ge_val (x := L.w0 ^ L.m)) (hv.ge_of_mem oG')))
  refine hv.ge_mono this ?_
  rw [vh2, vμ, vw]; omega

end ThetaLaws.Integrality.LemmaL
