import ThetaLaws.Ternary.Lattice

/-!
# Step 2 of Theorem F of `rvz-twists.md`: `Φ` as theta series of `O_K`

Part 1 of `cases.py`. For each row of Theorem F,

  `Φ(w) = Σ_{m,n} c(m, n) q^{f(m,n)} = Σ_t a_t Θ_O(t w)`,   `c(m, n) = (-1)^{2νm + 2μn + mn}`,

as an identity of the coefficients of `q^N` at every `N`. The substitution `α = σ(mz - n)` moves the sum onto
`O_K`; there the weight, averaged over the units, is a combination of the indicators of ideals `π O_K`, checked on
the residues mod 4; and the substitution `β ↦ πβ` turns the sum over `π O_K` into `Θ_O(N(π) w)`.
`cases.py` averages over the units, conjugation and `λ^i λ̄^j β ↦ λ^j λ̄^i β` on classes mod `2^5`. Here
the units alone suffice, mod 4, and over `ℚ(√-7)` no average is needed.
-/

namespace ThetaLaws.Ternary.Rvz

/-- `(-1)^k` -/
def sgn (k : Int) : Int := if k % 2 = 0 then 1 else -1

/-- `Re i^k` -/
def reI (k : Int) : Int := if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0

/-- `c` is unchanged when `m` or `n` moves by a multiple of `s` -/
def CPer (s : Int) (c : Pt → Int) : Prop := ∀ m n a b : Int, c (m + s * a, n + s * b) = c (m, n)

theorem cper_sgn (e1 e2 : Int) : CPer 2 fun v => sgn (e1 * v.1 + e2 * v.2 + v.1 * v.2) := by
  intro m n a b
  show sgn _ = sgn _
  have h : e1 * (m + 2 * a) + e2 * (n + 2 * b) + (m + 2 * a) * (n + 2 * b) =
      (e1 * m + e2 * n + m * n) + 2 * (e1 * a + e2 * b + a * n + b * m + 2 * a * b) := by grind
  unfold sgn
  rw [h, Int.add_mul_emod_self_left]

theorem cper_cross : CPer 4 fun v => sgn v.2 * reI (v.1 * v.2) := by
  intro m n a b
  show sgn _ * reI _ = sgn _ * reI _
  have h : (m + 4 * a) * (n + 4 * b) = m * n + 4 * (a * n + b * m + 4 * a * b) := by grind
  unfold sgn reI
  rw [h, Int.add_mul_emod_self_left]
  have : (n + 4 * b) % 2 = n % 2 := by omega
  rw [this]

theorem CPer.add {s : Int} {c c' : Pt → Int} (h : CPer s c) (h' : CPer s c') : CPer s fun v => c v + c' v := by
  intro m n a b; show c _ + c' _ = c _ + c' _; rw [h, h']

theorem CPer.four {c : Pt → Int} (h : CPer 2 c) : CPer 4 c := by
  intro m n a b
  have := h m n (2 * a) (2 * b)
  rw [← Int.mul_assoc, ← Int.mul_assoc] at this
  exact this

/-! ## The substitutions `(m, n) ↦ α = σ(mz - n)` -/

/-- `z = ω`, `α = mω - n` -/
def rotP (v : Pt) : Pt := (-v.2, v.1)
/-- `z = √-D = 2ω - 1`, `α = m√-D - n` -/
def sqP (v : Pt) : Pt := (-v.1 - v.2, 2 * v.1)
/-- `z' = (3 + √-7)/4`, `σ = ω`, `α = ω(m z' - n)` -/
def shP (v : Pt) : Pt := (-v.1, v.1 - v.2)
/-- `z_c = ω - 1`, `α = m z_c - n` -/
def crP (v : Pt) : Pt := (-v.1 - v.2, v.1)

/-- the weight `c(m, n)` read at `α = mω - n` -/
def rotW (c : Pt → Int) (w : Pt) : Int := c (w.2, -w.1)
/-- `c(m, n)` read at `α = m√-D - n`, and 0 off `ℤ[√-D]` -/
def sqW (c : Pt → Int) (w : Pt) : Int := if w.2 % 2 = 0 then c (w.2 / 2, -w.1 - w.2 / 2) else 0
def shW (c : Pt → Int) (w : Pt) : Int := c (-w.1, -w.1 - w.2)
def crW (c : Pt → Int) (w : Pt) : Int := c (w.2, -w.1 - w.2)

theorem per_rotW {c : Pt → Int} (h : CPer 4 c) : Per 4 (rotW c) := by
  intro x y a b
  unfold rotW
  have := h y (-x) b (-a)
  rw [show -(x + 4 * a) = -x + 4 * -a by omega]
  exact this

theorem per_sqW {c : Pt → Int} (h : CPer 2 c) : Per 4 (sqW c) := by
  intro x y a b
  unfold sqW
  simp only
  rw [show (y + 4 * b) % 2 = y % 2 by omega]
  split
  · have := h (y / 2) (-x - y / 2) b (-2 * a - b)
    rw [show (y + 4 * b) / 2 = y / 2 + 2 * b by omega,
      show -(x + 4 * a) - (y / 2 + 2 * b) = -x - y / 2 + 2 * (-2 * a - b) by omega]
    exact this
  · rfl

theorem per_shW {c : Pt → Int} (h : CPer 4 c) : Per 4 (shW c) := by
  intro x y a b
  unfold shW
  have := h (-x) (-x - y) (-a) (-a - b)
  rw [show -(x + 4 * a) = -x + 4 * -a by omega, show -x + 4 * -a - (y + 4 * b) = -x - y + 4 * (-a - b) by omega]
  exact this

theorem per_crW {c : Pt → Int} (h : CPer 4 c) : Per 4 (crW c) := by
  intro x y a b
  unfold crW
  have := h y (-x - y) b (-a - b)
  rw [show -(x + 4 * a) - (y + 4 * b) = -x - y + 4 * (-a - b) by omega]
  exact this

/-- from `Σ_{f(m,n) = N} c(m, n)` to a sum over `α ∈ O_K` of norm `N` -/
theorem phi_to_O {f : Pt → Int} (hf : Bounded f) {F : Fld} (hF : Bounded (normK F)) (φ ψ : Pt → Pt)
    (hψ : ∀ v, ψ (φ v) = v) (hQ : ∀ v, normK F (φ v) = f v) (I : Pt → Prop) [DecidablePred I]
    (hI : ∀ w, I w ↔ ∃ v, φ v = w) (c : Pt → Int) (N : Nat) :
    rsum f c N = rsum (normK F) (fun w => if I w then c (ψ w) else 0) N := by
  have := rsum_sub hf hF φ (fun a b h => by rw [← hψ a, ← hψ b, h]) hQ I hI (fun w => c (ψ w)) N
  simp only [hψ] at this
  exact this

theorem rot_to_O {f : Pt → Int} (hf : Bounded f) {F : Fld} (hF : Bounded (normK F))
    (hQ : ∀ v, normK F (rotP v) = f v) (c : Pt → Int) (N : Nat) : rsum f c N = rsum (normK F) (rotW c) N := by
  rw [phi_to_O hf hF rotP (fun w => (w.2, -w.1)) (fun v => by simp [rotP]) hQ (fun _ => True)
    (fun w => ⟨fun _ => ⟨(w.2, -w.1), by simp [rotP]⟩, fun _ => trivial⟩) c N]
  exact rsum_congr hF fun v _ => by simp [rotW]

theorem sq_to_O {f : Pt → Int} (hf : Bounded f) {F : Fld} (hF : Bounded (normK F))
    (hQ : ∀ v, normK F (sqP v) = f v) (c : Pt → Int) (N : Nat) : rsum f c N = rsum (normK F) (sqW c) N := by
  rw [phi_to_O hf hF sqP (fun w => (w.2 / 2, -w.1 - w.2 / 2))
    (fun v => by simp only [sqP]; ext <;> simp only <;> omega) hQ (fun w => w.2 % 2 = 0)
    (fun w => ⟨fun h => ⟨(w.2 / 2, -w.1 - w.2 / 2), by simp only [sqP]; ext <;> simp only <;> omega⟩,
      fun ⟨v, hv⟩ => by rw [← hv]; simp [sqP]⟩) c N]
  rfl

theorem sh_to_O {f : Pt → Int} (hf : Bounded f) {F : Fld} (hF : Bounded (normK F))
    (hQ : ∀ v, normK F (shP v) = f v) (c : Pt → Int) (N : Nat) : rsum f c N = rsum (normK F) (shW c) N := by
  rw [phi_to_O hf hF shP (fun w => (-w.1, -w.1 - w.2))
    (fun v => by simp only [shP]; ext <;> simp only <;> omega) hQ (fun _ => True)
    (fun w => ⟨fun _ => ⟨(-w.1, -w.1 - w.2), by simp only [shP]; ext <;> simp only <;> omega⟩,
      fun _ => trivial⟩) c N]
  exact rsum_congr hF fun v _ => by simp [shW]

theorem cr_to_O {f : Pt → Int} (hf : Bounded f) {F : Fld} (hF : Bounded (normK F))
    (hQ : ∀ v, normK F (crP v) = f v) (c : Pt → Int) (N : Nat) : rsum f c N = rsum (normK F) (crW c) N := by
  rw [phi_to_O hf hF crP (fun w => (w.2, -w.1 - w.2))
    (fun v => by simp only [crP]; ext <;> simp only <;> omega) hQ (fun _ => True)
    (fun w => ⟨fun _ => ⟨(w.2, -w.1 - w.2), by simp only [crP]; ext <;> simp only <;> omega⟩,
      fun _ => trivial⟩) c N]
  exact rsum_congr hF fun v _ => by simp [crW]

/-! ## Averaging over the units -/

theorem sum_const {α : Type} (U : List α) (c : Int) : (U.map fun _ => c).sum = U.length * c := by
  induction U with
  | nil => simp
  | cons u U ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; grind

/-- If the weight `W`, summed over the units `U`, is `Σ d_π [π ∣ α]`, then `|U| Σ_{N(α) = N} W(α) =
Σ d_π Θ_O(N(π) w)` at `q^N`. -/
theorem count_avg {F : Fld} (hF : Bounded (normK F)) (U : List Pt) (hU : ∀ u ∈ U, normK F u = 1)
    (W : Pt → Int) (L : List (Int × Pt)) (hL : ∀ cp ∈ L, 0 < normK F cp.2)
    (h : ∀ w, (U.map fun u => W (mulK F u w)).sum = (L.map fun cp => cp.1 * ind (dvdK F cp.2 w)).sum)
    (N : Nat) :
    U.length * rsum (normK F) W N = (L.map fun cp => cp.1 * thetaO F (normK F cp.2) N).sum := by
  have e1 := rsum_list (normK F) (U.map fun u => ((1 : Int), fun a => W (mulK F u a))) N
  have e2 := rsum_list (normK F) (L.map fun cp => (cp.1, fun a => ind (dvdK F cp.2 a))) N
  simp only [List.map_map, Function.comp_def, Int.one_mul] at e1 e2
  rw [rsum_congr hF (W' := fun v => (L.map fun cp => cp.1 * ind (dvdK F cp.2 v)).sum) (fun v _ => h v)] at e1
  rw [e2] at e1
  have e3 : (U.map fun u => rsum (normK F) (fun a => W (mulK F u a)) N) = U.map fun _ => rsum (normK F) W N :=
    List.map_congr_left fun u hu => rsum_unit F hF (hU u hu) W N
  rw [e3, sum_const] at e1
  rw [← e1]
  congr 1
  exact List.map_congr_left fun cp hcp => by rw [thetaO_ideal F hF (hL cp hcp)]

theorem mulK_one (F : Fld) (w : Pt) : mulK F (1, 0) w = w := by
  simp only [mulK]; ext <;> simp

/-- over `ℚ(√-7)` the units are `±1` and no average is needed -/
theorem count_pt {F : Fld} (hF : Bounded (normK F)) (W : Pt → Int) (L : List (Int × Pt))
    (hL : ∀ cp ∈ L, 0 < normK F cp.2) (h : ∀ w, W w = (L.map fun cp => cp.1 * ind (dvdK F cp.2 w)).sum)
    (N : Nat) : rsum (normK F) W N = (L.map fun cp => cp.1 * thetaO F (normK F cp.2) N).sum := by
  have h' : ∀ w, ([((1 : Int), (0 : Int))].map fun u => W (mulK F u w)).sum =
      (L.map fun cp => cp.1 * ind (dvdK F cp.2 w)).sum := by
    intro w
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, mulK_one]
    exact h w
  have := count_avg hF [(1, 0)] (fun u hu => by simp at hu; subst hu; simp [normK, qf]) W L hL h' N
  simpa using this

/-- the residue check: a weight identity mod 4 holds everywhere -/
theorem check4 {L R : Pt → Int} (hL : Per 4 L) (hR : Per 4 R)
    (h : ∀ a : Nat, a < 4 → ∀ b : Nat, b < 4 → L ((a : Int), (b : Int)) = R ((a : Int), (b : Int))) (w : Pt) :
    L w = R w :=
  per_check (M := 4) (by decide) hL hR h w

theorem per_units {F : Fld} (U : List Pt) {W : Pt → Int} (h : Per 4 W) :
    Per 4 fun w => (U.map fun u => W (mulK F u w)).sum := by
  have := Per.list (M := 4) (U.map fun u => ((1 : Int), fun a => W (mulK F u a))) (fun cw hcw => by
    simp only [List.mem_map] at hcw; obtain ⟨u, _, rfl⟩ := hcw; exact h.unit F u)
  simpa [List.map_map, Function.comp_def] using this

theorem per_ideals (F : Fld) (L : List (Int × Pt)) (hL : ∀ cp ∈ L, ∀ a b : Int, normK F cp.2 ∣ 4 *
    (mulK F (a, b) (conjK F cp.2)).1 ∧ normK F cp.2 ∣ 4 * (mulK F (a, b) (conjK F cp.2)).2) :
    Per 4 fun w => (L.map fun cp => cp.1 * ind (dvdK F cp.2 w)).sum := by
  have := Per.list (M := 4) (L.map fun cp => (cp.1, fun a => ind (dvdK F cp.2 a))) (fun cw hcw => by
    simp only [List.mem_map] at hcw; obtain ⟨cp, hcp, rfl⟩ := hcw; exact Per.dvd F cp.2 (hL cp hcp))
  simpa [List.map_map, Function.comp_def] using this

/-! ## The fields and their ideals above 2 -/

theorem bF7 : Bounded (normK F7) := bounded_qf (by decide) (by decide) (by decide) (by decide)
theorem bF4 : Bounded (normK F4) := bounded_qf (by decide) (by decide) (by decide) (by decide)
theorem bF3 : Bounded (normK F3) := bounded_qf (by decide) (by decide) (by decide) (by decide)

/-- the units of `ℤ[i]` and of `ℤ[(1 + √-3)/2]` -/
def U4 : List Pt := [(1, 0), (0, 1), (-1, 0), (0, -1)]
def U3 : List Pt := [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

theorem hU4 : ∀ u ∈ U4, normK F4 u = 1 := by decide
theorem hU3 : ∀ u ∈ U3, normK F3 u = 1 := by decide

/-- every ideal used divides 4, so its indicator is periodic mod 4 -/
theorem dvd4_7 (p : Pt) (hp : p ∈ [((1 : Int), (0 : Int)), (0, 1), (1, -1), (2, 0), (0, 2), (2, -2), (4, 0)]) :
    ∀ a b : Int, normK F7 p ∣ 4 * (mulK F7 (a, b) (conjK F7 p)).1 ∧ normK F7 p ∣ 4 * (mulK F7 (a, b) (conjK F7 p)).2 := by
  intro a b
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [normK, qf, mulK, conjK, F7] <;> omega

theorem dvd4_4 (p : Pt) (hp : p ∈ [((1 : Int), (0 : Int)), (1, 1), (0, 2), (-2, 2), (-4, 0)]) :
    ∀ a b : Int, normK F4 p ∣ 4 * (mulK F4 (a, b) (conjK F4 p)).1 ∧ normK F4 p ∣ 4 * (mulK F4 (a, b) (conjK F4 p)).2 := by
  intro a b
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    simp [normK, qf, mulK, conjK, F4] <;> omega

theorem dvd4_3 (p : Pt) (hp : p ∈ [((1 : Int), (0 : Int)), (2, 0), (4, 0)]) :
    ∀ a b : Int, normK F3 p ∣ 4 * (mulK F3 (a, b) (conjK F3 p)).1 ∧ normK F3 p ∣ 4 * (mulK F3 (a, b) (conjK F3 p)).2 := by
  intro a b
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    simp [normK, qf, mulK, conjK, F3] <;> omega

/-- `1, λ, λ̄, 2, 2λ, 2λ̄, 4` over `ℚ(√-7)`, `λ = ω`; `(1 + i)^j` for `j ≤ 4`; `1, 2, 4` over `ℚ(√-3)` -/
def I7 : List Pt := [(1, 0), (0, 1), (1, -1), (2, 0), (0, 2), (2, -2), (4, 0)]
def I4 : List Pt := [(1, 0), (1, 1), (0, 2), (-2, 2), (-4, 0)]
def I3 : List Pt := [(1, 0), (2, 0), (4, 0)]

theorem count7 {W : Pt → Int} (hW : Per 4 W) (L : List (Int × Pt)) (hsub : ∀ cp ∈ L, cp.2 ∈ I7)
    (hpos : ∀ cp ∈ L, 0 < normK F7 cp.2)
    (hchk : ∀ a : Nat, a < 4 → ∀ b : Nat, b < 4 →
      W ((a : Int), (b : Int)) = (L.map fun cp => cp.1 * ind (dvdK F7 cp.2 ((a : Int), (b : Int)))).sum) (N : Nat) :
    rsum (normK F7) W N = (L.map fun cp => cp.1 * thetaO F7 (normK F7 cp.2) N).sum :=
  count_pt bF7 W L hpos (check4 hW (per_ideals F7 L fun cp hcp => dvd4_7 cp.2 (hsub cp hcp)) hchk) N

theorem count4 {W : Pt → Int} (hW : Per 4 W) (L : List (Int × Pt)) (hsub : ∀ cp ∈ L, cp.2 ∈ I4)
    (hpos : ∀ cp ∈ L, 0 < normK F4 cp.2)
    (hchk : ∀ a : Nat, a < 4 → ∀ b : Nat, b < 4 → (U4.map fun u => W (mulK F4 u ((a : Int), (b : Int)))).sum =
      (L.map fun cp => cp.1 * ind (dvdK F4 cp.2 ((a : Int), (b : Int)))).sum) (N : Nat) :
    4 * rsum (normK F4) W N = (L.map fun cp => cp.1 * thetaO F4 (normK F4 cp.2) N).sum :=
  count_avg bF4 U4 hU4 W L hpos
    (check4 (per_units U4 hW) (per_ideals F4 L fun cp hcp => dvd4_4 cp.2 (hsub cp hcp)) hchk) N

theorem count3 {W : Pt → Int} (hW : Per 4 W) (L : List (Int × Pt)) (hsub : ∀ cp ∈ L, cp.2 ∈ I3)
    (hpos : ∀ cp ∈ L, 0 < normK F3 cp.2)
    (hchk : ∀ a : Nat, a < 4 → ∀ b : Nat, b < 4 → (U3.map fun u => W (mulK F3 u ((a : Int), (b : Int)))).sum =
      (L.map fun cp => cp.1 * ind (dvdK F3 cp.2 ((a : Int), (b : Int)))).sum) (N : Nat) :
    6 * rsum (normK F3) W N = (L.map fun cp => cp.1 * thetaO F3 (normK F3 cp.2) N).sum :=
  count_avg bF3 U3 hU3 W L hpos
    (check4 (per_units U3 hW) (per_ideals F3 L fun cp hcp => dvd4_3 cp.2 (hsub cp hcp)) hchk) N

/-! ## The rows of Theorem F

Each theorem is the coefficient of `q^N`, at every `N`, of `Φ(w) = Σ_t a_t Θ_O(t w)`, with `(m, n) = v`. -/

/-- **RVZ**, `z = z_7`, `(μ, ν) = (1/2, 0)`: `Σ (-1)^{n + mn} q^{2m² - mn + n²} = -Θ_O(w) + 4Θ_O(2w) - 2Θ_O(4w)`.
Not weaker: every `N`. -/
theorem step2_RVZ (N : Nat) :
    rsum (qf 2 (-1) 1) (fun v => sgn (v.2 + v.1 * v.2)) N = -thetaO F7 1 N + 4 * thetaO F7 2 N - 2 * thetaO F7 4 N := by
  have hc : (fun v : Pt => sgn (v.2 + v.1 * v.2)) = fun v => sgn (0 * v.1 + 1 * v.2 + v.1 * v.2) := by
    funext v; simp
  rw [hc, rot_to_O (bounded_qf (by decide) (by decide) (by decide) (by decide)) bF7
    (fun v => by simp only [normK, qf, rotP, F7]; grind)]
  rw [count7 (per_rotW (cper_sgn 0 1).four) [(-1, (1, 0)), (2, (0, 1)), (2, (1, -1)), (-2, (2, 0))]
    (by decide) (by decide) (by decide +kernel)]
  simp [normK, qf, F7] <;> omega

/-- **(41)**, `z = √-7`, `(μ, ν) = (0, 0)`: `Σ (-1)^{mn} q^{7m² + n²} = Θ_O(w) - 2Θ_O(2w) + 2Θ_O(4w) - 4Θ_O(8w)
+ 4Θ_O(16w)`. Not weaker: every `N`. -/
theorem step2_41 (N : Nat) :
    rsum (qf 7 0 1) (fun v => sgn (v.1 * v.2)) N =
      thetaO F7 1 N - 2 * thetaO F7 2 N + 2 * thetaO F7 4 N - 4 * thetaO F7 8 N + 4 * thetaO F7 16 N := by
  have hc : (fun v : Pt => sgn (v.1 * v.2)) = fun v => sgn (0 * v.1 + 0 * v.2 + v.1 * v.2) := by
    funext v; simp
  rw [hc, sq_to_O (bounded_qf (by decide) (by decide) (by decide) (by decide)) bF7
    (fun v => by simp only [normK, qf, sqP, F7]; grind)]
  rw [count7 (per_sqW (cper_sgn 0 0)) [(1, (1, 0)), (-1, (0, 1)), (-1, (1, -1)), (2, (2, 0)), (-2, (0, 2)),
    (-2, (2, -2)), (4, (4, 0))] (by decide) (by decide) (by decide +kernel)]
  simp [normK, qf, F7] <;> omega

/-- **(44), first line**, `z = z' = (3 + √-7)/4`, `σ = ω`, `(μ, ν) = (1/2, 1/2)`:
`Σ (-1)^{m + n + mn} q^{2m² - 3mn + 2n²} = -Θ_O(w) + 2Θ_O(4w)`. Not weaker: every `N`. -/
theorem step2_44a (N : Nat) :
    rsum (qf 2 (-3) 2) (fun v => sgn (v.1 + v.2 + v.1 * v.2)) N = -thetaO F7 1 N + 2 * thetaO F7 4 N := by
  have hc : (fun v : Pt => sgn (v.1 + v.2 + v.1 * v.2)) = fun v => sgn (1 * v.1 + 1 * v.2 + v.1 * v.2) := by
    funext v; simp
  rw [hc, sh_to_O (bounded_qf (by decide) (by decide) (by decide) (by decide)) bF7
    (fun v => by simp only [normK, qf, shP, F7]; grind)]
  rw [count7 (per_shW (cper_sgn 1 1).four) [(-1, (1, 0)), (2, (2, 0))] (by decide) (by decide) (by decide +kernel)]
  simp [normK, qf, F7] <;> omega

/-- **(44), second line**, `z = √-7`, `(μ, ν) = (1/2, 1/2)`: `Σ (-1)^{m + n + mn} q^{7m² + n²} = -Θ_O(w) + 2Θ_O(2w)
- 4Θ_O(8w) + 4Θ_O(16w)`. Not weaker: every `N`. -/
theorem step2_44b (N : Nat) :
    rsum (qf 7 0 1) (fun v => sgn (v.1 + v.2 + v.1 * v.2)) N =
      -thetaO F7 1 N + 2 * thetaO F7 2 N - 4 * thetaO F7 8 N + 4 * thetaO F7 16 N := by
  have hc : (fun v : Pt => sgn (v.1 + v.2 + v.1 * v.2)) = fun v => sgn (1 * v.1 + 1 * v.2 + v.1 * v.2) := by
    funext v; simp
  rw [hc, sq_to_O (bounded_qf (by decide) (by decide) (by decide) (by decide)) bF7
    (fun v => by simp only [normK, qf, sqP, F7]; grind)]
  rw [count7 (per_sqW (cper_sgn 1 1)) [(-1, (1, 0)), (1, (0, 1)), (1, (1, -1)), (-2, (0, 2)), (-2, (2, -2)),
    (4, (4, 0))] (by decide) (by decide) (by decide +kernel)]
  simp [normK, qf, F7] <;> omega

/-- **(43), `θ_3`**, `z = i`, `(μ, ν) = (0, 0)`: `Σ (-1)^{mn} q^{m² + n²} = Θ_O(w) - 2Θ_O(2w) + 2Θ_O(4w)`.
Not weaker: every `N`. -/
theorem step2_43a (N : Nat) :
    rsum (qf 1 0 1) (fun v => sgn (v.1 * v.2)) N = thetaO F4 1 N - 2 * thetaO F4 2 N + 2 * thetaO F4 4 N := by
  have hc : (fun v : Pt => sgn (v.1 * v.2)) = fun v => sgn (0 * v.1 + 0 * v.2 + v.1 * v.2) := by
    funext v; simp
  rw [hc, rot_to_O (bounded_qf (by decide) (by decide) (by decide) (by decide)) bF4
    (fun v => by simp only [normK, qf, rotP, F4]; grind)]
  have := count4 (per_rotW (cper_sgn 0 0).four) [(4, (1, 0)), (-8, (1, 1)), (8, (0, 2))] (by decide) (by decide)
    (by decide +kernel) N
  simp [normK, qf, F4] at this ⊢ <;> omega

/-- **(43), `η³`**, `z = i`, `(μ, ν) = (1/2, 1/2)`: `Σ (-1)^{m + n + mn} q^{m² + n²} = -Θ_O(w) + 2Θ_O(4w)`.
Not weaker: every `N`. -/
theorem step2_43b (N : Nat) :
    rsum (qf 1 0 1) (fun v => sgn (v.1 + v.2 + v.1 * v.2)) N = -thetaO F4 1 N + 2 * thetaO F4 4 N := by
  have hc : (fun v : Pt => sgn (v.1 + v.2 + v.1 * v.2)) = fun v => sgn (1 * v.1 + 1 * v.2 + v.1 * v.2) := by
    funext v; simp
  rw [hc, rot_to_O (bounded_qf (by decide) (by decide) (by decide) (by decide)) bF4
    (fun v => by simp only [normK, qf, rotP, F4]; grind)]
  have := count4 (per_rotW (cper_sgn 1 1).four) [(-4, (1, 0)), (8, (0, 2))] (by decide) (by decide)
    (by decide +kernel) N
  simp [normK, qf, F4] at this ⊢ <;> omega

/-- **(43), `θ_4`**, `z = i`, `(μ, ν) = (0, 1/2)`: `Σ (-1)^{m + mn} q^{m² + n²} = Θ_O(2w)`. Not weaker: every `N`. -/
theorem step2_43c (N : Nat) : rsum (qf 1 0 1) (fun v => sgn (v.1 + v.1 * v.2)) N = thetaO F4 2 N := by
  have hc : (fun v : Pt => sgn (v.1 + v.1 * v.2)) = fun v => sgn (1 * v.1 + 0 * v.2 + v.1 * v.2) := by
    funext v; simp
  rw [hc, rot_to_O (bounded_qf (by decide) (by decide) (by decide) (by decide)) bF4
    (fun v => by simp only [normK, qf, rotP, F4]; grind)]
  have := count4 (per_rotW (cper_sgn 1 0).four) [(4, (1, 1))] (by decide) (by decide) (by decide +kernel) N
  simp [normK, qf, F4] at this ⊢ <;> omega

/-- **(42), `X_{-4}`**, `z = z_3`, `(μ, ν) = (0, 0)`: `3 Σ (-1)^{mn} q^{m² - mn + n²} = Θ_O(w) + 2Θ_O(4w)`.
Not weaker: every `N`. -/
theorem step2_42a (N : Nat) :
    3 * rsum (qf 1 (-1) 1) (fun v => sgn (v.1 * v.2)) N = thetaO F3 1 N + 2 * thetaO F3 4 N := by
  have hc : (fun v : Pt => sgn (v.1 * v.2)) = fun v => sgn (0 * v.1 + 0 * v.2 + v.1 * v.2) := by
    funext v; simp
  rw [hc, rot_to_O (bounded_qf (by decide) (by decide) (by decide) (by decide)) bF3
    (fun v => by simp only [normK, qf, rotP, F3]; grind)]
  have := count3 (per_rotW (cper_sgn 0 0).four) [(2, (1, 0)), (4, (2, 0))] (by decide) (by decide)
    (by decide +kernel) N
  simp [normK, qf, F3] at this ⊢ <;> omega

/-- **(42), `X_{-8}`**, `z = √-3`, `(μ, ν) = (0, 0)`: `3 Σ (-1)^{mn} q^{3m² + n²} = Θ_O(w) - 2Θ_O(4w) + 4Θ_O(16w)`.
Not weaker: every `N`. -/
theorem step2_42b (N : Nat) :
    3 * rsum (qf 3 0 1) (fun v => sgn (v.1 * v.2)) N = thetaO F3 1 N - 2 * thetaO F3 4 N + 4 * thetaO F3 16 N := by
  have hc : (fun v : Pt => sgn (v.1 * v.2)) = fun v => sgn (0 * v.1 + 0 * v.2 + v.1 * v.2) := by
    funext v; simp
  rw [hc, sq_to_O (bounded_qf (by decide) (by decide) (by decide) (by decide)) bF3
    (fun v => by simp only [normK, qf, sqP, F3]; grind)]
  have := count3 (per_sqW (cper_sgn 0 0)) [(2, (1, 0)), (-4, (2, 0)), (8, (4, 0))] (by decide) (by decide)
    (by decide +kernel) N
  simp [normK, qf, F3] at this ⊢ <;> omega

/-- **(42), `X_8`**, `z = √-3`, `(μ, ν) = (1/2, 1/2)`: `3 Σ (-1)^{m + n + mn} q^{3m² + n²} = -Θ_O(w) + 4Θ_O(16w)`.
Not weaker: every `N`. -/
theorem step2_42c (N : Nat) :
    3 * rsum (qf 3 0 1) (fun v => sgn (v.1 + v.2 + v.1 * v.2)) N = -thetaO F3 1 N + 4 * thetaO F3 16 N := by
  have hc : (fun v : Pt => sgn (v.1 + v.2 + v.1 * v.2)) = fun v => sgn (1 * v.1 + 1 * v.2 + v.1 * v.2) := by
    funext v; simp
  rw [hc, sq_to_O (bounded_qf (by decide) (by decide) (by decide) (by decide)) bF3
    (fun v => by simp only [normK, qf, sqP, F3]; grind)]
  have := count3 (per_sqW (cper_sgn 1 1)) [(-2, (1, 0)), (8, (4, 0))] (by decide) (by decide)
    (by decide +kernel) N
  simp [normK, qf, F3] at this ⊢ <;> omega

/-- **(42), zeros**, `z = z_3`, `(μ, ν) = (1/2, 1/2)`: `Σ (-1)^{m + n + mn} q^{m² - mn + n²} = -Θ_O(w) + 2Θ_O(4w)`.
Not weaker: every `N`. -/
theorem step2_42d (N : Nat) :
    rsum (qf 1 (-1) 1) (fun v => sgn (v.1 + v.2 + v.1 * v.2)) N = -thetaO F3 1 N + 2 * thetaO F3 4 N := by
  have hc : (fun v : Pt => sgn (v.1 + v.2 + v.1 * v.2)) = fun v => sgn (1 * v.1 + 1 * v.2 + v.1 * v.2) := by
    funext v; simp
  rw [hc, rot_to_O (bounded_qf (by decide) (by decide) (by decide) (by decide)) bF3
    (fun v => by simp only [normK, qf, rotP, F3]; grind)]
  have := count3 (per_rotW (cper_sgn 1 1).four) [(-6, (1, 0)), (12, (2, 0))] (by decide) (by decide)
    (by decide +kernel) N
  simp [normK, qf, F3] at this ⊢ <;> omega

/-- **(42) at `χ = 1`, Step 1**: `Φ_2 + Φ_4 = 2Θ_O(4w)` at `z = √-3`, with `(μ, ν) = (1/2, 0)` and `(0, 1/2)`.
Not weaker: every `N`. -/
theorem step2_42_sum (N : Nat) :
    rsum (qf 3 0 1) (fun v => sgn (v.2 + v.1 * v.2) + sgn (v.1 + v.1 * v.2)) N = 2 * thetaO F3 4 N := by
  have hc : (fun v : Pt => sgn (v.2 + v.1 * v.2) + sgn (v.1 + v.1 * v.2)) =
      fun v => sgn (0 * v.1 + 1 * v.2 + v.1 * v.2) + sgn (1 * v.1 + 0 * v.2 + v.1 * v.2) := by
    funext v; simp
  rw [hc, sq_to_O (bounded_qf (by decide) (by decide) (by decide) (by decide)) bF3
    (fun v => by simp only [normK, qf, sqP, F3]; grind)]
  have := count3 (per_sqW ((cper_sgn 0 1).add (cper_sgn 1 0))) [(12, (2, 0))] (by decide) (by decide)
    (by decide +kernel) N
  simp [normK, qf, F3] at this ⊢ <;> omega

/-- **(42) at `χ = 1`, Step 3**: `Re Φ_×(w) = Σ (-1)^n Re(i^{mn}) q^{m² + mn + n²} = Θ_O(4w)`. Not weaker: every `N`. -/
theorem step2_42_cross (N : Nat) :
    rsum (qf 1 1 1) (fun v => sgn v.2 * reI (v.1 * v.2)) N = thetaO F3 4 N := by
  rw [cr_to_O (bounded_qf (by decide) (by decide) (by decide) (by decide)) bF3
    (fun v => by simp only [normK, qf, crP, F3]; grind)]
  have := count3 (per_crW cper_cross) [(6, (2, 0))] (by decide) (by decide) (by decide +kernel) N
  simp [normK, qf, F3] at this ⊢ <;> omega

end ThetaLaws.Ternary.Rvz
