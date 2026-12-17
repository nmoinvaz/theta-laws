/-!
# Arithmetic shared by the weights modules

Primes, Fermat's little theorem, and sums over the units mod `n`, in core Lean. A sum over the units mod `n` is a
sum over `List.range n` of terms that vanish off the units.
-/

namespace ThetaLaws.Weights

/-! ## Primes -/

/-- `p` is prime: at least 2, with no divisors but 1 and `p` -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem IsPrime.coprime_of_not_dvd {p x : Nat} (hp : IsPrime p) (h : ¬ p ∣ x) : Nat.Coprime p x := by
  rcases hp.2 (Nat.gcd p x) (Nat.gcd_dvd_left p x) with h1 | h1
  · exact h1
  · exact absurd (h1 ▸ Nat.gcd_dvd_right p x) h

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((hp.coprime_of_not_dvd ha).dvd_of_dvd_mul_left h)

theorem not_dvd_of_pos_of_lt {p i : Nat} (h0 : 0 < i) (h1 : i < p) : ¬ p ∣ i :=
  fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

/-! ## Fermat's little theorem -/

/-- a product of factors prime to `p` is prime to `p` -/
theorem coprime_prod {p : Nat} : ∀ l : List Nat, (∀ i ∈ l, Nat.Coprime p i) → Nat.Coprime p l.prod
  | [], _ => by simp [List.prod, Nat.Coprime]
  | i :: l, h => by
    simp only [List.prod_cons]
    exact Nat.Coprime.mul_right (h i (by simp)) (coprime_prod l (fun j hj => h j (by simp [hj])))

/-- multiplying each factor by `x` mod `p` multiplies the product by `x^length` mod `p` -/
theorem prod_map_mul_mod (x p : Nat) : ∀ l : List Nat,
    (l.map (fun i => x * i % p)).prod % p = (x ^ l.length * l.prod) % p
  | [] => by simp
  | i :: l => by
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [Nat.mul_mod, prod_map_mul_mod x p l, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ]
    congr 1
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem prod_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : l₁.prod = l₂.prod := by
  unfold List.prod
  exact h.foldr_eq' (fun _ _ _ _ z => by simp only [Nat.mul_left_comm]) 1

/-- Fermat: `x^(p-1) ≡ 1 (mod p)` for `x` prime to `p` -/
theorem fermat {p x : Nat} (hp : IsPrime p) (hx : ¬ p ∣ x) : x ^ (p - 1) % p = 1 := by
  have hp2 := hp.1
  let L := List.range' 1 (p - 1)
  let L' := L.map (fun i => x * i % p)
  have memL : ∀ i, i ∈ L ↔ 1 ≤ i ∧ i < p := by
    intro i; simp only [L, List.mem_range'_1]; omega
  have hnd : L.Nodup := List.nodup_range'
  -- the images are distinct
  have hnd' : L'.Nodup := by
    simp only [L', List.Nodup, List.pairwise_map]
    have hlt : L.Pairwise (· < ·) := List.pairwise_lt_range'
    refine hlt.imp_of_mem ?_
    intro i j hi hj hij heq
    have hi' := (memL i).1 hi
    have hj' := (memL j).1 hj
    have h1 : (x * j - x * i) % p = 0 := Nat.sub_mod_eq_zero_of_mod_eq heq.symm
    rw [← Nat.mul_sub] at h1
    rcases hp.dvd_mul (Nat.dvd_of_mod_eq_zero h1) with h2 | h2
    · exact hx h2
    · exact not_dvd_of_pos_of_lt (by omega) (by omega) h2
  -- the images lie in `[1, p - 1]`
  have hsub : ∀ a ∈ L', a ∈ L := by
    intro a ha
    simp only [L', List.mem_map] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    have hi' := (memL i).1 hi
    refine (memL _).2 ⟨?_, Nat.mod_lt _ (by omega)⟩
    apply Nat.pos_of_ne_zero
    intro h0
    rcases hp.dvd_mul (Nat.dvd_of_mod_eq_zero h0) with h2 | h2
    · exact hx h2
    · exact not_dvd_of_pos_of_lt (by omega) hi'.2 h2
  -- so they fill it
  have hfill : ∀ a ∈ L, a ∈ L' := by
    have hperm : L'.Perm (L.filter (fun a => decide (a ∈ L'))) := by
      refine (List.perm_ext_iff_of_nodup hnd' (List.Pairwise.filter _ hnd)).2 ?_
      intro a
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => ⟨hsub a h, h⟩, fun h => h.2⟩
    have hlen : (L.filter (fun a => decide (a ∈ L'))).length = L.length := by
      rw [← hperm.length_eq]; simp [L']
    rw [← List.countP_eq_length_filter, List.countP_eq_length] at hlen
    intro a ha
    simpa using hlen a ha
  have hperm : L'.Perm L := (List.perm_ext_iff_of_nodup hnd' hnd).2 (fun a => ⟨hsub a, hfill a⟩)
  have hprod := prod_map_mul_mod x p L
  rw [prod_perm hperm] at hprod
  have hlen : L.length = p - 1 := by simp [L]
  rw [hlen] at hprod
  have hcop : Nat.Coprime p L.prod :=
    coprime_prod L (fun i hi => hp.coprime_of_not_dvd
      (not_dvd_of_pos_of_lt ((memL i).1 hi).1 ((memL i).1 hi).2))
  have hpos : 0 < x ^ (p - 1) := Nat.pow_pos (Nat.pos_of_ne_zero (fun h => hx (h ▸ Nat.dvd_zero p)))
  have h3 : (x ^ (p - 1) * L.prod - L.prod) % p = 0 := Nat.sub_mod_eq_zero_of_mod_eq hprod.symm
  have h4 : x ^ (p - 1) * L.prod - L.prod = (x ^ (p - 1) - 1) * L.prod := by
    rw [Nat.sub_one_mul]
  rw [h4] at h3
  have h5 : p ∣ x ^ (p - 1) - 1 := hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h3)
  obtain ⟨c, hc⟩ := h5
  rw [show x ^ (p - 1) = 1 + p * c by omega, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

/-! ## Sums over the units mod `n` -/

/-- `e` is a unit mod `n` -/
def unit (n e : Nat) : Bool := Nat.gcd e n == 1

/-- `φ(n)`, the number of units in `[0, n)` -/
def phi (n : Nat) : Nat := (List.range n).countP (unit n)

/-- `Σ g(e)` over the units `e` in `[0, n)` -/
def usum (n : Nat) (g : Nat → Nat) : Nat := ((List.range n).map (fun e => if unit n e then g e else 0)).sum

theorem unit_iff {n e : Nat} : unit n e = true ↔ Nat.Coprime e n := by
  simp [unit, Nat.Coprime]

theorem sum_ite_const (P : Nat → Bool) (c : Nat) : ∀ l : List Nat,
    (l.map (fun e => if P e then c else 0)).sum = c * l.countP P
  | [] => by simp
  | e :: l => by
    simp only [List.map_cons, List.sum_cons, List.countP_cons, sum_ite_const P c l]
    cases P e <;> simp [Nat.mul_add, Nat.add_comm]

theorem usum_const (n c : Nat) : usum n (fun _ => c) = c * phi n := sum_ite_const _ c _

theorem sum_ite_add (P : Nat → Bool) (g h : Nat → Nat) : ∀ l : List Nat,
    (l.map (fun e => if P e then g e + h e else 0)).sum =
      (l.map (fun e => if P e then g e else 0)).sum + (l.map (fun e => if P e then h e else 0)).sum
  | [] => by simp
  | e :: l => by
    simp only [List.map_cons, List.sum_cons, sum_ite_add P g h l]
    cases P e <;> simp <;> omega

theorem usum_add (n : Nat) (g h : Nat → Nat) : usum n (fun e => g e + h e) = usum n g + usum n h :=
  sum_ite_add _ g h _

theorem sum_ite_mul (P : Nat → Bool) (c : Nat) (g : Nat → Nat) : ∀ l : List Nat,
    (l.map (fun e => if P e then c * g e else 0)).sum = c * (l.map (fun e => if P e then g e else 0)).sum
  | [] => by simp
  | e :: l => by
    simp only [List.map_cons, List.sum_cons, sum_ite_mul P c g l]
    cases P e <;> simp [Nat.mul_add]

theorem usum_mul (n c : Nat) (g : Nat → Nat) : usum n (fun e => c * g e) = c * usum n g :=
  sum_ite_mul _ c g _

theorem usum_congr {n : Nat} {g h : Nat → Nat} (H : ∀ e, e < n → unit n e = true → g e = h e) :
    usum n g = usum n h := by
  unfold usum
  congr 1
  apply List.map_congr_left
  intro e he
  have he' : e < n := List.mem_range.1 he
  by_cases hu : unit n e = true
  · simp [hu, H e he' hu]
  · simp [hu]

theorem unit_self {n : Nat} (hn : 2 ≤ n) : unit n n = false := by
  simp [unit, Nat.gcd_self]; omega

theorem unit_reflect {n e : Nat} (he : e ≤ n) : unit n (n - e) = unit n e := by
  simp [unit, Nat.gcd_self_sub_left he]

/-- the reflection `e ↦ n - e` permutes the units, so it leaves sums over them unchanged -/
theorem usum_reflect {n : Nat} (hn : 2 ≤ n) (g : Nat → Nat) : usum n (fun e => g (n - e)) = usum n g := by
  let H : Nat → Nat := fun e => if unit n e then g e else 0
  have hH : H n = 0 := by simp [H, unit_self hn]
  have ext : ∀ G : Nat → Nat, G n = 0 → ((List.range n).map G).sum = ((List.range (n + 1)).map G).sum := by
    intro G hG
    rw [List.range_succ, List.map_append, List.sum_append_nat]; simp [hG]
  have hrev : (List.range (n + 1)).reverse = (List.range (n + 1)).map (fun x => n - x) := by
    have := @List.reverse_range' 0 (n + 1)
    rw [← List.range_eq_range'] at this
    simpa using this
  have h1 : usum n g = ((List.range (n + 1)).map H).sum := ext H hH
  have h2 : ((List.range (n + 1)).map H).sum = ((List.range (n + 1)).map (fun x => H (n - x))).sum := by
    rw [← List.sum_reverse, ← List.map_reverse, hrev, List.map_map]; rfl
  have h3 : ((List.range (n + 1)).map (fun x => H (n - x))).sum =
      ((List.range (n + 1)).map (fun e => if unit n e then g (n - e) else 0)).sum := by
    congr 1
    apply List.map_congr_left
    intro x hx
    have hx' : x ≤ n := Nat.lt_succ_iff.1 (List.mem_range.1 hx)
    simp only [H]; rw [unit_reflect hx']
  rw [h1, h2, h3]
  have h4 := ext (fun e => if unit n e then g (n - e) else 0) (by simp only [unit_self hn]; rfl)
  exact h4

/-- twice the sum of the units mod `n` is `n φ(n)` -/
theorem usum_id {n : Nat} (hn : 2 ≤ n) : 2 * usum n (fun e => e) = n * phi n := by
  have h1 : usum n (fun e => e + (n - e)) = n * phi n := by
    rw [← usum_const]
    apply usum_congr
    intro e he _; omega
  rw [usum_add, usum_reflect hn (fun e => e)] at h1
  omega

/-! ## `4 ∣ φ(n)` where `8 ∣ n` -/

theorem coprime_two_iff (x : Nat) : Nat.Coprime x 2 ↔ x % 2 = 1 := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm, Nat.gcd_rec]
  have : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> decide

theorem coprime_four_iff (x : Nat) : Nat.Coprime x 4 ↔ x % 2 = 1 := by
  rw [show (4 : Nat) = 2 * 2 from rfl, Nat.coprime_mul_iff_right, coprime_two_iff]; simp

/-- shifting by `n/4` keeps the units mod `n`, where `8 ∣ n` -/
theorem unit_shift {n : Nat} (h8 : 8 ∣ n) (e : Nat) : unit n (e + n / 4) = unit n e := by
  obtain ⟨c, rfl⟩ := h8
  have hq : 8 * c / 4 = 2 * c := by omega
  have h4 : 8 * c = 4 * (2 * c) := by omega
  rw [hq, h4]
  generalize hm : 2 * c = m
  have hm2 : m % 2 = 0 := by omega
  have key : Nat.Coprime (e + m) (4 * m) ↔ Nat.Coprime e (4 * m) := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, coprime_four_iff, coprime_four_iff]
    unfold Nat.Coprime
    rw [Nat.gcd_add_self_left]
    constructor <;> intro h <;> exact ⟨by omega, h.2⟩
  cases hu : unit (4 * m) e
  · cases hv : unit (4 * m) (e + m)
    · rfl
    · exact absurd (unit_iff.2 (key.1 (unit_iff.1 hv))) (by simp [hu])
  · exact unit_iff.2 (key.2 (unit_iff.1 hu))

theorem countP_shift (P : Nat → Bool) (h k : Nat) (hP : ∀ e, P (e + h) = P e) :
    ((List.range h).map (fun x => k * h + x)).countP P = (List.range h).countP P := by
  rw [List.countP_map]
  congr 1
  funext x
  simp only [Function.comp]
  induction k with
  | zero => simp
  | succ k ih => rw [show (k + 1) * h + x = (k * h + x) + h by rw [Nat.succ_mul]; omega, hP, ih]

/-- `4 ∣ φ(n)` where `8 ∣ n`: the shift by `n/4` splits the units into four blocks of equal size -/
theorem four_dvd_phi {n : Nat} (h8 : 8 ∣ n) : 4 ∣ phi n := by
  have hP := unit_shift h8
  let h := n / 4
  have hn : n = h + h + h + h := by obtain ⟨c, rfl⟩ := h8; omega
  have hc : phi n = 4 * (List.range h).countP (unit n) := by
    unfold phi
    rw [hn, List.range_add, List.range_add, List.range_add]
    simp only [List.countP_append]
    rw [← hn]
    have e1 := countP_shift (unit n) h 1 hP
    have e2 := countP_shift (unit n) h 2 hP
    have e3 := countP_shift (unit n) h 3 hP
    simp only [Nat.one_mul] at e1
    rw [show h + h = 2 * h by omega, show 2 * h + h = 3 * h by omega, e1, e2, e3]
    omega
  exact ⟨_, hc⟩

end ThetaLaws.Weights
