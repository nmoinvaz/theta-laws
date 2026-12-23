import ThetaLaws.Congruent.Legendre

/-!
# The converse of Euler's criterion

For an odd prime `q` and `a^((q-1)/2) ≡ 1 (mod q)`, `a` is a square mod `q`. The proof follows
`docs/lean.md` (Classical inputs): the `(q-1)/2` numbers `1², …, m²` with `m = (q-1)/2` are incongruent
roots of `X^m - 1`, and Lagrange's bound says that a polynomial with a unit leading coefficient has fewer
roots mod a prime than its degree plus one, so a further root is one of them.

Polynomials are lists of integer coefficients, constant term first. `pev` is Horner's rule and `pquo`
divides by `X - r`.

* `pev_pquo`: `f(x) = f(r) + (x - r) · (f / (X - r))(x)`.
* `lagrange`: pairwise incongruent roots mod `q` of a list `f` of length at most their number force every
  coefficient of `f` to be `0 (mod q)`.
* `exists_sq_of_euler`: `a^((q-1)/2) ≡ 1 (mod q)` gives `x` with `x² ≡ a`.
* `euler_one_sq`: the same for naturals, `a^((q-1)/2) % q = 1 → ∃ x, x * x % q = a % q`, the form of the
  `euler` symbol of `ThetaLaws.Ternary.Inert256`.
* `leg_one_iff_sq`: `(a/q) = 1` exactly when `a` is a nonzero square mod `q`.

See `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruent

open ThetaLaws.Congruences

/-- Horner evaluation of a coefficient list, constant term first -/
def pev : List Int → Int → Int
  | [], _ => 0
  | c :: g, x => c + x * pev g x

/-- the quotient of a coefficient list by `X - r` -/
def pquo (r : Int) : List Int → List Int
  | [] => []
  | _ :: g => match g with
    | [] => []
    | _ :: _ => pev g r :: pquo r g

theorem pquo_length (r : Int) : ∀ f : List Int, (pquo r f).length = f.length - 1
  | [] => rfl
  | _ :: [] => rfl
  | _ :: d :: g => by
    have := pquo_length r (d :: g)
    simp only [pquo, List.length_cons] at this ⊢
    omega

theorem pev_pquo (r x : Int) : ∀ f : List Int, pev f x = pev f r + (x - r) * pev (pquo r f) x
  | [] => by simp [pev, pquo]
  | _ :: [] => by simp [pev, pquo]
  | c :: d :: g => by
    have ih := pev_pquo r x (d :: g)
    simp only [pquo, pev] at ih ⊢
    rw [ih]
    grind

/-- every coefficient is divisible by `q` -/
def Zq (q : Nat) (f : List Int) : Prop := ∀ c ∈ f, (q : Int) ∣ c

theorem zq_of_pquo {q : Nat} (r : Int) :
    ∀ f : List Int, Zq q (pquo r f) → (q : Int) ∣ pev f r → Zq q f
  | [], _, _ => fun c hc => absurd hc (by simp)
  | c :: [], _, h => by
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    simpa [pev] using h
  | c :: d :: g, hz, h => by
    have hz' : (q : Int) ∣ pev (d :: g) r ∧ Zq q (pquo r (d :: g)) := by
      refine ⟨hz _ (by simp [pquo]), fun e he => hz e ?_⟩
      simp only [pquo]
      exact List.mem_cons_of_mem _ he
    have ih := zq_of_pquo r (d :: g) hz'.2 hz'.1
    have hc : (q : Int) ∣ c := by
      have e : c = (c + r * pev (d :: g) r) - r * pev (d :: g) r := by grind
      rw [e]
      exact Int.dvd_sub h (Int.dvd_mul_of_dvd_right hz'.1)
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact hc
    · exact ih e he

/-- Lagrange's bound: a list of length at most the number of pairwise incongruent roots is 0 mod `q` -/
theorem lagrange {q : Nat} (hq : IsPrime q) :
    ∀ (rs f : List Int), rs.Pairwise (fun a b => ¬ (q : Int) ∣ a - b) →
      (∀ r ∈ rs, (q : Int) ∣ pev f r) → f.length ≤ rs.length → Zq q f
  | [], f, _, _, hl => by
    cases f with
    | nil => exact fun c hc => absurd hc (by simp)
    | cons c g => simp at hl
  | r :: rs, f, hp, hr, hl => by
    rw [List.pairwise_cons] at hp
    have hroot : ∀ s ∈ rs, (q : Int) ∣ pev (pquo r f) s := by
      intro s hs
      have h1 := pev_pquo r s f
      have h2 : (q : Int) ∣ (s - r) * pev (pquo r f) s := by
        have e : (s - r) * pev (pquo r f) s = pev f s - pev f r := by grind
        rw [e]
        exact Int.dvd_sub (hr s (List.mem_cons_of_mem _ hs)) (hr r (List.mem_cons_self))
      rcases hq.int_dvd_mul h2 with h3 | h3
      · exfalso
        apply hp.1 s hs
        have : r - s = -(s - r) := by grind
        rw [this]
        exact (Int.dvd_neg).2 h3
      · exact h3
    have hz := lagrange hq rs (pquo r f) hp.2 hroot (by
      rw [pquo_length]
      simp only [List.length_cons] at hl
      omega)
    exact zq_of_pquo r f hz (hr r List.mem_cons_self)

theorem pev_rep (k : Nat) (x : Int) : pev (List.replicate k 0 ++ [1]) x = x ^ k := by
  induction k with
  | zero => simp [pev]
  | succ k ih => simp only [List.replicate_succ, List.cons_append, pev, ih]; grind

/-- `X^m - 1` for `m ≥ 1` -/
def xm1 (m : Nat) : List Int := -1 :: (List.replicate (m - 1) 0 ++ [1])

theorem pev_xm1 {m : Nat} (hm : 1 ≤ m) (x : Int) : pev (xm1 m) x = x ^ m - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [xm1, pev, Nat.add_sub_cancel, pev_rep]
  grind

theorem xm1_length (m : Nat) : (xm1 m).length = m - 1 + 2 := by
  simp [xm1]

theorem not_zq_xm1 {q : Nat} (hq : IsPrime q) (m : Nat) : ¬ Zq q (xm1 m) := by
  intro h
  have := h 1 (by simp [xm1])
  have h2 := Int.le_of_dvd (by omega) this
  have := hq.two_le
  omega

theorem squares_incongruent {q i j : Nat} (hq : IsPrime q) (hodd : q % 2 = 1) (hij : i < j)
    (hj : j < (q - 1) / 2) : ¬ (q : Int) ∣ ((i : Int) + 1) ^ 2 - ((j : Int) + 1) ^ 2 := by
  intro h
  have e : ((i : Int) + 1) ^ 2 - ((j : Int) + 1) ^ 2 = ((i : Int) - j) * ((i : Int) + j + 2) := by grind
  rw [e] at h
  have hq3 := hq.two_le
  rcases hq.int_dvd_mul h with h | h
  · have := Int.le_of_dvd (by omega) ((Int.dvd_neg).2 h)
    omega
  · have := Int.le_of_dvd (by omega) h
    omega

/-- **the converse of Euler's criterion** -/
theorem exists_sq_of_euler {q : Nat} (hq : IsPrime q) (hodd : q % 2 = 1) {a : Int}
    (h : (q : Int) ∣ a ^ ((q - 1) / 2) - 1) : ∃ x : Int, (q : Int) ∣ x * x - a := by
  apply Classical.byContradiction
  intro hno
  have hq3 := three_le hq hodd
  have hm : 1 ≤ (q - 1) / 2 := by omega
  have hsq : ∀ i : Nat, i < (q - 1) / 2 → (q : Int) ∣ (((i : Int) + 1) ^ 2) ^ ((q - 1) / 2) - 1 := by
    intro i hi
    have hnd : ¬ (q : Int) ∣ (i : Int) + 1 := by
      intro hd
      have := Int.le_of_dvd (by omega) hd
      omega
    have := fermat_int_unit hq hnd
    rwa [← Int.pow_mul, show 2 * ((q - 1) / 2) = q - 1 by omega]
  let rs : List Int := a :: (List.range ((q - 1) / 2)).map (fun i : Nat => ((i : Int) + 1) ^ 2)
  have hp : rs.Pairwise (fun a b => ¬ (q : Int) ∣ a - b) := by
    rw [List.pairwise_cons, List.pairwise_map]
    refine ⟨?_, ?_⟩
    · intro s hs hd
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hs
      apply hno
      refine ⟨(i : Int) + 1, ?_⟩
      have : ((i : Int) + 1) * ((i : Int) + 1) - a = -(a - ((i : Int) + 1) ^ 2) := by grind
      rw [this]
      exact (Int.dvd_neg).2 hd
    · exact List.pairwise_lt_range.imp_of_mem (fun {i j} hi hj hlt => by
        rw [List.mem_range] at hj
        exact squares_incongruent hq hodd hlt hj)
  have hr : ∀ r ∈ rs, (q : Int) ∣ pev (xm1 ((q - 1) / 2)) r := by
    intro r hr
    rw [pev_xm1 hm]
    rcases List.mem_cons.1 hr with rfl | hr
    · exact h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      exact hsq i (List.mem_range.1 hi)
  exact not_zq_xm1 hq _ (lagrange hq rs _ hp hr (by
    rw [xm1_length]
    simp only [rs, List.length_cons, List.length_map, List.length_range]
    omega))

/-- the converse of Euler's criterion for naturals, in the form of the `euler` symbol -/
theorem euler_one_sq {q a : Nat} (hq : IsPrime q) (hodd : q % 2 = 1)
    (h : a ^ ((q - 1) / 2) % q = 1) : ∃ x : Nat, x * x % q = a % q := by
  have hq3 := three_le hq hodd
  have hd : (q : Int) ∣ (a : Int) ^ ((q - 1) / 2) - 1 := by
    have := Nat.div_add_mod (a ^ ((q - 1) / 2)) q
    rw [h] at this
    exact ⟨((a ^ ((q - 1) / 2) / q : Nat) : Int), by
      have : ((q * (a ^ ((q - 1) / 2) / q) + 1 : Nat) : Int) = ((a ^ ((q - 1) / 2) : Nat) : Int) := by
        rw [this]
      push_cast at this
      grind⟩
  obtain ⟨x, hx⟩ := exists_sq_of_euler hq hodd hd
  refine ⟨x.natAbs, ?_⟩
  have e : ((x.natAbs * x.natAbs : Nat) : Int) = x * x := by
    push_cast
    exact Int.natAbs_mul_self' x
  have h2 : ((x.natAbs * x.natAbs : Nat) : Int) % q = (a : Int) % q :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (by rw [e]; exact hx))
  exact_mod_cast h2

/-- `(a/q) = 1` exactly when `a` is a square mod `q` that `q` does not divide -/
theorem leg_one_iff_sq {q : Nat} (hq : IsPrime q) (hodd : q % 2 = 1) (a : Int) :
    leg a q = 1 ↔ (¬ (q : Int) ∣ a) ∧ ∃ x : Int, (q : Int) ∣ x * x - a := by
  have hq3 := three_le hq hodd
  constructor
  · intro h
    have h0 : ¬ (q : Int) ∣ a := by
      intro hd
      have := (leg_zero_iff a q).2 (Int.emod_eq_zero_of_dvd hd)
      omega
    refine ⟨h0, exists_sq_of_euler hq hodd ?_⟩
    have := leg_euler hq hodd a
    rwa [h] at this
  · rintro ⟨h0, x, hx⟩
    have hnd : ¬ (q : Int) ∣ x := by
      intro hd
      apply h0
      have : a = x * x - (x * x - a) := by grind
      rw [this]
      exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hd) hx
    have hf := fermat_int_unit hq hnd
    apply leg_unique hq hodd (Or.inr (Or.inl rfl))
    have h1 := Int.dvd_trans hx (pow_sub_pow_dvd (x * x) a ((q - 1) / 2))
    have h2 : (q : Int) ∣ (x * x) ^ ((q - 1) / 2) - 1 := by
      have := hf
      rwa [show q - 1 = 2 * ((q - 1) / 2) by omega, Int.pow_mul, show x ^ 2 = x * x by grind] at this
    have e : a ^ ((q - 1) / 2) - 1 = ((x * x) ^ ((q - 1) / 2) - 1) - ((x * x) ^ ((q - 1) / 2) - a ^ ((q - 1) / 2)) := by
      grind
    rw [e]
    exact Int.dvd_sub h2 h1

end ThetaLaws.Congruent
#print axioms ThetaLaws.Congruent.pquo_length
#print axioms ThetaLaws.Congruent.pev_pquo
#print axioms ThetaLaws.Congruent.zq_of_pquo
#print axioms ThetaLaws.Congruent.lagrange
#print axioms ThetaLaws.Congruent.pev_rep
#print axioms ThetaLaws.Congruent.pev_xm1
#print axioms ThetaLaws.Congruent.xm1_length
#print axioms ThetaLaws.Congruent.not_zq_xm1
#print axioms ThetaLaws.Congruent.squares_incongruent
#print axioms ThetaLaws.Congruent.exists_sq_of_euler
#print axioms ThetaLaws.Congruent.euler_one_sq
#print axioms ThetaLaws.Congruent.leg_one_iff_sq
