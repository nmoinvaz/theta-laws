/-!
# Proposition T: the root number as a product of local phases

`proofs/root-numbers.md`, Proposition T. For `φ((β)) = χ(β) (β/𝔫) β^{2j+1}` with `𝔫 = 𝔭₁⋯𝔭_k`,

`W_j (π̄_𝔫/|π_𝔫|)^{2j+1} = i^{2j+1} (-1/𝔫) χ(π_𝔫) Π_{v ∈ S} e_v(Φ_v)/e_v(η_v ω_{1/2})`.

The proof is an identity among local phases once Tate's local constants are evaluated. Those evaluations, and
`ε(η, 1/2) = 1`, are the hypotheses of `propT`, each named after its source. The values live in a commutative ring
`R`, standing for `ℂ`; the primes of `𝔫` are indexed by `i < k`.

References: [Tate], J. Tate, Number theoretic background, Proc. Sympos. Pure Math. 33 (1979), part 2, 3–26,
<https://ncatlab.org/nlab/files/TateNumberTheory.pdf>. [Neukirch], J. Neukirch, Algebraic Number Theory,
Springer 1999.
-/

namespace ThetaLaws.Congruences.PropT

open Lean.Grind

variable {R : Type} [CommRing R]

/-- `Π_{i < k} f i` -/
def prod (k : Nat) (f : Nat → R) : R := ((List.range k).map f).foldr (· * ·) 1

theorem prod_zero (f : Nat → R) : prod 0 f = 1 := rfl

theorem prod_succ (k : Nat) (f : Nat → R) : prod (k + 1) f = prod k f * f k := by
  unfold prod
  rw [List.range_succ, List.map_append, List.foldr_append]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  generalize f k = a
  induction ((List.range k).map f) with
  | nil => simp only [List.foldr_nil]; grind
  | cons x xs ih => simp only [List.foldr_cons]; rw [ih]; grind

theorem prod_mul (k : Nat) (f g : Nat → R) : prod k (fun i => f i * g i) = prod k f * prod k g := by
  induction k with
  | zero => simp only [prod_zero]; grind
  | succ k ih => rw [prod_succ, prod_succ, prod_succ, ih]; grind

theorem prod_one (k : Nat) : prod k (fun _ => (1 : R)) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prod_succ, ih]; grind

theorem prod_pow (k n : Nat) (f : Nat → R) : prod k (fun i => f i ^ n) = prod k f ^ n := by
  induction k with
  | zero => simp only [prod_zero]; exact (Semiring.one_pow n).symm
  | succ k ih => rw [prod_succ, prod_succ, ih, CommSemiring.mul_pow]

theorem prod_congr {k : Nat} {f g : Nat → R} (h : ∀ i, i < k → f i = g i) : prod k f = prod k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prod_succ, prod_succ, ih (fun i hi => h i (by omega)), h k (by omega)]

/-- Fubini for finite products -/
theorem prod_swap (k m : Nat) (f : Nat → Nat → R) :
    prod k (fun i => prod m (fun l => f i l)) = prod m (fun l => prod k (fun i => f i l)) := by
  induction k with
  | zero => simp only [prod_zero]; exact (prod_one m).symm
  | succ k ih =>
    rw [prod_succ, ih]
    rw [← prod_mul]
    apply prod_congr
    intro l _
    rw [prod_succ]

/-- `Π_i Π_{l ≠ i} s_{il} s_{li} = 1` when every `s_{il}² = 1`: each symbol `(πᵢ/𝔭_l)` appears twice. -/
theorem pairs_cancel (k : Nat) (s : Nat → Nat → R) (hs : ∀ i l, s i l * s i l = 1) :
    prod k (fun i => prod k (fun l => if l = i then 1 else s i l))
      * prod k (fun i => prod k (fun l => if l = i then 1 else s l i)) = 1 := by
  have hswap : prod k (fun i => prod k (fun l => if l = i then 1 else s l i))
      = prod k (fun i => prod k (fun l => if l = i then 1 else s i l)) := by
    rw [prod_swap]
    apply prod_congr
    intro i _
    apply prod_congr
    intro l _
    by_cases h : l = i
    · subst h; rfl
    · simp only [Ne.symm h, h, ↓reduceIte]
  rw [hswap, ← prod_mul]
  rw [prod_congr (g := fun _ => (1 : R)) (fun i _ => by
    rw [← prod_mul]
    rw [prod_congr (g := fun _ => (1 : R)) (fun l _ => by
      by_cases h : l = i
      · simp only [h, ↓reduceIte]; grind
      · simp only [h, ↓reduceIte]; exact hs i l)]
    exact prod_one k)]
  exact prod_one k

/-- **Proposition T.** `n = 2j + 1`. For the primes `𝔭ᵢ`, `i < k`, of `𝔫`: `p i = πᵢ/|πᵢ|` and `q i = π̄ᵢ/|πᵢ|`,
`c i = χ(πᵢ)`, `m i = (-1/𝔭ᵢ)`, `s i l = (πᵢ/𝔭_l)`; `eΦ i` and `eη i` are the phases of `ε(Φ_{𝔭ᵢ})` and of
`ε(η_{𝔭ᵢ} ω_{1/2})`, `Φu i = Φ^u_{𝔭ᵢ}(πᵢ)` and `ηπ i = η_{𝔭ᵢ}(πᵢ)`; `eSΦ` and `eSη` are the products over `S` of
`e_v(Φ_v)` and `e_v(η_v ω_{1/2})`; `I` is `i`. Then

`W (Π q)^n eSη = I^n (Π m) (Π c) eSΦ`,

which is Proposition T multiplied by `eSη`, with `Π q = π̄_𝔫/|π_𝔫|`, `Π m = (-1/𝔫)` and `Π c = χ(π_𝔫)`.

The hypotheses are the steps of the page's proof:

* `tate_3_5_4`: `W` is the product of the local phases, by [Tate (3.5.2), (3.5.4)] and Lemma R, with phase 1 at
  the unramified places outside `S` [Tate (3.2.6.1)] and `i^{2j+1}` at `∞` [Tate (3.2.5)];
* `tate_3_2_6_3`: at `𝔭ᵢ`, `e(Φ) = μᵢ(πᵢ) e(η ω_{1/2})` with `μᵢ = Φ^u η` unramified [Tate (3.2.6.3)];
* `hecke_triviality`: `Φ^u` is trivial on `πᵢ ∈ K^*`, with reciprocity [Neukirch VI (8.1)] for the symbols;
* `neukirch_tame`: the tame formula [Neukirch V (3.4)] for `η_{𝔭ᵢ}(πᵢ) = (πᵢ, π_𝔫)_{𝔭ᵢ}`;
* `tate_eps_eta`: `ε(η, 1/2) = 1`, from `Λ_L = Λ_K Λ(η)` for `L = K(√π_𝔫)` and positivity [Tate (3.1.2),
  (3.2.5), (3.2.6.1), (3.5.4)];
* `sym_sq`, `phase_conj`: the symbols are `±1`, and `π/|π|` times `π̄/|π|` is 1.

Weaker than the page: the local constants are given as elements of `R`, not computed from `Φ`, and the identity
is stated times `eSη` rather than divided by it. -/
theorem propT (k n : Nat) (W I eSΦ eSη : R) (p q c m eΦ eη Φu ηπ : Nat → R) (s : Nat → Nat → R)
    (tate_3_5_4 : W = I ^ n * prod k eΦ * eSΦ)
    (tate_3_2_6_3 : ∀ i, i < k → eΦ i = Φu i * ηπ i * eη i)
    (hecke_triviality : ∀ i, i < k → Φu i = p i ^ n * c i * prod k (fun l => if l = i then 1 else s i l))
    (neukirch_tame : ∀ i, i < k → ηπ i = m i * prod k (fun l => if l = i then 1 else s l i))
    (tate_eps_eta : prod k eη * eSη = 1)
    (sym_sq : ∀ i l, s i l * s i l = 1)
    (phase_conj : ∀ i, p i * q i = 1) :
    W * prod k q ^ n * eSη = I ^ n * prod k m * prod k c * eSΦ := by
  let A := fun i => prod k (fun l => if l = i then 1 else s i l)
  let B := fun i => prod k (fun l => if l = i then 1 else s l i)
  have e1 : prod k eΦ = prod k (fun i => (p i ^ n * c i * m i) * ((A i * B i) * eη i)) := by
    apply prod_congr
    intro i hi
    rw [tate_3_2_6_3 i hi, hecke_triviality i hi, neukirch_tame i hi]
    grind
  have e2 := prod_mul k (fun i => p i ^ n * c i * m i) (fun i => (A i * B i) * eη i)
  have e3 := prod_mul k (fun i => A i * B i) eη
  have e4 := prod_mul k A B
  have e5 : prod k (fun i => p i ^ n * c i * m i) = prod k p ^ n * prod k c * prod k m := by
    rw [prod_mul k (fun i => p i ^ n * c i) m, prod_mul k (fun i => p i ^ n) c, prod_pow]
  have h3 : prod k p ^ n * prod k q ^ n = 1 := by
    rw [← prod_pow, ← prod_pow, ← prod_mul]
    rw [prod_congr (g := fun _ => (1 : R)) (fun i _ => by
      rw [← CommSemiring.mul_pow, phase_conj, Semiring.one_pow])]
    exact prod_one k
  have h4 : prod k A * prod k B = 1 := pairs_cancel k s sym_sq
  rw [e1, e2, e3, e4, e5, h4] at tate_3_5_4
  rw [tate_3_5_4]
  grind

end ThetaLaws.Congruences.PropT
