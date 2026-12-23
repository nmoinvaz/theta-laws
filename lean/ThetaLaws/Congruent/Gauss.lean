import ThetaLaws.Congruent.Legendre
import ThetaLaws.Congruent.ListSum

/-!
# Gauss's lemma and the parity of Eisenstein's sum

Let `p` be an odd prime, `h = (p-1)/2`, and `a` a natural number prime to `p`. For `x ∈ [1, h]` write
`a x = p ⌊a x/p⌋ + r` and put `s = r` if `r ≤ h`, `s = p - r` otherwise. Then `x ↦ s` permutes `[1, h]`
(`gS_perm`). Comparing the products and the sums over `[1, h]` of `a x` and of `s` gives

* `leg_gauss`, **Gauss's lemma**: `(a/p) = (-1)^μ`, where `μ = gMu a p` is the number of `x ∈ [1, h]` with
  `a x mod p > h`;
* `leg_eisenstein`: for odd `a`, `(a/p) = (-1)^E` with `E = ∑_{x=1}^{h} ⌊a x/p⌋`.

The proof of the permutation is that of Fermat's little theorem in `ThetaLaws.Congruences.Prime`: the map is
injective on a finite set that it sends into itself. Eisenstein's lattice count is in
`ThetaLaws.Congruent.Lattice`. See the section `The Jacobi symbol` of `docs/lean.md`.
-/

namespace ThetaLaws.Congruent

open ThetaLaws.Congruences

/-- the product of a list of integers -/
def prodI : List Int → Int
  | [] => 1
  | x :: l => x * prodI l

theorem prodI_perm {l₁ l₂ : List Int} (h : l₁.Perm l₂) : prodI l₁ = prodI l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [prodI, ih]
  | swap x y l => simp only [prodI]; grind
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem prodI_not_dvd {p : Nat} (hp : IsPrime p) :
    ∀ l : List Int, (∀ x ∈ l, ¬ (p : Int) ∣ x) → ¬ (p : Int) ∣ prodI l
  | [], _ => fun h => by
    have := Int.le_of_dvd (by decide) (show (p : Int) ∣ 1 from h)
    have := hp.two_le
    omega
  | x :: l, h => fun hd => by
    rcases hp.int_dvd_mul hd with h1 | h1
    · exact h x (List.mem_cons_self ..) h1
    · exact prodI_not_dvd hp l (fun y hy => h y (List.mem_cons_of_mem _ hy)) h1

theorem prodI_map_mul (c : Int) (g : Nat → Int) :
    ∀ l : List Nat, prodI (l.map (fun x => c * g x)) = c ^ l.length * prodI (l.map g)
  | [] => by simp [prodI]
  | x :: l => by
    simp only [List.map_cons, prodI, List.length_cons, prodI_map_mul c g l, Int.pow_succ]; grind

theorem perm_of_inj {L : List Nat} (hnd : L.Nodup) {f : Nat → Nat} (hmap : ∀ x ∈ L, f x ∈ L)
    (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) : (L.map f).Perm L := by
  have nodupM : (L.map f).Nodup := by
    simp only [List.Nodup, List.pairwise_map]
    exact hnd.imp_of_mem (fun hx hy hne he => hne (hinj _ hx _ hy he))
  have subM : ∀ y ∈ L.map f, y ∈ L := by
    intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hmap x hx
  have supM : ∀ y ∈ L, y ∈ L.map f := by
    intro y hy
    false_or_by_contra
    rename_i hn
    have hsub : L.map f ⊆ L.erase y := fun z hz =>
      (List.mem_erase_of_ne (fun h => hn (by rw [← h]; exact hz))).2 (subM z hz)
    have h1 := nodupM.length_le_of_subset hsub
    rw [List.length_erase_of_mem hy] at h1
    have h2 : (L.map f).length = L.length := List.length_map ..
    have h3 := List.length_pos_of_mem hy
    omega
  exact (List.perm_ext_iff_of_nodup nodupM hnd).2 (fun y => ⟨subM y, supM y⟩)

/-- `1` if the residue of `n` mod `p` exceeds `(p-1)/2`, else `0` -/
def gUp (p n : Nat) : Nat := if (p - 1) / 2 < n % p then 1 else 0

/-- the residue of `n` mod `p`, or `p` minus it if that is smaller -/
def gS (p n : Nat) : Nat := if (p - 1) / 2 < n % p then p - n % p else n % p

/-- the number of `x ∈ [1, (p-1)/2]` with `a x mod p > (p-1)/2` -/
def gMu (a p : Nat) : Nat := lsum ((List.range' 1 ((p - 1) / 2)).map (fun x => gUp p (a * x)))

theorem g_resid_ne {p a x : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (ha : ¬ p ∣ a) (hx1 : 1 ≤ x)
    (hx2 : x ≤ (p - 1) / 2) : a * x % p ≠ 0 := by
  have := hp.two_le
  intro h0
  rcases hp.dvd_mul (Nat.dvd_of_mod_eq_zero h0) with h | h
  · exact ha h
  · have := Nat.le_of_dvd (by omega) h; omega

theorem gS_mem {p a x : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (ha : ¬ p ∣ a) (hx1 : 1 ≤ x)
    (hx2 : x ≤ (p - 1) / 2) : 1 ≤ gS p (a * x) ∧ gS p (a * x) ≤ (p - 1) / 2 := by
  have h0 := g_resid_ne hp hodd ha hx1 hx2
  have hl : a * x % p < p := Nat.mod_lt _ (by have := hp.two_le; omega)
  unfold gS; split <;> omega

theorem g_same {p a x y : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (ha : ¬ p ∣ a) (hx1 : 1 ≤ x)
    (hx2 : x ≤ (p - 1) / 2) (hy1 : 1 ≤ y) (hy2 : y ≤ (p - 1) / 2) (h : a * x % p = a * y % p) : x = y := by
  have key : ∀ x y, 1 ≤ x → x ≤ y → y ≤ (p - 1) / 2 → a * x % p = a * y % p → x = y := by
    intro x y hx hxy hy hf
    have h1 : (a * y - a * x) % p = 0 := Nat.sub_mod_eq_zero_of_mod_eq hf.symm
    rw [← Nat.mul_sub] at h1
    rcases hp.dvd_mul (Nat.dvd_of_mod_eq_zero h1) with h | h
    · exact absurd h ha
    · have := Nat.eq_zero_of_dvd_of_lt h (by omega)
      omega
  rcases Nat.le_total x y with h' | h'
  · exact key x y hx1 h' hy2 h
  · exact (key y x hy1 h' hx2 h.symm).symm

theorem g_opp {p a x y : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (ha : ¬ p ∣ a) (hx1 : 1 ≤ x)
    (hx2 : x ≤ (p - 1) / 2) (hy1 : 1 ≤ y) (hy2 : y ≤ (p - 1) / 2) (h : a * x % p + a * y % p = p) : False := by
  have := hp.two_le
  have h0 : a * (x + y) % p = 0 := by rw [Nat.mul_add, Nat.add_mod, h, Nat.mod_self]
  rcases hp.dvd_mul (Nat.dvd_of_mod_eq_zero h0) with h | h
  · exact ha h
  · have := Nat.le_of_dvd (by omega) h; omega

theorem gS_inj {p a x y : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (ha : ¬ p ∣ a) (hx1 : 1 ≤ x)
    (hx2 : x ≤ (p - 1) / 2) (hy1 : 1 ≤ y) (hy2 : y ≤ (p - 1) / 2) (h : gS p (a * x) = gS p (a * y)) :
    x = y := by
  have h0x := g_resid_ne hp hodd ha hx1 hx2
  have h0y := g_resid_ne hp hodd ha hy1 hy2
  have hlx : a * x % p < p := Nat.mod_lt _ (by have := hp.two_le; omega)
  have hly : a * y % p < p := Nat.mod_lt _ (by have := hp.two_le; omega)
  unfold gS at h
  by_cases cx : (p - 1) / 2 < a * x % p <;> by_cases cy : (p - 1) / 2 < a * y % p <;>
    simp only [cx, cy, ↓reduceIte] at h
  · exact g_same hp hodd ha hx1 hx2 hy1 hy2 (by omega)
  · exact (g_opp hp hodd ha hx1 hx2 hy1 hy2 (by omega)).elim
  · exact (g_opp hp hodd ha hx1 hx2 hy1 hy2 (by omega)).elim
  · exact g_same hp hodd ha hx1 hx2 hy1 hy2 h

theorem gS_perm {p a : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (ha : ¬ p ∣ a) :
    ((List.range' 1 ((p - 1) / 2)).map (fun x => gS p (a * x))).Perm (List.range' 1 ((p - 1) / 2)) := by
  apply perm_of_inj List.nodup_range'
  · intro x hx
    rw [List.mem_range'_1] at hx ⊢
    have := gS_mem hp hodd ha (x := x) (by omega) (by omega)
    omega
  · intro x hx y hy h
    rw [List.mem_range'_1] at hx hy
    exact gS_inj hp hodd ha (by omega) (by omega) (by omega) (by omega) h

theorem g_cong (p n : Nat) (hp : 0 < p) :
    (p : Int) ∣ (n : Int) - (-1) ^ gUp p n * (gS p n : Int) := by
  have e := Nat.div_add_mod n p
  have hl : n % p < p := Nat.mod_lt _ hp
  unfold gUp gS
  generalize n / p = q at e
  generalize n % p = r at e hl ⊢
  split
  · simp only [Int.pow_one]
    refine ⟨q + 1, ?_⟩
    have : ((p - r : Nat) : Int) = (p : Int) - r := by omega
    rw [this]
    grind
  · simp only [Int.pow_zero]
    exact ⟨q, by grind⟩

theorem g_prod (p a : Nat) (hp : 0 < p) : ∀ l : List Nat,
    (p : Int) ∣ prodI (l.map (fun x => ((a * x : Nat) : Int))) -
      (-1) ^ lsum (l.map (fun x => gUp p (a * x))) * prodI (l.map (fun x => (gS p (a * x) : Int)))
  | [] => by simp [prodI, lsum]
  | x :: l => by
    simp only [List.map_cons, prodI, lsum, Int.pow_add]
    have h1 := g_cong p (a * x) hp
    have h2 := g_prod p a hp l
    generalize prodI (l.map (fun x => ((a * x : Nat) : Int))) = P at h2 ⊢
    generalize prodI (l.map (fun x => (gS p (a * x) : Int))) = Q at h2 ⊢
    generalize (-1 : Int) ^ lsum (l.map (fun x => gUp p (a * x))) = e' at h2 ⊢
    generalize (-1 : Int) ^ gUp p (a * x) = e at h1 ⊢
    have : ((a * x : Nat) : Int) * P - e * e' * ((gS p (a * x) : Int) * Q) =
        (((a * x : Nat) : Int) - e * (gS p (a * x) : Int)) * P +
          e * (gS p (a * x) : Int) * (P - e' * Q) := by grind
    rw [this]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left h1) (Int.dvd_mul_of_dvd_right h2)

theorem neg_one_pow_cases (n : Nat) : (-1 : Int) ^ n = 1 ∨ (-1 : Int) ^ n = -1 := by
  rw [neg_one_pow]; split <;> simp

/-- **Gauss's lemma**: `(a/p) = (-1)^μ`, `μ` the number of `x ∈ [1, (p-1)/2]` with `a x mod p > (p-1)/2` -/
theorem leg_gauss {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) {a : Nat} (ha : ¬ p ∣ a) :
    leg (a : Int) p = (-1) ^ gMu a p := by
  have hp3 := three_le hp hodd
  have hperm := gS_perm hp hodd ha
  have hQ : prodI ((List.range' 1 ((p - 1) / 2)).map (fun x => (gS p (a * x) : Int))) =
      prodI ((List.range' 1 ((p - 1) / 2)).map (fun x : Nat => (x : Int))) := by
    apply prodI_perm
    have := hperm.map (fun x : Nat => (x : Int))
    simpa only [List.map_map, Function.comp_def] using this
  have hP : prodI ((List.range' 1 ((p - 1) / 2)).map (fun x => ((a * x : Nat) : Int))) =
      (a : Int) ^ ((p - 1) / 2) * prodI ((List.range' 1 ((p - 1) / 2)).map (fun x : Nat => (x : Int))) := by
    have := prodI_map_mul (a : Int) (fun x : Nat => (x : Int)) (List.range' 1 ((p - 1) / 2))
    rw [List.length_range'] at this
    rw [← this]
    simp only [Int.natCast_mul]
  have hd := g_prod p a (by omega) (List.range' 1 ((p - 1) / 2))
  rw [hQ, hP] at hd
  have hF : ¬ (p : Int) ∣ prodI ((List.range' 1 ((p - 1) / 2)).map (fun x : Nat => (x : Int))) := by
    apply prodI_not_dvd hp
    intro z hz
    simp only [List.mem_map, List.mem_range'_1] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    intro hdv
    have := Int.le_of_dvd (by omega) hdv
    omega
  have h2 : (p : Int) ∣ ((a : Int) ^ ((p - 1) / 2) - (-1) ^ gMu a p) *
      prodI ((List.range' 1 ((p - 1) / 2)).map (fun x : Nat => (x : Int))) := by
    have e : ((a : Int) ^ ((p - 1) / 2) - (-1) ^ gMu a p) *
        prodI ((List.range' 1 ((p - 1) / 2)).map (fun x : Nat => (x : Int))) =
        (a : Int) ^ ((p - 1) / 2) * prodI ((List.range' 1 ((p - 1) / 2)).map (fun x : Nat => (x : Int))) -
        (-1) ^ lsum ((List.range' 1 ((p - 1) / 2)).map (fun x => gUp p (a * x))) *
          prodI ((List.range' 1 ((p - 1) / 2)).map (fun x : Nat => (x : Int))) := by
      unfold gMu; grind
    rw [e]; exact hd
  have h3 := (hp.int_dvd_mul h2).resolve_right hF
  apply leg_unique hp hodd (by rcases neg_one_pow_cases (gMu a p) with h | h <;> simp [h]) h3

theorem g_parity_elem {p a x : Nat} (hodd : p % 2 = 1) (ha : a % 2 = 1) :
    (x + gS p (a * x) + a * x / p + gUp p (a * x)) % 2 = 0 := by
  have e := Nat.div_add_mod (a * x) p
  have hm : a * x % 2 = x % 2 := by rw [Nat.mul_mod, ha]; simp
  unfold gS gUp
  generalize a * x = n at *
  have hl : n % p < p := Nat.mod_lt _ (by omega)
  have pq : p * (n / p) % 2 = (n / p) % 2 := by rw [Nat.mul_mod, hodd]; simp
  generalize n / p = q at *
  generalize n % p = r at *
  generalize p * q = pq' at *
  by_cases c : (p - 1) / 2 < r <;> simp only [c, ↓reduceIte] <;> omega

/-- `∑ ⌊a x/p⌋` over `[1, (p-1)/2]` has the parity of Gauss's `μ`, for odd `a` -/
theorem g_eis {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) {a : Nat} (ha2 : a % 2 = 1) (ha : ¬ p ∣ a) :
    lsum ((List.range' 1 ((p - 1) / 2)).map (fun x => a * x / p)) % 2 = gMu a p % 2 := by
  have hs := lsum_perm (gS_perm hp hodd ha)
  have h0 := lsum_map_even (l := List.range' 1 ((p - 1) / 2))
    (f := fun x => x + gS p (a * x) + a * x / p + gUp p (a * x)) (fun x _ => g_parity_elem hodd ha2)
  rw [lsum_map_add, lsum_map_add, lsum_map_add, hs] at h0
  have h1 : lsum ((List.range' 1 ((p - 1) / 2)).map (fun x => x)) = lsum (List.range' 1 ((p - 1) / 2)) := by
    simp
  unfold gMu
  omega

/-- Eisenstein's form of Gauss's lemma: `(a/p) = (-1)^E`, `E = ∑ ⌊a x/p⌋`, for odd `a` -/
theorem leg_eisenstein {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) {a : Nat} (ha2 : a % 2 = 1)
    (ha : ¬ p ∣ a) :
    leg (a : Int) p = (-1) ^ lsum ((List.range' 1 ((p - 1) / 2)).map (fun x => a * x / p)) := by
  rw [leg_gauss hp hodd ha, neg_one_pow, neg_one_pow]
  have := g_eis hp hodd ha2 ha
  split <;> split <;> omega

end ThetaLaws.Congruent

#print axioms ThetaLaws.Congruent.prodI_perm
#print axioms ThetaLaws.Congruent.prodI_not_dvd
#print axioms ThetaLaws.Congruent.prodI_map_mul
#print axioms ThetaLaws.Congruent.perm_of_inj
#print axioms ThetaLaws.Congruent.g_resid_ne
#print axioms ThetaLaws.Congruent.gS_mem
#print axioms ThetaLaws.Congruent.g_same
#print axioms ThetaLaws.Congruent.g_opp
#print axioms ThetaLaws.Congruent.gS_inj
#print axioms ThetaLaws.Congruent.gS_perm
#print axioms ThetaLaws.Congruent.g_cong
#print axioms ThetaLaws.Congruent.g_prod
#print axioms ThetaLaws.Congruent.neg_one_pow_cases
#print axioms ThetaLaws.Congruent.leg_gauss
#print axioms ThetaLaws.Congruent.g_parity_elem
#print axioms ThetaLaws.Congruent.g_eis
#print axioms ThetaLaws.Congruent.leg_eisenstein
