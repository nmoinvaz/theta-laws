# Task 34: the term at d, and whether κ is governed by a field

**Summary.** (1) The premise Φ_d ≡ 0 is false, so it is not proved. Proved instead: Φ_d(αl) = Φ_d(α) + v_d(N_{L/Q} l) for every admissible α and l in L(S, 2) (Proposition 7), so Φ_d is 0 on exactly half of the admissible α of an entry. Proved: the lines U_d, Λ_d have odd valuation at both primes over d (Lemma 8, which replaces the "data" of Step 6(e)). Data: the whole coset of 2^8 α at each of the 35 entries (8,960 α, both halves H) has Φ_d = 1 at exactly half; at dα the formula of Theorem 6 holds and dropping Φ_d fails at 80 of 80. The stored α has Φ_d = 0 at 35 of 35 only through the labels of PARI. (2) No published theorem applies to κ(q) as written. (3) Data, five d (q ≤ 10^7 at d = 11, ≤ 3·10^6 elsewhere): κ is not a function of any candidate bit set. It is an exact F_2-quadratic function of governed bits and of the symbols of one or two normalized generators of primes over q at other primes over q (exact affine at d = 11 and 67, the same formula). One of these symbols is of cross-degree spin type and is not a function of the governed bits. At d = 19 no exact fit was found. (4) Not proved; the missing steps are listed.

## 1. Φ_d

- **Premise.** Admissible α differ by l in L(S, 2) (Hilbert 90 on N_{F/L}(α'/α) = l_0²). F splits over w_b and w_a, so v_{P_1}(l) + v_{P_2}(l) = v_d(N_{L/Q} l), and d ∈ L(S, 2) has v_d(d³) odd. So α ↦ dα flips the symbol part of Φ_d and leaves the flag part. By the product formula α ↦ (−d)α leaves M_c and every N_p fixed and moves the terms at 2, ∞, q by (−d, D)_v, whose sum is (−d, D)_d = 1: Φ_d must move by 1.
- **Why the stored α gave 0.** The alignment at d depends on d only: the half H ∈ 2E(Q_d) has aligned indices (0, 0) at d = 43 and (1, 1) at d = 163 in PARI's order, the other half (0, 1) and (1, 0). The script's α is odd at the second prime of each pair (λ_d = 1) or even everywhere (λ_d = 0). So Φ_d = 0 at both halves at every entry: one coincidence of labels per d, not 2^-35.
- **Lemma 8.** If v_{w_a}(θ_1 − θ_2) were even, then T_1 ∉ 2E and T_1^{(D)} ∉ 2E^{(D)} (c_d = 2) would force the class of T_1^{(D)} to be 0, since D is a nonsquare unit. So both classes have odd valuation at w_a and w_b, and λ_d(ξ') = 1 exactly where ξ' has odd valuation at both. The script asserts that v_{w_b}(f'(θ)) is odd and the valuation parities of ξ' at every entry.
- **Updated:** Theorem 6, Step 6 (a), (e), Proposition 7 with its consequence, the `classes` row of the check table, the list of what the proof rests on. The check of `classes --k 2` is kept with its controls (all mutants fail as before); new in it: α·d (80 pairs) and the whole coset at every entry.

## 2. Literature

Read: FIMR 1110.6331, KM 1611.10337, Smith 1607.07860 and 1702.02325, KP 2201.13424, CKMP 1908.01752 (introduction). Theorem numbers in the table of `proofs/inert-kappa.md`. Cohn–Lagarias is not read (their conjecture is quoted from KM §2.1 and Smith 1607.07860 §1). KM, Joint distribution of spins, Theorem 3, is cited by KP §8 and not read.

- FIMR Theorem 1.1, 1.2: spin of principal primes, K/Q cyclic totally real of degree n ≥ 3, unconditional for n = 3. Theorem 10.1: 2-Selmer rank jump equals spin, K = Q(E[2]) cyclic cubic. Section 12 (Prop 12.1, Thm 12.2): involution spin is a Hecke character.
- KM Theorem 1, 2: one octic dihedral field, conditional on the case n = 8 of Conjecture C_n; no governing field is known for the 16-rank (§2.1; KP §8).
- Smith 1607.07860 Theorem 3.2: governing field of the 4-Selmer pairing, A[2] ⊂ A(k), fixed (F, F'). Smith 1702.02325 Theorem 1.1: full rational 2-torsion, all d ≤ N.
- **None applies to κ(q).** E[2](Q) = 0 with S_3 image; the pair (ξ_E, ξ'(q)) moves with q; the spin fields have degree 6, S_3, σ of order 3. Needed: the case n = 6 of C_n, units handled as in KM, Chebotarev conditions in non-abelian fields, and a closed form of κ as governed terms plus one spin.

## 3. Is κ governed by a field? (`laws/inert_kappa_field.py`; data, in `proofs/inert-kappa.md`)

- Bits per eligible q (166,358 at d = 11, about 54,200 at the others), 122 to 140 in all: [P_E ∈ 2^j E], j = 2..6; q mod 64; quadratic and quartic symbols of bases of L(S_0, 2) (5) and F(S_0, 2) (7 to 9) at the primes over q (F in aligned order); spin of L with four normalizations; symbols of generators of the primes of F over q (raw and normalized); ray class bits of the normalized generators.
- **Not governed, every d.** 13 groups of governed bits: χ² and purity z in [−2.1, 2.1], no pure class. Best parity of ≤ 3 governed bits |z| ≤ 4.5 (shuffled κ up to 4.9). Best χ² of any function of ≤ 3 bits equals the shuffle value. L-level spin (π_q / 𝔮_2): |z| ≤ 2.2.
- **Control detected.** [H ∉ 2E] has purity 1 and share 0 or 1 in 7 of 7 classes, equals 1 + P_2 at every q, is the top parity (|z| 233 to 408) and an exact fit. Shuffled κ: z within 1.3 of null, no fit.
- **Shape of α.** At every q, v(α) is odd at exactly one prime of F of degree 2 over q (the aligned one at 83,394 of 166,358 at d = 11): α is a generator of that prime times an element of F(S_0, 2).
- **Spin signal.** With the 12 normalized generator symbols N_{i@j} added: best parity |z| 60 to 205 (null ≤ 5.1), best χ² 7,000 to 57,000 (null ≤ 33).

| d | exact affine fit | exact quadratic fit, symbols needed |
|---|---|---|
| 11, 67 | P_2 + [q ≡ 3 mod 4] + N_{3@1} + N_{3@2} + R_{s,3@1} + R_{2,3}, all q | N_{3@1}, N_{3@2} |
| 43 | none | N_{3@1} |
| 163 | none | N_{3@1}, N_{3@2} |
| 19 | none | none |

Without the generator symbols there is no solution at any d. The 8 cross-degree symbols (generator of 𝔔_2' at 𝔔_1' is N_{3@1}) are not determined by two governed bits (χ² 8.7 to 23.4, shuffled 8.7 to 22.8); the 4 pairs swapped by the conjugation of F/L are (χ² 6,865 to 166,358). At d = 11 and 67 the fit is the formula of the page with α replaced by the normalized generator of 𝔔_2'. Limits: functions of ≤ 3 bits or of a whole group; fits are exact on the range and are not proofs; the normalization uses four symbols at primes over 2 and d.

## 4. Stretch: the share 1/2 (not proved)

Reduction: κ = G(Frob_q) + N_{3@1}(q) (plus N_{3@2}, governed in principle by FIMR Prop 12.1), then equidistribution of the spin jointly with the Frobenius classes. Missing: a closed form of α and the reduction of the formula to symbols of one generator; the case n = 6 of C_n for a degree 6 field with σ of order 3; joint equidistribution with non-abelian Frobenius conditions. The share stays data (49.7% to 50.2%, within 1.6 standard errors of 1/2).

## Files

| file | usage | time |
|---|---|---|
| `laws/inert_base.py` (edited) | `--part classes --k 2 --Q 300 --nmax 4000 --nmax4 8000 --ntw 6 --ntw4 12 --workers 4` | 117 s |
| `results/inert_base.txt` | k = 2 block refreshed | |
| `proofs/inert-base.md` | Theorem 6, Step 6, Lemma 8, Proposition 7 | |
| `laws/inert_kappa_field.py` (new) | `--part scan --d D --qlo 1 --qhi B --workers 3 --dump PREFIX_D.txt`; `--part test --d D --dump PREFIX [--sections groups,scans,fits]` | scan 477 to 952 s per d at 3·10^6, 2,510 s at d = 11 (10^7); test 6 min per d, 13.5 min at d = 11 (two runs) |
| `results/inert_kappa_field.txt` | scans and tests, one block per command | |
| `proofs/inert-kappa.md` | sections: Literature; Is κ governed by a field?; The share 1/2 | |

Ruff clean. All asserts pass; each test prints its controls (governed bit detected, shuffled κ not, exact fit of the control, none for shuffled κ). Dumps are in `work/`, not in the repo. At most 3 workers under nice; memory under 2 GB.

## Open questions

1. Is the normalized generator of 𝔔_2' (times the F(S_0, 2) part fixed by its local classes) an admissible α with Φ_d = 0 at every even-k entry?
2. Prove the exact formula at d = 11, 67; find why d = 19 (type A) and the affine fit at d = 43, 163 differ.
3. Check the exact fits outside the range (q above 3·10^6).
4. Is N_{3@1} equidistributed? It needs a spin theorem for a degree 6 field (case n = 6 of FIMR C_n).
5. Read Cohn–Lagarias and Koymans–Milovic, Joint distribution of spins (Theorem 3 on governing fields for the 8-rank).
6. Planes without ξ_E (62 entries at k = 2): still open from the base matrix.
