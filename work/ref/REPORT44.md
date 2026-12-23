# Task 44: κ of (256) at a normalized generator

**Summary.** Proved, at all five d: for a generator g of Q_2' normalized by an explicit rule, κ(q) = P_2 + [q ≡ 3 mod 4] + N_3@1(g) + N_3@2(g) + R_2(g), with R_s(g) = 0 because g is totally positive (Theorem 5 of `proofs/inert-kappa-3.md`; table at the top of `proofs/inert-kappa-2.md`). The proof is short: ζ = N(g)ξ'' lies in a group Z_d of order 4 (positive, square norm; exact finite check), and its valuation at d is ν(ξ''). Item 1 (d = 19) closes as stated. Item 2 (d = 43, 163) closes with one correction: the premise "g totally positive gives ζ ∈ {1, ξ_E}" is true only where ν(ξ'') = 0, one half of the q. At the other half ζ is one of the two odd classes of Z_d, no totally positive generator of Q_2' is admissible, and g must be multiplied by a totally positive generator π of W_a W_b. ν(ξ'') is a Frobenius bit of q (Lemma 6, proved by reciprocity). Data: 0 failures at every eligible q (10,449 to 19,658 per d, q ≤ 5e5 at d = 11, 67 and ≤ 1e6 otherwise), with controls that fail. Item 4: data only; N_3@1 and the sum are flat against the governed bits, N_3@2 is partly governed. Nothing failed; the share 1/2 is not proved.

## 1. d = 19

- Proved (Lemma 1, Theorem 4): every generator of Q_2' has equal real signs; for g totally positive ζ ∈ {1, c_8}; c_8 = N_{F/L}(η_0) with η_0 a totally positive unit (finite check). The proof needs no local analysis at 2: Z_19 has 4 classes and ν(ξ'') = 0 gives even valuation, leaving {1, c_8}.
- The bit: ζ = c_8 iff (N_{F/L}(g), t − 4)_{w_2} = −1, which equals (g, t − 4)_{W_1}(g, t − 4)_{W_2} (projection formula), with t³ − 49248t + 4210704 = 0. No term in q mod 8 and no flag of ξ'': (c_8, t − 4) = −1 and t − 4 is orthogonal to the image of E^(D)(Q_2)/2 for D = 1, 3, 5, 7.
- Theorem: κ is the fit at g or g·η_0, chosen by that bit.
- Data: bit checked at 34,298 generators (every q ≤ 1e6 and three more generators at every 4th q): 0 failures. Controls: t + k for k = −2, 0, 2, 4 fail at 17,073 to 17,168; the symbol at one prime W_1 fails at 17,034 to 17,149 for every k. The fit without η_0 fails at 4,900 of 9,732 q where it is applied.

## 2. d = 43, 163

- Proved (Lemma 1, Proposition 2, Lemma 6, Theorem 3): g totally positive generator of Q_2'. If ν(ξ'') = 0, ζ ∈ {1, ξ_E}, and g is admissible for ξ'' or ξ_E ξ'' (both classes have an α since ν(ξ_E) = 0). If ν(ξ'') = 1, ζ ∈ Z_d∖Z_d^ev (odd valuation at both primes over d). Then g' = totally positive generator of Q_2' W_a W_b has ζ ∈ {1, ξ_E}. The "local condition at d" that the task asks for is the valuation: g is a unit at d. It rules out the two classes only where ν(ξ'') = 0.
- Lemma 6: ν(ξ'') = [β nonsquare at q_2] for β ∈ L(S_0,2) with two local orthogonality conditions (16 of 32 classes qualify). Exact at every q (19,623 and 19,658). So the rule is explicit in q.
- Data: ν(ξ'') = 1 at 9,713 of 19,623 (d = 43) and 9,912 of 19,658 (d = 163). Fit at g° exact at every q. Also exact for every totally positive generator g·ε (14,847 and 14,643 generators) and for all four choices of the pair (W_a, W_b) (9,940 and 10,284 generators).
- Controls that fail: g without π at 4,813 of 9,713 and 5,125 of 9,912; a generator with unequal real signs at 7,316 of 19,623 and 12,118 of 19,658; each dropped term at 20% to 75%.

## 3. All d in one statement

Theorem 5 on `proofs/inert-kappa-3.md`, table of rules at the top of `proofs/inert-kappa-2.md`:

| d | g |
|---|---|
| 11, 67 | any totally positive generator of Q_2' |
| 19 | totally positive generator g_0 of Q_2', times η_0 if (N(g_0), t − 4)_{w_2} = −1 |
| 43, 163 | totally positive generator of Q_2' if ν(ξ'') = 0, of Q_2' W_a W_b if ν(ξ'') = 1 |

d = 11, 67 uses the old Theorem 2 (class c_8 is excluded there by the line at 2 of ξ_E); at 11, 67 the data are re-run with totally positive g: 0 failures at 10,449 and 10,454 q, 7,737 and 7,845 other generators.

## 4. Stretch: the share 1/2 (data, no proof)

- Shares of N_3@1, N_3@2, their sum and κ are within 1.4 standard errors of 50% at all five d.
- N_3@1 and the sum: no group of governed bits (P_j, q mod 64, symbols of L(S_0,2) and F(S_0,2) at the primes over q, ray class bits of g) shows χ² z above 2.2; parities of at most 3 bits stay at shuffle level (max |z| 3.1 and 3.0).
- Not flat: N_3@2 against the F(S_0,2) symbols (parity |z| 35 to 70; three bits agree at 75% of the q): involution type. The pair (N_3@1, N_3@2) has χ² of independence 0.2 to 3.5 at four d and 7.1 at d = 163 (p = 0.008, one of five tests; not chased).
- κ at d = 67 (q ≤ 5e5) has |z| = 4.0 against the parity of two bits of q mod 8 (41 sets); the earlier 3e6 scan shows nothing. Read as a fluctuation.
- Controls: κ + N_3@1 + N_3@2 (governed) is detected at every d (χ² 2,595 to 9,781, parity |z| 24 to 74); shuffled targets are not.

## Files

| file | usage | time |
|---|---|---|
| `laws/inert_kappa_field.py --part normal` | `--d 19 --qlo 1 --qhi 1000000 --workers 3 --dump 'X_{d}.json'` | 500 s (d = 19); 235 s, 271 s (d = 11, 67, 5e5); 270 s to 330 s per 5e5 at d = 43, 163 |
| `--part share` | `--d 43 --dumps 'X_{d}_a.json' 'X_{d}_b.json'` | 20 s to 3 min |
| `results/inert_kappa_field.txt` | 12 new blocks, one per command | |
| `proofs/inert-kappa-3.md` | new: lemmas, Theorems 3 to 5, data, share | about 540 math expressions |
| `proofs/inert-kappa-2.md`, `proofs/inert-kappa.md` | top section, corrected "not proved" bullet, links | about 510 math expressions |
| `work/NOTES.md`, `work/dumps/`, `work/ex*.py` | notes, row dumps, exploration scripts | |

Lint: ruff E,F,W at 120 is clean. The script asserts every identity above at every q. Nothing committed or pushed.

## Open questions

1. A spin theorem for N_3@1 on the sextic F, jointly with Frobenius conditions in non-abelian fields. This is the missing step for the share 1/2.
2. Is N_3@2 an exact function of Frobenius data? Three F(S_0,2) bits give purity 0.75 only.
3. Is the weak dependence of (N_3@1, N_3@2) at d = 163 real? A larger range at d = 163 would tell.
4. Does the unit η_0 at d = 19 (and π at 43, 163) have a closed form, for example a fundamental unit of F, so that the rule does not depend on a PARI choice?
5. Lemmas 1 and 6 should extend to every d where F has class number 1 and the same local shape; the form at 2 and d for other d is untested.
6. The bias of κ against q mod 8 at d = 67, q ≤ 5e5: confirm or kill on (5e5, 3e6] with the same part.
