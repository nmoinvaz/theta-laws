# Task 40: κ as a spin symbol

**Summary.** (1) The fixed fit of the previous task has 0 failures at every one of 46,059 further eligible q at d = 11 and 49,229 at d = 67, beyond the scanned range; one-term-dropped controls fail at 25% to 75% of the q (the share of 1 of the dropped bit). (2) Proved: the fit is the formula of (256) at a generator g of the prime Q_2' of F of degree 2. For every d, every eligible q and every generator g there is u in F(S_0, 2) with g·u admissible, and κ = P_2 + [q ≡ 3 mod 4] + N_3@1 + N_3@2 + R_s + R_2 + Γ with an explicit Γ (Theorem 1 of `proofs/inert-kappa-2.md`). At d = 11 and 67 Γ = 0 for every generator of every prime of degree 2, so the fit is a theorem there (Theorem 2). Data, not proofs: the counts, the distribution of the class ζ at d = 19, 43, 163. (3) At d = 19, 43, 163 the fit fails exactly where ζ = N(ĝ)ξ'' is not a square; with ĝ' = ĝ·u(ζ) the same affine fit is exact at every q of every d, with controls. (4) No source read proves the share 1/2; the closest is Fischer–Uttenthal, which is cubic. Nothing failed. The earlier "no fit at d = 19" was a limit of the columns searched: the fit exists with the generator ĝ·u(ζ).

## 1. Out of range

`--part oor` of `laws/inert_kappa_field.py` evaluates the fixed fit P_2 + [q≡3 mod 4] + N_3@1 + N_3@2 + R_s,3@1 + R_2,3 and the formula of (256) at each q. Runs by range, 3 workers.

| d | q range | eligible q | κ = 1 | failures | wall |
|---|---|---|---|---|---|
| 11 | (1e7, 1.15e7] | 23,009 | 49.63% | 0 | 187 s |
| 11 | (1.15e7, 1.3e7] | 23,050 | 49.37% | 0 | 188 s |
| 67 | (3e6, 4.5e6] | 24,759 | 49.99% | 0 | 226 s |
| 67 | (4.5e6, 6e6] | 24,470 | 49.89% | 0 | 221 s |

Controls (share of q where the fit fails with a term dropped; d = 11 / d = 67): P_2 75.0 / 74.9%; [q≡3 mod 4] 50.0 / 50.1%; N_3@1 49.9 / 49.8%; N_3@2 25.0 / 50.2%; R_s 50.2 / 50.1%; R_2 25.0 / 25.0%; N_3@0 in place of N_3@1 50.0 / 49.9%. Terms with a biased bit fail at the share of 1 of that bit, not at half. Share of κ = 1 over all new q: 49.50% at d = 11 (2.2 standard errors below 1/2) and 49.94% at d = 67.

## 2. Proof

Proved in `proofs/inert-kappa-2.md` (new page, 456 math expressions; `inert-kappa.md` has 768):

- **Admissible α.** ζ = N_{F/L}(g)ξ'' lies in L(S_0, 2) (valuations) and in N F(S_0, 2) (projection formula gives (ξ_E, N g)_w = 1; (ξ_E, ξ'')_w = 1 by inert-h6.md Theorem 2; then H6 Theorem 1 with T empty). So g·u is admissible for some u in F(S_0, 2), unique modulo the image of L(S_0, 2).
- **Reduction of the terms.** Symbols of g at Q_1, Q_2 are Legendre symbols (g is a unit there); σ swaps Q_1 and Q_1', so N_3@0 + N_3@1 is the symbol of ζξ'' at q_1, and Lemma Q gives [q ≡ 1 mod 4] for ξ''. This turns the formula into the fit plus Γ = [ζ nonsquare at q_1] + Φ_q(u). The 2-adic term, the sign term and [H ∉ 2E] = 1 + P_2 are the terms of the fit.
- **d = 11, 67 (Theorem 2).** (a) h⁺(F) = 2 and FK/F unramified at finite places, so FK is the narrow Hilbert class field; a prime of degree 2 splits in FK, so all its generators have equal real signs. (b) With ξ_E nonzero at 2 and d, the norm N(g) and ξ'' lie in the line ⟨ξ_E⟩ of the plane H^1(Q_w, V), w = 2, d (duality, ξ_E isotropic). (c) Of the 32 classes of L(S_0, 2) only 1 and ξ_E are positive and locally in ⟨ξ_E⟩, and ξ_E is not in N F(S_0, 2). So ζ = 1. Data agree: ζ = 1 at all 10,449 and 10,454 q.
- **What makes 11 and 67 different.** ξ_E is nonzero at both 2 and d (so step (b) cuts ζ to a line), and h⁺(F) = 2 with F⁺ = FK (so the signs agree). d = 19: ξ_E trivial at 2, step (b) fails at 2; ζ in {1, 8} at half of the q, and 8 is the norm of a unit (at 19,607 of 19,607 q), so a unit chosen by N(η) ≡ ζ repairs it. d = 43, 163: ξ_E trivial at d and h⁺ = 1; ĝ has equal signs at exactly half of the q (9,910 of 19,623; 9,746 of 19,658), ζ is then 1 or ξ_E and the fit holds; at the other half ζ is a negative class that is not a unit norm, and u needs primes over 2 or d.
- **Data, not proved:** all counts; that at d = 43, 163 the equal-sign classes are only {1, ξ_E} (step (b) allows 4); h(F), h⁺(F) come from PARI under GRH. Inputs of Corollary 4 are as on inert-base.md.
- ζ is an F_2-affine function (exact at every q) of 52 to 80 local bits of ĝ (Hilbert symbols with 14 elements of L at the primes of F over 2, d; real signs), the flags of ξ'' and q mod 8: a ray class bit of conductor 8d∞. A shuffled coordinate has no fit.

## 3. Every d

`--part defect`, every eligible q of the range (d = 19, 43, 163 to 10^6; d = 11, 67 to 5·10^5).

| d | eligible q | formula at ĝ·u, failures | affine fit with ĝ' = ĝ·u(ζ), failures | fit with ĝ holds at | extra terms of the fit with ĝ |
|---|---|---|---|---|---|
| 11 | 10,449 | 0 | 0 | 10,449 | none |
| 67 | 10,454 | 0 | 0 | 10,454 | none |
| 19 | 19,607 | 0 | 0 | 14,743 | leg(ζ) + u_6 Φ(b_6) |
| 43 | 19,623 | 0 | 0 | 14,779 | leg(ζ) + u_2,u_4,u_5,u_7 products |
| 163 | 19,658 | 0 | 0 | 14,789 | leg(ζ) + u_3,u_4,u_6,u_7 products |

The normalization is: multiply ĝ by u, a fixed F_2-linear section of the norm map evaluated at ζ. Controls at every d: each dropped term fails at 20% to 75% of the q, the formula without Γ fails at 4,835 / 4,884 / 5,014 q (d = 19 / 43 / 163), shuffled κ has no solution on the same columns, and [H ∉ 2E] is found as 1 + P_2. The earlier page found no fit at d = 19 because its columns had no bit that sees ζ (only R_d, R_s, R_2). At d = 19 units alone suffice.

## 4. Literature (all in the table of `proofs/inert-kappa.md`, theorem numbers there)

Read in part (intro, definitions, theorem statements): Koymans–Milovic, *Joint distribution of spins* (arXiv:1809.09597); Fischer–Uttenthal (2512.14901); Koymans–Uttenthal (2407.15644); McMeekin erratum (first page only, 1807.00892).

- KMJ Theorem 1, 2: joint spins over any Galois K, conditional on C_{|S|n}, sum over primes of degree 1. Our q have Frobenius of order 2 in S_3, so none lies under a prime of degree 1 of the Galois closure of F: nothing for κ. Theorem 3: no governing field for the 16-rank; same pattern as the data.
- FU Theorem 1.2, 1.3: the only spin result for a base not Galois over Q (cubic symbols, F(ζ_3) of degree 8, degree-1 primes, abelian Chebotarev classes, conditional on C_12). N_3@1 has this shape. A quadratic version for F would give N_3@1 fair over abelian classes: the ray class bits and [q ≡ 3 mod 4], but not the joint law with P_2 or N_3@2.
- KU Theorem 1.1: unconditional, cubic. McMeekin Theorem 1.2*: cyclic fields. Nothing for the share 1/2.

## Files

| file | usage | run time |
|---|---|---|
| `laws/inert_kappa_field.py` (edited: parts `oor`, `defect`; helpers `prime_order`, `generator`, `dwinit`, `invariants`) | `--part oor --d 11 --qlo 10000000 --qhi 11500000 --workers 3` | 187 to 226 s per 1.5·10^6 |
| same | `--part defect --d 19 --qlo 1 --qhi 1000000 --workers 3` | 436 s (19), 680 s (43), 844 s (163); 298 s (11), 384 s (67) at 5·10^5 |
| `results/inert_kappa_field.txt` | blocks appended with commands | |
| `proofs/inert-kappa.md` | edited: intro, sources, literature rows, item 5, out of range, share 1/2, link | |
| `proofs/inert-kappa-2.md` | new: proof, d table, fits, proved vs data | |
| `proofs/inert-base.md` | one sentence after Corollary 4 | |

Ruff clean. Old `scan` dump at d = 11, q ≤ 2·10^4 is byte-identical before and after the edits. At most 4 processes, nice 10. Logs and drafts in `work/` (not linked).

## Open questions

1. Why are only 1 and ξ_E seen with equal signs at d = 43, 163, when step (b) allows 4 classes? A further local condition at d should cut them.
2. A closed form for the bit ζ mod (N(units) + ⟨ξ_E⟩) as a Frobenius of Q_2' (ray class field of conductor 8d∞), so that Γ is explicit.
3. Is N_3@2 a Hecke character (FIMR Proposition 12.1) for ĝ' as well? It is determined by two governed bits at d = 11 only.
4. A quadratic analogue of FU Theorem 1.3 for the sextic F (C_n for which n?), with a Chebotarev condition for P_2 that is not abelian over F.
5. Does the construction N_{M/F}(σ·) of FU produce Q_2' from Q_1'? Not checked.
6. Prove the narrow class group statement (h⁺ = 2, F⁺ = FK) without GRH, and for other d.
7. Cohn–Lagarias and Smith's relative governing fields were not read.
