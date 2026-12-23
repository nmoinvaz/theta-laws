# Inventory: classical results that enter `lean/ThetaLaws` as hypotheses or structure fields

Found with `grep -rniE 'Euler|Wilson|Fermat|supplement|reciprocity|Stickelberger|Gauss sum'` over `lean/ThetaLaws`,
then reading each hit. "Done" = proved in a new file of this task. Paths are under `lean/ThetaLaws/`.

| # | Result | Where it is assumed | Theorems that take it | Status |
|---|---|---|---|---|
| 1 | Wilson: `(p-1)! ≡ -1` | `Congruences/TheoremC.lean`: argument `wilson` | `reflection`, `half_sq`, `orbit_factorials` (and Prop. P, Cor. Q) | Done: `Congruences/Wilson.lean`, `wilson`, `wilson_half` |
| 2 | Wilson, `β² = -1`, `β = ((p-1)/2)!` | `Congruent/Law1112.lean`: field `Base.be_sq` | `Base.law11_core`, `law12_core`, `law11_page`, `law12_page` | Done: `Congruent/Law1112Classical.lean`, `BaseC.be_sq` |
| 3 | Fermat for 2: `2^{12n} = 1` | `Base.fer2` | same | Done: `BaseC.fer2` |
| 4 | `(3/p) = 1`, reciprocity and Euler | `Base.eu3` | same | Done: `BaseC.eu3`, `leg_three` |
| 5 | `(t/p) = 1`, Euler | `Base.ht6` | same | Done: `BaseC.ht6` (from `t_residue`, `jac_euler`) |
| 6 | Euler's criterion for `(2/𝔓₀)₁₂` and `(2/q)₃`, as exponents | `Base.hE12`, `Base.hE3` (with data `j12`, `e3`) | same | Done: `BaseC.exists_j12`, `exists_e3` (need no zero divisors in `R`) |
| 7 | Euler's criterion for `(w/p)`, `(-√-3/q)₂`, `(-2/p)`, `(2w/p)`, `(2/p)`; second supplement | arguments of `Base.sign_eq`, `law11_core`, `law12_core` | same | Done: `BaseC.law11_classical`, `law12_classical`, `sign_jac`, `sq_sq`, `two_six` |
| 8 | Euler's criterion for `(2/p)`, `(3/p)` | `Congruences/Hexagonal.lean`: `irelandRosen_euler2`, `irelandRosen_euler3_reciprocity` | `law46_sq1`, `law46_sq2`, `lambda1_sq`, `law46_of_48_29_42` | Done: `Congruences/HexagonalClassical.lean` |
| 9 | Euler and second supplement | `Congruent/Law16.lean`: `heuler`, `h2` | `law16_constants` | Done: `Congruent/Law16Classical.lean` |
| 10 | Euler's criterion, definition of `(2/p)₈` | `Pairing/Octic.lean`: fields `SymbolsAtP.euler`, `oct_def` | `sigma_symbol` | Done: `Pairing/OcticClassical.lean`, `SymbolsAtP.model` |
| 11 | Legendre symbol: multiplicative, periodic, Euler, second supplement | `Congruences/QuarticLinesM.lean`: structure `Leg p` | `lemmaM3`, `Leg.*` | Done: `Congruences/QuarticLinesClassical.lean`, `Leg.model` |
| 12 | Quartic residue symbol at `π` of prime norm | `Congruent/Law34.lean`: structure `QSym S π` | `two_supp`, `one_sub_i_four`, `two_i`, `odd`, `even` | Done: `Congruent/QSymModel.lean`, `QSym.model` |
| 13 | Quadratic symbol of `ℤ[ω]`, `ℤ[i]` with Euler | `Congruent/Law910.lean` `WSym.euler_sq`; `Symbols.lean` `GSym` | `phase_f`, `third_lines`, `law3_*` | Already done before this task (`WSymModel`, `SymbolModels`) |
| 14 | Euler, Jacobi reciprocity, second supplement | `Ternary/Biquadratic.lean`: `Law26Hyp.euler/jacobi/second` | `v_symbol`, `quartic_eq_two_h`, `law26_first_line(_M)` | Already done before this task (`Ternary/Models`, `Ternary/JacobiLaws`) |
| 15 | Euler, Jacobi reciprocity | `AtkinLehnerPair.lean`: `euler`; `Congruences/PropQ.lean` `lemmaJ_sign` (`euler_m1`, `supplement_2`, `jacobi_reciprocity`) | `quartic_eq`, `law220`; `lemmaJ_sign` | `AtkinLehnerPair`: done before. `lemmaJ_sign`: not done (provable; left) |
| 16 | Biquadratic reciprocity | `Ternary/Biquadratic.lean`: `Law26Hyp.bqr` | `quartic_neg3` and the four theorems of 14 | See report, item 4 |
| 17 | Cubic reciprocity for 2: `(2/q)₃ ≡ q (mod 2)` | `Congruent/Law910.lean`: `hc2` of `third_lines` | `third_lines`, `cubic_two` | Not done (needs Gauss sums, as 16) |
| 18 | Stickelberger: `ℓ!³ π̄₁ ≡ -1` | `Cubic1315.lean`: field `Hyp15.step4b` | `Hyp15.law15`, `xi_cube` | Not done (needs `J = -π̄₁`, a Gauss-sum fact) |
| 19 | Gauss sums mod `p` | `Congruent/Law3.lean` (cited, `χ(2f)√n`), `Integrality/Phases.lean` `gauss_pair`, `Inert2.lean`, `Sqrt7.lean`, `Congruences/*` (exact in `ℤ[ζ]`) | not hypotheses of Lean theorems in the sense above, or computed by `decide` | Not done |
| 20 | Fermat's little theorem | proved in `Congruences/Prime.lean` and `Weights/Basic.lean`; no field or hypothesis assumes it except item 3 | | Done |
