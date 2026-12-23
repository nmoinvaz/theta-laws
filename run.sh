#!/usr/bin/env bash
# Rerun every law check and write its results.
set -euo pipefail
cd "$(dirname "$0")"
py="uv run --with numpy --with mpmath python"
$py laws/lemniscatic.py > results/lemniscatic.txt
uv run --with numpy --with mpmath --with cypari2 python laws/phase.py > results/phase.txt
$py laws/lemniscatic_sign.py > results/lemniscatic_sign.txt
uv run --with numpy --with mpmath --with cypari2 python laws/hexagonal.py > results/hexagonal.txt
$py laws/hexagonal_sign.py > results/hexagonal_sign.txt
$py laws/hexsign.py > results/hexsign.txt
$py laws/hexsign_twist.py > results/hexsign_twist.txt
$py laws/hexsign_count.py > results/hexsign_count.txt
$py laws/hexsign_count.py --min 150000 --max 1000000 --sample 1000 --jobs 4 > results/hexsign_count_wide.txt
$py laws/hexcomposite.py > results/hexcomposite.txt
$py laws/hexnu.py > results/hexnu.txt
$py laws/hexodd.py > results/hexodd.txt
$py laws/hexrv.py > results/hexrv.txt
$py laws/hexrv2.py > results/hexrv2.txt
$py laws/hexrv3.py > results/hexrv3.txt
uv run --with numpy --with mpmath --with cypari2 python laws/hexwt.py > results/hexwt.txt
$py laws/hexeta.py > results/hexeta.txt
uv run --with numpy --with mpmath --with cypari2 python laws/hexsq.py > results/hexsq.txt
$py laws/hexsq_sign.py > results/hexsq_sign.txt
uv run --with numpy --with mpmath --with cypari2 python laws/lemsq.py > results/lemsq.txt
$py laws/hexfour.py > results/hexfour.txt
$py laws/lemrv.py > results/lemrv.txt
uv run --with numpy --with mpmath --with cypari2 python laws/hexcount.py > results/hexcount.txt
uv run --with numpy --with mpmath --with cypari2 python laws/cubic.py > results/cubic.txt
$py laws/composite.py > results/composite.txt
uv run --with numpy --with mpmath --with cypari2 python laws/lift.py --odd 800 > results/lift.txt
uv run --with numpy --with mpmath --with cypari2 python laws/rvz7.py > results/rvz7.txt
uv run --with numpy --with mpmath --with cypari2 python laws/rvz7b.py --lmax 10000 > results/rvz7b.txt
uv run --with numpy --with mpmath --with cypari2 python laws/rvz7c.py > results/rvz7c.txt
uv run --with numpy --with mpmath --with cypari2 python laws/rvz7d.py > results/rvz7d.txt
uv run --with numpy --with mpmath --with cypari2 python laws/rvz7e.py > results/rvz7e.txt
uv run --with numpy --with mpmath --with cypari2 python laws/rvz7f.py > results/rvz7f.txt
uv run --with numpy python laws/rvz7g.py --max 50000 --jobs 4 > results/rvz7g.txt
uv run --with numpy --with cypari2 python laws/hopkins7.py --max 50000 --jobs 4 --sha 1400 > results/hopkins7.txt
uv run --with numpy --with cypari2 python laws/heegner.py --max 50000 --jobs 4 --sha 500 > results/heegner.txt
uv run --with numpy python laws/heegner2.py --max 50000 --jobs 4 > results/heegner2.txt
uv run --with numpy --with cypari2 python laws/hopkins2.py --max 50000 --jobs 4 --sha 1000 > results/hopkins2.txt
uv run --with numpy --with sympy python laws/heegner3.py --max 8000 --j 3 --jobs 4 > results/heegner3.txt
uv run --with numpy --with sympy python laws/heegner4.py --max 8000 --v 4 --jobs 4 > results/heegner4.txt
uv run --with numpy --with sympy --with cypari2 python laws/heegner5.py --max 8000 --jobs 4 --sha 400 > results/heegner5.txt
uv run --with numpy --with sympy --with cypari2 --with mpmath python laws/heegner6.py --max 250 --w 6 --jobs 4 --mp > results/heegner6.txt
uv run --with numpy --with sympy --with cypari2 --with mpmath python laws/heegner6.py --max 0 --split 6000 --jobs 4 >> results/heegner6.txt
uv run --with numpy --with sympy --with cypari2 --with mpmath python laws/heegner7.py --max 3000 --phi 12 --imax 150 --jobs 4 --mp > results/heegner7.txt
uv run --with numpy --with sympy --with cypari2 --with mpmath python laws/heegner8.py --max 3000 --phi 8 --imax 150 --iphi 16 --jobs 4 --mp > results/heegner8.txt
uv run --with numpy --with sympy python laws/heegner9.py --max 4000 --phi 10 --jobs 4 > results/heegner9.txt
uv run --with numpy --with sympy --with cypari2 python laws/heegner10.py --max 3000 --phi 8 --jobs 4 > results/heegner10.txt
uv run --with numpy --with sympy --with cypari2 python laws/heegner11.py --max 300000 --jobs 4 > results/heegner11.txt
uv run --with numpy --with cypari2 python laws/heegner12.py --max 300000 --fit 30000 --jobs 4 > results/heegner12.txt
uv run --with numpy --with cypari2 python laws/heegner13.py --max 300000 --fit 30000 --jobs 4 > results/heegner13.txt
uv run --with numpy --with sympy --with cypari2 python laws/heegner14.py --max 300000 --max2 100000 --jobs 4 > results/heegner14.txt
uv run --with numpy --with sympy --with cypari2 python laws/heegner15.py --max 300000 --fit 100000 --jobs 4 > results/heegner15.txt
uv run --with numpy --with sympy --with cypari2 python laws/heegner16.py --max 100000 --max3 300000 --jobs 4 > results/heegner16.txt
uv run --with numpy --with sympy --with cypari2 python laws/heegner17.py --max 150000 --max3 300000 --fit 30000 --fit2 50000 --jobs 4 > results/heegner17.txt
uv run --with numpy --with cypari2 python laws/heegner18.py --max 500000 --max2 150000 --max3 400000 --max4 3000000 --cut 150000 --jobs 4 > results/heegner18.txt
uv run --with numpy --with sympy --with cypari2 python laws/heegner19.py --max 300000 --max2 100000 --max3 300000 --max4 4000000 --one2 1000000 --one3 3000000 --one4 30000000 --jobs 4 > results/heegner19.txt
uv run --with numpy --with sympy --with cypari2 python laws/heegner20.py --max 150000 --max3 300000 --fit 100000 --fit2 50000 --jobs 4 > results/heegner20.txt
uv run --with numpy --with sympy --with cypari2 python laws/heegner21.py --max 300000 --fit 100000 --jobs 4 > results/heegner21.txt
uv run --with numpy --with cypari2 python laws/heegner22.py --max 50000 --max2 50000 --max3 300000 --max4 3000000 --jobs 4 > results/heegner22.txt
uv run --with numpy --with cypari2 python laws/heegner23.py --max 20000 --max2 20000 --max3 100000 --jobs 4 > results/heegner23.txt
uv run --with numpy --with cypari2 python laws/heegner24.py --max 50000 --max2 50000 --max3 300000 --max4 3000000 --jobs 4 > results/heegner24.txt
uv run --with numpy --with cypari2 python laws/heegner25.py --max 50000 --max2 50000 --max3 300000 --max4 3000000 --one2 300000 --one3 1000000 --one4 10000000 --jobs 4 > results/heegner25.txt
uv run --with numpy --with cypari2 python laws/heegner26.py --max 50000 --max2 50000 --max3 300000 --max4 3000000 --jobs 4 > results/heegner26.txt
uv run --with numpy --with cypari2 python laws/heegner27.py --max 50000 --max2 50000 --max3 300000 --max4 3000000 --one2 300000 --one3 1000000 --one4 10000000 --jobs 4 > results/heegner27.txt
uv run --with numpy --with cypari2 python laws/heegner28.py --max2 100000 --max3 1000000 --max4 10000000 --jobs 4 > results/heegner28.txt
uv run --with numpy --with cypari2 python laws/heegner29.py --jobs 4 > results/heegner29.txt
uv run --with numpy --with cypari2 python laws/heegner30.py --jobs 4 > results/heegner30.txt
uv run --with numpy --with cypari2 python laws/heegner31.py --jobs 4 > results/heegner31.txt
uv run --with numpy --with cypari2 python laws/heegner32.py --jobs 4 > results/heegner32.txt
uv run --with numpy --with cypari2 python laws/heegner33.py --jobs 4 > results/heegner33.txt
uv run --with numpy --with cypari2 python laws/heegner34.py --jobs 4 > results/heegner34.txt
uv run --with numpy --with cypari2 python laws/heegner35.py --jobs 4 2>&1 | grep -v "PARI stack" > results/heegner35.txt
uv run --with numpy --with cypari2 python laws/heegner36.py --jobs 4 2>&1 | grep -v "PARI stack" > results/heegner36.txt
uv run --with numpy --with cypari2 python laws/heegner37.py --jobs 4 2>&1 | grep -v "PARI stack" > results/heegner37.txt
uv run --with numpy --with cypari2 python laws/heegner38.py --jobs 4 2>&1 | grep -v "PARI stack" > results/heegner38.txt
uv run --with numpy --with cypari2 python laws/heegner39.py --jobs 4 2>&1 | grep -v "PARI stack" > results/heegner39.txt
uv run --with numpy --with cypari2 python laws/heegner40.py --jobs 4 2>&1 | grep -v "PARI stack" > results/heegner40.txt
uv run --with numpy --with cypari2 python laws/heegner41.py --jobs 4 2>&1 | grep -v "PARI stack" > results/heegner41.txt
uv run --with numpy --with cypari2 python laws/heegner42.py --jobs 4 2>&1 | grep -v "PARI stack" > results/heegner42.txt
uv run --with numpy --with cypari2 --with mpmath --with gmpy2 python laws/heegner43.py --jobs 4 2>&1 | grep -v "PARI stack" > results/heegner43.txt
uv run --with numpy --with cypari2 --with mpmath --with gmpy2 python laws/heegner44.py --jobs 4 2>&1 | grep -v "PARI stack" > results/heegner44.txt
uv run --with numpy --with cypari2 --with mpmath --with gmpy2 python laws/heegner45.py --jobs 4 2>&1 | grep -v "PARI stack" > results/heegner45.txt
uv run --with numpy --with cypari2 --with mpmath python laws/heegner46.py --jobs 4 2>&1 | grep -v "PARI stack" > results/heegner46.txt
uv run --with numpy --with cypari2 --with mpmath --with gmpy2 python laws/heegner47.py --jobs 4 2>&1 | grep -v "PARI stack" > results/heegner47.txt
uv run --with numpy --with cypari2 --with mpmath --with gmpy2 python laws/heegner48.py --jobs 4 2>&1 | grep -v "PARI stack" > results/heegner48.txt
h49=$(mktemp -d)
uv run --with numpy --with cypari2 --with mpmath --with gmpy2 python laws/heegner49.py --jobs 4 --dump "$h49/n" 2>&1 | grep -v "PARI stack" > results/heegner49.txt
deep="--fields 7 --top 31 --max 150 --max2 0 --maxhi 150"
uv run --with numpy --with cypari2 --with mpmath --with gmpy2 python laws/heegner49.py --jobs 4 $deep --dump "$h49/deep" 2>&1 | grep -v "PARI stack" > results/heegner49-deep.txt
uv run --with numpy --with cypari2 --with mpmath python laws/heegner50.py --load "$h49/n" 2>&1 | grep -v "PARI stack" > results/heegner50.txt
uv run --with numpy --with cypari2 --with mpmath python laws/heegner50.py $deep --load "$h49/deep" 2>&1 | grep -v "PARI stack" > results/heegner50-deep.txt
uv run -q --with numpy --with cypari2 --with mpmath python proofs/weights-2-adic/reach152.py $deep --load "$h49/deep" 2>&1 | grep -v "PARI stack" > results/proofs_weights-2-adic-reach152.txt
uv run --with numpy --with cypari2 --with mpmath python laws/heegner53.py --load "$h49/n" 2>&1 | grep -v "PARI stack" > results/heegner53.txt
uv run --with numpy --with cypari2 --with mpmath python laws/heegner53.py $deep --load "$h49/deep" 2>&1 | grep -v "PARI stack" > results/heegner53-deep.txt
uv run --with numpy --with cypari2 python laws/sqrt2.py --max 1500 --max-l 1000 --max4 600 --jobs 4 2>&1 | grep -v "PARI stack" > results/sqrt2.txt
uv run --with numpy --with cypari2 --with mpmath python laws/sqrt2_weights.py --max 300 --max-j 7 --hp-j 50 --jobs 4 2>&1 | grep -v "PARI stack" > results/sqrt2_weights.txt
uv run --with numpy --with cypari2 --with mpmath python laws/sqrt2_recursion.py 2>&1 | grep -v "PARI stack" > results/sqrt2_recursion.txt
uv run --with numpy --with cypari2 --with mpmath python laws/inert_taylor.py 2>&1 | grep -v "PARI stack" > results/inert_taylor.txt
uv run --with numpy --with cypari2 --with mpmath python laws/rvz_shift.py 2>&1 | grep -v "PARI stack" > results/rvz_shift.txt
uv run --with numpy --with cypari2 python laws/sqrt2_division.py --max 1500 2>&1 | grep -v "PARI stack" > results/sqrt2_division.txt
uv run -q --with numpy --with cypari2 --with mpmath python proofs/weights-2-adic/law156.py --load "$h49/n" 2>&1 | grep -v "PARI stack" > results/proofs_weights-2-adic-law156.txt
uv run -q --with numpy --with cypari2 --with mpmath python proofs/weights-2-adic/law156.py $deep --load "$h49/deep" 2>&1 | grep -v "PARI stack" > results/proofs_weights-2-adic-law156-deep.txt
prod="--fields 7 --max 0 --max2 3000 --maxhi 0"
uv run --with numpy --with cypari2 --with mpmath --with gmpy2 python laws/heegner49.py --jobs 4 $prod --dump "$h49/prod" 2>&1 | grep -v "PARI stack" > results/heegner49-products.txt
uv run -q --with numpy --with cypari2 --with mpmath python proofs/weights-2-adic/law156.py $prod --load "$h49/prod" 2>&1 | grep -v "PARI stack" > results/proofs_weights-2-adic-law156-products.txt
uv run --with numpy --with cypari2 --with mpmath --with gmpy2 python laws/heegner51.py --jobs 4 2>&1 | grep -v "PARI stack" > results/heegner51.txt
uv run --with numpy --with cypari2 --with mpmath --with gmpy2 python laws/heegner51.py --jobs 4 --top 31 --max 150 --max2 0 --max3 0 2>&1 | grep -v "PARI stack" > results/heegner51-deep.txt
uv run --with numpy --with cypari2 --with mpmath --with gmpy2 python laws/heegner52.py --jobs 4 2>&1 | grep -v "PARI stack" > results/heegner52.txt
uv run --with numpy --with cypari2 --with mpmath --with gmpy2 python laws/heegner52.py --jobs 4 --top 31 --max 150 --max2 0 --max3 0 2>&1 | grep -v "PARI stack" > results/heegner52-deep.txt
$py laws/eta27.py > results/eta27.txt
uv run --with numpy --with mpmath --with cypari2 python laws/ringclass.py > results/ringclass.txt
uv run --with numpy --with mpmath --with cypari2 python laws/fermat.py > results/fermat.txt
uv run --with numpy --with mpmath --with cypari2 python laws/sextic.py > results/sextic.txt
uv run --with numpy --with mpmath --with cypari2 python laws/quartic.py > results/quartic.txt
uv run --with numpy --with cypari2 python laws/cmuniv.py > results/cmuniv.txt
uv run --with numpy --with cypari2 python laws/cmweights.py > results/cmweights.txt
uv run --with numpy --with cypari2 python laws/cmrank1.py > results/cmrank1.txt
U="uv run --with cypari2 --with mpmath --with numpy"
{ for f in chk14 chk21 chk21_sha chk21_line2 t12 chk21_L; do echo "## proofs/rosu/$f.py"; $U python proofs/rosu/$f.py 2>&1 | grep -v "PARI stack"; done; } > results/proofs_rosu.txt
{
  for f in step1_level hex_lattice_check eis_val chain_check hex_chain_check eta_check arith6_check hex_arith_check \
      hex_lemma_check hexconst x_equals_a; do
    echo "## proofs/katz/$f.py"; $U python proofs/katz/$f.py 2>&1 | grep -v "PARI stack\| done$"
  done
  echo "## ALL4=1 proofs/katz/step1_level.py"; ALL4=1 $U python proofs/katz/step1_level.py 2>&1
  echo "## proofs/katz/eis_check.py"; uv run --with cypari2 --with sympy python proofs/katz/eis_check.py 2>&1 | grep -v "PARI stack"
  echo "## proofs/katz/eis2_check.py"; uv run --with cypari2 python proofs/katz/eis2_check.py 2>&1 | grep -v "PARI stack"
  echo "## proofs/katz/qcheck.py 5 13 17 29"; $U python proofs/katz/qcheck.py 5 13 17 29 2>&1 | grep -v "PARI stack"
} > results/proofs_katz.txt
echo "## proofs/katz/qcheck.py 37 41 53 61 73" >> results/proofs_katz.txt
$U python proofs/katz/qcheck.py 37 41 53 61 73 2>&1 | grep -v "PARI stack" >> results/proofs_katz.txt
{
  for f in s1_level s2_qexp s2_unit s3_automorphy s4_period sign_lemma sign_lemma_steps s6_ordinary s6_fourier; do
    echo "## proofs/np/$f.py"; $U python proofs/np/$f.py 2>&1 | grep -v "PARI stack"
  done
  for a in "chain_theta.py 25 1,5,13,17,29,37,41,65,85" "chain_theta_b.py 17 1,5,13,17,65" "qcheck3.py 13 5 120" \
      "qcheck3.py 17 5 130" "qcheck3.py 5 13 160"; do
    echo "## proofs/np/$a"; $U python proofs/np/$a 2>&1 | grep -v "PARI stack\| done$"
  done
} > results/proofs_np.txt
S="uv run --with sympy --with mpmath python"
{
  for f in kz_qexp_check arith_lift_check cubic_gamma_check eta_unit_check dP_check; do
    echo "## proofs/lift/$f.py"; $S proofs/lift/$f.py 2>&1
  done
  for D in D-7 D-8 D-11 D-16 D-12 D-19; do
    echo "## proofs/lift/kz_pcheck.py $D"; $S proofs/lift/kz_pcheck.py $D 5,7,11,13,17,19,23,29,31,37,41,43 2>&1
  done
  for f in u g t2 t4; do
    echo "## proofs/lift/kz_dcheck.py D-16q $f"; $S proofs/lift/kz_dcheck.py D-16q 5,13,17,29,37 5 $f 2>&1
  done
  echo "## proofs/lift/kz_dcheck.py D-16 u"; $S proofs/lift/kz_dcheck.py D-16 5,13,17,29 4 u 2>&1
} > results/proofs_lift.txt
{
  for f in level bijection rewrite rosu64 coefficients characters automorphy multiplier eta_taylor hasse assembly; do
    echo "## proofs/cubic_theta/$f.py"; $U python proofs/cubic_theta/$f.py 2>&1 | grep -v "PARI stack"
  done
  echo "## proofs/cubic_theta/epsilon.py"; $U python proofs/cubic_theta/epsilon.py 2>&1 | grep -v "PARI stack"
  echo "## proofs/cubic_theta/sextic.py"; $U python proofs/cubic_theta/sextic.py 2>&1 | grep -v "PARI stack"
  echo "## proofs/cubic_theta/branch.py 24"; $S proofs/cubic_theta/branch.py 24 2>&1
  echo "## proofs/cubic_theta/sextic23.py"; $U python proofs/cubic_theta/sextic23.py 2>&1 | grep -v "PARI stack"
  echo "## proofs/cubic_theta/lift.py 330"; $U python proofs/cubic_theta/lift.py 330 2>&1 | grep -v "PARI stack"
} > results/proofs_cubic_theta.txt
{ echo "## proofs/quartic/comparison.py 17 41 73 89 97 113"; $U python proofs/quartic/comparison.py 17 41 73 89 97 113 2>&1 | grep -v "PARI stack"; } > results/proofs_quartic.txt
uv run -q --with numpy --with mpmath python proofs/twist-phases/phase.py > results/proofs_twist-phases.txt
uv run -q --with numpy --with mpmath --with cypari2 python proofs/twist-phases/integrality.py 2>&1 | grep -v "PARI stack" > results/proofs_twist-phases-integrality.txt
uv run -q --with numpy --with mpmath --with cypari2 python proofs/quartic-lines/lines.py 2>&1 | grep -v "PARI stack" > results/proofs_quartic-lines.txt
{ for f in bridge inert0 oneprime7 qi_selmer oneprime2 periods redei7 redei3 redei2 inert1 cassels7 inert2 zeta8 fisher2; do echo "# proofs/two_adic/$f.py"; uv run -q --with numpy --with cypari2 python proofs/two_adic/$f.py 2>&1 | grep -v "PARI stack"; done; } > results/proofs_two_adic.txt
uv run -q --with sympy python proofs/two_adic/pushout2.py > results/proofs_two_adic-pushout2.txt
uv run -q --with numpy --with cypari2 python proofs/two_adic/schaefer7.py 2>&1 | grep -v "PARI stack" > results/proofs_two_adic-schaefer7.txt
uv run -q --with cypari2 python proofs/two_adic/criteria.py 2>&1 | grep -v "PARI stack" > results/proofs_two_adic-criteria.txt
uv run -q --with numpy --with cypari2 --with mpmath --with gmpy2 python proofs/weights-p-adic/constants.py 2>&1 | grep -v "PARI stack" > results/proofs_weights-p-adic.txt
uv run -q --with numpy --with cypari2 python proofs/weights-p-adic/sign.py 2>&1 | grep -v "PARI stack" > results/proofs_weights-p-adic-sign.txt
uv run -q --with numpy --with cypari2 python proofs/root-numbers/local.py 2>&1 | grep -v "PARI stack" > results/proofs_root-numbers.txt
uv run -q --with numpy --with cypari2 --with mpmath python proofs/root-numbers/chi0.py 2>&1 | grep -v "PARI stack" > results/proofs_root-numbers-chi0.txt
uv run -q --with numpy --with cypari2 --with mpmath python proofs/root-numbers/quartic_root.py 2>&1 | grep -v "PARI stack" > results/proofs_root-numbers-quartic.txt
uv run -q --with numpy --with cypari2 --with mpmath python proofs/root-numbers/sextic_root.py 2>&1 | grep -v "PARI stack" > results/proofs_root-numbers-sextic.txt
uv run -q --with numpy --with cypari2 --with mpmath python proofs/congruences/signs.py 2>&1 | grep -v "PARI stack" > results/proofs_congruences.txt
uv run -q --with numpy --with cypari2 --with mpmath python proofs/congruences/kappa.py 2>&1 | grep -v "PARI stack" > results/proofs_congruences-kappa.txt
uv run -q --with numpy --with sympy python proofs/congruences/xsq.py 2>&1 | grep -v "PARI stack" > results/proofs_congruences-xsq.txt
uv run -q --with numpy python proofs/congruences/trivial.py 2>&1 | grep -v "PARI stack" > results/proofs_congruences-trivial.txt
uv run -q --with numpy --with mpmath --with cypari2 python proofs/congruences/torsion.py 2>&1 | grep -v "PARI stack" > results/proofs_congruences-torsion.txt
uv run -q --with numpy --with sympy --with cypari2 python proofs/congruences/integral.py 2>&1 | grep -v "PARI stack" > results/proofs_congruences-integral.txt
uv run -q --with numpy --with sympy --with cypari2 python proofs/congruences/vanish63.py 2>&1 | grep -v "PARI stack" > results/proofs_congruences-vanish63.txt
uv run -q --with numpy --with sympy --with cypari2 python proofs/congruences/dpart.py 2>&1 | grep -v "PARI stack" > results/proofs_congruences-dpart.txt
uv run -q --with numpy --with sympy --with mpmath python proofs/congruences/ubound.py 2>&1 | grep -v "PARI stack" > results/proofs_congruences-ubound.txt
uv run -q --with numpy python proofs/inert-p/rubin.py > results/proofs_inert-p.txt
{ echo "## units.py"; uv run -q --with numpy --with cypari2 --with mpmath python proofs/weights-2-adic/units.py 2>&1 | grep -v "PARI stack"; echo; echo "## pairs.py, on heegner49.py at d = 7 with its defaults (--max 200 --max2 600)"; uv run -q --with numpy --with cypari2 --with mpmath python proofs/weights-2-adic/pairs.py 2>&1 | grep -v "PARI stack"; echo; echo "## steps.py, same values"; uv run -q --with numpy --with cypari2 --with mpmath python proofs/weights-2-adic/steps.py 2>&1 | grep -v "PARI stack"; } > results/proofs_weights-2-adic.txt
uv run -q --with numpy --with cypari2 --with mpmath --with gmpy2 python proofs/weights-2-adic/reach.py 2>&1 | grep -v "PARI stack" > results/proofs_weights-2-adic-reach.txt
{ echo "== uv run -q python proofs/rvz-twists/cases.py"; uv run -q python proofs/rvz-twists/cases.py 2>&1 | grep -v "PARI stack"; echo "== uv run -q --with mpmath --with cypari2 python proofs/rvz-twists/checks.py"; uv run -q --with mpmath --with cypari2 python proofs/rvz-twists/checks.py 2>&1 | grep -v "PARI stack"; } > results/proofs_rvz-twists.txt
{ echo "== uv run -q --with cypari2 python proofs/twists-29/check29.py"; uv run -q --with cypari2 python proofs/twists-29/check29.py 2>&1 | grep -v "PARI stack"; } > results/proofs_twists-29.txt
uv run -q --with cypari2 python proofs/twists-45/check45.py 2>&1 | grep -v "PARI stack" > results/proofs_twists-45.txt
uv run -q --with cypari2 python proofs/twists-28/check28.py 2>&1 | grep -v "PARI stack" > results/proofs_twists-28.txt
uv run -q python proofs/twists-28/reciprocity.py > results/proofs_twists-28-reciprocity.txt 2>&1
uv run -q --with cypari2 python proofs/twists-28/descent27.py 2>&1 | grep -v "PARI stack" > results/proofs_twists-28-descent27.txt
uv run -q python proofs/multiplier/jacobi.py > results/proofs_multiplier.txt 2>&1
uv run -q --with numpy --with cypari2 --with mpmath python proofs/sqrt-2/phase158.py --max 1000 2>&1 | grep -v "PARI stack" > results/proofs_sqrt-2-phase158.txt
uv run -q --with numpy --with cypari2 --with mpmath python proofs/sqrt-2/phase158n3.py 2>&1 | grep -v "PARI stack" > results/proofs_sqrt-2-phase158n3.txt
uv run -q --with numpy --with cypari2 --with mpmath python proofs/sqrt-2/phase159.py 2>&1 | grep -v "PARI stack" > results/proofs_sqrt-2-phase159.txt
uv run -q --with numpy --with cypari2 --with mpmath python proofs/sqrt-2/phase163.py 2>&1 | grep -v "PARI stack" > results/proofs_sqrt-2-phase163.txt
uv run -q --with numpy --with cypari2 --with mpmath python proofs/sqrt-2/phase164.py 2>&1 | grep -v "PARI stack" > results/proofs_sqrt-2-phase164.txt
uv run -q --with numpy --with cypari2 python proofs/sqrt-2/division160.py 2>&1 | grep -v "PARI stack" > results/proofs_sqrt-2-division160.txt
uv run -q --with numpy --with cypari2 python proofs/sqrt-2/roots161.py 2>&1 | grep -v "PARI stack" > results/proofs_sqrt-2-roots161.txt
uv run -q --with numpy --with cypari2 --with mpmath --with sympy python proofs/sqrt-2/recursion168.py 2>&1 | grep -v "PARI stack" > results/proofs_sqrt-2-recursion168.txt
uv run -q --with numpy --with cypari2 --with mpmath --with sympy python proofs/sqrt-2/hasse172.py 2>&1 | grep -v "PARI stack" > results/proofs_sqrt-2-hasse172.txt
uv run -q --with numpy --with cypari2 --with mpmath --with sympy python proofs/sqrt-2/twists166.py 2>&1 | grep -v "PARI stack" > results/proofs_sqrt-2-twists166.txt
# slower, one at a time: qcheck_hex.py 13 37 61; DPS=420 qcheck_hex2.py 13 37;
# propA_check.py 17 41; PROPA_DPS=700 propA_check.py 73; DPS=160 mod_p2_check.py 5; DPS=1000 mod_p2_check.py 13
uv run -q --with numpy --with cypari2 python proofs/atkin-lehner/signs.py > results/proofs_atkin-lehner-signs.txt 2>&1
uv run -q --with numpy --with cypari2 python proofs/atkin-lehner/theta.py > results/proofs_atkin-lehner-theta.txt 2>&1
uv run -q --with numpy --with cypari2 python proofs/atkin-lehner/sqrt2.py > results/proofs_atkin-lehner-sqrt2.txt 2>&1
uv run -q --with numpy --with cypari2 python laws/hopkins_height.py > results/hopkins_height.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_sha.py 2>&1 | grep -v "Warn\|stack" > results/inert_sha.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_cassels.py 2>&1 | grep -v "Warn\|stack" > results/inert_cassels.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_255_proof.py 2>&1 | grep -v "Warn\|stack" > results/inert_255_proof.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_256.py 2>&1 | grep -v "Warn\|stack" > results/inert_256.txt
{ uv run -q --with numpy --with sympy --with cypari2 python laws/inert_256_fit.py; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_256_fit.py --pairs 11:19 11:29 19:31 19:53 43:37 43:71 67:41 67:79 163:11 163:23; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_256_fit.py --which; } 2>&1 | grep -v "Warn\|stack" > results/inert_256_fit.txt
{ uv run -q --with numpy --with sympy --with cypari2 python laws/inert_256_proof.py --X 2000000; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_256_proof.py --X 1000000 --pairs 11:19 11:29 19:31 19:53 43:37 43:71 67:41 67:79 163:11 163:23; } 2>&1 | grep -v "Warn\|stack" > results/inert_256_proof.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_257.py 2>&1 | grep -v "Warn\|stack" > results/inert_257.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_258.py 2>&1 | grep -v "Warn\|stack" > results/inert_258.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_259.py 2>&1 | grep -v "Warn\|stack" > results/inert_259.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_259_kappa.py 2>&1 | grep -v "Warn\|stack" > results/inert_259_kappa.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_260.py 2>&1 | grep -v "Warn\|stack" > results/inert_260.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_sha1.py 2>&1 | grep -v "Warn\|stack" > results/inert_sha1.txt
{
  echo "# python laws/inert_261.py --step arith --Q 200"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step arith --Q 200 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step base --Q 100"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step base --Q 100 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step local --Q 200"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step local --Q 200 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step compare --Q 100 --nsample 60"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step compare --Q 100 --nsample 60 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step recip --Q 100 --nsample 60"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step recip --Q 100 --nsample 60 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step sign --d 11 19 67 --Q 800"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step sign --d 11 19 67 --Q 800 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step sign --d 43 163 --Q 1500"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step sign --d 43 163 --Q 1500 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step bsd --Q 200 --workers 3"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step bsd --Q 200 --workers 3 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step law --k 1 2 3 4 5 6 --Q 100 --workers 3"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step law --k 1 2 3 4 5 6 --Q 100 --workers 3 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step law --k 3 --Q 300 --nsample 2500 --workers 3"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step law --k 3 --Q 300 --nsample 2500 --workers 3 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step law --d 43 163 --k 2 --Q 1000 --nsample 4000 --workers 3"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step law --d 43 163 --k 2 --Q 1000 --nsample 4000 --workers 3 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step law --d 11 19 67 --k 3 5 --zonly --Q 400 --nsample 1500 --workers 3"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step law --d 11 19 67 --k 3 5 --zonly --Q 400 --nsample 1500 --workers 3 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step law --d 43 --k 3 4 5 --zonly --Q 1000 --nsample 1500 --workers 3"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step law --d 43 --k 3 4 5 --zonly --Q 1000 --nsample 1500 --workers 3 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step law --d 163 --k 3 4 5 --zonly --Q 1000 --nsample 1500 --workers 3"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step law --d 163 --k 3 4 5 --zonly --Q 1000 --nsample 1500 --workers 3 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step stats --d 11 --Q 600 --k 3 4 --nsample 6000"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step stats --d 11 --Q 600 --k 3 4 --nsample 6000 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step stats --d 19 --Q 600 --k 3 4 --nsample 6000"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step stats --d 19 --Q 600 --k 3 4 --nsample 6000 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step stats --d 67 --Q 600 --k 3 4 --nsample 6000"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step stats --d 67 --Q 600 --k 3 4 --nsample 6000 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step stats --d 43 --Q 1500 --k 3 4 --nsample 6000"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step stats --d 43 --Q 1500 --k 3 4 --nsample 6000 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step stats --d 163 --Q 1500 --k 3 4 --nsample 6000"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step stats --d 163 --Q 1500 --k 3 4 --nsample 6000 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step stretch --d 11 --Q 800"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step stretch --d 11 --Q 800 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step stretch --d 19 --Q 800"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step stretch --d 19 --Q 800 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step stretch --d 67 --Q 800"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step stretch --d 67 --Q 800 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step stretch --d 43 --Q 1500"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step stretch --d 43 --Q 1500 2>&1 | grep -v "Warn\|stack"; echo
  echo "# python laws/inert_261.py --step stretch --d 163 --Q 1500"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_261.py --step stretch --d 163 --Q 1500 2>&1 | grep -v "Warn\|stack"; echo
} > results/inert_261.txt
{
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_262.py --tame"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_262.py --tame 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 11 --r4 3 --bsd --workers 3"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 11 --r4 3 --bsd --workers 3 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 19 --r4 3 --bsd --workers 3"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 19 --r4 3 --bsd --workers 3 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 43 --r4 3 --bsd --workers 3"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 43 --r4 3 --bsd --workers 3 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 67 --r4 3 --bsd --workers 3"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 67 --r4 3 --bsd --workers 3 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 163 --r4 3 --limit 55 --bsd --workers 3"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 163 --r4 3 --limit 55 --bsd --workers 3 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 163 --skip 55 --bsd --workers 3"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 163 --skip 55 --bsd --workers 3 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 11 --k 4 --Q 60 --sample 5 --r4 2 --nmax 32000 --nmax4 32000 --bsd --workers 3"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 11 --k 4 --Q 60 --sample 5 --r4 2 --nmax 32000 --nmax4 32000 --bsd --workers 3 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 19 --k 4 --Q 60 --sample 5 --r4 2 --nmax 32000 --nmax4 32000 --bsd --workers 3"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 19 --k 4 --Q 60 --sample 5 --r4 2 --nmax 32000 --nmax4 32000 --bsd --workers 3 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 43 --k 4 --Q 60 --sample 5 --r4 2 --nmax 32000 --nmax4 32000 --bsd --workers 3"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 43 --k 4 --Q 60 --sample 5 --r4 2 --nmax 32000 --nmax4 32000 --bsd --workers 3 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 67 --k 4 --Q 60 --sample 5 --r4 2 --nmax 32000 --nmax4 32000 --bsd --workers 3"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 67 --k 4 --Q 60 --sample 5 --r4 2 --nmax 32000 --nmax4 32000 --bsd --workers 3 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 163 --k 4 --Q 60 --sample 5 --r4 2 --nmax 32000 --nmax4 32000 --bsd --workers 3"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_262.py --d 163 --k 4 --Q 60 --sample 5 --r4 2 --nmax 32000 --nmax4 32000 --bsd --workers 3 2>&1 | grep -v "Warn\|stack"
} > results/inert_262.txt
{
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_local2.py --k 1 --Q 200 --allalpha --stretch --workers 3"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_local2.py --k 1 --Q 200 --allalpha --stretch --workers 3 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_local2.py --k 2 --pairs259 --nmax 4000 --nmax4 8000 --stretch --workers 3"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_local2.py --k 2 --pairs259 --nmax 4000 --nmax4 8000 --stretch --workers 3 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_local2.py --k 3 --r4 3 --stretch --workers 3"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_local2.py --k 3 --r4 3 --stretch --workers 3 2>&1 | grep -v "Warn\|stack"
} > results/inert_local2.txt
{
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_base.py --part algebra"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_base.py --part algebra 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_base.py --part sweep256 --Q 1000"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_base.py --part sweep256 --Q 1000 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_base.py --part classes --k 1 --Q 200 --ntw 6"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_base.py --part classes --k 1 --Q 200 --ntw 6 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_base.py --part classes --k 2 --Q 300 --nmax 4000 --nmax4 8000 --ntw 6 --ntw4 12"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_base.py --part classes --k 2 --Q 300 --nmax 4000 --nmax4 8000 --ntw 6 --ntw4 12 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_base.py --part classes --k 3 --Q 60 --r4 3 --ntw 6 --ntw4 12"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_base.py --part classes --k 3 --Q 60 --r4 3 --ntw 6 --ntw4 12 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_base.py --part b1 --k 1 --Q 200 --stretch"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_base.py --part b1 --k 1 --Q 200 --stretch 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_base.py --part b1 --k 2 --stretch"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_base.py --part b1 --k 2 --stretch 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_base.py --part b1 --k 3 --Q 60 --r4 3 --stretch"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_base.py --part b1 --k 3 --Q 60 --r4 3 --stretch 2>&1 | grep -v "Warn\|stack"
} > results/inert_base.txt
{
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa.py --part identity --d 11 19 43 67 163 --qhi 300000"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa.py --part identity --d 11 19 43 67 163 --qhi 300000 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa.py --part scan --d 11 19 43 67 163 --qhi 20000 --nalpha 8"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa.py --part scan --d 11 19 43 67 163 --qhi 20000 --nalpha 8 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa.py --part sample --d 11 19 43 67 163 --qlo 1000 --qhi 200000 --ns 100"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa.py --part sample --d 11 19 43 67 163 --qlo 1000 --qhi 200000 --ns 100 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa.py --part sample --d 11 --qlo 500000 --qhi 1000000 --ns 12 --seed 2"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa.py --part sample --d 11 --qlo 500000 --qhi 1000000 --ns 12 --seed 2 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa.py --part scan --d 11 --qhi 10000000"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa.py --part scan --d 11 --qhi 10000000 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa.py --part scan --d 19 43 67 163 --qhi 3000000"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa.py --part scan --d 19 43 67 163 --qhi 3000000 2>&1 | grep -v "Warn\|stack"
} > results/inert_kappa.txt
kf=$(mktemp -d)
{
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part scan --d 163 --qlo 1 --qhi 3000000 --dump "$kf/field_163.txt"'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part scan --d 163 --qlo 1 --qhi 3000000 --dump "$kf/field_163.txt" 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part scan --d 43 --qlo 1 --qhi 3000000 --dump "$kf/field_43.txt"'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part scan --d 43 --qlo 1 --qhi 3000000 --dump "$kf/field_43.txt" 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part scan --d 19 --qlo 1 --qhi 3000000 --dump "$kf/field_19.txt"'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part scan --d 19 --qlo 1 --qhi 3000000 --dump "$kf/field_19.txt" 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part scan --d 67 --qlo 1 --qhi 3000000 --dump "$kf/field_67.txt"'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part scan --d 67 --qlo 1 --qhi 3000000 --dump "$kf/field_67.txt" 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part scan --d 11 --qlo 1 --qhi 10000000 --dump "$kf/field_11.txt"'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part scan --d 11 --qlo 1 --qhi 10000000 --dump "$kf/field_11.txt" 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part test --d 11 --dump "$kf/field" --sections groups,fits'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part test --d 11 --dump "$kf/field" --sections groups,fits 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part test --d 11 --dump "$kf/field" --sections groups,scans'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part test --d 11 --dump "$kf/field" --sections groups,scans 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part test --d 19 --dump "$kf/field"'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part test --d 19 --dump "$kf/field" 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part test --d 43 --dump "$kf/field"'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part test --d 43 --dump "$kf/field" 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part test --d 67 --dump "$kf/field"'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part test --d 67 --dump "$kf/field" 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part test --d 163 --dump "$kf/field"'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part test --d 163 --dump "$kf/field" 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part oor --d 11 --qlo 10000000 --qhi 11500000 --workers 3'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part oor --d 11 --qlo 10000000 --qhi 11500000 --workers 3 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part oor --d 11 --qlo 11500000 --qhi 13000000 --workers 3'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part oor --d 11 --qlo 11500000 --qhi 13000000 --workers 3 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part oor --d 67 --qlo 3000000 --qhi 4500000 --workers 3'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part oor --d 67 --qlo 3000000 --qhi 4500000 --workers 3 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part oor --d 67 --qlo 4500000 --qhi 6000000 --workers 3'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part oor --d 67 --qlo 4500000 --qhi 6000000 --workers 3 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part defect --d 19 --qlo 1 --qhi 1000000 --workers 3'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part defect --d 19 --qlo 1 --qhi 1000000 --workers 3 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part defect --d 43 --qlo 1 --qhi 1000000 --workers 3'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part defect --d 43 --qlo 1 --qhi 1000000 --workers 3 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part defect --d 163 --qlo 1 --qhi 1000000 --workers 3'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part defect --d 163 --qlo 1 --qhi 1000000 --workers 3 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part defect --d 11 --qlo 1 --qhi 500000 --workers 3'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part defect --d 11 --qlo 1 --qhi 500000 --workers 3 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part defect --d 67 --qlo 1 --qhi 500000 --workers 3'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part defect --d 67 --qlo 1 --qhi 500000 --workers 3 2>&1 | grep -v "Warn\|stack"
  kd=$(mktemp -d)
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part normal --d 11 --qlo 1 --qhi 500000 --workers 3 --dump "$kd/n_{d}_a.json"'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part normal --d 11 --qlo 1 --qhi 500000 --workers 3 --dump "$kd/n_{d}_a.json" 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part normal --d 67 --qlo 1 --qhi 500000 --workers 3 --dump "$kd/n_{d}_a.json"'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part normal --d 67 --qlo 1 --qhi 500000 --workers 3 --dump "$kd/n_{d}_a.json" 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part normal --d 19 --qlo 1 --qhi 1000000 --workers 3 --dump "$kd/n_{d}_a.json"'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part normal --d 19 --qlo 1 --qhi 1000000 --workers 3 --dump "$kd/n_{d}_a.json" 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part normal --d 43 --qlo 1 --qhi 500000 --workers 3 --dump "$kd/n_{d}_a.json"'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part normal --d 43 --qlo 1 --qhi 500000 --workers 3 --dump "$kd/n_{d}_a.json" 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part normal --d 43 --qlo 500000 --qhi 1000000 --workers 3 --dump "$kd/n_{d}_b.json"'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part normal --d 43 --qlo 500000 --qhi 1000000 --workers 3 --dump "$kd/n_{d}_b.json" 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part normal --d 163 --qlo 1 --qhi 500000 --workers 3 --dump "$kd/n_{d}_a.json"'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part normal --d 163 --qlo 1 --qhi 500000 --workers 3 --dump "$kd/n_{d}_a.json" 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part normal --d 163 --qlo 500000 --qhi 1000000 --workers 3 --dump "$kd/n_{d}_b.json"'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part normal --d 163 --qlo 500000 --qhi 1000000 --workers 3 --dump "$kd/n_{d}_b.json" 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part share --d 11 --dumps "$kd/n_{d}_a.json"'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part share --d 11 --dumps "$kd/n_{d}_a.json" 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part share --d 67 --dumps "$kd/n_{d}_a.json"'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part share --d 67 --dumps "$kd/n_{d}_a.json" 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part share --d 19 --dumps "$kd/n_{d}_a.json"'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part share --d 19 --dumps "$kd/n_{d}_a.json" 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part share --d 43 --dumps "$kd/n_{d}_a.json" "$kd/n_{d}_b.json"'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part share --d 43 --dumps "$kd/n_{d}_a.json" "$kd/n_{d}_b.json" 2>&1 | grep -v "Warn\|stack"
  echo '## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part share --d 163 --dumps "$kd/n_{d}_a.json" "$kd/n_{d}_b.json"'; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part share --d 163 --dumps "$kd/n_{d}_a.json" "$kd/n_{d}_b.json" 2>&1 | grep -v "Warn\|stack"
} > results/inert_kappa_field.txt
{
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_h6.py --steps base exact control"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_h6.py --steps base exact control 2>&1 | grep -v "Warn\|stack"; echo
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_h6.py --steps sweep --fams 256 --d 11 19 43 --cert-q 1000 --cert-secs 30"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_h6.py --steps sweep --fams 256 --d 11 19 43 --cert-q 1000 --cert-secs 30 2>&1 | grep -v "Warn\|stack"; echo
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_h6.py --steps sweep --fams 256 --d 67 163 --cert-q 1000 --cert-secs 30"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_h6.py --steps sweep --fams 256 --d 67 163 --cert-q 1000 --cert-secs 30 2>&1 | grep -v "Warn\|stack"; echo
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_h6.py --steps sweep --fams 255 259 262 --cert-secs 10"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_h6.py --steps sweep --fams 255 259 262 --cert-secs 10 2>&1 | grep -v "Warn\|stack"; echo
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_h6.py --steps sweep --fams 259r4 262r4 --r4 2 --cert-secs 10"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_h6.py --steps sweep --fams 259r4 262r4 --r4 2 --cert-secs 10 2>&1 | grep -v "Warn\|stack"; echo
} > results/inert_h6.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_256_q.py 2>&1 | grep -v "Warn\|stack" > results/inert_256_q.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_256_kappa.py 2>&1 | grep -v "Warn\|stack" > results/inert_256_kappa.txt
uv run -q --with numpy --with sympy --with cypari2 --with mpmath python proofs/sqrt-2/integrality165.py 2>&1 | grep -v "PARI stack" > results/proofs_sqrt-2-integrality.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_190_proof.py --d 11 2>&1 | grep -v "Warn\|stack" > results/inert_190_proof.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_190_proof.py --d 19 --q 3 2>&1 | grep -v "Warn\|stack" > results/inert_190_proof_19.txt
{ uv run -q --with numpy --with sympy --with cypari2 python laws/inert_190_proof.py --d 43; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_190_proof.py --d 43 --step mftime; } 2>&1 | grep -v "Warn\|stack" > results/inert_190_proof_43.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_190_proof.py --d 67 --mem 14 2>&1 | grep -v "Warn\|stack" > results/inert_190_proof_67.txt
{ uv run -q --with numpy --with sympy --with cypari2 python laws/inert_190_proof.py --d 163 --step hecke; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_190_proof.py --d 163 --step classes; } 2>&1 | grep -v "Warn\|stack" > results/inert_190_proof_163.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_190_proof.py --step symbols 2>&1 | grep -v "Warn\|stack" > results/inert_190_proof_symbols.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_190_proof.py --step u4 2>&1 | grep -v "Warn\|stack" > results/inert_190_proof_u4.txt
{
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_191_proof.py --step hyp"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_191_proof.py --step hyp 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_191_proof.py --step char"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_191_proof.py --step char 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_191_proof.py --step space --d 11 19 --top 1500"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_191_proof.py --step space --d 11 19 --top 1500 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_191_proof.py --step data --d 11 19"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_191_proof.py --step data --d 11 19 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_191_proof.py --step data --d 43"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_191_proof.py --step data --d 43 2>&1 | grep -v "Warn\|stack"
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_191_proof.py --step data --d 67"; uv run -q --with numpy --with sympy --with cypari2 python laws/inert_191_proof.py --step data --d 67 2>&1 | grep -v "Warn\|stack"
} > results/inert_191_proof.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_190_level.py --d 11 2>&1 | grep -v "Warn\|stack" > results/inert_190_level_11.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_190_level.py --d 19 2>&1 | grep -v "Warn\|stack" > results/inert_190_level_19.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_190_level.py --d 43 2>&1 | grep -v "Warn\|stack" > results/inert_190_level_43.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_190_level.py --d 67 2>&1 | grep -v "Warn\|stack" > results/inert_190_level_67.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_190_level.py --d 163 2>&1 | grep -v "Warn\|stack" > results/inert_190_level_163.txt
uv run -q --with numpy --with sympy --with cypari2 python laws/inert_190_level.py --d 19 --q 31 2>&1 | grep -v "Warn\|stack" > results/inert_190_level_19_q31.txt
