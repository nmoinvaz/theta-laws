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
uv run --with numpy --with mpmath --with cypari2 python laws/cubic.py > results/cubic.txt
$py laws/composite.py > results/composite.txt
uv run --with numpy --with mpmath --with cypari2 python laws/lift.py > results/lift.txt
uv run --with numpy --with mpmath --with cypari2 python laws/rvz7.py > results/rvz7.txt
uv run --with numpy --with mpmath --with cypari2 python laws/ringclass.py > results/ringclass.txt
uv run --with numpy --with mpmath --with cypari2 python laws/fermat.py > results/fermat.txt
uv run --with numpy --with mpmath --with cypari2 python laws/sextic.py > results/sextic.txt
uv run --with numpy --with mpmath --with cypari2 python laws/quartic.py > results/quartic.txt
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
# slower, one at a time: qcheck_hex.py 13 37 61; DPS=420 qcheck_hex2.py 13 37;
# propA_check.py 17 41; PROPA_DPS=700 propA_check.py 73; DPS=160 mod_p2_check.py 5; DPS=1000 mod_p2_check.py 13
