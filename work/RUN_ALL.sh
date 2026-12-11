#!/usr/bin/env bash
# Reruns every check of the theta-side proof of (15), (21); outputs in work/out/. Needs only uv. Run from ~/w5.
set -u
U="nice -n 10 uv run --with cypari2 --with mpmath --with numpy python"
cd "$(dirname "$0")/.."
for s in s1_level s1b_formal s1c_numeric t_rosu64 s3_auto s3_dedekind v_norm v_hasse s2_coeff s2_mod s5_theta; do
  echo "## work/$s.py"; $U work/$s.py 2>&1 | grep -v "PARI stack" > work/out/$s.txt; tail -n 3 work/out/$s.txt
done
echo "## work/s6_p2.py 330"; $U work/s6_p2.py 330 2>&1 | grep -v "PARI stack" > work/out/s6_p2.txt; tail -n 18 work/out/s6_p2.txt
