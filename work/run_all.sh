#!/usr/bin/env bash
cd ~/w53
out=results/duodecic_sign.txt
: > $out
: > work/times.txt
for args in "primes 13 12000" "primes 12000 50000" "pairs 0 12000" "pairs 12000 40000" "triples 0 45000" "search 12000 36000"; do
  cmd="uv run --with numpy --with sympy --with cypari2 python laws/duodecic_sign.py $args"
  echo "## $cmd" >> $out
  s=$(date +%s)
  nice -n 10 $cmd >> $out 2>&1
  echo "$args: $(( $(date +%s) - s )) s, exit $?" >> work/times.txt
  echo >> $out
done
