#!/bin/zsh
cd ~/w51
out=results/inert_256_every_q.txt
run() {
  echo "## $*" >> $out
  t0=$(date +%s)
  nice -n 10 "$@" 2>&1 | grep -v "stack size" >> $out
  echo "wall $(( $(date +%s) - t0 )) s total" >> $out
  echo "$(date -u +%H:%MZ) done: $*" >> work/NOTES.md
}
py="uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py"
for d in 11 19 43 67 163; do
  run ${=py} --d $d --first 0 --near 100000 --nnear 6 --nmax 12 --mmax 1500000 --workers 3 --units 2
done
for d in 11 19 43 67 163; do
  run ${=py} --d $d --first 0 --near 1000000 --nnear 4 --nmax 1 --mmax 8000000 --workers 3 --units 2
done
