#!/bin/zsh
cd ~/w51
out=results/inert_256_every_q.txt
py="uv run --with numpy --with sympy --with cypari2 python laws/inert_256_every_q.py"
for d in 11 19 43 67 163; do
  echo "## $py --d $d --first 0 --near 1000000 --nnear 10 --nmax 1 --mmax 20000000 --workers 3 --units 2 --noellrank" >> $out
  t0=$(date +%s)
  nice -n 10 ${=py} --d $d --first 0 --near 1000000 --nnear 10 --nmax 1 --mmax 20000000 --workers 3 --units 2 --noellrank 2>&1 | grep -v "stack size" >> $out
  echo "wall $(( $(date +%s) - t0 )) s total" >> $out
done
echo "$(date -u +%H:%MZ) 1e6 blocks done" >> work/NOTES.md
