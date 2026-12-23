#!/bin/zsh
cd ~/w46/laws
run() { # d lo hi tag
  cmd="uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part spin --d $1 --qlo $2 --qhi $3 --workers 2 --dump 'SPIN_{d}_$4.json'"
  echo "## $cmd" >> ../work/runs/spin.log
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_kappa_field.py --part spin --d $1 --qlo $2 --qhi $3 --workers 2 --dump "../work/dumps/SPIN_{d}_$4.json" 2>&1 | grep -v "PARI stack" >> ../work/runs/spin.log
}
for d in 43 19 163; do
  run $d 1 500000 a
  run $d 500001 1000000 b
done
run 163 1000001 1500000 c
run 163 1500001 2000000 d
run 163 2000001 2500000 e
run 163 2500001 3000000 f
