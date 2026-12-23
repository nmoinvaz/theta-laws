#!/bin/zsh
cd ~/w46/laws
run() {
  cmd="uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part spin --d $1 --qlo $2 --qhi $3 --workers 2 --dump 'SPIN_{d}_$4.json'"
  echo "## $cmd" >> ../work/runs/spinB.log
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_kappa_field.py --part spin --d $1 --qlo $2 --qhi $3 --workers 2 --dump "../work/dumps/SPIN_{d}_$4.json" 2>&1 | grep -v "PARI stack" >> ../work/runs/spinB.log
}
for d in 11 67; do
  run $d 1 500000 a
  run $d 500001 1000000 b
done
