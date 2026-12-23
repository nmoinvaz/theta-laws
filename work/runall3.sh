#!/bin/zsh
cd ~/w44/laws
for d in 11 67 19; do
  cmd="uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part share --d $d --dumps ../work/dumps/n_{d}_a.json"
  echo "## $cmd" >> ../work/dumps/results_new3.txt
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_kappa_field.py --part share --d $d --dumps '../work/dumps/n_{d}_a.json' 2>&1 | grep -v "stack size" >> ../work/dumps/results_new3.txt
done
for d in 43 163; do
  cmd="uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part share --d $d --dumps ../work/dumps/n_{d}_a.json ../work/dumps/n_{d}_b.json"
  echo "## $cmd" >> ../work/dumps/results_new3.txt
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_kappa_field.py --part share --d $d --dumps '../work/dumps/n_{d}_a.json' '../work/dumps/n_{d}_b.json' 2>&1 | grep -v "stack size" >> ../work/dumps/results_new3.txt
done
echo alldone > ../work/dumps/progress3.txt
