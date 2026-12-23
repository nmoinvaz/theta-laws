#!/bin/zsh
cd ~/w44/laws
run() {
  cmd="uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py $*"
  echo "## $cmd" >> ../work/dumps/results_new2.txt
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_kappa_field.py "$@" 2>&1 | grep -v "stack size" >> ../work/dumps/results_new2.txt
  echo "done2: $*" >> ../work/dumps/progress2.txt
}
run --part normal --d 43 --qlo 1 --qhi 500000 --workers 3 --dump '../work/dumps/n_{d}_a.json'
run --part normal --d 43 --qlo 500000 --qhi 1000000 --workers 3 --dump '../work/dumps/n_{d}_b.json'
run --part share --d 11 --dumps '../work/dumps/n_{d}_a.json'
run --part share --d 67 --dumps '../work/dumps/n_{d}_a.json'
run --part share --d 19 --dumps '../work/dumps/n_{d}_a.json'
run --part share --d 43 --dumps '../work/dumps/n_{d}_a.json' '../work/dumps/n_{d}_b.json'
run --part share --d 163 --dumps '../work/dumps/n_{d}_a.json' '../work/dumps/n_{d}_b.json'
