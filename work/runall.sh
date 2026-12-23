#!/bin/zsh
# sequential runs of --part normal; blocks appended to work/dumps/results_new.txt
cd ~/w44/laws
run() {
  cmd="uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py $*"
  echo "## $cmd" >> ../work/dumps/results_new.txt
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_kappa_field.py "$@" 2>&1 | grep -v "stack size" >> ../work/dumps/results_new.txt
  echo "done: $*" >> ../work/dumps/progress.txt
}
run --part normal --d 11 --qlo 1 --qhi 500000 --workers 3 --dump '../work/dumps/n_{d}_a.json'
run --part normal --d 67 --qlo 1 --qhi 500000 --workers 3 --dump '../work/dumps/n_{d}_a.json'
run --part normal --d 19 --qlo 1 --qhi 1000000 --workers 3 --dump '../work/dumps/n_{d}_a.json'
run --part normal --d 43 --qlo 1 --qhi 500000 --workers 3 --dump '../work/dumps/n_{d}_a.json'
run --part normal --d 43 --qlo 500000 --qhi 1000000 --workers 3 --dump '../work/dumps/n_{d}_b.json'
run --part normal --d 163 --qlo 1 --qhi 500000 --workers 3 --dump '../work/dumps/n_{d}_a.json'
run --part normal --d 163 --qlo 500000 --qhi 1000000 --workers 3 --dump '../work/dumps/n_{d}_b.json'
