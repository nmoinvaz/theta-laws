#!/bin/zsh
cd ~/w22/laws
run() {
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_h6.py $*"
  local t0=$SECONDS
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_h6.py "$@" 2>&1 | grep -v "PARI stack"
  echo "## wall $((SECONDS - t0)) s"
  echo
}
{
run --steps sweep --fams 256 --d 11 19 43 --cert-q 1000 --cert-secs 30
run --steps sweep --fams 256 --d 67 163 --cert-q 1000 --cert-secs 30
} > ~/w22/work/final256.log 2>&1
echo DONE >> ~/w22/work/final256.log
