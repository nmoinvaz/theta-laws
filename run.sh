#!/usr/bin/env bash
# Rerun every law check and write its results.
set -euo pipefail
cd "$(dirname "$0")"
py="uv run --with numpy --with mpmath python"
$py laws/lemniscatic.py > results/lemniscatic.txt
uv run --with numpy --with mpmath --with cypari2 python laws/phase.py > results/phase.txt
$py laws/lemniscatic_sign.py > results/lemniscatic_sign.txt
uv run --with numpy --with mpmath --with cypari2 python laws/hexagonal.py > results/hexagonal.txt
$py laws/hexagonal_sign.py > results/hexagonal_sign.txt
uv run --with numpy --with mpmath --with cypari2 python laws/cubic.py > results/cubic.txt
$py laws/composite.py > results/composite.txt
uv run --with numpy --with mpmath --with cypari2 python laws/lift.py > results/lift.txt
uv run --with numpy --with mpmath --with cypari2 python laws/rvz7.py > results/rvz7.txt
uv run --with numpy --with mpmath --with cypari2 python laws/ringclass.py > results/ringclass.txt
uv run --with numpy --with mpmath --with cypari2 python laws/fermat.py > results/fermat.txt
uv run --with numpy --with mpmath --with cypari2 python laws/sextic.py > results/sextic.txt
uv run --with numpy --with mpmath --with cypari2 python laws/quartic.py > results/quartic.txt
