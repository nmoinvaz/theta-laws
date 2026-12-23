#!/bin/bash
cd ~/w28/lean
for f in ThetaLaws/Ternary/Inert261Rank.lean ThetaLaws/TwoAdic/Laws108Det.lean ThetaLaws/Integrality/IntegralAtEveryPrime.lean ThetaLaws/Ternary/InertLocal2Mod8.lean; do
  s=$(date +%s.%N)
  ~/leancheck.sh $f 15 > ~/w28/work/final_$(basename $f .lean).log 2>&1
  e=$(date +%s.%N)
  echo "$f $(echo "$e - $s" | bc) s" >> ~/w28/work/final_times.log
done
echo done >> ~/w28/work/final_times.log
