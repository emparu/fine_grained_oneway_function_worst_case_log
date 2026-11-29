#!/bin/bash
# Replay the declarations of the given modules through Lean's kernel with leanchecker,
# in batches so that memory stays bounded. Usage: check_batches.sh <project dir> <module list> <batch size> <log>
set -u
PROJ="$1"; LIST="$2"; BS="$3"; LOG="$4"
# needs `lake` and `leanchecker` of the pinned toolchain on PATH (e.g. via elan)
cd "$PROJ" || exit 1
: > "$LOG"
total=$(wc -l < "$LIST"); i=0; b=0
while [ $i -lt $total ]; do
  b=$((b+1))
  mods=$(tail -n +$((i+1)) "$LIST" | head -n "$BS" | tr '\n' ' ')
  n=$(echo $mods | wc -w)
  start=$(date +%s)
  out=$(lake env leanchecker $mods 2>&1); rc=$?
  end=$(date +%s)
  echo "batch $b: modules $((i+1))-$((i+n)) of $total, exit $rc, $((end-start)) s" >> "$LOG"
  if [ -n "$out" ]; then echo "$out" | head -20 | sed 's/^/  | /' >> "$LOG"; fi
  i=$((i+n))
done
echo "done" >> "$LOG"
