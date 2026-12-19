#!/bin/sh
set -eu
r=$1; p=$2; shift 2
h=$(cd "$(dirname "$0")" && pwd)
d=$HOME/.cache/mutate-bench
mkdir -p "$d"
git -C "$h" show "$r:Mutate.lean" > "$d/a.lean"
cp "$h/Mutate.lean" "$d/b.lean"
cd "$p"
for v in a b; do
  /usr/bin/time -f "$v  %es  %MKB" -o "$d/$v.t" \
    lake env lean --run "$d/$v.lean" -v --sample 40 --seed 1 "$@" > "$d/$v.log" 2>&1 || true
  sed -nE -e 's/^\[([0-9]+)\/[0-9]+\] .*  (killed|stillborn|crashed)  [^ ]*$/\1 \2/p' \
          -e 's/^\[([0-9]+)\/[0-9]+\] .*  survived$/\1 survived/p' "$d/$v.log" | sort -n > "$d/$v.c"
done
cat "$d/a.t" "$d/b.t"
diff "$d/a.c" "$d/b.c"
echo "classes identical: $(wc -l < "$d/b.c") mutants"
