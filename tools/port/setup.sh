#!/bin/sh
# Fetches and builds the outside verifiers that finish.sh runs.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
REPO=$(cd "$HERE/../.." && pwd)
MMCHECK="${MMCHECK:-/tmp/mmcheck}"
mkdir -p "$MMCHECK/out" "$MMCHECK/old" "$MMCHECK/work"
if [ ! -d "$MMCHECK/metamath-exe" ]; then
  git clone -q --depth 1 https://github.com/metamath/metamath-exe \
    "$MMCHECK/metamath-exe"
fi
cc -O2 -w -o "$MMCHECK/out/metamath" "$MMCHECK"/metamath-exe/src/*.c
if [ ! -d "$MMCHECK/mmverify" ]; then
  git clone -q --depth 1 https://github.com/david-a-wheeler/mmverify.py \
    "$MMCHECK/mmverify"
fi
# The verifier as it was before the rewrite, as an independent check.
git -C "$REPO" show 38a52af:src/forematics.nim > "$MMCHECK/old/forematics.nim"
nim c -d:release --mm:arc --hints:off -o:"$MMCHECK/old/fm" \
  "$MMCHECK/old/forematics.nim"
echo "Verifiers are ready in $MMCHECK"
