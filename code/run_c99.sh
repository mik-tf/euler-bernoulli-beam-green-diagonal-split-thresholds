#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SRC="$DIR/certify_beam_splits.c"
WORK="$DIR/.c99_work"
mkdir -p "$WORK"
trap 'rm -rf "$WORK"' EXIT

FLAGS="-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin"

echo "Compiler: $(gcc --version | head -n1)"
gcc $FLAGS -O0 "$SRC" -o "$WORK/cert_O0"
gcc $FLAGS -O2 "$SRC" -o "$WORK/cert_O2"
gcc $FLAGS -O1 -fsanitize=undefined,address "$SRC" -o "$WORK/cert_ubsan"

"$WORK/cert_O0" > "$WORK/out_O0.txt"
"$WORK/cert_O2" > "$WORK/out_O2.txt"
"$WORK/cert_ubsan" > "$WORK/out_ubsan.txt"

H_O0="$(sha256sum "$WORK/out_O0.txt" | awk '{print $1}')"
H_O2="$(sha256sum "$WORK/out_O2.txt" | awk '{print $1}')"
H_UB="$(sha256sum "$WORK/out_ubsan.txt" | awk '{print $1}')"

if [ "$H_O0" != "$H_O2" ] || [ "$H_O2" != "$H_UB" ]; then
    echo "FAIL: O0 vs O2 or UBSan digest mismatch ($H_O0 vs $H_O2 vs $H_UB)"
    exit 1
fi

DISASM="$WORK/disasm_O2.txt"
objdump -d "$WORK/cert_O2" > "$DISASM"
FMA_COUNT="$(grep -icE 'v?fn?m(add|sub)' "$DISASM" || true)"
if [ "$FMA_COUNT" -ne 0 ]; then
    echo "FAIL: FMA=$FMA_COUNT (expected 0)"
    exit 1
fi

"$WORK/cert_O2" --selftest > "$WORK/selftest.txt"
tail -n 1 "$WORK/selftest.txt"

cat "$WORK/out_O2.txt"
echo "-O0 == -O2 (SHA256=$H_O2, UBSan+ASan identical)"
echo "FMA=0"
