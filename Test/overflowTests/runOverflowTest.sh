#!/bin/bash
# Build and run test_overflow against polDiscTest_cpu.cpp.  Linux (or MSYS2 with CXXEXTRA=-DMINGW).
#   bash runOverflowTest.sh                       the version in ../../GetDecicsSrc
#   SRC=/path/to/polDiscTest_cpu.cpp bash runOverflowTest.sh      another version, e.g. a checkout of an older commit
#   CXXEXTRA="-fsanitize=undefined -fno-sanitize-recover" bash runOverflowTest.sh    also report any signed-integer overflow
# Needs g++ and the GMP library and headers.  Exit status 0: every case got its expected verdict.
set -e
HERE="$(cd "$(dirname "$0")" && pwd)"
SRC="${SRC:-$HERE/../../GetDecicsSrc/polDiscTest_cpu.cpp}"
OUT="${OUT:-$(mktemp -d)}"
mkdir -p "$OUT"
# The same optimisation level as the Makefiles, and no -fwrapv: the code must not depend on it.
g++ -O3 -Wall $CXXEXTRA -o "$OUT/test_overflow" "$HERE/test_overflow.cpp" "$SRC" -lgmp
"$OUT/test_overflow"
