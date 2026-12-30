#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# Build the proofs and print the two declarations with their dependencies.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

for source in FreeFlags.lean FreeFlags/Defs.lean FreeFlags/Main.lean \
              RegistrySolution.lean PrintAxioms.lean; do
  if [[ ! -s "$source" ]]; then
    printf 'Missing or empty source file %s\n' "$source" >&2
    exit 1
  fi
done

if [[ -f FROZEN_STATEMENTS_SHA256SUMS ]]; then
  sha256sum --check FROZEN_STATEMENTS_SHA256SUMS
fi

# Only the independent statement file may contain open proof bodies.
find . \( -name .lake -o -name .git \) -prune -o -type f -name '*.lean' -print0 |
  while IFS= read -r -d '' file; do
    forbidden='admit|native_decide|unsafe|extern|implemented_by|csimp|debug\.skipKernelTC'
    forbidden+='|^[[:space:]]*((public|private|protected|noncomputable)[[:space:]]+)*axiom'
    if [[ "$file" != ./RegistryChallenge.lean ]]; then
      forbidden+='|sorry'
    fi
    status=0
    grep -nHEw -- "$forbidden" "$file" || status=$?
    if (( status != 1 )); then
      printf 'Source check failed for %s\n' "$file" >&2
      exit 1
    fi
  done

lake build FreeFlags RegistrySolution
lake env lean PrintAxioms.lean
