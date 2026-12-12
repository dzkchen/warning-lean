#!/bin/sh
set -eu
cd "$(dirname "$0")/.."

status=0

lean_files() {
  find . -path ./.lake -prune -o -name '*.lean' -print
}

if lean_files | xargs grep -nwE 'sorry|admit'; then
  echo "audit: sorry or admit in the files above" >&2
  status=1
fi

decl='^[[:space:]]*(@\[[^]]*\][[:space:]]*)?((private|protected|noncomputable|unsafe|partial|nonrec)[[:space:]]+)*axiom[[:space:]]'
if lean_files | xargs grep -nE "$decl"; then
  echo "audit: axiom declaration in the files above" >&2
  status=1
fi

if ! lake env lean scripts/Audit.lean; then
  echo "audit: the Lean checks above failed (axioms or coverage)" >&2
  status=1
fi

if [ "$status" -eq 0 ]; then
  echo "audit: passed"
fi
exit $status
