#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
agda --version
check=(agda --no-libraries --safe -i src -i test)
"${check[@]}" test/Positive.agda

# Check every fixture in isolation. A parser, scope or infrastructure failure
# must never be mistaken for the type error under test.
reject() {
  local name=$1 diagnostic=$2 source="test/negative/$1.agda" output status
  if output=$("${check[@]}" -i test/negative "$source" 2>&1); then
    echo "Unexpectedly accepted: $source" >&2
    exit 1
  else
    status=$?
  fi
  if [[ $status -ne 42 || $output != *"$name.agda:"* || $output != *"$diagnostic"* ]]; then
    printf 'Unexpected diagnostic for %s (exit %d):\n%s\n' "$source" "$status" "$output" >&2
    exit 1
  fi
  printf 'Expected rejection: %s\n' "$name"
}

for source in test/negative/*.agda; do
  name=$(basename "$source" .agda)
  case "$name" in
    ToughPassive|ToughIntransitive|ToughSaturated) reject "$name" 'No instance of type NonSubject closed' ;;
    SubjectControlExpletive|RaisingMismatch) reject "$name" 'weather != referential' ;;
    ObjectControlExpletive) reject "$name" 'existential != referential' ;;
    ObjectRaisingMismatch) reject "$name" 'weather != existential' ;;
    UnfilledGap) reject "$name" 'direct-object != closed' ;;
    SelectionViolation) reject "$name" 'false != true' ;;
    *) echo "Missing expected diagnostic for $source" >&2; exit 1 ;;
  esac
done
echo 'All positive and negative checks passed.'
