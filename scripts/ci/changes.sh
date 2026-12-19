#!/bin/bash
# Which CI jobs a pull request needs (ci.yaml, job `changes`), from the files it changes.
#
#   scripts/ci/changes.sh BASE   print code=… and lean=… for the diff BASE...HEAD
#
# code=false  every changed file is documentation (*.md, docs/** except docs/audit/, which the
#             statement audit reads): the Rust and Lean jobs are skipped.
# lean=false  nothing under lean/ or the other inputs of the Lake build changed: the jobs that
#             only test Lean modules (lean-tests) are skipped. The `lean` job itself still runs
#             when code=true (the Rust jobs need its build); with lean/ unchanged it restores
#             main's build of the same sources and lake has nothing to do.
# heavy=false a pull request runs no heavy regressions (rel-extended); ci.yaml turns them on
#             for the label `full-verification`, nightly and by hand.
# An empty or unreadable diff counts as a change to everything.
set -euo pipefail
base=${1:?usage: changes.sh BASE}
if ! files=$(git diff --name-only "$base"...HEAD) || [ -z "$files" ]; then
  printf 'code=true\nlean=true\nheavy=false\n'; exit 0
fi
code=false lean=false heavy=false
# grep reads a here-string, not a pipe: with pipefail, `printf … | grep -q` fails when grep exits at
# the first match while printf is still writing (SIGPIPE), which a large diff makes likely, and the
# job would then be skipped as if nothing had changed.
if grep -qvE '(\.md$|^docs/)' <<<"$files" || grep -qE '^docs/audit/' <<<"$files"; then
  code=true
fi
# The Lake build's inputs (lean/lakefile.toml: the `Examples` and `LeanExamples` srcDirs, the `deployExamples`
# input_dir) and CI itself.
if grep -qE '^(lean/|examples/deployment/|examples/equivalence/|tests/regression/equivalence/|benchmarks/optimization/person/elf/|examples/lean/|benchmarks/memory-safety/musl-rv64/lean/|\.github/|scripts/ci/)' <<<"$files"; then
  lean=true
fi
printf 'code=%s\nlean=%s\nheavy=%s\n' "$code" "$lean" "$heavy"
