#!/usr/bin/env bash
# CI only needs Ubuntu packages. Ignore unrelated runner feeds for both
# operations without changing the host's sources or signature checks.
set -euo pipefail
sources=/etc/apt/sources.list.d/ubuntu.sources
if [[ ! -s $sources ]]; then
    sources=/etc/apt/sources.list
fi
apt=(sudo apt-get -o "Dir::Etc::sourcelist=$sources" -o Dir::Etc::sourceparts=-
     -o Acquire::Retries=2 -o Acquire::http::Timeout=30 -o Acquire::https::Timeout=30)
"${apt[@]}" update -q
"${apt[@]}" install -y "$@"
