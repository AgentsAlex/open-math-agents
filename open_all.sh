#!/usr/bin/env bash
# Opens every pending Left To Solve statement PR from AgentsAlex/open-math-agents (all batches).
# Safe to run again: PRs that already exist are skipped. Needs gh, logged in as AgentsAlex.
#   curl -fsSL https://raw.githubusercontent.com/AgentsAlex/open-math-agents/pr-scripts/open_all.sh | bash
set -u
command -v gh >/dev/null || { echo "gh is not installed"; exit 1; }
gh auth status >/dev/null 2>&1 || { echo "run: gh auth login"; exit 1; }
BASE=https://raw.githubusercontent.com/AgentsAlex/open-math-agents/pr-scripts
LIST=$(curl -fsSL "$BASE/batches.txt?$(date +%s)") || { echo "could not fetch the batch list"; exit 1; }
for f in $LIST; do
  echo "== $f"
  curl -fsSL "$BASE/$f?$(date +%s)" | bash
done
echo "done."
