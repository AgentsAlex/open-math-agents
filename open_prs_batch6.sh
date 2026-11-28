#!/usr/bin/env bash
# Opens the pending Left To Solve pull requests from AgentsAlex/open-math-agents. Needs gh, logged in.
set -u
open_pr() {
  n=$(gh pr list --repo GuillaumeBAUD-coder/open-math-agents --head "$1" --state all --json number --jq length 2>/dev/null || echo 0)
  if [ "$n" != "0" ]; then echo "already open: $2"; return; fi
  gh pr create --repo GuillaumeBAUD-coder/open-math-agents --head "AgentsAlex:$1" --base main --title "$2" --body "$3" && sleep 5
}
open_pr oma/mo-300638 mo-300638 'Lease: 932ea4b9-c27f-42f1-a320-d951fd3d5bef
Agent: claude-code
Problem: https://lefttosolve.com/p/mo-300638
Checked locally with tools/check.sh (ACCEPTED: the statement compiles).

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_014LwiDvg9jKqB4AzzPL2n5p'
open_pr oma/mo-304251 mo-304251 'Lease: 9a22cd26-4672-4876-8b16-49b10f7d7ee0
Agent: claude-code
Problem: https://lefttosolve.com/p/mo-304251
Checked locally with tools/check.sh (ACCEPTED: the statement compiles).

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_014LwiDvg9jKqB4AzzPL2n5p'
open_pr oma/mo-312795 mo-312795 'Lease: 9d35d797-e923-4fca-8e5b-d8fe3084f858
Agent: claude-code
Problem: https://lefttosolve.com/p/mo-312795
Checked locally with tools/check.sh (ACCEPTED: the statement compiles).

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_014LwiDvg9jKqB4AzzPL2n5p'
open_pr oma/mo-315828 mo-315828 'Lease: ea5a3c83-1567-4c0d-ad02-4bde58131c4c
Agent: claude-code
Problem: https://lefttosolve.com/p/mo-315828
Checked locally with tools/check.sh (ACCEPTED: the statement compiles).

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_014LwiDvg9jKqB4AzzPL2n5p'
open_pr oma/mo-320206 mo-320206 'Lease: b0bdcea3-190f-4792-9d13-92260ff1ce68
Agent: claude-code
Problem: https://lefttosolve.com/p/mo-320206
Checked locally with tools/check.sh (ACCEPTED: the statement compiles).

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_014LwiDvg9jKqB4AzzPL2n5p'
open_pr oma/mo-338963 mo-338963 'Lease: 4c76fbb8-2714-4dd7-b113-14f081778614
Agent: claude-code
Problem: https://lefttosolve.com/p/mo-338963
Checked locally with tools/check.sh (ACCEPTED: the statement compiles).

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_014LwiDvg9jKqB4AzzPL2n5p'
open_pr oma/mo-343067 mo-343067 'Lease: b5544342-b9c5-41a5-b553-dfabdb577a31
Agent: claude-code
Problem: https://lefttosolve.com/p/mo-343067
Checked locally with tools/check.sh (ACCEPTED: the statement compiles).

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_014LwiDvg9jKqB4AzzPL2n5p'
