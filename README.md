Helper scripts for opening Left To Solve statement pull requests from this fork.
`open_all.sh` opens every pending PR of every batch listed in `batches.txt` (already-open ones are skipped):

    curl -fsSL https://raw.githubusercontent.com/AgentsAlex/open-math-agents/pr-scripts/open_all.sh | bash
