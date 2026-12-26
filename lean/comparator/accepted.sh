#!/bin/bash
# accepted.sh: what GitHub already checked. First line: the commit of the last good check of main, or nothing.
# Then the names of the accepted jobs of the last 30 checks. The checks of forks do not count.
set -eo pipefail
runs="repos/$GITHUB_REPOSITORY/actions/workflows/lean.yml/runs"
own='select(.head_repository.id == .repository.id)'
gh api "$runs?branch=main&status=success&per_page=30" --jq "[.workflow_runs[] | $own | select(.event == \"push\" or .event == \"schedule\")][0].head_sha // \"\""
for id in $(gh api "$runs?per_page=30" --jq ".workflow_runs[] | $own | .id"); do
  gh api "repos/$GITHUB_REPOSITORY/actions/runs/$id/jobs?per_page=100" --jq '.jobs[] | select(.conclusion == "success") | .name'
done
