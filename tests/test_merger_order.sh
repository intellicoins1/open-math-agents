#!/usr/bin/env bash
# An unknown predecessor holds both candidates. Once it publishes its path, an
# unrelated writer can proceed. If it dies the kernel releases the lease.
set -eu -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
source "$root/tools/merger_order.sh"
ORDER_DIR=$(mktemp -d); ORDER_SEQ=0
trap 'rm -rf "$ORDER_DIR"' EXIT
ORDER_ROWS="$ORDER_DIR/rows"; mkdir "$ORDER_ROWS"
reserve_merger_turn "fixture" 1.1
first=$OMA_ORDER_TICKET
verdict() { read -r _ < "$ORDER_DIR/release"; }
mkfifo "$ORDER_DIR/release"
OMA_ORDER_MODE=use; ordered_verdict 1 fake 1 & owner=$!
exec {ORDER_FD}>&-
reserve_merger_turn "fixture" 2.1
second=$OMA_ORDER_TICKET
wait_for_turn() { python3 -I "$root/tools/merger_turn.py" use "$second" "$1"; }
wait_for_turn proofs/other.lean & independent=$!
wait_for_turn proofs/one.lean & competing=$!
sleep 0.3
kill -0 "$independent"; kill -0 "$competing"
printf 'proofs/one.lean\n' > "$first.path.tmp"; mv "$first.path.tmp" "$first.path"
await_exit() {
  for _ in {1..60}; do if ! kill -0 "$1" 2>/dev/null; then wait "$1"; return; fi; sleep 0.1; done
  return 1
}
await_exit "$independent"
kill -0 "$competing"
kill -KILL "$owner"; wait "$owner" 2>/dev/null || true
await_exit "$competing"
exec {ORDER_FD}>&-
# Check the actual control reader through a warm transition and expiry.
ROOT=$ORDER_DIR; mkdir -p "$ROOT/base/.github" "$ROOT/done" "$ROOT/spool"
NOW=1900000000; declare -A SPID=() SLOT_TICKET=()
control="$ROOT/base/.github/merger-review-order"
review_order_mode; [[ $OMA_ORDER_MODE = off ]]
echo 'use nonsense' > "$control"; review_order_mode; [[ $OMA_ORDER_MODE = off ]]
echo observe > "$control"; review_order_mode; [[ $OMA_ORDER_MODE = observe ]]
echo 'use 1900000030' > "$control"; SPID[1]=$$
review_order_mode; [[ $OMA_ORDER_MODE = observe ]]
SLOT_TICKET[1]=$first; review_order_mode; [[ $OMA_ORDER_MODE = use ]]
NOW=1900000030; review_order_mode; [[ $OMA_ORDER_MODE = off ]]
declare -A SLOT_FAST=([1]=1)
finish_trial_mode; [[ $OMA_ORDER_MODE = settle ]]
unset 'SLOT_FAST[1]'; review_order_mode; finish_trial_mode; [[ $OMA_ORDER_MODE = off ]]

# Recover the confirmed and provisional markers from an interrupted snapshot.
ORDER_ROWS="$ROOT/review-rows"; mkdir "$ORDER_ROWS" "$ROOT/snapshot"
head=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
row=$(printf '%s\t%s\t1\tlink\twhen\tsuccess\tcheck-proof #12' 123 "$head")
echo "$row" > "$ORDER_ROWS/123.1"; printf '123.1\nother.1\n' > "$ROOT/snapshot/done.list"
echo another > "$ROOT/snapshot/queue.tsv"
python3 -I "$root/tools/merger_turn.py" checkpoint "$ORDER_ROWS" "$ROOT/snapshot"
[[ $(head -1 "$ROOT/snapshot/queue.tsv") = "$row" && $(cat "$ROOT/snapshot/done.list") = other.1 ]]
python3 -I "$root/tools/merger_turn.py" checkpoint "$ORDER_ROWS" "$ROOT/snapshot"
[[ $(wc -l < "$ROOT/snapshot/queue.tsv") -eq 2 ]]
touch "$ROOT/done/123.1"; touch -t 202001010000 "$ORDER_ROWS/123.1"
now=$(date +%s)
python3 -I "$root/tools/merger_turn.py" recover "$ROOT" "$now" 123.1
[[ -f "$ROOT/done/123.1" ]]
python3 -I "$root/tools/merger_turn.py" recover "$ROOT" "$now"
[[ ! -e "$ROOT/done/123.1" && $(cat "$ROOT"/spool/c.*) = "$row" && -s "$ORDER_ROWS/123.1" ]]
python3 -I "$root/tools/merger_turn.py" recover "$ROOT" "$now"
[[ $(ls "$ROOT"/spool/c.* | wc -l) -eq 1 ]]
touch "$ROOT/done/pr.12.$head"
python3 -I "$root/tools/merger_turn.py" recover "$ROOT" "$now"
[[ -s "$ORDER_ROWS/123.1" ]]
# Only the trusted worker can acknowledge this row, including an already-done head.
verdict() { return 0; }
reserve_merger_turn "$row" 123.1
ordered_verdict 123 fake 1 & ack=$!
exec {ORDER_FD}>&-
wait "$ack"; [[ ! -e "$ORDER_ROWS/123.1" ]]
# Keep all failed attempts eligible. Each must get a retry even when the
# earliest run IDs have already failed again by the next sweep.
rm -f "$ROOT"/spool/c.*
for n in {101..124}; do
  printf '%s\t%s\t1\tlink\twhen\tsuccess\tcheck-proof #%s\n' "$n" "$head" "$n" > "$ORDER_ROWS/$n.1"
  touch -t 202001010000 "$ORDER_ROWS/$n.1"
done
for pass in 1 2 3; do
  python3 -I "$root/tools/merger_turn.py" recover "$ROOT" "$now"
  retries=("$ROOT"/spool/c.*)
  [[ ${#retries[@]} -eq 8 ]]
  for retry in "${retries[@]}"; do
    n=$(cut -f1 "$retry")
    echo "$n" >> "$ROOT/rotation"
    touch -t 202001020000 "$ORDER_ROWS/$n.1"
    rm "$retry"
  done
done
[[ $(sort -u "$ROOT/rotation" | wc -l) -eq 24 ]]

# Observe the lease at the first PR read in the real worker. A closed PR
# lets the worker finish through its normal path without touching GitHub.
(
  cd "$ROOT"
  mkdir -p work_2/artifact
  cd work_2
  echo 12 > artifact/pr.txt
  export OMA_ORDER_TICKET="$first" OMA_ORDER_MODE=use GITHUB_WORKSPACE="$ROOT" REPO=owner/repo
  gh() {
    [[ $# == 2 && $1 == api && $2 == repos/owner/repo/pulls/12 ]] || return 1
    if [[ -f $OMA_ORDER_TICKET.path ]]; then cat "$OMA_ORDER_TICKET.path"; else echo waiting; fi > observed
    echo '{"state":"closed"}'
  }
  export -f gh
  policy="$ROOT/base/.github/merger-early-rejections"
  check_early() {
    rm -f "$OMA_ORDER_TICKET.path" observed
    printf '%s\n' "$1" > artifact/verdict.json
    bash "$root/tools/verdict_one.sh" >/dev/null
    [[ $(cat observed) == "$2" ]]
  }
  rejection='{"verdict":"rejected"}'
  check_early "$rejection" waiting
  echo 'use 2 4102444800' > "$policy"
  check_early "$rejection" none
  for artifact in '{"verdict":"accepted"}' '{"verdict":"fault"}' '{}' 'broken' $'{}\n{"verdict":"rejected"}'; do
    check_early "$artifact" waiting
  done
  OMA_ORDER_MODE=observe check_early "$rejection" waiting
  for setting in 'use 1 4102444800' 'use 2 1000000000' 'use 2 4102444800 extra'; do
    echo "$setting" > "$policy"
    check_early "$rejection" waiting
  done
)
# A saved batch row without its trusted verdict file (issue #150007). The real verdict() from merger_loop.sh decides:
# acknowledged when the head is given, released to the census when no artifact can reach this runner, kept otherwise.
(
  eval "$(sed -n '/^verdict() {/,/^}/p' "$root/tools/merger_loop.sh")"
  ROOT="$ORDER_DIR/stranded"; ORDER_ROWS="$ROOT/review-rows"; ORDER_DIR="$ROOT/tickets"; ORDER_SEQ=0
  mkdir -p "$ROOT/done" "$ROOT/spool" "$ROOT/base/.github" "$ROOT/base_1" "$ORDER_ROWS" "$ORDER_DIR"
  START=1900000000
  recovery="$ROOT/base/.github/merger-batch-recovery"
  url=https://github.com/owner/repo/actions/runs/4242
  stranded_case() {  # $1 PR, $2 verdict time, $3 row id (default: the one batch_verdicts.sh makes)
    local pr=$1 sha id row child
    sha=$(printf '%040x' "$pr"); id=${3:-b$pr-${sha:0:12}}
    row=$(printf '%s\t%s\t3\t%s#pr-%s-%s\t%s\tsuccess\tbatch #%s\tbatch' "$id" "$sha" "$url" "$pr" "${sha:0:12}" "$2" "$pr")
    reserve_merger_turn "$row" "$id.3"; touch "$ROOT/done/$id.3"
    ordered_verdict "$id" "$sha" 3 "$url#pr-$pr-${sha:0:12}" 0 1 success "batch #$pr" batch & child=$!
    exec {ORDER_FD}>&-
    wait "$child"
    CASE_ID=$id
  }
  kept() { [[ -s "$ORDER_ROWS/$CASE_ID.3" && ! -e "$ROOT/done/$CASE_ID.3" ]]; }
  released() { [[ ! -e "$ORDER_ROWS/$CASE_ID.3" && -e "$ROOT/done/$CASE_ID.3" ]]; }
  old=2026-11-29T14:07:22Z; recent=$(date -u -d "@$(( START - 600 ))" +%FT%TZ)
  # the head already has its verdict: acknowledged, whatever its age
  touch "$ROOT/done/pr.11.$(printf '%040x' 11)"
  stranded_case 11 "$recent"; released; grep -q 'head already given' "$ROOT/vlog.txt"
  # a recent verdict can still be reloaded by the batch poll: kept, logged once
  stranded_case 12 "$recent"; kept
  stranded_case 12 "$recent"; kept; [[ $(grep -c "row $CASE_ID.3: batch verdict not on this runner yet" "$ROOT/vlog.txt") == 1 ]]
  # older than the reload window and no recovery entry: released to the census (the run marker stays for it)
  stranded_case 13 "$old"; released; grep -q "#13 row $CASE_ID.3: .* left to the census" "$ROOT/vlog.txt"
  # an unexpired recovery entry for its run keeps it; an expired one, another run or a malformed line does not
  echo "4242 $(( $(date +%s) + 3600 ))" > "$recovery"; stranded_case 14 "$old"; kept
  for setting in "4242 $(( $(date +%s) - 60 ))" "4243 $(( $(date +%s) + 3600 ))" "4242 $(( $(date +%s) + 3600 )) extra"; do
    echo "$setting" > "$recovery"; stranded_case 15 "$old"; released
  done
  # a row whose id does not match its title and head is only ever kept, even when that head is given
  touch "$ROOT/done/pr.16.$(printf '%040x' 16)"
  stranded_case 16 "$old" "b99-$(printf '%040x' 16 | cut -c1-12)"; kept
  # recover(): saved batch rows whose verdict file has arrived go back first and outside the allowance of 8
  rm -rf "$ORDER_ROWS" "$ROOT"/spool/c.*; mkdir "$ORDER_ROWS"
  for n in {201..230}; do
    sha=$(printf '%040x' "$n"); id="b$n-${sha:0:12}"
    printf '%s\t%s\t3\t%s#pr-%s-%s\t%s\tsuccess\tbatch #%s\tbatch\n' "$id" "$sha" "$url" "$n" "${sha:0:12}" "$old" "$n" > "$ORDER_ROWS/$id.3"
    touch -t 202001010000 "$ORDER_ROWS/$id.3"
    if (( n > 220 )); then mkdir -p "$ROOT/batch/$id"; echo '{"verdict":"accepted"}' > "$ROOT/batch/$id/verdict.json"; fi
  done
  python3 -I "$root/tools/merger_turn.py" recover "$ROOT" "$(date +%s)"
  [[ $(cat "$ROOT"/spool/c.* | wc -l) == 18 ]]
  [[ $(cat "$ROOT"/spool/c.* | cut -f7 | sed 's/batch #//' | awk '$1 > 220' | wc -l) == 10 ]]
  [[ $(ls "$ORDER_ROWS" | wc -l) == 30 ]]
)
echo 'Verified ordering, observation, trial expiry, recovery of an interrupted review, and stranded batch rows.'
