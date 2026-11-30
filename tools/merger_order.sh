# Recovery uses a durable queue row even when the ordering trial is off.
# The open lease keeps the worker visible to the ordering check when enabled.
prepare_merger_order() {
  [[ -d "$ORDER_ROWS" ]] || mkdir -p "$ORDER_ROWS" || return 1
  [[ -n "$ORDER_DIR" && -d "$ORDER_DIR" ]] || ORDER_DIR=$(mktemp -d "$ROOT/merger-order.XXXXXXXX")
}

reserve_merger_turn() {
  local key=$2 row=$1
  [[ "$key" =~ ^[A-Za-z0-9][A-Za-z0-9_.-]*$ ]] || return 1
  prepare_merger_order || return 1
  ORDER_SEQ=$((ORDER_SEQ + 1))
  printf -v OMA_ORDER_TICKET '%s/%012d.lock' "$ORDER_DIR" "$ORDER_SEQ"
  exec {ORDER_FD}>"$OMA_ORDER_TICKET" || return 1
  if flock -x "$ORDER_FD" &&
      printf '%s\n' "$row" > "$ORDER_ROWS/.$key.tmp" && mv "$ORDER_ROWS/.$key.tmp" "$ORDER_ROWS/$key"; then
    return 0
  fi
  exec {ORDER_FD}>&-
  rm -f -- "$OMA_ORDER_TICKET" "$ORDER_ROWS/.$key.tmp"
  return 1
}
finish_ordered_review() {
  local status=$?
  rm -f -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path" "$OMA_ORDER_TICKET"
  if [[ $status == 0 && $ORDER_RETRY == 0 ]]; then
    # Workers finish independently. Only the local receipt snapshot takes an
    # exclusive lock. A failed lock leaves the original row available to retry.
    ( flock -s -w 30 9 && rm -f -- "${OMA_WRITER_TURN:-$ORDER_ROW}" "$ORDER_ROW" ) 9>> "$ROOT/review-checkpoint.lock"
  fi
}
# A batch row whose trusted verdict file (batch/<id>/verdict.json, written by tools/batch_verdicts.sh) is not on this
# runner. A cold runner reloads only the verdicts of the last 3 hours before it took over (FLOOR), plus the runs listed
# in .github/merger-batch-recovery. Any other row was retried for ever: on 30 Nov 2,178 saved rows (about 850 accepted
# proofs of open PRs) were neither merged nor checked again, since the census skips heads that are still queued.
# - the head already has its verdict: the row is acknowledged (it only names a verdict; the title comes from the
#   trusted artifact that produced the row);
# - the verdict predates FLOOR and no unexpired recovery entry names its run: no artifact can arrive here any more.
#   The row is dropped and its run marker kept, so the next census lists the head in recheck.tsv and the batch checker
#   gives it a new verdict (a new row);
# - otherwise the row stays for a later retry (ORDER_RETRY), as before.
missing_batch_verdict() {  # $1 row id, $2 head, $3 attempt, $4 url, $5 title
  local id=$1 sha=$2 att=$3 url=$4 title=$5 pr="" run="" when="" upd="" entry expiry extra now covered=0
  now=${EPOCHSECONDS:-$(date -u +%s)}
  if [[ $title =~ ^batch\ \#([1-9][0-9]*)$ ]]; then pr=${BASH_REMATCH[1]}; fi
  if [[ -n $pr && $sha =~ ^[0-9a-f]{40}$ && ( $id == "b$pr-${sha:0:12}" || $id =~ ^b$pr-${sha:0:12}-r[1-9][0-9]*$ ) ]]; then
    if [[ -e "$ROOT/done/pr.$pr.$sha" ]]; then
      echo "$(date -u +%H:%M:%S) #$pr row $id.$att: head already given, saved batch row acknowledged" >> "$ROOT/vlog.txt"
      return 0
    fi
    if [[ $url =~ ^https://github\.com/[^/]+/[^/]+/actions/runs/([1-9][0-9]*)\#pr- ]]; then run=${BASH_REMATCH[1]}; fi
    if [[ -n ${ORDER_ROW:-} && -r $ORDER_ROW ]]; then IFS=$'\t' read -r _ _ _ _ upd _ < "$ORDER_ROW" || upd=""; fi
    if [[ $upd =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ ]]; then when=$(date -u -d "$upd" +%s 2>/dev/null) || when=""; fi
    if [[ -n $run && $when =~ ^[1-9][0-9]*$ && ${START:-} =~ ^[1-9][0-9]*$ ]] && (( when < START - 10800 )); then
      if [[ -r "$ROOT/base/.github/merger-batch-recovery" ]]; then
        while read -r entry expiry extra; do
          if [[ $entry == "$run" && $expiry =~ ^[1-9][0-9]{9}$ && -z $extra ]] && (( now < expiry )); then covered=1; fi
        done < "$ROOT/base/.github/merger-batch-recovery"
      fi
      if (( ! covered )); then
        echo "$(date -u +%H:%M:%S) #$pr row $id.$att: batch verdict of $upd (run $run) cannot be reloaded on this runner, left to the census for a new check" >> "$ROOT/vlog.txt"
        return 0
      fi
    fi
  fi
  if [[ ! -e "$ROOT/noart/b.$id.$att" ]]; then
    mkdir -p "$ROOT/noart" && touch "$ROOT/noart/b.$id.$att"
    echo "$(date -u +%H:%M:%S) row $id.$att: batch verdict not on this runner yet, kept for a retry" >> "$ROOT/vlog.txt"
  fi
  # On a fresh runner the saved row can arrive before its trusted artifact.
  # Let the ordinary batch poll hydrate the artifact and submit the row again.
  rm -f "$ROOT/done/$id.$att"
  if [[ -n ${ORDER_ROW:-} ]]; then ORDER_RETRY=1; fi
  return 0
}
ordered_verdict() {
  export OMA_ORDER_TICKET OMA_ORDER_MODE
  ORDER_ROW="$ORDER_ROWS/$1.$3"; ORDER_RETRY=0
  if [[ -n ${ROOT:-} ]]; then export OMA_WRITER_TURN="$ROOT/writer-turns/$1.$3"; fi
  trap finish_ordered_review EXIT
  verdict "$@"
}
review_order_mode() {
  # A timed trial stops admitting accelerated work on expiry. Older workers keep
  # their settings through completion. Missing or malformed instructions turn it off.
  local mode="" expiry="" rest=""
  OMA_ORDER_MODE=off; ORDER_END=0
  [ -n "$ORDER_DIR" ] && [ -r "$ROOT/base/.github/merger-review-order" ] || return 0
  read -r mode expiry rest < "$ROOT/base/.github/merger-review-order" || return 0
  [[ -z "$rest" ]] || return 0
  if [[ "$mode" = observe && -z "$expiry" ]]; then OMA_ORDER_MODE=observe; fi
  if [[ "$mode" = use && "$expiry" =~ ^[1-9][0-9]{9}$ ]] && (( NOW < expiry )); then
    OMA_ORDER_MODE=use; ORDER_END=$expiry
    # An already running classic worker has no lease. Admit new work in
    # observation mode until every such worker finishes, without draining the queue.
    local slot
    for slot in "${!SPID[@]}"; do
      if [[ -n "${SPID[$slot]:-}" && -z "${SLOT_TICKET[$slot]:-}" ]] && kill -0 "${SPID[$slot]}" 2>/dev/null; then
        OMA_ORDER_MODE=observe; break
      fi
    done
  fi
}

# New reviews stop coalescing on expiry. While a trial worker is still running,
# continue to respect its turn on the same path without stopping other files.
finish_trial_mode() {
  if [[ "$OMA_ORDER_MODE" = off || "$OMA_ORDER_MODE" = observe ]]; then
    local slot
    for slot in "${!SLOT_FAST[@]}"; do
      if [[ -n "${SPID[$slot]:-}" ]] && kill -0 "${SPID[$slot]}" 2>/dev/null; then
        OMA_ORDER_MODE=settle; break
      fi
    done
  fi
}

# Heads to give their verdict again: .github/merger-redo.tsv on main, one "<pr> <head sha> <expiry, unix time>" per
# line (# comments). For a head the merger marked as given (done/pr.<n>.<head>, and <run>.<attempt> for its run) whose
# verdict never reached the pull request (#152117: accepted PRs of 29 Nov ~12:00-13:15, never merged, never
# commented; the markers made every later look, a check re-run included, a no-op). Once per PR and head
# (done/redo.<n>.<head>, saved with the state like every marker), the merger itself drops the head's marker and the
# run markers of its completed check-proof runs and queues those runs again. The verdict then takes the ordinary path:
# filing order, trusted re-lint, duplicate, shortest-proof and filed-early rules, and a rejection already reported is
# not repeated (the old-run comment check in verdict()). A head with no check-proof run (the batch checker answered it)
# only loses its marker: the next census lists it for a new check (recheck.tsv while its b<n>-<head>.3 marker stays,
# else as an unanswered head); so does a run whose artifact cannot be read (verdict() leaves it to the batch checker).
# An entry counts only before its expiry and at most 2 days ahead; a head a worker holds a row for waits for it.
# An optional fourth column r<k> makes a new round (its own once-marker, done/redo.<n>.<head>.r<k>): for a head that
# must be released again after a release whose verdict was lost too. One API read per entry, REDO_PER_PASS per pass.
release_redo_heads() {  # $1 now
  local control="$ROOT/base/.github/merger-redo.tsv" now=$1 pr head expiry round extra rows id att n acted=0 was key
  [[ -r $control ]] || return 0
  while read -r pr head expiry round extra; do
    [[ $pr =~ ^[1-9][0-9]{0,8}$ && $head =~ ^[0-9a-f]{40}$ && $expiry =~ ^[1-9][0-9]{9}$ && -z $extra ]] || continue
    [[ -z $round || $round =~ ^r[1-9][0-9]?$ ]] || continue
    (( now < expiry && expiry <= now + 172800 )) || continue
    key="redo.$pr.$head${round:+.$round}"
    [[ -e "$ROOT/done/$key" ]] && continue
    (( acted < ${REDO_PER_PASS:-20} )) && [[ ! -e "$ROOT/budget_low" ]] || break
    if [[ -d $ORDER_ROWS ]] && grep -rqsF -- "$head" "$ORDER_ROWS"; then continue; fi
    rows=$(gh api "repos/$REPO/actions/workflows/check-proof.yml/runs?head_sha=$head&status=completed&per_page=100" \
      --jq ".workflow_runs[] | select(.conclusion != \"cancelled\" and .head_sha == \"$head\" and .display_title == \"check-proof #$pr\") | $JQ_RUN") || continue
    acted=$((acted + 1))
    # The once-marker comes first: an interruption after it leaves the head as it was, never released twice.
    touch "$ROOT/done/$key" || continue
    was="not marked given"; [[ -e "$ROOT/done/pr.$pr.$head" ]] && was="marked given"
    rm -f -- "$ROOT/done/pr.$pr.$head" || continue
    n=0
    while IFS=$'\t' read -r id _ att _; do
      [[ $id =~ ^[1-9][0-9]*$ && $att =~ ^[1-9][0-9]*$ ]] || continue
      rm -f -- "$ROOT/done/$id.$att" "$ROOT/noart/$id.$att" "$ROOT/noart/c.$id.$att"; n=$((n + 1))
    done <<< "$rows"
    if (( n )); then
      printf '%s\n' "$rows" | spool
      echo "$(date -u +%H:%M:%S) #$pr head ${head:0:12}: redo${round:+ $round} ($was), $n check-proof run(s) queued again" >> "$ROOT/vlog.txt"
    else
      echo "$(date -u +%H:%M:%S) #$pr head ${head:0:12}: redo${round:+ $round} ($was), no check-proof run, left to the batch census" >> "$ROOT/vlog.txt"
    fi
  done < <(sed 's/#.*//' "$control")
  (( acted == 0 )) || echo "merger: redo released $acted head(s) listed in .github/merger-redo.tsv"
}
