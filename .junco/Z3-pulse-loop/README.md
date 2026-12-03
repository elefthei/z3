# Local Pulse proof-checker loop

The private proof factory (`continuous.yml`, `continuous.ts`) has two independent lanes. One runs Z3 on the [bench regression workflow’s](https://github.com/Z3Prover/bench/actions/runs/42064291043) six cohorts and saves native proof terms. The other builds the Pulse checker and feeds compiler failures or measured checker gaps to ProofAuthor. Each completion returns a `next-target` credit to the same graph. A rejected edit is not a proof, and a slow checker build does not block certificate production.

`bun run loop --allow-paid` starts **fresh**: it deletes the previous factory’s private source, proof edits, proofs, worker scratch and SQLite trace, and checks out the current tip of `Z3Prover/z3:feat/fstar-independent-proof-checker` as the reviewed upstream and parent. No fork, rebase, backup or resume. The proof lane first builds its own Z3 from that tip into `state/solver`. This entry point requires provisioned `PULSE_DISCOVERY_ASSETS`, `FSTAR_EXE`, and `Z3_PULSE_LOOP_MODEL_STORE`. Use the installed `z3-proof-factory.service` for automatic restart, not a second manual instance.

The checker lane follows that branch’s CI: a strict build of the checker dependency closure (no `-RunTests`), plus strict verification of every registered test module a candidate edits. Every Monitor card between `Factory`, `Record` and the sink is task-shaped: click it for the readable result (proof terms with paths and hashes, baseline outcome, measured gaps, ProofAuthor assignment, round verdict) and the lane’s next step. If the checker lane hits an ambiguous failure it suspends, and the service restarts fresh after 15 minutes.

When a checker round is `verified` (strict build, edited tests and all 242 control cases pass), `Record` pushes it to PR #11947 before crediting `Factory` for the next regression. It fetches `elefthei/z3:pr/continuous-pulse-proof-factory`, cherry-picks every private commit not yet pushed as one commit, and pushes a fast-forward with the operator’s `gh` login. The private repository stays remote-free; `state/publish` is the only clone with credentials. The push result is the second line of the `next-target` card. A conflict or rejected push is reported there and retried with the next verified round.

Open `http://127.0.0.1:3000/` for the Monitor. It serves the live SQLite stream and retains a bounded recent event window. The listener binds `0.0.0.0` without authentication; use a trusted network or firewall. Inspect `/btrfs/z3-proof-factory/state/certificates/<ordinal>/receipt.json` for actual coverage; `work/cases.jsonl` maps SMT inputs and query ordinals to full content-addressed proof terms. Six recent cohorts plus one complete example are retained. `proved` means a saved UNSAT proof term with a matched independent-process verdict; `proofChecked` counts terms additionally replayed by the native finite-field checker. Neither count is a Pulse `ACCEPT` or a claim that the solver is universally correct.

The [2026-12-03 proof checkpoint](proof-checkpoints/2026-12-03/) contains the retained public-input proof terms themselves, their per-query index and verification instructions, and the proof-author candidate patch.

`wf.ts` remains the finite strict checker and explicit legacy publication CLI.

## Run

Requires Linux, a writable Btrfs mount with `user_subvol_rm_allowed`, Bun, a built Junco checkout and frontend client, `pwsh`, CMake/C++/GMP, Python, the pinned F* release, and the `aeneas` OCaml 5.3.0 switch with `ocamlfind` and `zarith`. `bun run link` uses `$JUNCO` or `$HOME/git/junco`. Grafana must already serve its Junco Prometheus datasource on port 8000. The workflow never owns that service.

```sh
cd .junco/Z3-pulse-loop
bun run link
FSTAR_EXE=/absolute/path/to/pinned/fstar.exe bun run check   # private fixtures, no paid requests
bun run wf.ts --prepare           # build/diagnose/select only; item ID on stdout
bun run wf.ts --once --allow-paid # at most one graph; no idle or crash retry
bun run loop --allow-paid         # fresh private factory; use systemd for automatic restart
```

For automatic restart, install `z3-proof-factory.service` in `~/.config/systemd/user/`. Set the three factory paths listed above as `NAME=/absolute/path` entries in a private `~/.config/z3-proof-factory.env`. The unit assumes a checkout at `~/.local/state/z3-proof-factory-src/z3`; override `WorkingDirectory` if needed. After provisioning, run `systemctl --user daemon-reload` and `systemctl --user enable --now z3-proof-factory.service` **instead of** the manual loop. Each restart discards the previous factory run, and starting the service permits paid agent calls.

The compiler fixtures require the Linux v2026.10.25 F* executable, writable Btrfs, and a CMake build of this checkout at `../build` relative to the repository root (`cmake -S . -B ../build && cmake --build ../build --parallel`). They do not substitute a system solver.

Use `--prepare` and `--once` directly, not through the factory. For those finite commands the `record-settled` FIFO carries the current verdict to the root sink. The continuous service uses a separate streaming graph; its sink never signals campaign completion.

Use `syntax.parse(text, {sourceName:'wf.yml'})` to load the literal workflow. Measurement preparation and execution use `graphHash` of that same parsed document. `JUNCO_GRAPH_RUN_DIR` receives a completion receipt only after successful verification and cleanup.

- `Z3_PULSE_LOOP_REPO`: read-only local Z3 checkout (default `~/git/z3`). First use fetches its local `origin/master` SHA, or the immutable `Z3_PULSE_LOOP_BASE`, into a separate private repository. Later cycles start at `loop/pulse-local`.
- `Z3_PULSE_LOOP_STATE`: new private state, default `/btrfs/Z3-pulse-loop-local`. Use an owned, real directory with mode 0700. No remotes, reset, clean or migration of previous state. A second owner or unexpected dirty tree is an error: inspect the evidence, not `git reset --hard`.
- `Z3_PULSE_LOOP_CORPUS`: clean pinned z3test checkout (default `/btrfs/Z3-pulse-loop/z3test`). Campaign: `91c60596fd6a43de189a1ccba8080a3b48797537`, all 17 `regressions/proofs` and 225 hash-manifest-selected `regressions/smtlib-sample` cases, `Z3_PULSE_LOOP_MAX_CASES=0`.
- `FSTAR_EXE`: local policy uses `/opt/fstar-v2026.09.27/bin/fstar.exe`; PR policy requires the verified `v2026.10.25` release. Both use `OPAMSWITCH=aeneas`.
- `Z3_PULSE_LOOP_MODEL_STORE`: private nonsecret Copilot catalog populated by the installed Pi updater with the saved login. The workflow loads this catalog offline. It checks both contexts, prices and supported thinking before creating agents. OMP's `-1m` suffix is not a Pi model ID. Model-free preparation needs no catalog or login.
- `GRAFANA_URL`: `http://localhost:8000` by default. Startup prints the dashboard URL with its stream selector. The Junco Monitor is at `http://127.0.0.1:3000/`, listening on **all interfaces**. Missing assets, a port collision, or a mismatched Grafana datasource fails startup.
- `<state>/frontend.sqlite` appends the same Monitor event stream across restarts. Read it during a run with `sqlite3 -readonly "$Z3_PULSE_LOOP_STATE/frontend.sqlite" 'SELECT seq, kind, node, body FROM events WHERE session = (SELECT max(session) FROM events) ORDER BY seq'`. Protect the state directory: the log contains raw messages and tool output.

`python3 watch-events.py "$Z3_PULSE_LOOP_EVENT_DB"` follows the SQLite log read-only. It checks every 30 seconds and reports `STALL_SUSPECTED` once an open activation has had no node-local event for five minutes. A subsequent event reports `PROGRESS_RESUMED`; a quiet compiler or tool can be healthy. The watcher does not interrupt work or print payloads.

### PR campaign

`bun run wf.ts --allow-paid --publish-pr=N` binds continuous operation to one existing, open `elefthei:feat/junco-fstar` pull request against `Z3Prover/z3:master`. It is invalid with `--prepare`, `--once`, or graph measurement. A login or `--allow-paid` alone does not enable publication.

The operator supplies a separate private `pr-N-publisher` checkout, the confirmed bootstrap head, and new state `/btrfs/Z3-pulse-loop-pr-N`. The initial seed and acknowledged fork head live in the publisher’s `.git/pulse-binding.json`. Each cycle measures the acknowledged feature after rebasing it on the fetched official trunk. Do not copy another campaign’s queue or evidence. The worker checkout has no remotes, and public updates do not move the operator’s runner checkout.

After `Record` accepts a fully verified change, the same Leader can call `publish_verified` once. The tool takes no arguments. The host checks the archived patch, rebases the feature, and repeats paired verification if its inputs changed. It pushes only the fork ref, with the previously acknowledged OID as its lease. Do not replace that OID to resolve a conflict.

The PR body lists only newly certified pinned inputs and named F* lemmas checked under their declared assumptions. Each row links to a public commit and its source or input. A speedup can advance the PR without adding a claim. The private decision in `result.json` is not a public receipt: check `runs/<iteration>/publication/receipt.json`, the fork ref and the PR. The Git push and body edit are separate operations. Preserve a pending request or intent on exit 78; restarting must not infer authorization from an accepted local commit.

### Fork branch without a PR

`bun run wf.ts --allow-paid --publish-branch=feat/fstar-proofs-junco` targets only `elefthei/z3:feat/fstar-proofs-junco`. The operator first creates that ref at the tested runner commit and initializes a separate `fstar-proofs-junco-publisher` checkout against its exact OID. Use fresh state `/btrfs/Z3-pulse-loop-fstar-proofs-junco`.

Each independently accepted task gives the Leader one publication turn. The host verifies the patch and pushes with an explicit lease; there is no timer, PR, body edit, or claims list. Idle, rejected, and proof-recovery results do not push. If the run parks for review, the branch-mode frontend remains on port 3000 with its event history; no further model work is scheduled.

#### Discovery assets and offline checks

The fixed 17 proofs and 225 manifest cases are the publication control. Discovery is a separate measurement: 25 generated QF_FF, 225 sampled SMT-LIB, 285 extended SMT-LIB, 300 fixed QF_BV, 583 complete F* SMT sessions, then 17 proofs. The two samples reuse verified compressed archives, not an earlier selection. Do not mix discovery rows into the control or publish their logs.

Run provisioning on the host. `PUB` is the canonical bound publisher; `Z3TEST` is the clean pinned checkout. Do not give the discovery agents a GitHub token.

```sh
A=$(dirname "$PUB")/pulse-discovery-assets
# First provision only:
(umask 077; mkdir -m 700 -- "$A" &&
 uv venv --python /usr/bin/python3.12 "$A/venv" &&
 uv pip install --python "$A/venv/bin/python" 'zstandard==0.25.0')
# Also safe on subsequent provisions: existing content must match the pinned bytes.
"$A/venv/bin/python" -IBS cohorts.py provision --assets "$A" --repo "$PUB" --z3test "$Z3TEST"
"$A/venv/bin/python" -IBS cohorts.check.py --assets "$A" --repo "$PUB" --z3test "$Z3TEST"
"$A/venv/bin/python" -IBS discovery-observe.check.py --assets "$A"
bun run discovery.check.ts
bun run target-gate.check.ts
```

The compiler fixture reads the reviewed upstream revision from the current checkout and constructs its own proof-body change. Set `PULSE_RULE_FIXTURE_REPO` only if that revision is in another local clone. It needs no historical campaign output.

The local `--native-fork` publication fixture uses a different proof of the typed `x + 0 = x` obligation and keeps the original test assertions. It does not retry the rejected repair. Its optional `REPRODUCED_OUT` is a read-only compiler output directory, not evidence of success. With that input the fixture seeds only historical `.checked` files whose sealed bytes were also reproduced by strict declaration checks, excluding the edited module. Without it, only the red parent’s ordinary compiler cache is available. Both paths still require the current full build, native tests, all 242 control cases, and separate fork certification.

An interactive target identifies both a **check index** and an **UNSAT callback ordinal**. Batch replay must agree with the scored verdict. An unrelated speedup, timeout, malformed replay, or truncated proof excerpt is not a discharged obligation. Preserve the private reports and their hashes on a conflict.

### Failed upstream proof

The Monitor’s node callout lists each host build command with its live stdout and stderr, Btrfs seed, and marsh staged directory.

A cold or rebased parent that fails F* is not a corpus improvement. `Checkpoint` reserves a recovery only when the host can tie the strict compiler diagnostic to the official source. If other build inputs differ from `master`, the host first reproduces the same failure on the official tree. Infrastructure failures, changed proofs and ambiguous diagnostics do not trigger a repair.

Checkpoint assigns each inherited failure to ProofAuthor as one task, appending the verifier’s reason to its history on each retry, until verified or 99 attempts. The author sees its previous turns and can use only `read_proof` and `edit_proof` on the private checkout. In a nontrivial registered test proof, prepend assertions or parenthesized helper calls to the intact body.

After each return Checkpoint revokes editing access and verifies the actual Git diff, not the report. Original declarations and assertions remain protected. Verification requires the strict build, native tests and all 242 corpus cases.

For a retained failure before PR service startup, use `bun run wf.ts --allow-paid --recover-proof-pr=N` with the bound campaign environment. A closed or merged PR is ineligible. The branch service can reuse a matching failed baseline. A completed, rejected substitution from an older runner stays intact; a direct-edit attempt has a separate reservation under `proof-recovery/<head>/<upstream>/<parent>/direct-edit/<evaluator>/`. A partial or already verified attempt is not permission to retry.

Retries keep the parent captured at iteration start. The verifier seeds each private F* cache from the failed baseline or the preceding attempt; F* checks source and dependency digests. Native Z3 builds stay cold. An F* wall timeout reports the last module being verified, not the C++ compiler’s stderr.

Inspect `attempt.patch`, `after/build.log` and `result.json` in the attempt directory. A verified private proof parks for operator review; it does not promote the patch, advance the fork, or add a public claim. A cancelled attempt, untrusted evidence or configuration conflict is not permission for another paid turn. The explicit `--recover-proof-pr` command remains one-shot.

**Trust boundary:** the worker uses ordinary Btrfs and the operator's Unix UID, not an OS sandbox. The native shell receives a minimal environment, separate home/build scratch and a per-process 1,800 CPU-second limit. Absolute paths and host sockets accessible to that UID remain accessible. Use only an account whose privileges you would give the worker. No agent receives credentials; only the Leader is assigned the bound publication tool. The unauthenticated frontend displays raw messages and tool I/O: use a trusted network. Cgroup pipeline memory is reported only with actual delegation.

## What counts

The host runs `fstar/tools/build_ocaml_checker.ps1 -RunTests` with checkout Z3, the native uninstrumented checker and a pinned external regression harness. Native bridge tests are not the separate in-memory Pulse tests. `ACCEPT` alone certifies a formula. A complete pre-existing failed case can become a work item; missing inputs, failed infrastructure, incomplete diagnostics or an altered evaluator are not improvements. Stats totals are from checker stderr and reported with their case coverage.

Factory passes `-BuildJobs 8` to the checker build script for baseline and candidate builds (`cmake --build … --parallel 8`). This limits C++ compilation; F* still checks modules in dependency order.

The first F* work invocation starts one 120-minute monotonic deadline for the entire checkpoint. Later F* invocations get only the remaining time. This does not change F* or SMT options or put native configuration, linking or corpus runs under GNU timeout. A wall expiry rejects the candidate and records `proof_checkpoint_timeout` at Checkpoint; a compiler-reported SMT timeout before that deadline remains a compiler diagnostic. Host process-group cleanup requires Linux 6.9 or later, procfs and glibc.

Scored cases have a 60-second wall limit. A separate diagnostic replay of a scored `PARTIAL` or `REJECT` has 30 minutes to reproduce the verdict; both invocations keep the 10-second solver timeout. The Monitor’s Graph panel follows the latest top-level run, while the event log retains earlier cycles.

Queue order is least attempts, then crash, reject, obligation family, timeout and slow case, then weight. The judge requires no new soundness marker or disallowed per-case regression, plus a targeted or corpus improvement. Previously near-budget cases use the existing 80% noise rule; targeted speedups use the existing 20% threshold.

Inspect `queue.json`, `analytics.jsonl` and `runs/<iteration>/result.json` under the private state. Changed attempts include `attempt.patch` (full indexed binary diff, including new files). A private acceptance advances `loop/pulse-local`; rejection retains evidence and reverses only the still-identical patch. `accept` counts formulas, `accepted_change` counts retained changes, and `queue_open` counts remaining work. Local-only mode never writes to GitHub.
