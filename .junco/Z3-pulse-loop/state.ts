import { execFile, execFileSync } from "node:child_process";
import { createHash, randomUUID } from "node:crypto";
import { closeSync, constants, fstatSync, fsyncSync, linkSync, lstatSync, mkdirSync, mkdtempSync, openSync, readFileSync, readdirSync, realpathSync, renameSync, rmSync, statfsSync, unlinkSync, writeFileSync } from "node:fs";
import { homedir } from "node:os";
import { basename, dirname, isAbsolute, join, resolve } from "node:path";
import { isDeepStrictEqual } from "node:util";
import { forkPaths, judge, metrics, pickItem, prCandidateFailure, validatePatch, type Analysis, type Item, type Queue } from "./evaluation.ts";
import { assessBranch, readBranchBasis, requireBranchAssessment, type BranchBasis, type BranchAssessment } from "./branch-basis.ts";
import type { Parent, Publisher } from "./publication.ts";

const LEGACY = "/btrfs/Z3-pulse-loop", BRANCH = "loop/pulse-local", MARKER = ".pulse-local.json";
const REF = `refs/heads/${BRANCH}`, MOVE = ".pr-parent-move.json";
const IMPORT = ".branch-import.pending.json", IMPORTED = "branch-import.json", PENDING = ".result.pending.json", RESULT = "result.json";
const OID = /^[0-9a-f]{40}$/;
const digest = (b: Buffer) => createHash("sha256").update(b).digest("hex");
const gitEnv = {
  PATH: "/usr/bin:/bin", HOME: "/nonexistent", LC_ALL: "C", GIT_CONFIG_NOSYSTEM: "1", GIT_CONFIG_GLOBAL: "/dev/null",
  GIT_ATTR_NOSYSTEM: "1", GIT_ALLOW_PROTOCOL: "file", GIT_TERMINAL_PROMPT: "0", GIT_NO_REPLACE_OBJECTS: "1", GIT_OPTIONAL_LOCKS: "0",
  GIT_AUTHOR_NAME: "Z3 Pulse local", GIT_AUTHOR_EMAIL: "pulse@localhost", GIT_COMMITTER_NAME: "Z3 Pulse local", GIT_COMMITTER_EMAIL: "pulse@localhost",
};
const gitArgs = ["/usr/bin/git", "-c", "core.hooksPath=/dev/null", "-c", "core.fsmonitor=false", "-c", "gc.auto=0", "-c", "commit.gpgSign=false", "-c", "credential.helper="];

export type Paths = {
  repo: string; state: string; worktree: string; corpus: string; fstarExe: string; opamSwitch: string; maxCases: number; base?: string; reviewedUpstream?: string;
  z3Build: string; z3Install: string; fstarCache: string; checkerDir: string; checker: string;
};
const outputs = (dir: string) => ({ z3Build: join(dir, "z3-build"), z3Install: join(dir, "z3-install"), fstarCache: join(dir, "fstar-cache"), checkerDir: join(dir, "checker"), checker: join(dir, "checker", "checker") });
export function paths(env: NodeJS.ProcessEnv = process.env): Paths {
  const state = env.Z3_PULSE_LOOP_STATE ?? "/btrfs/Z3-pulse-loop-local", base = env.Z3_PULSE_LOOP_BASE;
  const maxCases = Number(env.Z3_PULSE_LOOP_MAX_CASES ?? 0);
  if (!Number.isSafeInteger(maxCases) || maxCases < 0) throw new StateConflict("invalid nonnegative case limit");
  if (base !== undefined && !OID.test(base)) throw new StateConflict("Z3_PULSE_LOOP_BASE must be an immutable full commit SHA");
  return { repo: env.Z3_PULSE_LOOP_REPO ?? join(homedir(), "git", "z3"), state, worktree: join(state, "worktree"),
    corpus: env.Z3_PULSE_LOOP_CORPUS ?? join(LEGACY, "z3test"), fstarExe: env.FSTAR_EXE ?? "/opt/fstar-v2026.09.27/bin/fstar.exe",
    opamSwitch: env.OPAMSWITCH ?? "aeneas", maxCases, base, ...outputs(state) };
}
export class StateConflict extends Error { override name = "StateConflict"; }
function need(ok: unknown, message: string): asserts ok { if (!ok) throw new StateConflict(message); }
function conflict(error: unknown): never {
  if (error instanceof StateConflict || (error instanceof Error && error.name === "AbortError")) throw error;
  throw new StateConflict(String(error), { cause: error });
}
const exists = (p: string) => lstatSync(p, { throwIfNoEntry: false }) !== undefined;
const below = (path: string, parent: string) => path === parent || path.startsWith(parent.endsWith("/") ? parent : `${parent}/`);
function directory(path: string, owned = false) {
  const s = lstatSync(path);
  need(s.isDirectory() && realpathSync.native(path) === path && (!owned || s.uid === process.getuid!()), `unexpected directory or ownership: ${path}`);
  return s;
}
function file(path: string): Buffer {
  directory(dirname(path));
  const fd = openSync(path, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  try {
    const s = fstatSync(fd); need(s.isFile() && s.uid === process.getuid!() && s.nlink === 1, `unexpected private file: ${path}`);
    return readFileSync(fd);
  } finally { closeSync(fd); }
}
function save(path: string, data: string | Buffer, exclusive = false) {
  const parent = dirname(path); directory(parent, true);
  const tmp = join(parent, `.pulse-write-${randomUUID()}`), fd = openSync(tmp, "wx", exclusive ? 0o400 : 0o600);
  try { writeFileSync(fd, data); fsyncSync(fd); } finally { closeSync(fd); }
  if (exclusive) { linkSync(tmp, path); unlinkSync(tmp); }
  else { if (exists(path)) need(lstatSync(path).isFile() && lstatSync(path).nlink === 1, `refusing to replace ${path}`); renameSync(tmp, path); }
  const d = openSync(parent, constants.O_RDONLY | constants.O_DIRECTORY | constants.O_NOFOLLOW);
  try { fsyncSync(d); } finally { closeSync(d); }
}
export { directory as ownedDirectory, file as evidenceBytes, save as saveEvidence };
const json = (value: unknown) => `${JSON.stringify(value, null, 2)}\n`;
function command(cwd: string, argv: string[], signal?: AbortSignal, input?: Buffer, env: NodeJS.ProcessEnv = gitEnv): Promise<Buffer> {
  signal?.throwIfAborted();
  const { promise, resolve: done, reject } = Promise.withResolvers<Buffer>();
  const child = execFile(argv[0]!, argv.slice(1), { cwd, env, encoding: "buffer", signal, maxBuffer: 256 * 1024 * 1024 },
    (err, out) => err ? reject(err) : done(out));
  child.stdin!.on("error", (err: NodeJS.ErrnoException) => { if (err.code !== "EPIPE") reject(err); });
  child.stdin!.end(input);
  return promise;
}
const git = (cwd: string, args: string[], signal?: AbortSignal, input?: Buffer) => command(cwd, [...gitArgs, ...args], signal, input);
const text = async (cwd: string, args: string[], s?: AbortSignal) => (await git(cwd, args, s)).toString().trimEnd();

function boundPr(p: Paths): { pr: number | null; head: string; iteration: number } | undefined {
  if (isPrivateCampaign(p)) return undefined;
  const match = /^Z3-pulse-loop-pr-([1-9]\d*)$/.exec(basename(p.state));
  const branchOnly = basename(p.state) === "Z3-pulse-loop-fstar-proofs-junco";
  if (p.reviewedUpstream === undefined) {
    need(!match && !branchOnly, "publication state requires the reviewed verification policy");
    return undefined;
  }
  const pr = branchOnly ? null : Number(match?.[1]);
  const checkout = branchOnly ? "fstar-proofs-junco-publisher" : `pr-${pr}-publisher`;
  need((branchOnly || Number.isSafeInteger(pr)) && basename(p.repo) === checkout && !below(p.state, "/btrfs/Z3-pulse-loop-local"), "not a bound publication campaign path");
  need(p.base && OID.test(p.base) && OID.test(p.reviewedUpstream), "PR state requires immutable seed and official upstream commits");
  need(!(directory(p.repo, true).mode & 0o077), "PR publisher checkout must be private");
  const binding = JSON.parse(file(join(p.repo, ".git", "pulse-binding.json")).toString());
  if (branchOnly) need(binding.branch === "feat/fstar-proofs-junco" && binding.block === "", "wrong branch-only publication binding");
  need(binding.version === 1 && binding.pr === pr && binding.state === p.state && binding.seed === p.base && OID.test(binding.head) && OID.test(binding.upstream), "PR publisher/seed binding mismatch");
  need(Number.isSafeInteger(binding.iteration) && binding.iteration >= 0, "invalid acknowledged PR iteration");
  return binding;
}

export type Attempt = Readonly<{ iteration: number; base: string; tree: string; patch: string; hash: string }>;
type Lock = { fd: number; attempt?: Attempt; validated?: Attempt };
const locks = new Map<string, Lock>();
function held(p: Paths) {
  const lock = locks.get(p.state); need(lock, `state ownership required: ${p.state}`);
  const s = directory(p.state, true), open = fstatSync(lock.fd);
  need(s.dev === open.dev && s.ino === open.ino && !(s.mode & 0o077) && p.worktree === join(p.state, "worktree"), `state directory changed: ${p.state}`);
  return lock;
}

// In-memory capability, never inferred from an absent binding or a caller-supplied mode string.
const privateScope = Symbol("remote-free proof factory");
type PrivatePaths = Paths & { [privateScope]?: { paths:Paths; lock:Lock; config:string } };
export async function privateCampaignPaths(local:Paths, parent:Parent, signal?:AbortSignal):Promise<Paths> {
  const lock=held(local), m=await authority(local,parent.P,signal);
  need(local.reviewedUpstream===undefined && !boundPr(local) && !exists(join(local.repo,'.git','pulse-binding.json')) &&
    basename(local.repo)==='private-proof-source' && !(directory(local.repo,true).mode & 0o077) &&
    !await text(local.repo,['remote'],signal) && m.base===local.base && parent.P===m.tip &&
    parent.P===await text(local.repo,['rev-parse','HEAD'],signal) &&
    parent.P===await text(local.repo,['rev-parse',`refs/pulse/parents/${parent.H}/${parent.M}`],signal),'unbound private factory');
  await git(local.repo,['merge-base','--is-ancestor',parent.M,parent.P],signal);
  return { ...local, reviewedUpstream:parent.M, [privateScope]:{paths:local,lock,config:digest(file(join(local.repo,'.git','config')))} } as PrivatePaths;
}
export function isPrivateCampaign(p:Paths):boolean {
  const cap=(p as PrivatePaths)[privateScope];
  if(!cap)return false;
  need(cap.lock===held(cap.paths) && cap.paths.repo===p.repo && cap.paths.base===p.base &&
    below(p.state,cap.paths.state) && !exists(join(p.repo,'.git','pulse-binding.json')) &&
    digest(file(join(p.repo,'.git','config')))===cap.config,'expired private factory');
  return true;
}

/** Import only a host-verified index and its exact patch into two remote-free private checkouts. */
export async function promotePrivateProof(p:Paths,parent:Parent,workspace:string,tree:string,patch:string,signal:AbortSignal):Promise<Parent> {
  need(isPrivateCampaign(p) && p.reviewedUpstream===parent.M && OID.test(tree) && below(workspace,p.state) && below(patch,p.state),'unbound private proof promotion');
  directory(workspace,true);
  const m=await authority(p,parent.P,signal);await clean(p.worktree,signal);await clean(p.repo,signal);
  need(await text(workspace,['rev-parse','HEAD'],signal)===parent.P && await text(workspace,['write-tree'],signal)===tree &&
    await text(p.repo,['rev-parse','HEAD'],signal)===parent.P && !await text(p.repo,['remote'],signal),'changed private proof parent or tree');
  const diff=await git(workspace,['diff','--cached','--binary','--full-index','--no-ext-diff','--no-textconv','--no-renames',parent.P,'--'],signal);
  const files=(await text(workspace,['diff','--cached','--name-status','--no-renames',parent.P,'--'],signal)).split('\n');
  need(diff.length && diff.equals(file(patch)) && files.every(f=>/^M\tfstar\/Z3\w+\.fst$/.test(f)),'unexpected private proof patch');
  const tip=await text(workspace,['commit-tree',tree,'-p',parent.P,'-m','Independently verified private Pulse proof'],signal);
  need(OID.test(tip),'invalid private proof commit');
  for(const w of [p.repo,p.worktree]) {
    await git(w,['fetch','--no-tags','--no-recurse-submodules','--',workspace,tip],signal);
    await git(w,['merge','--ff-only','--no-edit',tip],signal);
    need(await text(w,['rev-parse','HEAD','HEAD^{tree}'],signal)===`${tip}\n${tree}`,'private promotion changed the tree');
  }
  await git(p.repo,['update-ref',`refs/pulse/parents/${tip}/${parent.M}`,tip,''],signal);
  save(join(p.state,MARKER),json({...m,tip}));return {H:tip,M:parent.M,P:tip};
}
/** flock(1) locks the inherited open file description. Only the owner closes its directory FD. */
export function acquire(p: Paths): () => void {
  let fd: number | undefined;
  try {
    need(!locks.has(p.state) && isAbsolute(p.state) && p.state === resolve(p.state), `state already owned or noncanonical: ${p.state}`);
    directory(p.repo); directory(p.corpus); directory(dirname(p.state));
    boundPr(p);
    for (const other of [p.repo, p.corpus, LEGACY]) need(!below(p.state, other) && !below(other, p.state), `state overlaps protected path: ${other}`);
    if (!exists(p.state)) {
      need(statfsSync(dirname(p.state)).type === 0x9123683e, `state parent must be on Btrfs: ${dirname(p.state)}`);
      mkdirSync(p.state, { mode: 0o700 });
    }
    const s = directory(p.state, true);
    need(!(s.mode & 0o077) && statfsSync(p.state).type === 0x9123683e, `state must be private and on Btrfs: ${p.state}`);
    fd = openSync(p.state, constants.O_RDONLY | constants.O_DIRECTORY | constants.O_NOFOLLOW);
    const open = fstatSync(fd); need(open.dev === s.dev && open.ino === s.ino, `state replaced at open: ${p.state}`);
    execFileSync("/usr/bin/flock", ["-n", "3"], { env: gitEnv, stdio: ["ignore", "ignore", "pipe", fd] });
    need(exists(join(p.state, MARKER)) || readdirSync(p.state).length === 0, `refusing nonempty uninitialized state: ${p.state}`);
    const lock: Lock = { fd }; locks.set(p.state, lock);
    return () => { if (locks.get(p.state) === lock) { locks.delete(p.state); closeSync(lock.fd); } };
  } catch (e) { if (fd !== undefined) closeSync(fd); conflict(e); }
}

type Marker = { version: 1; repo: string; base: string; tip: string; config: string; pr?: number | null };
function marker(p: Paths): Marker {
  held(p);
  const m = JSON.parse(file(join(p.state, MARKER)).toString()) as Marker;
  need(m.version === 1 && m.pr === boundPr(p)?.pr && m.repo === p.repo && OID.test(m.base) && OID.test(m.tip) && (!p.base || p.base === m.base), `unexpected private seed identity in ${p.state}`);
  return m;
}
function subvolume(p: Paths) {
  const s = directory(p.worktree, true);
  need(s.ino === 256 && statfsSync(p.worktree).type === 0x9123683e, `not an owned Btrfs seed subvolume: ${p.worktree}`);
}
async function checkout(p: Paths, signal?: AbortSignal) {
  const m = marker(p), w = p.worktree, d = join(w, ".git"); subvolume(p); directory(d, true);
  for (const dir of ["objects", "objects/info", "objects/pack", "refs", "refs/heads"]) directory(join(d, dir), true);
  if (exists(join(d, "refs/heads/loop"))) directory(join(d, "refs/heads/loop"), true);
  for (const name of ["HEAD", "index", ...[`refs/heads/${BRANCH}`, "packed-refs"].filter(n => exists(join(d, n)))]) {
    const s = lstatSync(join(d, name)); need(s.isFile() && s.nlink === 1 && s.uid === process.getuid!(), `foreign Git file: ${join(d, name)}`);
  }
  for (const name of ["commondir", "gitdir", "objects/info/alternates", "info/grafts", "info/attributes", "info/exclude", "info/sparse-checkout", "worktrees", "modules", "MERGE_HEAD", "rebase-merge", "rebase-apply", "CHERRY_PICK_HEAD", "REVERT_HEAD"]) need(!exists(join(d, name)), `foreign Git metadata: ${join(d, name)}`);
  need(digest(file(join(d, "config"))) === m.config, `private repository configuration changed: ${d}`);
  const info = await text(w, ["rev-parse", "--show-toplevel", "--absolute-git-dir", "--path-format=absolute", "--git-common-dir", "HEAD"], signal);
  const head = info.split("\n").at(-1)!;
  need(OID.test(head) && info === [w, d, d, head].join("\n") && !await text(w, ["remote"], signal), `foreign checkout, Git directory or remote: ${w}`);
  const refs = await text(w, ["for-each-ref", "--format=%(refname) %(objectname)"], signal), ref = refs.slice(-40);
  need(OID.test(ref) && refs === `${REF} ${ref}`, `unexpected private refs: ${w}`);
  const field = file(join(d, "HEAD")).toString(), attached = field === `ref: ${REF}\n`;
  need(attached ? head === ref : field === `${head}\n`, `foreign HEAD: ${w}`);
  return { m, head, ref, attached };
}
async function authority(p: Paths, expected?: string, signal?: AbortSignal) {
  const { m, head, attached } = await checkout(p, signal);
  need(attached && head === m.tip && (expected === undefined || head === expected), `private HEAD changed (expected ${expected ?? m.tip}): ${p.worktree}`);
  return m;
}
async function checkIndex(w: string, s?: AbortSignal) {
  const flags = (await git(w, ["ls-files", "-v", "-z"], s)).toString().split("\0");
  need(flags.every(v => !v || v.startsWith("H ")), `unexpected skip-worktree/assume-unchanged/unmerged index entry: ${w}`);
}
async function clean(w: string, s?: AbortSignal) {
  await checkIndex(w, s);
  need(!(await git(w, ["status", "--porcelain=v1", "-z", "--untracked-files=all", "--ignore-submodules=none"], s)).length, `dirty checkout; preserving ${w}`);
}
async function init(w: string, signal?: AbortSignal) {
  await git(w, ["init", "-q", "--template=", "--initial-branch=bootstrap"], signal);
  await git(w, ["config", "core.hooksPath", "/dev/null"], signal);
  await git(w, ["config", "push.default", "nothing"], signal);
}
export async function prepare(p: Paths, signal?: AbortSignal): Promise<string> {
  try {
    held(p);
    const binding = boundPr(p);
    if (!exists(join(p.state, MARKER))) {
      need(!binding?.iteration, "missing state for a previously acknowledged publication");
      need(!readdirSync(p.state).length, `refusing partial initial state: ${p.state}`);
      need(await text(p.repo, ["rev-parse", "--show-toplevel"], signal) === p.repo, `source is not an exact checkout: ${p.repo}`);
      const base = await text(p.repo, ["rev-parse", "--verify", `${p.base ?? "refs/remotes/origin/master"}^{commit}`], signal);
      need(OID.test(base) && (!p.base || p.base === base), "invalid source base");
      await command(p.state, ["/usr/bin/btrfs", "subvolume", "create", p.worktree], signal);
      subvolume(p); await init(p.worktree, signal);
      await git(p.worktree, ["fetch", "--no-tags", "--no-recurse-submodules", "--", p.repo, base], signal);
      await git(p.worktree, ["switch", "--no-track", "-c", BRANCH, "FETCH_HEAD"], signal);
      mkdirSync(join(p.state, "runs"), { mode: 0o700 });
      save(join(p.state, "iteration"), "0\n"); save(join(p.state, "queue.json"), json({ items: [] }));
      const m: Marker = { version: 1, repo: p.repo, base, tip: base, config: digest(file(join(p.worktree, ".git", "config"))), pr: binding?.pr };
      save(join(p.state, MARKER), json(m));
    }
    if (exists(join(p.state, MOVE))) await finishMove(p, signal);
    if (binding?.pr === null) need(!exists(join(p.state, "runs", String(current(p)), IMPORT)), "unfinished branch import; recover under the state lock first");
    const m = await authority(p, undefined, signal); await clean(p.worktree, signal);
    return m.tip;
  } catch (e) { conflict(e); }
}

export function current(p: Paths): number {
  try {
    marker(p); const raw = file(join(p.state, "iteration")).toString().trim(); const n = Number(raw);
    need(/^(0|[1-9]\d*)$/.test(raw) && Number.isSafeInteger(n), "invalid private iteration counter"); return n;
  } catch (e) { conflict(e); }
}
function checkLastDecision(p: Paths, n = current(p)) {
  if (!n) return;
  const dir = join(p.state, "runs", String(n)); directory(dir, true);
  const result = join(dir, "result.json");
  const typed = exists(join(dir, "basis.json")) || exists(join(dir, IMPORTED));
  if (typed) need(exists(result), "unfinished typed branch decision; resume its current iteration");
  need(!exists(join(dir, IMPORT)), "unfinished branch import; recover under the state lock first");
  if (p.reviewedUpstream === undefined && exists(result)) return;
  need(!readdirSync(dir).some(f => f.startsWith(".result.") || f.startsWith(".pulse-write-") || (f === "attempt.patch" && !exists(result))), `unfinished archive for iteration ${n}; preserving evidence`);
  if (p.reviewedUpstream !== undefined && exists(result)) {
    const r = JSON.parse(file(result).toString());
    need(r.iteration === n && typeof r.ok === "boolean" && r.ok === (r.commit !== null) && r.accepted_change === Number(r.ok), `invalid decision for iteration ${n}`);
    if(isPrivateCampaign(p)) {
      need(!typed && !exists(join(dir,'publication')) && (!r.ok || r.commit===marker(p).tip),'unbound private round decision');
      return;
    }
    if (typed || r.kind !== undefined || r.basisHash !== undefined) {
      need(boundPr(p)?.pr === null && typed && r.ok && exists(join(dir, IMPORTED)), "typed branch decision lacks a completed private import");
      const { basis, hash } = readBranchBasis(p, n, r.basisHash);
      requireBranchRecord(p, basis, hash, r);
    }
    if (r.ok) {
      const path = join(dir, "publication", "receipt.json");
      need(boundPr(p)?.iteration === n && OID.test(r.commit) && exists(path) && file(path).length, `unacknowledged publication for iteration ${n}`);
    }
  }
}

type ParentMove = { old: string; new: string; iteration: number; head: string; upstream: string };
async function retained(p: Paths, oid: string, signal?: AbortSignal) {
  need(await text(p.repo, ["for-each-ref", "--contains", oid, "--count=1", "--format=%(refname)"], signal), `publisher did not retain ${oid}`);
}
async function preparedParent(p: Paths, head: string, upstream: string, parent: string, signal?: AbortSignal) {
  need(OID.test(head) && OID.test(upstream) && await text(p.repo, ["rev-parse", "--verify", `refs/pulse/parents/${head}/${upstream}`], signal) === parent, "PR parent does not match the bound fork head and official upstream");
}
async function cleanTree(w: string, sha: string, signal?: AbortSignal) {
  await clean(w, signal);
  need(await text(w, ["write-tree"], signal) === await text(w, ["rev-parse", `${sha}^{tree}`], signal), `index does not match ${sha}: ${w}`);
}
async function finishMove(p: Paths, signal?: AbortSignal) {
  const path = join(p.state, MOVE), move: ParentMove = JSON.parse(file(path).toString());
  need(boundPr(p) && OID.test(move.old) && OID.test(move.new) && move.old !== move.new && move.iteration === current(p), "invalid PR parent-move journal");
  checkLastDecision(p, move.iteration); readQueue(p);
  const w = p.worktree, { m, head, ref, attached } = await checkout(p, signal);
  // The four checkpoints are attached old, detached new/old ref, detached new/new ref, attached new.
  const atOld = attached && head === move.old, atNew = attached && head === move.new;
  need((m.tip === move.old && (atOld || atNew || (!attached && head === move.new && (ref === move.old || ref === move.new)))) ||
    (m.tip === move.new && atNew), "private checkout diverged from PR parent-move journal");
  await cleanTree(w, head, signal);
  await retained(p, move.old, signal); await preparedParent(p, move.head, move.upstream, move.new, signal);
  if (atOld) await git(w, ["switch", "--no-overwrite-ignore", "--detach", move.new], signal);
  if (ref === move.old) await git(w, ["update-ref", REF, move.new, move.old], signal);
  if (!atNew) await git(w, ["switch", "--no-overwrite-ignore", "--no-guess", BRANCH], signal);
  if (m.tip !== move.new) {
    saveQueue(p, { items: [] });
    save(join(p.state, MARKER), json({ ...m, tip: move.new }));
  }
  await authority(p, move.new, signal); await cleanTree(w, move.new, signal);
  need(!readQueue(p).items.length, "PR parent changed without invalidating its queue");
  unlinkSync(path); fsyncSync(held(p).fd);
}

/** The publisher retains both objects under its own refs. Never add a remote or a recovery branch here. */
export async function adoptPrParent(p: Paths, expectedTip: string, parent: string, signal?: AbortSignal): Promise<void> {
  try {
    held(p);
    const binding = boundPr(p);
    need(binding && OID.test(expectedTip) && OID.test(parent), "parent adoption requires a bound PR state and immutable commits");
    const path = join(p.state, MOVE);
    if (exists(path)) {
      const move: ParentMove = JSON.parse(file(path).toString());
      need(move.old === expectedTip && move.new === parent, "conflicting unfinished PR parent move");
      await finishMove(p, signal); return;
    }
    await authority(p, expectedTip, signal); await cleanTree(p.worktree, expectedTip, signal);
    checkLastDecision(p);
    await preparedParent(p, binding.head, p.reviewedUpstream!, parent, signal);
    if (parent === expectedTip) return;
    await retained(p, expectedTip, signal);
    await git(p.repo, ["merge-base", "--is-ancestor", p.reviewedUpstream!, parent], signal);
    await git(p.worktree, ["fetch", "--no-tags", "--no-recurse-submodules", "--no-write-fetch-head", "--", p.repo, parent], signal);
    need(await text(p.worktree, ["rev-parse", "--verify", `${parent}^{commit}`], signal) === parent, "fetched object is not the prepared PR parent");
    save(path, json({ old: expectedTip, new: parent, iteration: current(p), head: binding.head, upstream: p.reviewedUpstream! } satisfies ParentMove));
    await finishMove(p, signal);
  } catch (e) { conflict(e); }
}

export function next(p: Paths): number {
  try {
    const n = current(p), dir = join(p.state, "runs"); directory(dir, true);
    need(!exists(join(p.state, MOVE)), "unfinished PR parent move; prepare state before advancing");
    checkLastDecision(p, n);
    need(Number.isSafeInteger(n + 1), "iteration counter overflow");
    mkdirSync(join(dir, String(n + 1)), { mode: 0o700 }); save(join(p.state, "iteration"), `${n + 1}\n`);
    const lock = held(p); delete lock.attempt; delete lock.validated; return n + 1;
  } catch (e) { conflict(e); }
}
export function readQueue(p: Paths): Queue {
  try {
    marker(p); const q = JSON.parse(file(join(p.state, "queue.json")).toString()) as Queue;
    need(Array.isArray(q.items) && new Set(q.items.map(i => i.id)).size === q.items.length && q.items.every(i => i.status === "open" && Number.isSafeInteger(i.attempts) && i.attempts >= 0 && Array.isArray(i.notes)), "invalid private queue"); return q;
  } catch (e) { conflict(e); }
}
export function saveQueue(p: Paths, q: Queue): void {
  try { marker(p); save(join(p.state, "queue.json"), json(q)); } catch (e) { conflict(e); }
}
function runDir(p: Paths, iteration: number) {
  need(!exists(join(p.state, MOVE)), "cannot record or capture during a PR parent move");
  need(iteration > 0 && iteration === current(p), `stale iteration ${iteration}`);
  const dir = join(p.state, "runs", String(iteration)); directory(dir, true);
  need(!exists(join(dir, IMPORT)) && !exists(join(dir, "basis.json")), "typed branch decision cannot enter the ordinary capture/record path");
  need(!exists(join(dir, "result.json")) && !exists(join(dir, ".result.pending.json")), `iteration ${iteration} already recorded or interrupted`); return dir;
}
const diff = (p: Paths, base: string, s?: AbortSignal) => git(p.worktree, ["diff", "--cached", "--binary", "--full-index", "--no-ext-diff", "--no-textconv", base, "--"], s);
async function indexMatchesWorktree(w: string, s?: AbortSignal) {
  await checkIndex(w, s);
  const status = (await git(w, ["status", "--porcelain=v1", "-z", "--no-renames", "--untracked-files=all", "--ignore-submodules=none"], s)).toString().split("\0");
  need(status.every(row => !row || row[1] === " "), `worktree changed after staging; preserving ${w}`);
}
async function archived(p: Paths, a: Attempt, signal?: AbortSignal) {
  await authority(p, a.base, signal);
  need(held(p).attempt === a && current(p) === a.iteration && a.patch === join(p.state, "runs", String(a.iteration), "attempt.patch"), "foreign or stale capture");
  const bytes = file(a.patch);
  need(digest(bytes) === a.hash && bytes.equals(await diff(p, a.base, signal)) && await text(p.worktree, ["write-tree"], signal) === a.tree, "archive or staged tree changed; preserving attempt");
  await indexMatchesWorktree(p.worktree, signal); return bytes;
}
export async function capture(p: Paths, iteration: number, sha: string, signal?: AbortSignal): Promise<Attempt | null> {
  try {
    return await captureIn(p, runDir(p, iteration), iteration, sha, signal);
  } catch (e) { conflict(e); }
}
async function captureIn(p: Paths, dir: string, iteration: number, sha: string, signal?: AbortSignal) {
    const lock = held(p), w = p.worktree;
    need(!lock.attempt && !exists(join(dir, "attempt.patch")), "attempt already archived");
    await authority(p, sha, signal); await checkIndex(w, signal);
    need(await text(w, ["write-tree"], signal) === await text(w, ["rev-parse", `${sha}^{tree}`], signal), "private index changed before capture; refusing to restage it");
    await git(w, ["add", "-A", "--", "."], signal);
    const bytes = await diff(p, sha, signal); await indexMatchesWorktree(w, signal);
    if (!bytes.length) return null;
    const patch = join(dir, "attempt.patch"), tree = await text(w, ["write-tree"], signal);
    return sealAttempt(p, { iteration, base: sha, tree, patch, hash: digest(bytes) }, bytes, false, signal);
}
function sameOrSave(path: string, bytes: Buffer, resume: boolean) {
  if (resume && exists(path)) need(file(path).equals(bytes), `conflicting archive: ${path}`);
  else save(path, bytes, true);
}
async function sealAttempt(p: Paths, a: Attempt, bytes: Buffer, resume: boolean, signal?: AbortSignal) {
  const sum = join(dirname(a.patch), "attempt.sha256");
  need(!exists(sum) || exists(a.patch), "orphan patch digest");
  sameOrSave(a.patch, bytes, resume);
  sameOrSave(sum, Buffer.from(`${a.hash}  attempt.patch\n`), resume);
  held(p).attempt = Object.freeze(a);
  await archived(p, a, signal); return a;
}
async function checkedTree(w: string, a: Attempt, signal?: AbortSignal) {
  need(await text(w, ["rev-parse", "HEAD"], signal) === a.base && await text(w, ["write-tree"], signal) === a.tree, "independent checkout differs from captured base or tree");
  await indexMatchesWorktree(w, signal);
}
export async function verificationPaths(p: Paths, a: Attempt, signal?: AbortSignal): Promise<Paths> {
  const dir = join(runDir(p, a.iteration), "verification");
  const result = await verificationCheckout(p, a, dir, await archived(p, a, signal), signal);
  await validatePatch(p, a.base, result.worktree);
  held(p).validated = a; return result;
}
async function detached(p: Paths, dir: string, base: string, signal?: AbortSignal): Promise<Paths> {
  const w = join(dir, "worktree"); mkdirSync(dir, { mode: 0o700 }); mkdirSync(w, { mode: 0o700 });
  await init(w, signal); await git(w, ["fetch", "--depth=1", "--no-tags", "--no-recurse-submodules", "--", p.worktree, base], signal);
  await git(w, ["switch", "--detach", "FETCH_HEAD"], signal);
  return { ...p, worktree: w, ...outputs(dir) };
}
async function verificationCheckout(p: Paths, a: Attempt, dir: string, bytes: Buffer, signal?: AbortSignal) {
  try {
    const right = await detached(p, dir, a.base, signal);
    await git(right.worktree, ["apply", "--index", "--binary", "--whitespace=nowarn", "-"], signal, bytes);
    await checkedTree(right.worktree, a, signal);
    need((await diff(right, a.base, signal)).equals(bytes), "independent checkout differs from archived patch");
    return right;
  } catch (e) { conflict(e); }
}

export type Report = { text: string; stopReason: string } | null;
export type LocalResult = { iteration: number; base: string; item: string | null; before: Record<string, number>; after: Record<string, number> | null; title: string | null; report: Report; patch: string | null; commit: string | null; reasons: string[]; ok: boolean; ciPass: boolean; queue_open: number; accepted_change: number; kind?: BranchBasis["kind"]; basisHash?: string };
export type RecordInput = { iteration: number; before: Analysis; item: Item | null; attempt: Attempt | null; after: Analysis | null; report: Report; reasons?: string[] };
export async function record(p: Paths, input: RecordInput, signal?: AbortSignal): Promise<LocalResult> {
  try {
    const { iteration, before, item, attempt: a, after, report } = input, w = p.worktree;
    const dir = runDir(p, iteration), m = await authority(p, before.sha, signal), lock = held(p);
    need((lock.attempt ?? null) === a && (!a || a.iteration === iteration && a.base === before.sha), "wrong captured attempt");
    const q = readQueue(p), selected = pickItem(q) ?? null;
    need((!before.buildOk && !item) || isDeepStrictEqual(selected, item), "selected work item no longer matches the queue");
    const baseTree = await text(w, ["rev-parse", `${m.tip}^{tree}`], signal);
    need(!before.buildOk || before.tree === baseTree, "baseline belongs to another tree");
    if (!a) await clean(w, signal); else await archived(p, a, signal);
    if (a && after && lock.validated === a) await checkedTree(join(dir, "verification", "worktree"), a, signal);
    let reasons = [...(input.reasons ?? [])], ok = false, commit: string | null = null;
    const title = item ? /^Title:[ \t]*(\S[^\r\n]*)/mi.exec(report?.text ?? "")?.[1]?.trim() || item.title : null;
    if (!item) {
      need(!a && !after && !report, "idle cycle has unexpected work");
      if (!reasons.length) reasons.push(before.buildOk ? "idle: queue empty" : "idle: base build failed");
    } else {
      if (report?.stopReason !== "stop" || !report.text.trim()) reasons.push("missing, blank or nonterminal Developer report");
      if (!a) reasons.push("the Developer left no changes");
      if (!before.buildOk || !after?.buildOk || !a || lock.validated !== a) reasons.push("missing complete, policy-checked verification");
      if (after && a && (after.sha !== m.tip || after.tree !== a.tree || !before.evaluator || after.evaluator !== before.evaluator)) reasons.push("verification belongs to another base, patch or evaluator");
      if (after) {
        if (p.reviewedUpstream !== undefined) {
          const failure = prCandidateFailure(after);
          if (failure && !reasons.includes(failure)) reasons.push(failure);
        }
        const keys = Object.keys(before.cases);
        if (!keys.length || before.tested !== keys.length || after.tested !== keys.length || Object.keys(after.cases).length !== keys.length || keys.some(k => !Object.hasOwn(after.cases, k) || [before.cases[k]!.outcome, after.cases[k]!.outcome].includes("NOT_RUN"))) reasons.push("before/after case identities or coverage differ");
      }
      if (!reasons.length && after) ({ ok, reasons } = judge(item, before, after));
      if (ok && a) {
        // Bind both tree and parent explicitly: never commit a newer index. update-ref below is compare-and-swap.
        commit = await commitAttempt(p, a, title!, `Z3-pulse-loop iteration ${iteration}; ${item.id}.`, signal);
        q.items = q.items.filter(i => i.id !== item.id);
      } else {
        selected!.attempts++; selected!.notes.push(`iteration ${iteration}: ${reasons.join("; ")}${a ? `. Patch: ${a.patch}` : ""}${report?.text ? `. Developer report: ${report.text.slice(0, 600).replace(/\s+/g, " ")}` : ""}`);
      }
    }
    const result: LocalResult = { iteration, base: m.tip, item: item?.id ?? null, before: metrics(before), after: after ? metrics(after) : null,
      title, report, patch: a?.patch ?? null, commit, reasons, ok, ciPass: after?.ciPass ?? false, queue_open: q.items.length, accepted_change: commit ? 1 : 0 };
    return await finishDecision(p, dir, m, result, a, item ? q : undefined, false, signal);
  } catch (e) { conflict(e); }
}

async function commitAttempt(p: Paths, a: Attempt, title: string, detail: string, signal?: AbortSignal, timestamp?: number) {
  const date = `@${timestamp} +0000`;
  const env = timestamp === undefined ? gitEnv : { ...gitEnv, GIT_AUTHOR_DATE: date, GIT_COMMITTER_DATE: date };
  const commit = (await command(p.worktree, [...gitArgs, "commit-tree", a.tree, "-p", a.base, "-m", title, "-m", detail], signal, undefined, env)).toString().trimEnd();
  need(OID.test(commit), "invalid local commit object"); return commit;
}

/** Pending bytes authorize exactly one local ref CAS. An import may resume it only after independent reassessment. */
async function finishDecision(p: Paths, dir: string, m: Marker, result: LocalResult, a: Attempt | null, queue: Queue | undefined, replay: boolean, signal?: AbortSignal) {
  const pending = join(dir, PENDING), final = join(dir, RESULT), bytes = Buffer.from(json(result));
  const done = exists(final);
  if (done) need(replay && file(final).equals(bytes), "conflicting completed decision");
  if (!done || exists(pending)) sameOrSave(pending, bytes, replay);
  const { head, attached, m: actual } = await checkout(p, signal);
  const commit = result.commit, base = result.base;
  need(attached && (head === base && actual.tip === base && !done ||
    replay && commit && head === commit && (actual.tip === base && !done || actual.tip === commit)), "private ref or marker diverged from decision");
  const patch = a && head === base ? await archived(p, a, signal) : null;
  if (commit) {
    if (head === base) await git(p.worktree, ["update-ref", REF, commit, base], signal);
    if (actual.tip !== commit) save(join(p.state, MARKER), json({ ...m, tip: commit }));
  } else if (patch) await git(p.worktree, ["apply", "--reverse", "--index", "--binary", "--whitespace=nowarn", "-"], signal, patch);
  await authority(p, commit ?? base, signal); await clean(p.worktree, signal);
  if (result.kind) await noExtras(p.worktree, signal);
  if (queue) saveQueue(p, queue);
  if (!done) {
    if (result.kind) save(final, bytes, true);
    else linkSync(pending, final);
  }
  if (exists(pending)) unlinkSync(pending);
  syncDir(dir); return result;
}
function syncDir(dir: string) {
  const fd = openSync(dir, constants.O_RDONLY | constants.O_DIRECTORY | constants.O_NOFOLLOW);
  try { fsyncSync(fd); } finally { closeSync(fd); }
}
function branchDir(p: Paths, iteration: number, checkingForImport = false) {
  need(boundPr(p)?.pr === null && iteration > 0 && current(p) === iteration && (checkingForImport || !exists(join(p.state, MOVE))), "not the current bound fork iteration");
  const dir = join(p.state, "runs", String(iteration));
  need(!(directory(dir, true).mode & 0o077), "nonprivate branch run");
  need(!readdirSync(dir).some(f => f.startsWith(".pulse-write-") || f.startsWith(".result.") && f !== PENDING), "unknown interrupted decision");
  return dir;
}
function undecided(dir: string) {
  for (const f of [IMPORT, IMPORTED, PENDING, RESULT, "attempt.patch", "attempt.sha256", "publication"])
    need(!exists(join(dir, f)), `conflicting branch decision: ${f}`);
}
async function branchParent(p: Paths, parent: Parent, signal?: AbortSignal) {
  const binding = boundPr(p);
  need(binding?.pr === null && binding.head === parent.H && binding.iteration < current(p) && p.reviewedUpstream === parent.M, "branch decision is not bound to this fork parent");
  await preparedParent(p, parent.H, parent.M, parent.P, signal);
}
async function noExtras(w: string, signal?: AbortSignal) {
  for (const name of ["index.lock", "HEAD.lock", `${REF}.lock`]) need(!exists(join(w, ".git", name)), "unfinished private Git operation");
  await checkIndex(w, signal);
  // Unlike status, ls-files without --exclude-standard includes ignored files.
  need(!(await git(w, ["ls-files", "--others", "-z"], signal)).length, "extra bytes in private checkout");
}

/** lastClosed comes from the contiguous durable campaign dispositions, not from a guessed latest run. */
export function branchIteration(p: Paths, lastClosed: number): number {
  const n = current(p);
  need(boundPr(p)?.pr === null && Number.isSafeInteger(lastClosed) && lastClosed >= 0 && (n === lastClosed || n === lastClosed + 1), "branch iteration/disposition gap");
  if (!n) return next(p);
  const dir = branchDir(p, n);
  if (n === lastClosed) {
    need(exists(join(dir, RESULT)), "closed branch round has no decision");
    return next(p);
  }
  need(!exists(join(dir, RESULT)), "branch decision awaits round disposition");
  undecided(dir); return n;
}

export async function recordNoBranch(p: Paths, parent: Parent, iteration: number, reason: string, signal?: AbortSignal): Promise<LocalResult> {
  try {
    const dir = branchDir(p, iteration); undecided(dir);
    need(!held(p).attempt && !exists(join(dir, "basis.json")) && typeof reason === "string" && reason.trim(), "unaccepted branch decision conflicts with accepted evidence or lacks a reason");
    await branchParent(p, parent, signal); await requireBranchTip(p, parent.P, signal);
    const result: LocalResult = { iteration, base: parent.P, item: null, before: {}, after: null, title: null, report: null,
      patch: null, commit: null, reasons: [reason], ok: false, ciPass: false, queue_open: readQueue(p).items.length, accepted_change: 0 };
    undecided(dir); need(!exists(join(dir, "basis.json")), "an accepted branch basis now exists");
    save(join(dir, RESULT), json(result), true); return result;
  } catch (e) { conflict(e); }
}

type ImportJournal = { version: 1; iteration: number; base: string; tree: string; patchHash: string; basisHash: string; timestamp: number; report: Report };
function importJournal(b: BranchBasis, basisHash: string, timestamp: number, report: Report): ImportJournal {
  need(Number.isSafeInteger(timestamp) && timestamp > 0 && timestamp <= 253402300799, "invalid import timestamp");
  need(report === null || report && typeof report.text === "string" && report.text.trim() && report.stopReason === "stop" &&
    isDeepStrictEqual(report, { text: report.text, stopReason: report.stopReason }), "invalid author settlement on branch decision");
  return { version: 1, iteration: b.iteration, base: b.P, tree: b.tree, patchHash: b.patchHash, basisHash, timestamp, report };
}
const gitDiff = ["--binary", "--full-index", "--no-ext-diff", "--no-textconv"];
async function preflightIndex(left: Paths, a: Attempt, bytes: Buffer, scratch: string, signal?: AbortSignal) {
  const env = { ...gitEnv, GIT_INDEX_FILE: join(scratch, "disposable.index") };
  const run = (args: string[], input?: Buffer) => command(left.worktree, [...gitArgs, ...args], signal, input, env);
  await run(["read-tree", a.base]); await run(["apply", "--cached", "--binary", "--whitespace=nowarn", "-"], bytes);
  need((await run(["write-tree"])).toString().trim() === a.tree && (await run(["diff", "--cached", ...gitDiff, a.base, "--"])).equals(bytes),
    "sealed patch does not produce the exact tested tree and canonical diff");
}
function privateCommit(b: BranchBasis, journal: ImportJournal) {
  const item = b.kind === "regression-target" ? b.id : b.kind;
  const title = b.kind === "build-repair" ? "Repair inherited checker build" : `Improve native regression witness ${item}`;
  const detail = `Z3-pulse-loop iteration ${b.iteration}; branch basis ${journal.basisHash}.`;
  const identity = `${gitEnv.GIT_AUTHOR_NAME} <${gitEnv.GIT_AUTHOR_EMAIL}> ${journal.timestamp} +0000`;
  const content = Buffer.from(`tree ${b.tree}\nparent ${b.P}\nauthor ${identity}\ncommitter ${identity}\n\n${title}\n\n${detail}\n`);
  const id = createHash("sha1").update(`commit ${content.length}\0`).update(content).digest("hex");
  return { id, detail, item, title };
}
async function importState(p: Paths, a: Attempt, expected: string, bytes: Buffer, dir: string, signal?: AbortSignal) {
  const w = p.worktree, { m, head, attached } = await checkout(p, signal);
  const committed = head === expected, pending = exists(join(dir, PENDING)), finished = exists(join(dir, RESULT));
  need(attached && (head === a.base && m.tip === a.base || committed && (m.tip === a.base || m.tip === expected)) &&
    (!committed || pending || finished) && (!finished || committed && m.tip === expected), "private import ref, marker or decision diverged");
  await noExtras(w, signal);
  const baseTree = await text(w, ["rev-parse", `${a.base}^{tree}`], signal), index = await text(w, ["write-tree"], signal);
  const working = await git(w, ["diff", ...gitDiff, a.base, "--"], signal);
  const staged = index === a.tree, cleanOld = !working.length;
  need(baseTree !== a.tree && (staged ? working.equals(bytes) && (await diff(p, a.base, signal)).equals(bytes) :
    index === baseTree && !committed && (cleanOld || working.equals(bytes))), "private checkout is not the exact old, applied, indexed or committed import");
  const sum = join(dir, "attempt.sha256"), archivedPatch = exists(a.patch), archivedHash = exists(sum);
  need((!archivedPatch || staged && file(a.patch).equals(bytes)) && (!archivedHash || archivedPatch && file(sum).toString() === `${a.hash}  attempt.patch\n`) &&
    (!(pending || finished) || staged && archivedHash), "branch import archive is incomplete, unexpected or divergent");
  return { m, committed, staged, cleanOld };
}

async function promoteBranch(p: Paths, pub: Publisher, dir: string, b: BranchBasis, journal: ImportJournal, assessment: BranchAssessment | undefined, signal?: AbortSignal) {
  const replay = !assessment, { iteration, basisHash, report } = journal;
  const bytes = file(b.patch);
  need(bytes.length && digest(bytes) === b.patchHash, "branch patch changed after assessment");
  const a: Attempt = { iteration, base: b.P, tree: b.tree, patch: join(dir, "attempt.patch"), hash: b.patchHash };
  const { id: expected, detail, item: id, title } = privateCommit(b, journal);
  await branchParent(p, b, signal);
  const fp = await forkPaths(p, pub, b, signal);
  const old = await importState(p, a, expected, bytes, dir, signal);
  need(replay || old.cleanOld && !old.staged && !old.committed, "branch import requires a clean original tree");
  const scratch = mkdtempSync(join(dir, "record-check-"));
  try {
    const left = await detached(fp, join(scratch, "parent"), b.P, signal);
    await preflightIndex(left, a, bytes, scratch, signal);
    const verify = async (patch: Buffer) => {
      const right = await verificationCheckout(fp, a, join(scratch, "candidate"), patch, signal);
      await validatePatch(fp, b.P, right.worktree, undefined, signal);
      const checked = await assessBranch(p, pub, b, left, right, signal);
      await requireBranchAssessment(p, checked);
      need(checked.basisHash === basisHash, "independent branch verdict changed");
      return checked;
    };
    // On restart the journal is not a verdict. Authenticate the transition before resuming *any* mutation.
    if (!assessment) assessment = await verify(bytes);
    else {
      await requireBranchAssessment(p, assessment);
      await cleanTree(p.worktree, b.P, signal); await noExtras(p.worktree, signal); undecided(dir);
      save(join(dir, IMPORT), json(journal), true);
    }
    let phase = await importState(p, a, expected, bytes, dir, signal);
    let captured = a;
    if (!phase.committed) {
      if (!phase.staged) {
        if (phase.cleanOld) await git(p.worktree, ["apply", "--binary", "--whitespace=nowarn", "-"], signal, bytes);
        const applied = await importState(p, a, expected, bytes, dir, signal);
        need(!applied.cleanOld && !applied.staged, "branch application differs from original unstaged patch");
        const staged = await captureIn(p, dir, iteration, b.P, signal);
        need(staged && isDeepStrictEqual(staged, a), "canonical branch capture differs from sealed attempt"); captured = staged;
      } else captured = await sealAttempt(p, a, bytes, true, signal);
    }
    if (!replay) assessment = await verify(await archived(p, captured, signal));
    await requireBranchAssessment(p, assessment);
    await readBranchBasis(p, iteration, basisHash);
    need(file(b.patch).equals(bytes) && file(join(dir, IMPORT)).equals(Buffer.from(json(journal))), "branch import changed during verification");
    await branchParent(p, b, signal);
    phase = await importState(p, a, expected, bytes, dir, signal);
    need(phase.staged, "branch index changed during verification");
    const result: LocalResult = { iteration, base: b.P, item: id, before: metrics(assessment.before), after: metrics(assessment.after),
      title, report, patch: a.patch, commit: expected, reasons: [], ok: true, ciPass: assessment.after.ciPass,
      queue_open: readQueue(p).items.length, accepted_change: 1, kind: b.kind, basisHash };
    // Validate any existing pending bytes before creating a commit object, never select a commit from disk.
    for (const f of [PENDING, RESULT]) if (exists(join(dir, f))) need(file(join(dir, f)).equals(Buffer.from(json(result))), "branch result differs from the independently assessed decision");
    const object = (await git(p.worktree, ["cat-file", "--batch-check=%(objectname) %(objecttype)"], signal, Buffer.from(`${expected}\n`))).toString().trimEnd();
    if (object === `${expected} missing`) {
      need(!exists(join(dir, PENDING)) && !phase.committed, "branch commit object is missing from a recorded decision");
      need(await commitAttempt(p, a, title, detail, signal, journal.timestamp) === expected, "branch commit differs from the exact intended object");
    }
    else need(object === `${expected} commit`, "intended branch object is not a commit");
    await finishDecision(p, dir, phase.m, result, captured, undefined, replay, signal);
    need(!exists(join(dir, IMPORTED)), "conflicting completed branch import journal");
    renameSync(join(dir, IMPORT), join(dir, IMPORTED)); syncDir(dir);
    return result;
  } finally { rmSync(scratch, { recursive: true, force: true }); }
}

export async function recordBranch(p: Paths, pub: Publisher, assessment: BranchAssessment, report: Report, signal?: AbortSignal): Promise<LocalResult> {
  try {
    await requireBranchAssessment(p, assessment);
    const { basis: b, hash } = await readBranchBasis(p, assessment.basis.iteration, assessment.basisHash);
    const dir = branchDir(p, b.iteration); undecided(dir);
    need(!held(p).attempt, "branch decision has an unrelated capture");
    return await promoteBranch(p, pub, dir, b, importJournal(b, hash, Math.floor(Date.now()/1000), report), assessment, signal);
  } catch (e) { conflict(e); }
}

/** Invoke under acquire(), before prepare(): the old marker may legitimately lag the single journaled CAS. */
export async function recoverBranchImport(p: Paths, pub: Publisher, signal?: AbortSignal): Promise<LocalResult | null> {
  try {
    held(p);
    need(boundPr(p)?.pr === null && pub.pr === null && pub.repo === p.repo && pub.state === p.state, "not a bound branch import");
    if (!exists(join(p.state, MARKER))) return null;
    const iteration = current(p); if (!iteration) return null;
    const dir = branchDir(p, iteration, true), path = join(dir, IMPORT);
    if (!exists(path)) {
      need(!exists(join(dir, PENDING)) && (exists(join(dir, RESULT)) || !exists(join(dir, IMPORTED)) && !exists(join(dir, "attempt.patch")) && !exists(join(dir, "attempt.sha256"))), "unknown pending branch decision; preserving evidence");
      return null;
    }
    need(!exists(join(p.state, MOVE)) && !exists(join(dir, IMPORTED)) && !exists(join(dir, "publication")), "unfinished branch import overlaps another transition");
    need((lstatSync(path).mode & 0o777) === 0o400, "branch import journal is not sealed");
    const raw = file(path), j: ImportJournal = JSON.parse(raw.toString());
    const { basis: b, hash } = await readBranchBasis(p, iteration, j.basisHash);
    const journal = importJournal(b, hash, j.timestamp, j.report);
    need(raw.equals(Buffer.from(json(journal))), "unexpected, stale or altered branch import journal");
    // At startup the binding can still name the last published M; the retained H/M ref, not that cursor, pins this private import.
    return await promoteBranch({ ...p, reviewedUpstream: b.M }, pub, dir, b, journal, undefined, signal);
  } catch (e) { conflict(e); }
}

export async function requireBranchTip(p: Paths, commit: string, signal?: AbortSignal): Promise<void> {
  try {
    const dir = branchDir(p, current(p));
    need(OID.test(commit) && !exists(join(dir, IMPORT)) && !exists(join(dir, PENDING)), "unfinished branch decision or invalid private commit");
    await authority(p, commit, signal); await cleanTree(p.worktree, commit, signal); await noExtras(p.worktree, signal);
  } catch (e) { conflict(e); }
}

/** Match even a historical decision to the exact completed import; not a substitute for paired certification. */
export function requireBranchRecord(p: Paths, b: BranchBasis, basisHash: string, r: LocalResult): void {
  try {
    held(p);
    need(boundPr(p)?.pr === null && Number.isSafeInteger(b.iteration) && b.iteration > 0, "not a bound branch record");
    const dir = join(p.state, "runs", String(b.iteration)), patch = join(dir, "attempt.patch");
    need(!(directory(dir, true).mode & 0o077) && !readdirSync(dir).some(f => f === IMPORT || f.startsWith(".result.") || f.startsWith(".pulse-write-")), "unfinished or nonprivate branch record");
    for (const name of [IMPORTED, RESULT, "attempt.patch", "attempt.sha256"]) need((lstatSync(join(dir, name)).mode & 0o777) === 0o400, "branch record is not sealed");
    const basis = file(join(dir, "basis.json")), raw = file(join(dir, IMPORTED)), j: ImportJournal = JSON.parse(raw.toString());
    need(digest(basis) === basisHash && isDeepStrictEqual(JSON.parse(basis.toString()), b) && raw.equals(Buffer.from(json(importJournal(b, basisHash, j.timestamp, j.report)))), "branch import journal or basis changed");
    const { id, title, item } = privateCommit(b, j);
    need(file(join(dir, RESULT)).equals(Buffer.from(json(r))) && r.iteration === b.iteration && r.base === b.P && r.kind === b.kind && r.basisHash === basisHash &&
      r.item === item && r.commit === id && r.title === title && r.ok === true && r.ciPass === true && r.accepted_change === 1 && r.reasons.length === 0 &&
      r.before.tested === (b.kind === "build-repair" ? 0 : 242) && r.after?.tested === 242 && isDeepStrictEqual(r.report, j.report) && r.patch === patch &&
      digest(file(patch)) === b.patchHash && file(join(dir, "attempt.sha256")).toString() === `${b.patchHash}  attempt.patch\n`, "branch result does not match the journaled commit, control or patch");
  } catch (e) { conflict(e); }
}
