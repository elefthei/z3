// Model-free checks, with a fresh private Btrfs seed rather than the service worktree.
import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdtemp, mkdir, readFile, rm, writeFile } from 'node:fs/promises';
import { join } from 'node:path';
import { schedules, syntax } from 'junco';
import { type Analysis, analyticsMarkdown, judge, metrics, pickItem, refreshQueue } from './evaluation.ts';
import { graphHash, ladder, makePublishTool, openCollection, parkCampaign, parseMode, readGraphRun, writeCompletion } from './wf.ts';
import { checkPublisherParent } from './publication.check.ts';
import { checkPublication } from './publication.integration.check.ts';
import { checkClaims } from './claims.check.ts';
import { checkRecoveryDiagnostic } from './recovery.check.ts';
import { checkRecoveryProof } from './recovery-verify.check.ts';
import { checkCheckpointCompiler } from './checkpoint-fstar.check.ts';
import { paths } from './state.ts';
import { checkState } from './state.check.ts';
import './evaluation.check.ts';

schedules.validateLadder(ladder);
for (const args of [['--publish-pr=7'],['--allow-paid','--publish-pr=0'],['--allow-paid','--publish-pr=01'],['--allow-paid','--publish-pr=2x'],['--allow-paid','--publish-pr=1','--publish-pr=2'],['--allow-paid','--once','--publish-pr=7'],['--prepare','--publish-pr=7']]) assert.equal(parseMode(args,false),undefined);
assert.equal(parseMode(['--allow-paid','--publish-pr=7'],true),undefined);
assert.equal(parseMode(['--allow-paid','--publish-pr=7'],false)?.pr,7);
assert.equal(parseMode(['--allow-paid'],false)?.pr,undefined);
const recovery = '--recover-proof-pr=7', paid = '--allow-paid';
const branch = '--publish-branch=feat/fstar-proofs-junco';
const stop = new AbortController(), parkedEvents: string[] = [];
let stopped = false;
const parked = parkCampaign('fixture conflict', {
  record: event => { if (event.kind === 'probe') parkedEvents.push(String(event.edgeId)); },
  flush: async () => { parkedEvents.push('flush'); },
},stop.signal).then(() => { stopped = true; });
await Promise.resolve();
assert.deepEqual(parkedEvents,['campaign_parked','flush']); assert.equal(stopped,false);
stop.abort(); await parked; assert.equal(stopped,true);
assert.equal(parseMode([paid,branch],false)?.branch,true);
assert.equal(parseMode([paid,branch],true),undefined);
for (const args of [[branch],[paid,branch,branch],[paid,branch,recovery],[paid,branch,'--publish-pr=7'],[paid,branch,'--once'],[paid,branch,'--prepare'],[paid,'--publish-branch=master'],[paid,'--publish-branch=']]) assert.equal(parseMode(args,false),undefined);
for (const args of [[recovery],[paid,'--recover-proof-pr'],[paid,'--recover-proof-pr='],[paid,'--recover-proof-pr=0'],[paid,'--recover-proof-pr=07'],[paid,'--recover-proof-pr=-7'],[paid,'--recover-proof-pr=9007199254740992'],[paid,recovery,recovery],[paid,recovery,'--recover-proof-pr=8'],[paid,recovery,'--publish-pr=7'],[paid,recovery,'--once'],[paid,recovery,'--prepare'],[paid,recovery,'--unknown']]) assert.equal(parseMode(args,false),undefined);
assert.equal(parseMode([paid,recovery],true),undefined);
assert.deepEqual(parseMode([paid,recovery],false),{pr:undefined,prepareOnly:false,once:false,recoverPr:7});
const wrongMode=spawnSync(process.execPath,['run','loop',paid,recovery],{cwd:import.meta.dir,env:{PATH:process.env.PATH},stdio:'pipe',timeout:10_000});
assert.ok(!wrongMode.error && wrongMode.status!==null && wrongMode.status!==0,'private factory must reject legacy recovery arguments');
process.umask(0o077);
await checkPublisherParent();
await checkPublication();
await checkClaims();
await checkRecoveryDiagnostic();
await checkRecoveryProof();
await checkCheckpointCompiler();
const disabled = makePublishTool(()=>({paths:paths(), sha:'', iteration:0}));
await assert.rejects(disabled.execute('local',{},undefined), /No verified publication task/);
const document = syntax.parse(await readFile(new URL('./wf.yml',import.meta.url),'utf8'),{sourceName:'wf.yml'});
const roles = await syntax.resolveAgents(document,{cwd:import.meta.dir});
assert.deepEqual(roles.map(role=>role.path).sort(),['Developer','Leader','ProofAuthor']);
for (const [name,node] of Object.entries(document.graph.nodes)) assert.equal(node.repeat,100,`${name} admission limit`);
const {Regress,ProofAuthor,Checkpoint} = document.graph.nodes;
assert.deepEqual(Object.keys(document.graph.nodes).sort(),['Analytics','Checkpoint','Developer','Leader','ProofAuthor','Record','Regress']);
assert.ok(ProofAuthor?.kind === 'agent' && Checkpoint?.kind === 'code' && Regress?.kind === 'code');
assert.deepEqual(document.graph.source?.routes,{start:['$source~>Checkpoint']});
assert.equal(document.graph.sink?.returns,'Regress');
assert.equal(ProofAuthor.trigger,'Checkpoint~>ProofAuthor');
assert.deepEqual(Checkpoint.trigger,{any:['$source~>Checkpoint','author-settled','developer-authored','Analytics~>Checkpoint']});
assert.deepEqual(Regress.trigger,{any:['Checkpoint~>Regress','checkpoint-settled','record-settled']});
const edges = new Map(document.graph.edges?.map(e=>[e.id ?? `${e.from}${e.kind==='message'?'~>':'->'}${e.to}`,e]));
assert.deepEqual([...edges.keys()].sort(),['$source~>Checkpoint','Analytics~>Checkpoint','Analytics~>Developer','Analytics~>Leader','Analytics~>Record',
  'Checkpoint~>ProofAuthor','Checkpoint~>Regress','Leader->Developer','Record~>Leader','Regress->$sink','Regress~>Analytics',
  'author-settled','checkpoint-settled','developer-authored','leader-settled','record-settled','verify-settled'].sort());
for (const [edge,from,to,on] of [['author-settled','ProofAuthor','Checkpoint','return'],['checkpoint-settled','Checkpoint','Regress',undefined]] as const) {
  const link=edges.get(edge); assert.deepEqual([link?.from,link?.to,link?.kind,link?.on],[from,to,'message',on]);
}

const run = (over: Partial<Analysis> = {}): Analysis => ({
  sha: "abc", buildOk: true, tested: 4, counts: { ACCEPT: 1, PARTIAL: 2, REJECT: 1 }, pending: 7, proofNodes: 100, checkMs: 300, solveMs: 50,
  tree: 'fixture-tree', evaluator: 'fixture-evaluator', ciPass: true, statsCases: 3,
  families: [
    { rule: "PR_TH_LEMMA", shape: "arith", pending: 5, cases: [{ path: "a.smt2", count: 3, first: "7" }, { path: "b.smt2", count: 2, first: "1" }] },
    { rule: "PR_REWRITE", shape: "bv", pending: 2, cases: [{ path: "b.smt2", count: 2, first: "9" }] },
  ],
  cases: { "ok.smt2": { outcome: "ACCEPT", wall: 1, checkMs: 200 }, "a.smt2": { outcome: "PARTIAL", wall: 1, pending: 3, checkMs: 50 }, "b.smt2": { outcome: "PARTIAL", wall: 1, pending: 4, checkMs: 50 }, "r.smt2": { outcome: "REJECT", wall: 1, stage: "stage=rewrite index=4" } },
  lemmas: 10, assumed: 2, ...over,
});

const before = run();
const queue = refreshQueue({ items: [{ id: "obligation:PR_TH_LEMMA|arith", kind: "obligation", title: "", detail: "", cases: [], weight: 0, attempts: 2, status: "open", notes: ["tried"] }] }, before);
assert.deepEqual(queue.items.map((i) => i.id).sort(), ["obligation:PR_REWRITE|bv", "obligation:PR_TH_LEMMA|arith", "reject:stage=rewrite index=4", "slow:a.smt2", "slow:b.smt2", "slow:ok.smt2"]);
assert.equal(queue.items.find((i) => i.id === "obligation:PR_TH_LEMMA|arith")?.attempts, 2, "attempts survive a refresh");
assert.equal(pickItem(queue)?.id, "reject:stage=rewrite index=4", "rejects outrank obligations");
const th = queue.items.find((i) => i.id === "obligation:PR_TH_LEMMA|arith")!;
const rw = queue.items.find((i) => i.id === "obligation:PR_REWRITE|bv")!;
assert.equal(pickItem({ items: [th, rw] })?.id, rw.id, "fewer attempts first");
th.attempts = 0;
assert.equal(pickItem({ items: [th, rw] })?.id, th.id, "then larger pending first");

const improved = run({ pending: 4, families: [{ rule: "PR_TH_LEMMA", shape: "arith", pending: 2, cases: [{ path: "a.smt2", count: 2, first: "7" }] }, before.families[1]!], cases: { ...before.cases, "a.smt2": { outcome: "PARTIAL", wall: 1, pending: 2 }, "b.smt2": { outcome: "PARTIAL", wall: 1, pending: 2 } } });
assert.equal(judge(th, before, improved).ok, true);
assert.equal(judge(th, before, run()).ok, false, "unchanged corpus is not an improvement");
assert.equal(judge(th, before, run({ ...improved, assumed: 3 })).ok, false, "new assume/admit rejects");
assert.equal(judge(th, before, run({ ...improved, cases: { ...improved.cases, "ok.smt2": { outcome: "PARTIAL", wall: 1, pending: 1 } } })).ok, false, "ACCEPT -> PARTIAL rejects");
assert.equal(judge(th, before, run({ ...improved, cases: { ...improved.cases, "b.smt2": { outcome: "REJECT", wall: 1 } } })).ok, false, "PARTIAL -> REJECT rejects");
assert.equal(judge(th, before, run({ buildOk: false })).ok, false);
const timedOut = { ...improved, cases: { ...improved.cases, "ok.smt2": { outcome: "TIMEOUT", wall: 60 } } };
assert.equal(judge(th, before, run(timedOut)).ok, false, "ACCEPT -> TIMEOUT far from the budget rejects");
const edge = run({ cases: { ...before.cases, "ok.smt2": { outcome: "ACCEPT", wall: 50, checkMs: 200 } } });
assert.equal(judge(th, edge, run(timedOut)).ok, true, "ACCEPT -> TIMEOUT at the case budget is noise");
assert.match(judge(th, edge, run(timedOut)).reasons.join(), /budget-edge noise ignored/);
const solverEdge = run({ cases: { ...before.cases, "a.smt2": { outcome: "PARTIAL", wall: 10.4, pending: 3, solveMs: 9990 } } });
assert.equal(judge(th, solverEdge, run({ ...improved, cases: { ...improved.cases, "a.smt2": { outcome: "UNKNOWN", wall: 10.7 } } })).ok, true, "PARTIAL -> UNKNOWN at the solver budget is noise");
const reject = queue.items.find((i) => i.kind === "reject")!;
assert.equal(judge(reject, before, run({ cases: { ...before.cases, "r.smt2": { outcome: "PARTIAL", wall: 1, pending: 9 } }, pending: 16 })).ok, true, "REJECT -> PARTIAL is targeted progress");
assert.equal(metrics(before).proof_steps_checked, 93);
assert.match(analyticsMarkdown(before, improved), /\| proof_steps_pending \| 7 \| 4 \|/);
const root = await mkdtemp(join(process.env.PULSE_CHECK_TMPDIR ?? '/btrfs', 'pulse-check-'));
const seed = join(root,'seed'), home = join(root,'home');
await mkdir(home);
const hash = graphHash(document), measurement = await mkdtemp(join(root,'measurement-'));
const stale = graphHash({...document,graph:{...document.graph,nodes:{...document.graph.nodes,
  ProofAuthor:{...ProofAuthor,system:'unbound measurement role'}}}});
assert.notEqual(stale,hash);
await writeFile(join(measurement,'request.json'),JSON.stringify({version:1,nonce:'fixture',expectedGraphHash:stale}));
const refused = spawnSync(process.execPath,['run','wf.ts','--once','--allow-paid'],{cwd:import.meta.dir,encoding:'utf8',
  env:{HOME:home,PATH:process.env.PATH,JUNCO_GRAPH_RUN_DIR:measurement,Z3_PULSE_LOOP_EXPECT_ITEM:'fixture',Z3_PULSE_LOOP_STATE:join(root,'unused-state')}});
assert.equal(refused.status,78); assert.match(refused.stderr,/Measurement requires the nonce-bound graph/);
await assert.rejects(readFile(join(measurement,'completion.json')),{code:'ENOENT'});
await writeFile(join(measurement,'request.json'),JSON.stringify({version:1,nonce:'effective-fixture',expectedGraphHash:hash}));
const priorRunDir = process.env.JUNCO_GRAPH_RUN_DIR;
try {
  process.env.JUNCO_GRAPH_RUN_DIR = measurement;
  const run = await readGraphRun();
  assert.ok(run); assert.equal(run.expectedGraphHash,hash);
  await writeCompletion(run,hash,{tested:242});
} finally {
  if (priorRunDir === undefined) delete process.env.JUNCO_GRAPH_RUN_DIR;
  else process.env.JUNCO_GRAPH_RUN_DIR = priorRunDir;
}
assert.deepEqual(JSON.parse(await readFile(join(measurement,'completion.json'),'utf8')),
  {version:1,nonce:'effective-fixture',terminal:true,graphHash:hash,metrics:{tested:242}});
await checkState(root);
execFileSync('btrfs',['subvolume','create',seed],{stdio:'ignore'});
try {
  const p = { ...paths(), state:root, worktree:seed };
  process.env.PULSE_NONSECRET_SENTINEL = 'host-only fixture';
  const collection = await openCollection(p);
  try {
    const binding=collection.bind();
    try {
      const bash=binding.tools.get(collection.tools.find(t=>t.name==='bash')!)!;
      const result=await bash.execute('worker-preflight',{command:'test -z "${PULSE_NONSECRET_SENTINEL:-}" && test -w "$HOME" && ulimit -t'},undefined);
      assert.equal(result.content.map(x=>x.type==='text'?x.text:'').join('').trim(),'1800');
    } finally { await binding.close(); }
  } finally { await collection.close(); }
  const env = { PATH:process.env.PATH, HOME:home, LANG:'C.UTF-8', PULSE_CHECK_TMPDIR:root, FSTAR_EXE:process.env.FSTAR_EXE, ...(process.env.PULSE_CHECK_GRAFANA ? {PULSE_CHECK_GRAFANA:process.env.PULSE_CHECK_GRAFANA}: {}) };
  for (const check of ['wiring.check.ts','telemetry.check.ts']) {
    execFileSync(process.execPath,['run',check,seed,root],{cwd:import.meta.dir,env,stdio:'inherit'});
  }
} finally { execFileSync('btrfs',['subvolume','delete',seed],{stdio:'ignore'}); }
await rm(root,{recursive:true});
console.log('Z3-pulse-loop: queue, judge, evaluator, local Git, graph and telemetry checks passed');
