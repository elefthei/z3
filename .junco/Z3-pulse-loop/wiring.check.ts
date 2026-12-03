// Literal YAML, scheduler and agent tools. Only the model and verifier measurements are offline fixtures.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { existsSync } from 'node:fs';
import { link, mkdir, readFile, readdir, rename, symlink, unlink, writeFile } from 'node:fs/promises';
import { basename, dirname, join } from 'node:path';
import { spyOn } from 'bun:test';
import * as evaluation from './evaluation.ts';
import * as state from './state.ts';
import { contentText, fauxAssistantMessage, fauxProvider, fauxToolCall, InMemoryCredentialStore, type FauxResponseFactory, type FauxResponseStep, type Message, type ToolCall } from '@earendil-works/pi-ai';
import { ModelRuntime } from '@earendil-works/pi-coding-agent';
import { agent, graph, JuncoGraph, type JuncoParameters, schedules, syntax, tools, tracer } from 'junco';
import { JuncoFrontend, type FrontendEvent } from 'junco-frontend';
import type { TSchema } from 'typebox';
import { Analytics, Record, Regress, buildLoop, campaignParent, checkpointNode, failureCode, ladder as production, recordNode, recoveryParent, runCycle, scheduler, type Loop } from './wf.ts';
import { acquire, current, next, prepare, StateConflict } from './state.ts';
import type { Recovery } from './recovery.ts';
import { digest, parts } from './publication.ts';
import { publicationFixture } from './publication.check.ts';
import { acceptedGraphFixture } from './publication.integration.check.ts';

const document = syntax.parse(await readFile(new URL('./wf.yml', import.meta.url), 'utf8'),{sourceName:'wf.yml'});
const cwd = process.argv[2];
assert.ok(cwd);
const id = graph.EdgeId.create;
const provider = 'pulse-wiring-fixture';
const recoveryModel = 'gpt-6.2-astra';
const faux = fauxProvider({api:provider, provider, models:[{id:'worker',reasoning:true},{id:'leader',reasoning:true,maxTokens:128},{id:recoveryModel,reasoning:true,maxTokens:128}]});
const credentials = new InMemoryCredentialStore();
await credentials.modify(provider, async () => ({type:'api_key', key:'offline-fixture'}));
const models = await ModelRuntime.create({credentials,modelsPath:null,allowModelNetwork:false,refreshOnCreate:false});
const catalog = faux.provider.getModels().map(m=>m.id === recoveryModel ? {...m,thinkingLevelMap:{xhigh:'xhigh' as const}} : m);
models.registerNativeProvider({...faux.provider,getModels:()=>catalog,getAllModels:()=>catalog});
const worker = {model:`${provider}/worker`,thinking:'high'} as const;
const leader = {model:`${provider}/leader`,thinking:'high'} as const;
const rungs = {smol:worker,low:worker,med:worker,high:leader,xhigh:{model:`${provider}/${recoveryModel}`,thinking:'xhigh'}} as const;
const ladder = new schedules.ModelLadder(models,rungs);
assert.throws(()=>new schedules.ModelLadder(models,{...rungs,xhigh:{...worker,thinking:'xhigh'}}),/xhigh is not supported/);
assert.deepEqual(production.xhigh,{model:`github-copilot/${recoveryModel}`,thinking:'xhigh'});
const leaderId = graph.NodeId.create('Leader'), recordId = graph.NodeId.create('Record');
const assignment = 'Formula fixture-case.smt2. Diagnostic: prove fixture obligation #17.';
const plan = 'Plan: check lemma at fixture#17; falsify using a different key.';
const authorId = graph.NodeId.create('ProofAuthor');
const expectedTools = {Leader:['find','grep','publish_verified','read'],Developer:['bash','edit','find','grep','read','release'],ProofAuthor:['edit_proof','read_proof']};
const call = (id:string) => fauxAssistantMessage([fauxToolCall('publish_verified',{}, {id})],{stopReason:'toolUse'});
function toolResult(messages: readonly Message[], id: string, error: boolean) {
  const result = messages.find(m => m.role === 'toolResult' && m.toolCallId === id);
  assert.ok(result?.role === 'toolResult');
  assert.equal(result.isError, error);
  return contentText(result.content);
}

function checkRoles(root: JuncoGraph<TSchema,unknown>) {
  for (const [node,names] of Object.entries(expectedTools)) {
    const member = root.getNode(graph.NodeId.create(node))?.state;
    assert.ok(member instanceof agent.JuncoAgent);
    assert.deepEqual(member.getTools().map(t=>t.name).sort(),names);
    assert.deepEqual(member.getActiveTools().map(t=>t.name).sort(),names);
  }
}

async function checkedBuild(...args: Parameters<typeof buildLoop>) {
  const roles: tools.ToolCollection[] = [], create = tools.ToolCollection.create;
  tools.ToolCollection.create = async (...options) => {
    const role = await create(...options);
    roles.push(role); return role;
  };
  const retired = async () => {
    assert.equal(roles.length,2);
    for (const role of roles) assert.throws(()=>role.lease(),/ToolCollection is closed/);
    await collection.lease().close(); // Caller-owned collection survives a failed or closed build.
  };
  const built = await buildLoop(...args)
    .catch(async error => { await retired(); throw error; })
    .finally(()=>{ tools.ToolCollection.create = create; });
  return {execution:built.execution,close:async () => { await built.close(); await built.close(); await retired(); }};
}


async function checkRecoveryTrace(frontend:JuncoFrontend,profile:string,report:string,verdict:unknown) {
  const response = await fetch(frontend.url+'/api/events?after=0'); assert.ok(response.ok);
  const events: FrontendEvent[] = await response.json();
  const root = events.find(e=>e.kind==='graph' && e.nodes.some(n=>n.id==='Checkpoint'));
  assert.ok(root?.kind==='graph' && root.nodes.some(n=>n.id==='ProofAuthor' && !n.child));
  const steps: string[] = [];
  for (const e of events) {
    if (e.kind!=='step' || e.graph!==root.graph) continue;
    if (e.node==='Checkpoint' && e.outcome==='yield' && e.messages.some(m=>m.edge==='checkpoint-settled')) {
      assert.deepEqual(e.messages,[{edge:'checkpoint-settled',payload:verdict}]); steps.push(e.node);
    }
    if (e.outcome!=='return') continue;
    if (e.node==='ProofAuthor') steps.push(syntax.finalText(e.value,e.node));
    if (['Regress','$sink'].includes(e.node)) { assert.deepEqual(e.value,verdict); steps.push(e.node); }
  }
  assert.deepEqual(steps,[report,'Checkpoint','Regress','$sink']);
  const phases = (await readFile(profile,'utf8')).trim().split('\n').flatMap(line=>{
    const row = JSON.parse(line);
    return (row.measurement?.probe ?? []).filter((p:{edgeId:string})=>p.edgeId==='proof_verifying')
      .map((p:{value:number})=>[row.node,p.value]);
  });
  assert.deepEqual(phases,[['Checkpoint',0],['Checkpoint',1],['Checkpoint',0]]);
}
async function checkTimeoutTrace(frontend: JuncoFrontend, recorder: Pick<tracer.ProfileRecorder<string>,'flush'>, profile: string, reason: string) {
  await recorder.flush();
  const events: FrontendEvent[] = await (await fetch(frontend.url+'/api/events?after=0')).json();
  const settled = events.flatMap(e=>e.kind==='step' && e.node==='Checkpoint' && e.outcome==='yield'
    ? e.messages.filter(m=>m.edge==='checkpoint-settled') : []).at(-1);
  assert.equal((settled?.payload as {reason?:string} | undefined)?.reason,reason);
  const rows = (await readFile(profile,'utf8')).trim().split('\n').map(line=>JSON.parse(line));
  assert.deepEqual(rows.flatMap(row=>(row.measurement?.probe ?? []).filter((p:{edgeId:string})=>p.edgeId==='proof_checkpoint_timeout')
    .map((p:{value:number})=>[row.node,p.value])),[['Checkpoint',1]]);
}

process.umask(0o077);
const collection = await tools.ToolCollection.create(cwd,{bash:{commandPrefix:'ulimit -t 1800',spawnHook:() => { throw Error('No shell calls in the offline wiring check'); }}});
try {
  for (const branchOnly of [false,true]) { await checkRecoveryGraph(branchOnly); await checkGraph(branchOnly); }
} finally { await collection.close(); }

async function checkRecoveryGraph(branchOnly: boolean) {
  const f = await publicationFixture(false,branchOnly), file = 'fstar/Z3Fixture.fst', test = 'fstar/Z3FixtureTests.fst';
  const oldText = 'let next = fuel - 1 in', newText = 'let next : nat = fuel - 1 in', edits = [{oldText,newText}];
  const source = `let prove (fuel:nat) : Lemma (fuel >= 0) =\n  if fuel > 0 then\n    ${oldText} assert (next >= 0)`;
  const original = `module Z3Fixture\n${source}\n`, revised = original.replace(oldText,newText);
  const testSource = 'module Z3FixtureTests\nlet preserves (fuel:nat) : Lemma (fuel >= 0) = ()\n';
  const testEdit = {oldText:'= ()',newText:'= assert (fuel >= 0); ()'};
  const diagnostic = 'F* Error 19 at Z3Fixture.fst:4; failed to prove: next >= 0';
  const priorDiagnostic = 'Z3TypedRootTests.plus_zero_is_identity timed out at Z3TypedRootTests.fst:677';
  const aliases = ['fstar/Z3Link.fst','fstar/Z3Hard.fst'];
  const profile = join(f.dir,'proof-profile.jsonl');
  const observer = branchOnly ? undefined : await JuncoFrontend.listen();
  const recorder = observer ? new tracer.JsonlRecorder({path:profile,costMode:'usage'}) : undefined;
  try {
    await mkdir(join(f.author,'fstar/tools'),{recursive:true});
    await Promise.all(Object.entries({
      [file]:original, [test]:testSource, [file+'i']:'module Z3Fixture\n', [aliases[0]]:original, [aliases[1]]:original,
      'fstar/tools/checker_modules.json':JSON.stringify({modules:['Z3Fixture.fst','Z3Link.fst','Z3Hard.fst'],tests:[basename(test)],cherry_modules:[]}),
    }).map(([path,bytes])=>writeFile(join(f.author,path),bytes)));
    f.git(f.author,'add','--','fstar'); f.git(f.author,'commit','-qm','Fixture proof modules');
    await f.advance('fixture-round','verified\n');
    const binding = await f.pub.initialize(f.first), p = {...f.p,base:binding.seed,reviewedUpstream:binding.upstream,fstarExe:process.env.FSTAR_EXE ?? f.p.fstarExe};
    const unlock = acquire(p);
    try {
      await prepare(p); const n = next(p); // A failed baseline leaves the current run without a Record decision.
      const head = f.head(), body = f.data.body;
      for (const mode of ['verified','duplicate','rejected','no-op','deleted-test','blank','nonterminal','provider-error','cancelled','wrong-final','stale-author','duplicate-settlement','timeout','escape','stale-turn','stale-parent','wrong-source','retry','timeout-retry','retry-cap','cancel-during-verification'] as const) {
        if (branchOnly && !['verified','duplicate','no-op','retry'].includes(mode)) continue;
        if (mode !== 'verified' && mode !== 'duplicate') await f.advance('fixture-round',mode+'\n');
        const controller = new AbortController(), {signal} = controller;
        const parent = await campaignParent(p,f.pub,signal);
        if (mode==='verified') assert.deepEqual(await recoveryParent(p,f.pub,signal),parent,'retained private parent has PR or branch authority');
        if (!branchOnly && mode === 'verified') {
          f.data.state = 'closed';
          try { await assert.rejects(recoveryParent(p,f.pub,signal), /PR authority/); }
          finally { f.data.state = 'open'; }
        }
        const evaluator = digest('fixture evaluator'), dir = join(p.state,'proof-recovery',parent.H,parent.M,parent.P,'direct-edit',evaluator);
        const r: Recovery = {...parent, pr:f.pub.pr, evaluator, dir, out:join(p.state,'baseline',parent.P,evaluator,'attempt-Fixture'), file, line:4, name:'Z3Fixture.prove',
          source:mode === 'wrong-source' ? source+' bogus' : source, diagnostic, priorDiagnostic};
        const x: Loop = {paths:p, publisher:f.pub, parent, sha:parent.P, iteration:n};
        if (mode === 'retry' || mode === 'timeout-retry' || mode === 'retry-cap' || mode === 'cancel-during-verification') {
          const io = [f.calls.reads,f.calls.writes];
          await checkCheckpointRetry(x,r,controller,mode,f.git,test,testEdit,()=>f.advance('upstream-drift',r.M+'\n'));
          assert.deepEqual([f.head(),f.data.body,f.calls.reads,f.calls.writes],[head,body,...io]);
          continue;
        }
        if (mode !== 'duplicate') x.recoveryOnly = mode === 'stale-parent' ? {...r,M:'0'.repeat(40)} : r;
        const w = join(dir,'candidate'), editedFile = join(w,file), io = [f.calls.reads,f.calls.writes];
        const savedRequest = mode==='duplicate' ? await readFile(join(dir,'request.json')) : undefined;
        const readCall = (path:string, id:string) => fauxToolCall('read_proof',{path},{id});
        const editCall = (path:string, id:string) => fauxToolCall('edit_proof',{path,edits},{id});
        const toolUse = (...calls: ToolCall[]) => fauxAssistantMessage(calls,{stopReason:'toolUse'});
        const calls = faux.state.callCount;
        let verifications = 0;
        const edited = ['verified','rejected','timeout'].includes(mode), monitored = mode==='verified' && !!observer;
        const observeTimeout = mode==='timeout' && !!observer;
        const config = {cwd,collection,context:x,signal,recorder:(monitored || observeTimeout) ? recorder : undefined,tracers:(monitored || observeTimeout) && observer !== undefined ? [observer] : []};
        const report = mode==='no-op' ? JSON.stringify({old:oldText,replacement:newText}) : 'Annotated the binder in Z3Fixture.prove.';
        const timeoutReason = `${new evaluation.FstarCheckpointTimeout().message} while verifying Z3FixtureTests.fst`;
        let checkRevoked: (()=>Promise<void>) | undefined;
        let faultDelivered = false;
        const code = {Analytics,Record,Regress,Checkpoint:checkpointNode(mode === 'no-op' || mode === 'deleted-test' ? undefined : async (_p,input) => {
            ++verifications; assert.equal(input,r); assert.ok(edited,'abnormal reports never reach verification');
            assert.ok(checkRevoked); await checkRevoked();
            assert.equal(await readFile(editedFile,'utf8'),revised,'verify the bytes edited by this author');
            const ok = mode === 'verified';
            return {status:ok ? 'verified' : 'rejected', patch:'', tree:'', out:dir, reason:ok ? 'Fixture verified' : mode==='timeout' ? timeoutReason :
              'F* Error 19 at fstar/Z3TypedRootTests.fst:677 in Z3TypedRootTests.plus_zero_is_identity; failed to prove: private goal (SMT query timed out)', tested:ok ? 242 : 0, ciPass:ok};
          })};
        if (mode==='stale-author' || mode==='duplicate-settlement') {
          const checkpoint = code.Checkpoint;
          code.Checkpoint = async c => {
            const node = await checkpoint(c), advance = node.next.bind(node);
            node.next = (...args) => {
              const view = args[0], edge = id('author-settled'), final = view?.messages.get(edge)?.[0];
              if (!view || !final) return advance(...args);
              faultDelivered = true;
              return advance({...view,messages:new Map([[edge,mode==='stale-author' ? [structuredClone(final)] : [final,final]]])});
            };
            return node;
          };
        }
        if (monitored) {
          const fail = { ...code, Record:()=>{throw Error('deliberate late construction failure');} };
          await assert.rejects(checkedBuild(document,{args:{...config,code:fail},parameters:{scheduler,ladder}}),/deliberate late construction failure/);
          assert.equal(faux.state.callCount,calls); assert.equal(existsSync(dir),false);
        }
        const {execution,close} = await checkedBuild(document,{args:{...config,code},parameters:{scheduler,ladder}});
        try {
          checkRoles(execution.graph);
          const leaf = execution.graph.getNode(authorId)!, role = leaf.state;
          assert.ok(role instanceof agent.JuncoAgent);
          const [edit,read] = role.getActiveTools().sort((a,b)=>a.name.localeCompare(b.name));
          checkRevoked = async () => {
            assert.notEqual(leaf.status,'running');
            await assert.rejects(edit.execute('no-grant',{path:file,edits}),/No active proof/);
            await assert.rejects(read.execute('no-grant',{path:file}),/No active proof/);
          };
          x.activeRecovery = r; // A forged field on the context does not grant file access.
          await assert.rejects(edit.execute('unprepared',{path:file,edits}),/No active proof/);
          await assert.rejects(read.execute('unprepared',{path:file}),/No active proof/);
          delete x.activeRecovery;
          const assigned = !['duplicate','stale-parent','wrong-source'].includes(mode);
          const responses: FauxResponseFactory[] = assigned ? [async (ctx,_options,_state,model)=>{
            assert.equal(leaf.status,'running');
            assert.ok(existsSync(join(dir,'request.json')) && existsSync(join(dir,'prepared.json')));
            assert.equal(f.git(w,'rev-parse','HEAD'),parent.P); assert.equal(f.git(w,'remote'),'');
            const users = ctx.messages.flatMap(m=>m.role==='user'?[contentText(m.content)]:[]);
            assert.equal(users.length,2); assert.ok([r.name,diagnostic,priorDiagnostic,oldText].every(t=>users[1]!.includes(t)));
            assert.ok(!users.join('').includes(p.state),'private evidence paths are not task inputs');
            if (mode==='deleted-test') return toolUse(fauxToolCall('edit_proof',{path:test,edits:[{oldText:testSource,newText:'module Z3FixtureTests\n'}]},{id:'delete-test'}));
            if (mode==='stale-turn') { x.sha='0'.repeat(40); return toolUse(editCall(file,'stale')); }
            if (mode==='escape') {
              for (const alias of aliases) await unlink(join(w,alias));
              await symlink(join(p.repo,file),join(w,aliases[0])); await link(join(p.repo,file),join(w,aliases[1]));
              return toolUse(readCall('/etc/passwd','absolute'),readCall('.git/config','git'),editCall(`../candidate/${file}`,'traversal'),
                fauxToolCall('edit_proof',{path:test,edits:[testEdit]},{id:'test'}),editCall(file+'i','interface'),editCall('fstar/Z3Untracked.fst','untracked'),
                editCall(aliases[0],'symlink'),editCall(aliases[1],'hardlink'),readCall(test,'read-test'),readCall(file+'i','read-interface'));
            }
            if (mode==='cancelled') { controller.abort(new Error('author cancelled')); return toolUse(editCall(file,'cancelled')); }
            if (mode==='nonterminal') return fauxAssistantMessage('part'.repeat(model.maxTokens),{stopReason:'length'});
            if (mode==='provider-error') return fauxAssistantMessage('',{stopReason:'error',errorMessage:'author unavailable'});
            if (mode==='blank') return fauxAssistantMessage(' ');
            if (mode==='wrong-final') {
              assert.throws(()=>execution.graph.emit(authorId,{id:id('author-settled'),payload:fauxAssistantMessage(report)}),/cannot emit on return-message/);
              x.parent={...parent,H:'0'.repeat(40)};
            }
            return edited ? toolUse(readCall(file,'before')) : fauxAssistantMessage(report);
          }] : [];
          if (edited) responses.push(ctx=>{
            assert.equal(toolResult(ctx.messages,'before',false),original);
            return toolUse(editCall(file,'apply'));
          },ctx=>{
            assert.match(toolResult(ctx.messages,'apply',false),/Successfully replaced/);
            return toolUse(readCall(file,'after'));
          },ctx=>{
            assert.equal(toolResult(ctx.messages,'after',false),revised);
            return fauxAssistantMessage(report);
          });
          if (mode==='deleted-test') responses.push(ctx=>{
            assert.match(toolResult(ctx.messages,'delete-test',false),/Successfully replaced/); return fauxAssistantMessage(report);
          });
          if (mode==='stale-turn') responses.push(ctx=>{
            assert.match(toolResult(ctx.messages,'stale',true),/No active proof/);
            return fauxAssistantMessage(' ');
          });
          if (mode==='escape') responses.push(async ctx=>{
            for (const key of ['absolute','git','traversal','interface','untracked','symlink','hardlink']) {
              const message = toolResult(ctx.messages,key,true); assert.ok(!message.includes(p.state) && !message.includes(p.repo));
            }
            assert.match(toolResult(ctx.messages,'test',false),/Successfully replaced/);
            assert.equal(await readFile(join(w,test),'utf8'),testSource.replace(testEdit.oldText,testEdit.newText));
            assert.match(toolResult(ctx.messages,'read-test',false),/module Z3FixtureTests/);
            assert.match(toolResult(ctx.messages,'read-interface',false),/module Z3Fixture/);
            return fauxAssistantMessage(' ');
          });
          const scriptErrors: unknown[] = [];
          faux.setResponses(responses.map<FauxResponseFactory>(step=>async (...args)=>{
            try { assert.equal(args[3].id,recoveryModel); assert.equal(args[1]?.reasoning,'xhigh'); return await step(...args); }
            catch (error) { scriptErrors.push(error); throw error; } // Faux converts thrown assertions to provider errors.
          }));
          await execution.run(); assert.equal(faux.state.callCount,calls,'no recovery before ingress');
          await assert.rejects(runCycle(execution,x,n,signal), e=>signal.aborted ? e===signal.reason : failureCode([e],true,false,false,false)===78);
          if (scriptErrors.length) throw new AggregateError(scriptErrors,'Recovery provider assertions');
          await assert.rejects(edit.execute('after-final',{path:file,edits}),/No active proof/);
          const sink = execution.graph.result(execution.graph.sink.id);
          if (edited || mode==='no-op' || mode==='deleted-test') {
            assert.ok(sink._tag === 'Some');
            const reason = mode === 'rejected' ? 'F* Error 19 at fstar/Z3TypedRootTests.fst:677 in Z3TypedRootTests.plus_zero_is_identity (SMT query timed out)' :
              mode === 'no-op' ? 'Private proof repair rejected while checking recovery checkout' : mode==='deleted-test' ? 'Private proof repair rejected while checking proof boundaries' : x.recoveryResult!.reason;
            assert.deepEqual(sink.value,{kind:'private-proof-recovery',status:mode === 'verified' ? 'verified' : 'rejected',tested:mode === 'verified' ? 242 : 0,reason});
            if (mode === 'no-op') assert.match(JSON.parse(await readFile(join(dir,'result.json'),'utf8')).detail,/No proof files edited/);
            if (mode==='deleted-test') assert.match(JSON.parse(await readFile(join(dir,'result.json'),'utf8')).detail,/Missing original proof declaration/);
            const author = execution.graph.result(authorId); assert.ok(author._tag==='Some');
            assert.equal(syntax.finalText(author.value,'ProofAuthor'),report);
            if (monitored) { await recorder!.flush(); await checkRecoveryTrace(observer!,profile,report,sink.value); }
            if (observeTimeout) await checkTimeoutTrace(observer!,recorder!,profile,timeoutReason);
            await assert.rejects(runCycle(execution,x,n,signal));
          } else assert.equal(sink._tag,'None');
          if (assigned) assert.equal(await readFile(editedFile,'utf8'),edited ? revised : original);
          assert.equal(faultDelivered,mode==='stale-author' || mode==='duplicate-settlement');
          for (const name of ['Analytics','Leader','Developer','Record'])
            assert.equal(execution.graph.getNode(graph.NodeId.create(name))!.status,'ready',`${name} was activated`);
          assert.equal(x.result,undefined); assert.equal(x.publication,undefined); assert.equal(current(p),n);
          assert.equal(f.git(p.worktree,'rev-parse','HEAD'),parent.P); assert.equal(await readFile(join(p.repo,file),'utf8'),original);
          if (mode !== 'duplicate' || branchOnly) assert.deepEqual([f.calls.reads,f.calls.writes],io);
          assert.equal(f.calls.writes,io[1]); assert.equal(f.head(),head); assert.equal(f.data.body,body);
          assert.equal(faux.state.callCount-calls,responses.length);
          assert.equal(verifications,Number(edited),'verify the actual candidate once, never an abnormal return');
          console.log(`private proof ${mode}: ${responses.length} provider responses, no public work`);
        } finally { await close(); }
        assert.equal(existsSync(join(dir,'request.json')),mode!=='stale-parent');
        assert.equal(existsSync(join(dir,'prepared.json')),!['wrong-source','stale-parent'].includes(mode));
        if (savedRequest) assert.deepEqual(await readFile(join(dir,'request.json')),savedRequest,'parked reservation was not replaced');
        if (mode==='no-op') assert.ok(existsSync(join(dir,'result.json')),'cleanup retained the independent rejection');
        assert.equal((await f.pub.binding()).head,binding.head);
      }
    } finally { unlock(); if (existsSync(p.worktree)) execFileSync('/usr/bin/btrfs',['subvolume','delete',p.worktree],{stdio:'pipe'}); }
  } finally { try { await recorder?.close(); } finally { try { await observer?.close(); } finally { await f.close(); } } }
}

/** Local transport and measured outcomes only; keep the real verifier, parser, evidence and retry reservations. */
async function checkCheckpointRetry(x:Loop, r:Recovery, controller:AbortController,
  mode:'retry'|'timeout-retry'|'retry-cap'|'cancel-during-verification', git:(cwd:string,...args:string[])=>string,
  test:string, testEdit:{oldText:string;newText:string}, advanceUpstream:()=>Promise<string>) {
  const {signal} = controller, p = x.paths, n = x.iteration;
  const cancel = mode==='cancel-during-verification', capped = mode==='retry-cap', timeout = mode==='timeout-retry';
  const expected = cancel ? 1 : 2;
  assert.ok(x.publisher?.isFixture && !x.recoveryOnly);
  p.fstarExe = process.env.FSTAR_EXE ?? p.fstarExe;
  const sourceEdit = {oldText:'let next = fuel - 1 in',newText:'let next : nat = fuel - 1 in'};
  const changes = [{path:r.file,edit:sourceEdit},{path:test,edit:testEdit}];
  const originals = await Promise.all(changes.map(c=>readFile(join(p.repo,c.path),'utf8')));
  const candidate = (i:number,j:number) => i>j ? originals[j]!.replace(changes[j]!.edit.oldText,changes[j]!.edit.newText) : originals[j]!;
  const diagnostic = '* Error 19 at Z3FixtureTests.fst(2,4-2,9):\n  - Failed to prove: fuel >= 0\nZ3FixtureTests.preserves, profiled FStarC.TypeChecker.Tc.process_one_decl:\nF* verification failed: Z3FixtureTests.fst\n';
  const errorReason = 'F* Error 19 at fstar/Z3FixtureTests.fst:2 in Z3FixtureTests.preserves; failed to prove: fuel >= 0';
  const timeoutReason = `${new evaluation.FstarCheckpointTimeout().message} while verifying Z3FixtureTests.fst`;
  const stderr = 'dropped stderr prefix'+'x'.repeat(9000)+'\n'+diagnostic, cpp = 'smt_model_checker.cpp:28: compiler output';
  const stdout = 'fixture stdout is not checkpoint feedback';
  const attempts:string[] = [];
  let firstTask:string | undefined, previousRecord:Buffer | undefined, previousPatch:Buffer | undefined;
  let measurements = 0, baselines = 0;
  const edge = id('Checkpoint~>ProofAuthor');
  const observed: JuncoParameters['scheduler'] = (label,path) => {
    const policy = scheduler(label,path);
    return async (snapshot,stop) => {
      const decision = await policy(snapshot,stop);
      if (!path && snapshot.nodes.get(authorId)?.status==='running' && decision.selected.some(node=>node.nodeId===authorId && node.readEdges.includes(edge))) {
        const batch = snapshot.inputs.get(authorId)!.messages.get(edge)!;
        assert.equal(batch.length,1);
        const task = batch[0] as {taskId:string;text:string;history:unknown[]};
        const i = attempts.length, active = x.activeRecovery!;
        assert.equal(measurements,i,'one independent verification between consecutive assignments');
        assert.ok(!attempts.includes(active.dir),'never reopen a checked workspace for editing');
        if (!i) {
          assert.ok(task.taskId); firstTask=task.taskId;
          assert.deepEqual(task.history,[]); assert.ok(task.text.includes(r.diagnostic));
        } else {
          assert.equal(task.taskId,firstTask,'one repair retains its task identity');
          const reason = timeout ? timeoutReason : errorReason, handoff = timeout ? '' : stderr.slice(-8192);
          assert.deepEqual(task.history,[{node:'Checkpoint',desc:reason,handoff}]);
          assert.ok(task.text.includes(reason) && task.text.includes(test.split('/')[1]!));
          assert.ok(!task.text.includes(stdout) && !task.text.includes(cpp) && !task.text.includes('dropped stderr prefix'));
          if (!timeout) assert.ok(task.text.includes(handoff));
          const dir=attempts[i-1]!;
          previousRecord=await readFile(join(dir,'result.json')); previousPatch=await readFile(join(dir,'attempt.patch'));
          assert.equal(JSON.parse(previousRecord.toString()).reason,reason);
        }
        attempts.push(active.dir);
      }
      return decision;
    };
  };
  const code = {Regress,Analytics,Record,Checkpoint:checkpointNode(undefined,async ()=>{ ++baselines; return r; })};
  const doc = capped ? structuredClone(document) : document;
  if (capped) for (const role of ['ProofAuthor','Checkpoint']) doc.graph.nodes[role]!.repeat=3;
  const {execution,close} = await checkedBuild(doc,{args:{cwd,collection,context:x,signal,code,tracers:[]},parameters:{scheduler:observed,ladder}});
  // The local parent lacks the protected upstream/corpus; measure only the registered files edited in this attempt.
  const scope = spyOn(evaluation,'validatePatch').mockImplementation(async (_p,base,w)=>{
    assert.equal(base,r.P);
    assert.deepEqual(git(w,'diff','--cached','--name-only',base,'--').split('\n'),changes.slice(0,measurements+1).map(c=>c.path));
  });
  const identity = spyOn(evaluation,'evaluatorIdentity').mockResolvedValue(r.evaluator);
  const build = spyOn(evaluation,'regress').mockImplementation(async (q,out,stop,run,cache)=>{
    const i = measurements++;
    assert.ok(run && i < expected);
    assert.equal(out,join(attempts[i]!,'after'));
    assert.equal(cache,join(i ? join(attempts[i-1]!,'after') : r.out,'fstar-cache'));
    for (const [j,c] of changes.entries()) assert.equal(await readFile(join(q.worktree,c.path),'utf8'),candidate(i+1,j));
    const ok = i===1 && !capped, log = join(out,'build.log');
    const result = await run(['/bin/sh','-c','printf "%s\\n" "$1"; printf "%s" "$2" >&2; exit "$3"','checkpoint',
      timeout && !i ? 'Verifying Z3Fixture.fst\nVerifying Z3FixtureTests.fst' : stdout,
      timeout && !i ? cpp : ok ? 'verified stderr is not a rejection\n' : stderr,ok ? '0' : '1'],{cwd:q.worktree,log,signal:stop});
    if (cancel) { controller.abort(new Error('cancelled during checkpoint verification')); signal.throwIfAborted(); }
    if (!i && mode==='retry') assert.notEqual(await advanceUpstream(),r.M,'retry must keep its retained parent after upstream moves');
    if (!i && timeout) throw new evaluation.FstarCheckpointTimeout();
    const bytes = await readFile(log);
    assert.ok(bytes.includes(stdout));
    await writeFile(join(out,'build.json'),JSON.stringify({sha:r.P,tree:git(q.worktree,'write-tree'),evaluator:r.evaluator,
      exit_code:result.code,build_log_sha256:digest(bytes)}),{flag:'wx'});
    return result.code===0;
  });
  const analysis = spyOn(evaluation,'analyze').mockImplementation(async (_q,out,sha)=>{
    const build = JSON.parse(await readFile(join(out,'build.json'),'utf8')), ok = build.exit_code===0;
    const cases:evaluation.Analysis['cases']={}, counts:evaluation.Analysis['counts']={};
    if (ok) { for (let i=0;i<242;++i) cases[`fixture/${i}.smt2`]={outcome:'ACCEPT',wall:1}; counts.ACCEPT=242; }
    return {sha,tree:build.tree,evaluator:r.evaluator,buildOk:ok,ciPass:ok,tested:ok?242:0,
      evidenceSha256:ok?digest(JSON.stringify(cases)):undefined,counts,cases,pending:0,proofNodes:0,checkMs:0,solveMs:0,
      statsCases:0,families:[],lemmas:0,assumed:0};
  });
  try {
    if (mode==='retry') x.collection = await tools.ToolCollection.create(p.worktree);
    const calls = faux.state.callCount, steps:FauxResponseFactory[] = [], errors:unknown[] = [];
    for (let i=0;i<expected;++i) {
      const {path,edit}=changes[i]!;
      steps.push(async ctx=>{
        assert.equal(measurements,i); assert.equal(x.activeRecovery!.dir,attempts[i]);
        for (const [j,c] of changes.entries()) assert.equal(await readFile(join(attempts[i]!,'candidate',c.path),'utf8'),candidate(i,j));
        const task = ctx.messages.flatMap(m=>m.role==='user'?[contentText(m.content)]:[]).at(-1)!;
        assert.ok(task.includes(firstTask!));
        if (i) {
          assert.ok(task.includes(timeout ? timeoutReason : errorReason));
          assert.ok(ctx.messages.some(m=>m.role==='assistant' && contentText(m.content)===`Edited ${r.file}.`),'same ProofAuthor session');
        }
        return fauxAssistantMessage([fauxToolCall('edit_proof',{path,edits:[edit]},{id:`change-${i}`})],{stopReason:'toolUse'});
      },ctx=>{
        assert.match(toolResult(ctx.messages,`change-${i}`,false),/Successfully replaced/);
        return fauxAssistantMessage(`Edited ${path}.`);
      });
    }
    faux.setResponses(steps.map<FauxResponseFactory>(step=>async (...args)=>{
      try { assert.equal(args[3].id,recoveryModel); assert.equal(args[1]?.reasoning,'xhigh'); return await step(...args); }
      catch (e) { errors.push(e); throw e; }
    }));
    await execution.run(); assert.equal(faux.state.callCount,calls);
    await assert.rejects(runCycle(execution,x,n,signal),e=>{
      if (errors.length) throw new AggregateError(errors,'Retry provider assertions');
      return cancel ? signal.aborted && e===signal.reason :
        e instanceof StateConflict && (capped?/rejected.*parked for operator review/i:/verified.*parked for operator review/i).test(e.message);
    });
    assert.equal(baselines,1); assert.equal(measurements,expected); assert.equal(attempts.length,expected);
    assert.equal(x.activeRecovery!.dir,attempts.at(-1));
    assert.deepEqual((await readdir(dirname(r.dir))).sort(),attempts.map(d=>basename(d)).sort(),'no unfinished successor reservation');
    const sink = execution.graph.result(execution.graph.sink.id);
    if (cancel) {
      assert.equal(sink._tag,'None'); assert.equal(x.recoveryResult,undefined);
      assert.ok(!existsSync(join(r.dir,'result.json')));
    } else {
      assert.deepEqual(await readFile(join(r.dir,'result.json')),previousRecord);
      assert.deepEqual(await readFile(join(r.dir,'attempt.patch')),previousPatch);
      for (const [i,dir] of attempts.entries()) for (const [j,c] of changes.entries())
        assert.equal(await readFile(join(dir,'candidate',c.path),'utf8'),candidate(i+1,j));
      assert.ok(sink._tag==='Some');
      assert.deepEqual(sink.value,capped ? {kind:'private-proof-recovery',status:'rejected',tested:0,
        reason:'F* Error 19 at fstar/Z3FixtureTests.fst:2 in Z3FixtureTests.preserves',stderr:stderr.slice(-8192)} :
        {kind:'private-proof-recovery',status:'verified',tested:242,reason:'Private proof repair passed strict verification and all 242 cases'});
      await assert.rejects(runCycle(execution,x,n,signal));
    }
    assert.equal(faux.state.callCount-calls,steps.length,'no stale activation or extra paid turn');
    for (const node of ['Analytics','Leader','Developer','Record']) assert.equal(execution.graph.getNode(graph.NodeId.create(node))!.status,'ready');
    assert.equal(x.selected,undefined); assert.equal(x.result,undefined); assert.equal(x.publication,undefined);
    assert.equal(current(p),n); assert.equal(git(p.worktree,'rev-parse','HEAD'),r.P);
    for (const [j,c] of changes.entries()) assert.equal(await readFile(join(p.repo,c.path),'utf8'),originals[j]);
  } finally {
    analysis.mockRestore(); build.mockRestore(); identity.mockRestore(); scope.mockRestore();
    try { await close(); } finally { await x.collection?.close(); }
  }
}

async function checkGraph(branchOnly: boolean) {
  const fixture = await acceptedGraphFixture(branchOnly);
  try {
  const {f} = fixture;
  const modes = ['idle','verification-first','plan-first','rejected','ci-red','timeout','mixed-input','local-accepted','stale-feedback','duplicate-plan','stale-plan','blank-writer','aborted-writer','wrong-tree','missing-receipt','blank-leader','nonterminal-leader','cancelled-leader','stale-evidence','measurement','accepted','blank-after-push'] as const;
  let localIteration = 0;
  for (const mode of modes) {
    if (branchOnly && !['idle','rejected','accepted'].includes(mode)) continue;
    const {context:seed,result:privateResult,verify} = mode === 'blank-after-push' ? await fixture.cycle() : fixture;
    const before = seed.selected!.before, item = seed.selected!.item!, verified = seed.verification!;
    const evidence = verified.report!.text;
    const originalHead = fixture.head(), originalBody = fixture.body();
    const second = ['missing-receipt','blank-leader','nonterminal-leader','cancelled-leader','stale-evidence','measurement','accepted','blank-after-push'].includes(mode);
    const extraPlan = mode === 'duplicate-plan' || mode === 'stale-plan';
    const privateAccept = second || extraPlan || mode === 'wrong-tree' || mode === 'local-accepted';
    const active = !['idle','verification-first','stale-feedback'].includes(mode);
    const iteration = privateAccept ? seed.iteration : ++localIteration;
    const x: Loop = {paths:seed.paths, sha:seed.sha, iteration, parent:seed.parent, beforeOut:seed.beforeOut, publisher:mode === 'local-accepted' ? undefined : f.pub};
    const base = {sha:x.sha, out:seed.beforeOut!};
    const selected = {before, item:active ? item : null};
    const controller = new AbortController(), events: string[] = [];
    const task = graph.nodes.Task.create({kind:'prompt',text:assignment,spec:'One checked change with a falsifying case.'});
    const io = () => [f.calls.reads, f.calls.writes];
    const priorIO = io(), nBefore = faux.state.callCount;
    let planning: unknown;
    const timeoutProfile = join(f.dir,'ordinary-timeout.jsonl');
    const observer = mode==='timeout' ? await JuncoFrontend.listen() : undefined;
    const recorder = observer ? new tracer.JsonlRecorder({path:timeoutProfile,costMode:'usage'}) : undefined;
    const code: Record<string, syntax.DeterministicNode<Loop>> = {
      Regress,
      Checkpoint: checkpointNode(undefined,async (_c, _signal, received) => {
        assert.equal(received, iteration - 1);
        events.push('baseline'); return base;
      }),
      Analytics: c=>new graph.nodes.Deterministic<TSchema,unknown>(async function*(){
        const inputs = yield [];
        assert.deepEqual(inputs.messages.get(id('Regress~>Analytics')),[base]);
        x.selected = selected; events.push('analytics');
        const send = (edge:string, value:unknown)=>graph.Message.create(c.edges.get(edge)!,value);
        const outputs=[send('Analytics~>Record', selected)];
        if(active) outputs.push(send('Analytics~>Leader',task),send('Analytics~>Developer',task));
        else outputs.push(send('Analytics~>Checkpoint',{idle:true}));
        return new graph.FinalMessages(outputs);
      },c.policy),
      Record:recordNode(async (_p,input)=>{
        assert.equal(input.before,selected.before); assert.equal(input.item,selected.item); assert.equal(input.after,x.verification!.after);
        if (mode==='timeout') { assert.ok(input.reasons?.includes(new evaluation.FstarCheckpointTimeout().message)); assert.equal(input.after,null); }
        if (mode==='blank-writer') { assert.ok(input.attempt); assert.equal(input.report,null); assert.equal(input.after,null); }
        if (mode === 'ci-red') assert.match(input.reasons?.join() ?? '',/candidate build or corpus CI failed/);
        events.push('record');
        if (privateAccept) return privateResult; // Already archived by the real state.record() in this fixture.
        return {...privateResult,iteration:mode==='stale-feedback'?iteration-1:iteration,item:selected.item?.id ?? null,ok:false,ciPass:false,commit:null,patch:null,after:null,report:input.report,reasons:input.reasons ?? ['idle'],accepted_change:0};
      }),
    };
    const recordReads: string[] = [];
    const policy: JuncoParameters['scheduler'] = scheduler;
    const testScheduler: JuncoParameters['scheduler'] = (label,path) => {
      const next = policy(label,path);
      return async (snapshot,signal) => {
        const decision = await next(snapshot,signal);
        if (path || !decision.selected.some(n=>n.nodeId===recordId)) return decision;
        // Let the real producers fill the FIFOs; the stale case first consumes the genuine plan.
        const others = decision.selected.filter(n=>n.nodeId!==recordId);
        if (others.length && (mode==='duplicate-plan' || mode==='plan-first' || mode==='verification-first' || (mode==='stale-plan' && x.verification)))
          return {selected:others};
        const inbox = snapshot.inputs.get(recordId)!.messages;
        return {selected:decision.selected.map(n=>{
          if (n.nodeId!==recordId || snapshot.nodes.get(recordId)?.status!=='running') return n;
          const readEdges = ((mode==='stale-plan' || mode==='verification-first') && inbox.get(id('verify-settled'))?.length)
            ? [id('verify-settled')] : n.readEdges;
          assert.equal(readEdges.length,1,'each Record admission reads one satisfied FIFO');
          const edge = readEdges[0]!;
          recordReads.push(`${edge}:${inbox.get(edge)!.length}`);
          return {...n,readEdges};
        })};
      };
    };
    const capture = spyOn(state,'capture').mockImplementation(async (_p,i,sha)=>{
      assert.equal(i,iteration); assert.equal(sha,base.sha);
      return seed.attempt!; // This fixture already archived and validated this exact tree with state.capture.
    });
    const paths = spyOn(state,'verificationPaths').mockImplementation(async (p,a)=>{ assert.equal(a,seed.attempt); return p; });
    const build = spyOn(evaluation,'regress').mockImplementation(async ()=>{
      if (mode==='timeout') throw new evaluation.FstarCheckpointTimeout();
      if (!privateAccept && mode!=='ci-red') throw Error('Fixture build rejected');
      return true;
    });
    const analysis = spyOn(evaluation,'analyze').mockImplementation(async ()=>{
      if (extraPlan) execution.graph.emit(graph.NodeId.create('Analytics'),{id:id('Analytics~>Leader'),payload:task});
      return mode==='ci-red' ? {...verified.after!,ciPass:false} : mode==='wrong-tree' ? {...verified.after!,tree:'0'.repeat(40)} : verified.after!;
    });
    const {execution,close}=await checkedBuild(document,{args:{cwd,collection,code,context:x,signal:controller.signal,recorder,tracers:observer === undefined ? [] : [observer]},parameters:{scheduler:testScheduler,ladder}},x.publisher ? verify : undefined);
    try {
      const originalLeader = execution.graph.getNode(leaderId)!.state;
      checkRoles(execution.graph);
      await execution.run();
      assert.equal(events.length,0,'no cycle before source ingress');
      assert.equal(faux.state.callCount,nBefore,'no model before source ingress');
      assert.equal(execution.graph.result(execution.graph.sink.id)._tag,'None');
      const script: FauxResponseStep[] = [];
      if (active) {
        for (const role of ['leader','worker'] as const) {
          script.push((context,options,_state,model)=>{
            const users = context.messages.flatMap(m=>m.role==='user'?[contentText(m.content)]:[]);
            assert.equal(model.id,role); assert.equal(options?.reasoning,'high');
            assert.equal(users.length,2,'one staged instruction and one separately steered task');
            assert.ok(users[1]!.includes(task.taskId)); assert.equal(users[1]!.split(assignment).length-1,1);
            if (role==='worker') {
              const l = execution.graph.result(leaderId); assert.ok(l._tag==='Some'); planning=l.value;
              if (mode==='mixed-input') execution.graph.emit(graph.NodeId.create('Analytics'),{id:id('Analytics~>Checkpoint'),payload:{idle:true}});
            }
            assert.ok(!users[0]!.includes(assignment));
            if(role==='worker') assert.ok(users[0]!.includes(plan));
            events.push(role);
            if(role==='leader' && mode==='accepted') return call('premature');
            if(role==='worker' && mode==='aborted-writer') controller.abort(new Error('fixture cancelled during Developer turn'));
            return fauxAssistantMessage(role==='leader'?plan:mode==='blank-writer'?'   ':evidence);
          });
          if (role==='leader' && mode==='accepted') script.push(ctx=>{
            assert.match(toolResult(ctx.messages,'premature',true), /No verified publication task/);
            assert.deepEqual(io(),priorIO);
            events.push('denied'); return fauxAssistantMessage(plan);
          });
        }
      }
      if (extraPlan) script.push((ctx,_options,_state,model)=>{
        assert.equal(model.id,'leader');
        assert.ok(ctx.messages.some(m=>m.role==='assistant' && contentText(m.content)===plan));
        assert.equal(x.publication,undefined,'no permit on the duplicate planning admission');
        events.push('replan'); return fauxAssistantMessage('Second planning return, not a receipt.');
      });
      if (second) {
        script.push((ctx,options,_state,model)=>{
          assert.equal(model.id,'leader'); assert.equal(options?.reasoning,'high');
          assert.equal(execution.graph.getNode(leaderId)!.state,originalLeader);
          assert.ok(ctx.messages.some(m=>m.role==='assistant' && contentText(m.content)===plan),'same planning session');
          const tasks = ctx.messages.flatMap(m=>m.role==='user'?[contentText(m.content)]:[]);
          assert.ok(tasks.at(-1)?.includes(`verified iteration ${iteration} for ${f.pub.url}`));
          const stillPlanning = execution.graph.result(leaderId);
          assert.ok(stillPlanning._tag==='Some' && stillPlanning.value === planning);
          assert.equal(execution.graph.observe().inputs.get(recordId)?.messages.get(id('leader-settled'))?.length ?? 0,0,'planning FIFO was drained before publication');
          assert.deepEqual(io(),priorIO,'requesting a turn must not query the PR');
          events.push('publication');
          if (mode==='cancelled-leader') controller.abort(new Error('fixture cancelled during publication turn'));
          if (mode==='missing-receipt' || mode==='cancelled-leader') return fauxAssistantMessage('Published, according to the model.');
          if (mode==='blank-leader') return fauxAssistantMessage('  ');
          // Faux counts four characters per token. A short "length" response asks Pi to compact and retry.
          if (mode==='nonterminal-leader') return fauxAssistantMessage('part'.repeat(model.maxTokens),{stopReason:'length'});
          if (mode==='stale-evidence') x.verification = {...x.verification!,after:{...verified.after!,tree:'0'.repeat(40)}};
          if (mode==='measurement') process.env.JUNCO_GRAPH_RUN_DIR = cwd;
          return call('publish');
        });
        if (mode==='stale-evidence' || mode==='measurement') script.push(ctx=>{
          assert.match(toolResult(ctx.messages,'publish',true), /No verified publication task|Stale publication permission/);
          assert.deepEqual(io(),priorIO); events.push('denied'); return fauxAssistantMessage('No receipt.');
        });
        if (mode==='blank-after-push') script.push(ctx=>{
          assert.equal(toolResult(ctx.messages,'publish',false), f.pub.commitUrl(fixture.head()));
          events.push('published'); return fauxAssistantMessage('  ');
        });
        if (mode==='accepted') {
          let updated: number[];
          script.push(ctx=>{
            assert.equal(toolResult(ctx.messages,'publish',false), f.pub.commitUrl(fixture.head()));
            updated = io(); events.push('published'); return call('duplicate');
          },ctx=>{
            const text = toolResult(ctx.messages,'duplicate',false);
            assert.equal(text,f.pub.commitUrl(fixture.head())); assert.deepEqual(io(),updated);
            events.push('duplicate'); return fauxAssistantMessage(text);
          });
        }
      }
      faux.setResponses(script);
      const cycle = runCycle(execution,x,iteration-1,controller.signal);
      if (extraPlan) {
        await assert.rejects(cycle,e=>failureCode([e],true,false,false,false)===78);
        assert.ok(recordReads.includes(mode==='duplicate-plan' ? 'leader-settled:2' : 'leader-settled:1'));
        if (mode==='stale-plan') {
          assert.equal(recordReads.at(-1),'verify-settled:1');
          assert.equal(execution.graph.observe().inputs.get(recordId)!.messages.get(id('leader-settled'))?.length,1,'another real plan was queued before publication');
        }
        assert.equal(x.publication,undefined);
        assert.equal(existsSync(join(x.paths.state,'runs',String(iteration),'publication','request.json')),false);
        assert.equal(execution.graph.result(execution.graph.sink.id)._tag,'None');
        assert.equal(fixture.head(),originalHead); assert.deepEqual(io(),priorIO);
      } else if (second && mode!=='accepted' || mode==='wrong-tree') {
        await assert.rejects(cycle,(err:unknown)=>err instanceof StateConflict && failureCode([err],true,controller.signal.aborted,false,false)===78);
        assert.equal(execution.graph.result(execution.graph.sink.id)._tag,'None');
        if (mode==='blank-after-push') {
          assert.notEqual(fixture.head(),originalHead); assert.equal(f.calls.writes,priorIO[1]!+1);
          await assert.rejects(campaignParent(x.paths,f.pub,controller.signal),/lacks a confirmed final Leader return/);
          assert.equal(fixture.verified.length,2); assert.equal(f.calls.writes,priorIO[1]!+1);
        } else {
          assert.equal(fixture.head(),originalHead); assert.deepEqual(io(),priorIO);
          if (second) {
            const dir=join(x.paths.state,'runs',String(iteration),'publication');
            const saved=JSON.parse(await readFile(join(dir,'request.json'),'utf8'));
            assert.equal(saved.privateCommit,privateResult.commit); assert.equal(saved.tree,seed.attempt!.tree);
            // Preserve this parked trial and start the next graph at the same immutable private decision.
            await rename(dir,join(f.dir,`parked-${mode}`));
          }
        }
      } else if(mode==='mixed-input'||mode==='aborted-writer'||mode==='stale-feedback') {
        await assert.rejects(cycle);
        assert.equal(execution.graph.result(execution.graph.sink.id)._tag,'None');
      } else {
        const {result}=await cycle; assert.equal(result,x.result);
        if (observer) await checkTimeoutTrace(observer,recorder!,timeoutProfile,new evaluation.FstarCheckpointTimeout().message);
        for (const n of [recordId,graph.NodeId.create('Regress'),execution.graph.sink.id]) {
          const ret=execution.graph.result(n); assert.ok(ret._tag==='Some' && ret.value===result);
        }
        await assert.rejects(runCycle(execution,x,iteration,controller.signal));
        if(mode==='accepted'){
          const h=fixture.head();
          assert.notEqual(h,originalHead); assert.notEqual(h,result.commit);
          assert.equal(f.git(f.fork,'rev-parse',`${h}^`),seed.parent!.P); assert.equal(f.git(f.fork,'rev-parse',`${h}^{tree}`),seed.attempt!.tree);
          if (branchOnly) {
            assert.equal(f.pub.commitUrl(h),`https://github.com/elefthei/z3/commit/${h}`);
            assert.equal(f.git(f.fork,'rev-parse','refs/heads/feat/fstar-proofs-junco'),h);
            assert.deepEqual(io(),[0,0]); assert.equal(fixture.body(),originalBody);
          } else {
            const body=parts(fixture.body()), previousBody=parts(originalBody);
            assert.equal(body.prefix,previousBody.prefix); assert.equal(body.suffix,previousBody.suffix);
            assert.equal(body.block.split('[PR #7]').length-1,1); assert.ok(body.block.includes(f.pub.commitUrl(h)));
            assert.equal(f.calls.writes,priorIO[1]!+1);
          }
          assert.equal(fixture.verified.length,1);
        } else { assert.deepEqual(io(),priorIO); assert.equal(fixture.head(),originalHead); }
        events.push('sink');
      }
      const expected=['baseline','analytics',...(active?['leader',...(mode==='accepted'?['denied']:[]),'worker']:[])];
      if(mode!=='aborted-writer' && mode!=='mixed-input') expected.push(extraPlan?'replan':'record');
      if(second) expected.push('publication');
      if(mode==='accepted') expected.push('published','duplicate');
      if(mode==='blank-after-push') expected.push('published');
      if(mode==='stale-evidence'||mode==='measurement') expected.push('denied');
      if(['idle','plan-first','verification-first','local-accepted','rejected','ci-red','blank-writer','timeout','accepted'].includes(mode)) expected.push('sink');
      if(mode==='plan-first') assert.deepEqual(recordReads,['leader-settled:1','Analytics~>Record:1','verify-settled:1']);
      if(mode==='verification-first') assert.deepEqual(recordReads,['verify-settled:1','Analytics~>Record:1']);
      if(mode==='accepted') assert.deepEqual(recordReads,['Analytics~>Record:1','leader-settled:1','verify-settled:1','leader-settled:1']);
      assert.deepEqual(events,expected);
      assert.equal(faux.state.callCount-nBefore,script.length);
      assert.equal(execution.graph.getNode(authorId)!.status,'ready','ordinary cycle must not activate recovery');
      assert.equal(capture.mock.calls.length,Number(active && !['aborted-writer','mixed-input'].includes(mode)));
      assert.equal(build.mock.calls.length,Number(active && !['aborted-writer','blank-writer','mixed-input'].includes(mode)));
      if (x.verification?.report) assert.equal(x.verification.report.text,evidence);
      console.log(`${mode}: ${events.join(' -> ')}`);
    }finally{
      capture.mockRestore(); paths.mockRestore(); build.mockRestore(); analysis.mockRestore();
      delete process.env.JUNCO_GRAPH_RUN_DIR;
      try { await close(); } finally { try { await recorder?.close(); } finally { await observer?.close(); } }
    }
  }
  } finally { await fixture.close(); }
}
