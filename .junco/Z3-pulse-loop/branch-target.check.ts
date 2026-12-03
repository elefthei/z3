import assert from 'node:assert/strict';
import { lstatSync, mkdirSync, mkdtempSync, readdirSync, writeFileSync } from 'node:fs';
import { basename, dirname, join } from 'node:path';
import { fauxAssistantMessage } from '@earendil-works/pi-ai';
import { assessBranch, readBranchBasis, regressionBasis } from './branch-basis.ts';
import { requestPublication } from './certification.ts';
import { freezeDiscovery, observedWitnesses, scanDiscovery, seal, witnessPage, type Frozen, type Observation, type OfferHistory, type RoundVerdict } from './discovery.ts';
import { analyze, evaluatorIdentity, evaluationPaths, forkPaths, must, prCandidateFailure, regress, sh, validatePatch } from './evaluation.ts';
import { checkForkTransaction } from './fork-transaction.check.ts';
import { nativeRuleFixture } from './native-rule-fixture.check.ts';
import { branchName, digest, Publisher, type Parent } from './publication.ts';
import { recoveryTools } from './recovery-tools.ts';
import { reviewedHooks, type RuleHook } from './rule-edit.ts';
import { acquire, adoptPrParent, branchIteration, current, evidenceBytes, ownedDirectory, paths, prepare, recordBranch, StateConflict, type Paths } from './state.ts';
import { admitGenerator, bindOffer, closeActivity, generatorReturn, type Assignment } from './target.ts';
import { reserveTargetAttempt, revokeTargetAttempt, targetWorkspace } from './target-attempt.ts';
import { promotedLedger, retainPromoted, targetFailure, verifyPromoted } from './target-gate.ts';
import { verifyTarget } from './target-verify.ts';
import { reconcile, type Receipt } from './transaction.ts';

const read=(path:string)=>JSON.parse(evidenceBytes(path).toString());
const runDir=(p:Paths,n:number)=>join(p.state,'runs',String(n));
type Repair={p:Paths;pub:Publisher;receipt:Receipt};
function fixtureRoot(dir:string) {
  assert.equal(dirname(dir),'/btrfs/junco-test-tmp');assert.match(basename(dir),/^native-fork\.[A-Za-z0-9]+$/);
  assert.equal(ownedDirectory(dir,true).mode & 0o077,0);
}

/** Reopen a finished local repair without rerunning its import or impersonating its evaluator. */
export async function reopenNativeRepair(dir:string):Promise<Repair> {
  fixtureRoot(dir);
  const state=join(dir,'Z3-pulse-loop-fstar-proofs-junco'),repo=join(dir,'fstar-proofs-junco-publisher');
  const binding=read(join(repo,'.git','pulse-binding.json'));
  assert.equal(binding.iteration,1);assert.equal(binding.state,state);assert.equal(binding.branch,branchName);assert.equal(binding.pr,null);
  const p={...paths({...process.env,Z3_PULSE_LOOP_STATE:state,Z3_PULSE_LOOP_REPO:repo,Z3_PULSE_LOOP_BASE:binding.seed}),reviewedUpstream:binding.upstream};
  const pub=await Publisher.fixtureBranch(p,join(dir,'official.git'),join(dir,'fork.git'));
  return {p,pub,receipt:read(join(runDir(p,1),'publication','receipt.json'))};
}

async function copyInput(root:string,source:string,name:string,signal:AbortSignal) {
  ownedDirectory(source,true);const dest=join(root,name);
  assert.ok(!source.startsWith(root+'/') && !root.startsWith(source+'/') && root!==source,'Fixture inputs must come from outside its private root');
  mkdirSync(dest,{mode:0o700}); // Refuse to overlay an existing checkout, staging directory or alias.
  // Assets can be on ext4; --reflink=auto falls back to private bytes, never hard links to the source.
  await must(['/bin/cp','-aT','--no-preserve=links','--reflink=auto','--',source,dest],{cwd:root,signal});
  ownedDirectory(dest,true);return dest;
}

// Exercise the inherited checked-test exception on the new parent, not a synthetic body or weakened original request.
async function rejectWeakerTest(p:Paths,pub:Publisher,parent:Parent,root:string,signal:AbortSignal) {
  const cwd=mkdtempSync(join(root,'weakened-test-')),file='fstar/Z3TypedRootTests.fst';
  await pub.git(['init','-q','--template='],cwd,undefined,signal);
  await pub.git(['fetch','--no-tags','--depth=1',p.repo,parent.P],cwd,undefined,signal);
  await pub.git(['switch','--detach','FETCH_HEAD'],cwd,undefined,signal);
  const path=join(cwd,file),s=evidenceBytes(path).toString(),start=s.indexOf('let plus_zero_is_identity '),assertion='  assert_norm (zero == inum 0);';
  assert.ok(start>=0);assert.equal(s.slice(start).split(assertion).length,2,'Expected the repaired equality test');
  writeFileSync(path,s.slice(0,start)+s.slice(start).replace(assertion,'  assert_norm (true);'));
  await pub.git(['add','--',file],cwd,undefined,signal);
  await assert.rejects(validatePatch({...p,worktree:cwd},parent.P,cwd,undefined,signal),/Keep the original test body/);
}

/** Fixture-only paging: each prior page is genuinely offered and declined, outside the campaign ordinal ledger. */
function chooseMeasured(f:Frozen,scan:{dir:string;inventory:Observation},hooks:RuleHook[],rule:Omit<Assignment,'iteration'>,checker:string,root:string) {
  const all=observedWitnesses(f.header.cohort,scan.inventory);assert.ok(all.has(rule.id),'The current native checker did not observe the selected witness');
  const history=new Map<string,OfferHistory>(),pages=mkdtempSync(join(root,'fixture-offer-pages-'));
  while(history.size<all.size) {
    const page=witnessPage(f.header.cohort,scan.inventory,history),selected=page.offered.some(w=>w.id===rule.id);
    const here=selected?f:{...f,dir:mkdtempSync(join(pages,'declined-'))};
    const {offer,offerHash}=bindOffer(here,scan.dir,scan.inventory,history,hooks),task=admitGenerator(here,offer);
    assert.deepEqual(offer.offered,page.offered);
    const {id,hook,obligation,positive,negative}=rule;
    const proposal=selected?{iteration:offer.iteration,id,hook,obligation,positive,negative}:{iteration:offer.iteration,skip:'No matching native-rule fixture on this offered page.'};
    const x=generatorReturn(here,offer,checker,{taskId:task.taskId,value:fauxAssistantMessage(JSON.stringify(proposal))});
    if(selected) {
      assert.ok('w' in x && x.w && x.hook && x.task,'Selected proposal did not receive a host grant');
      assert.equal(x.w.id,rule.id);assert.ok(x.task.text.includes(x.w.id) && x.task.text.includes(x.w.verdict));
      return {offerHash,w:x.w,hook:x.hook,task:x.task,offered:offer.offered,history};
    }
    assert.ok('deferred' in x && x.deferred===proposal.skip);
    for(const w of page.offered) {assert.ok(!history.has(w.id));history.set(w.id,{offered:1,attempts:0,exhausted:false});}
  }
  assert.fail('Exhausted real measured pages without selecting the fixture witness');
}

/** Actual native proof -> private CAS -> paired certification -> leased local-bare push. Never a production destination. */
export async function nativeTargetFixture(repair:Repair,assets:string,signal=new AbortController().signal) {
  const {receipt:previous}=repair,root=dirname(repair.p.state);fixtureRoot(root);
  assert.ok(repair.pub.isFixture && repair.pub.pr===null && repair.pub.repo===repair.p.repo && repair.pub.state===repair.p.state);
  assert.equal(repair.p.repo,join(root,'fstar-proofs-junco-publisher'));assert.equal(repair.p.state,join(root,'Z3-pulse-loop-fstar-proofs-junco'));
  const pub=await Publisher.fixtureBranch(repair.p,join(root,'official.git'),join(root,'fork.git'));
  for(const name of ['official.git','fork.git']) {
    const dir=join(root,name);assert.equal(ownedDirectory(dir,true).mode & 0o077,0);
    assert.equal(await pub.text(['rev-parse','--is-bare-repository'],dir,signal),'true');
  }
  assert.ok(previous.version===2 && previous.kind==='build-repair' && previous.iteration===1);
  const release=acquire(repair.p);
  try {
    assert.equal(current(repair.p),1);assert.equal(await reconcile(pub,repair.p,signal),undefined);
    assert.deepEqual(read(join(runDir(repair.p,1),'publication','receipt.json')),previous);
    const binding=await pub.binding(),observed=await pub.observed(signal);
    assert.deepEqual([binding.iteration,binding.head,observed.H,observed.M],[1,previous.publicCommit,previous.publicCommit,previous.upstream]);
    const {basis:repairBasis}=readBranchBasis(repair.p,1,previous.basisHash);
    assert.equal(repairBasis.kind,'build-repair');assert.equal(repairBasis.tree,previous.tree);
    const tip=await prepare(repair.p,signal);assert.equal(tip,previous.privateCommit);
    const parent=await pub.parent(binding.head,signal);
    assert.equal(await pub.text(['rev-parse',`${parent.P}^{tree}`]),previous.tree);
    const priorDisposition:RoundVerdict={iteration:1,ordinal:null,outcome:'published',targetId:null,head:previous.publicCommit};
    const priorPath=join(runDir(repair.p,1),'round-verdict.json');
    if(lstatSync(priorPath,{throwIfNoEntry:false}))assert.deepEqual(read(priorPath),priorDisposition);else seal(priorPath,priorDisposition);
    const corpus=await copyInput(root,repair.p.corpus,'z3test',signal);
    await copyInput(root,assets,'pulse-discovery-assets',signal);
    const p=await forkPaths({...repair.p,corpus},pub,parent,signal);
    await adoptPrParent(p,tip,parent.P,signal);const iteration=branchIteration(p,1);assert.equal(iteration,2);
    const prior=promotedLedger(p,1);assert.deepEqual(prior.entries,[]);
    const rule=await nativeRuleFixture(p,parent.P);
    await rejectWeakerTest(p,pub,parent,root,signal);
    // New parent identity: a fresh 242-case green control, never the old repair's green afterOut relabelled.
    const cache=join(previous.afterOut,'fstar-cache'),inv=read(join(previous.afterOut,'evidence.json'));
    assert.equal(digest(evidenceBytes(join(previous.afterOut,'evidence.json'))),previous.afterHash);
    const modules=read(join(previous.afterOut,'scope-ocaml.json')).selected_modules as string[];
    assert.deepEqual(readdirSync(cache).sort(),modules.map(n=>n+'.checked').sort());
    for(const n of modules) assert.equal(digest(evidenceBytes(join(cache,n+'.checked'))),inv['fstar-cache/'+n+'.checked']);
    const identity=await evaluatorIdentity(p,signal),base=join(p.state,'baseline',parent.P,identity);
    mkdirSync(base,{recursive:true,mode:0o700});const out=mkdtempSync(join(base,'attempt-'));
    assert.equal(await regress(p,out,signal,sh,cache),true,'Published repair failed the independent green-parent control');
    const before=await analyze(p,out,parent.P,signal);
    assert.equal(prCandidateFailure(before),null);assert.equal(before.tree,previous.tree);assert.notEqual(out,previous.afterOut);
    assert.notEqual(before.evaluator,previous.evaluator);assert.equal(before.sha,parent.P);
    const f=await freezeDiscovery(p,parent,iteration,binding.seed,rule.ordinal,before,sh,signal);
    assert.equal(f.header.cohort,'qfbv');assert.equal(f.selection.corpusCommit,'91c60596fd6a43de189a1ccba8080a3b48797537');
    assert.equal(f.selection.cases.length,300);assert.equal(f.selection.root,p.corpus);assert.equal(f.selection.manifest,join(p.corpus,'regressions/smtlib-qfbv/manifest.json'));
    const scan=await scanDiscovery(p,f,out,before,undefined,undefined,signal),hooks=await reviewedHooks(p,parent.P,signal);
    const checker=evaluationPaths(p,out).checker,{offerHash,w,hook,task,offered,history}=chooseMeasured(f,scan,hooks,rule,checker,root);
    assert.ok(!Object.hasOwn(before.cases,w.path),'Selected witness must be outside the fixed control queue');
    const b={...parent,iteration,evaluator:before.evaluator,discoveryVersion:f.header.discoveryVersion,targetId:w.id,hook:hook.hook,offerHash,selectionHash:f.selectionHash,taskId:task.taskId};
    const a=await reserveTargetAttempt(p,b,[hook.module,...hook.tests],signal);
    const grant=await targetWorkspace(a,()=>true,signal),tools=recoveryTools(()=>grant);
    try {
      assert.deepEqual(tools.map(t=>t.name),['read_proof','edit_proof']);
      for(const {file,before,after} of rule.edits) {
        assert.ok(grant.editable.has(file));await tools[1]!.execute('fixture-author',{path:file,edits:[{oldText:before,newText:after}]},signal);
        assert.equal(evidenceBytes(join(a.workspace,file)).toString(),after);
      }
    } finally {revokeTargetAttempt(a);}
    assert.equal(grant.active(),false);
    // verifyTarget runs checkRuleEdit before any build and measures the paired native checkers on the same frozen cohort.
    const report={text:`Implemented and tested the ${hook.hook} rule.`,stopReason:'stop'};
    const verdict=await verifyTarget(p,f,out,w,a,report.text,undefined,undefined,signal);
    assert.equal(verdict.status,'verified',`${verdict.reason}\n${verdict.diagnostic}`);assert.ok(verdict.policyValid && verdict.afterOut);
    const right={...p,worktree:a.workspace},after=await analyze(right,verdict.afterOut,parent.P,signal),post:Observation=read(join(a.dir,'discovery-after','inventory.json'));
    assert.equal(after.tested,242);assert.equal(post.attempted,300);assert.equal(targetFailure(w,scan.inventory,post,before,after),null);
    // Same real improving patch, wrong target: another measured and offered query retained its complete bound.
    const survivors=observedWitnesses(f.header.cohort,post),wrong=offered.find(old=>{
      const now=survivors.get(old.id);return old.inputSha256!==w.inputSha256 && now && old.verdict===now.verdict && old.pending===now.pending && old.familyCount===now.familyCount;
    });
    assert.ok(wrong,'No unchanged distinct witness on the measured page');
    const alternative={...f,dir:mkdtempSync(join(root,'fixture-wrong-assignment-'))};
    const other=bindOffer(alternative,scan.dir,scan.inventory,history,hooks);assert.equal(other.offerHash,offerHash);
    const {taskId}=admitGenerator(alternative,other.offer),{obligation,positive,negative}=rule;
    const counter=generatorReturn(alternative,other.offer,checker,{taskId,value:fauxAssistantMessage(JSON.stringify({iteration,id:wrong.id,hook:hook.hook,obligation,positive,negative}))});
    assert.ok('w' in counter && counter.w);assert.deepEqual(counter.w,wrong);
    assert.match(targetFailure(counter.w,scan.inventory,post,before,after)??'',/Selected (query needs strictly fewer|REJECT did not become ACCEPT)/);
    assert.throws(()=>regressionBasis(p,f,wrong,hook.hook,a.k,out),StateConflict);
    assert.equal(lstatSync(join(runDir(p,iteration),'basis.json'),{throwIfNoEntry:false}),undefined);
    assert.equal((await pub.observed(signal)).H,previous.publicCommit);
    const basis=regressionBasis(p,f,w,hook.hook,a.k,out);
    assert.equal(basis.priorLedgerHash,prior.digest);assert.notEqual(basis.patchHash,repairBasis.patchHash);assert.notEqual(basis.tree,repairBasis.tree);
    await assert.rejects(assessBranch(p,pub,repairBasis,p,right,signal),StateConflict);
    const assessment=await assessBranch(p,pub,basis,p,right,signal),result=await recordBranch(p,pub,assessment,report,signal);
    const request=await requestPublication({paths:p,publisher:pub,parent,iteration,sha:parent.P,result},signal);
    assert.ok(request.version===2 && request.kind==='regression-target' && request.itemId===w.id);assert.notEqual(request.basisHash,previous.basisHash);
    const receipt=await checkForkTransaction(pub,p,request,signal);
    assert.ok(receipt.version===2 && receipt.kind==='regression-target' && receipt.promotedBound);
    assert.equal(receipt.expectedHead,previous.publicCommit);assert.equal(receipt.priorLedgerHash,prior.digest);
    const published:RoundVerdict={iteration,ordinal:f.header.ordinal,outcome:'published',targetId:w.id,head:receipt.publicCommit};
    closeActivity(f,published,a.k);seal(join(runDir(p,iteration),'round-verdict.json'),published);
    retainPromoted(p,f,w,post);const ledger=promotedLedger(p,iteration);
    assert.equal(ledger.entries.length,1);assert.equal(ledger.entries[0]!.w.id,w.id);assert.deepEqual(ledger.entries[0]!.bound,receipt.promotedBound);
    assert.equal(digest(evidenceBytes(join(p.state,'promoted-inputs',w.inputSha256,'case.smt2'))),w.inputSha256);
    // Reserve the next iteration only for native ledger replay. No simulated third decision or authority to publish it.
    assert.equal(branchIteration(p,iteration),iteration+1);
    const replay=async(candidate:boolean)=>verifyPromoted(p,ledger,candidate?verdict.afterOut!:out,candidate?after:before,
      join(root,candidate?'ledger-repaired-checker':'ledger-previous-checker'),undefined,undefined,signal);
    const good=await replay(true),bad=await replay(false);
    assert.equal(good.failure,null);assert.match(bad.failure??'',/pending \d+\/\d+ exceeds \d+\/\d+/);
    assert.equal(good.ledgerHash,ledger.digest);assert.equal(bad.ledgerHash,ledger.digest);
    const summary={fixture:root,id:w.id,hook:hook.hook,control:after.tested,cohort:f.header.cohort,attempted:post.attempted,
      before:{verdict:w.verdict,pending:w.pending,family:w.familyCount},after:receipt.promotedBound,unchanged:wrong.id,receipt:receipt.publicCommit};
    console.log(JSON.stringify(summary));return {p,pub,receipt,summary};
  } finally {release();}
}
