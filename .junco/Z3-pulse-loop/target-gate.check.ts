// Decision fixtures, not checker measurements or publication authority.
import assert from 'node:assert/strict';
import { mkdirSync, mkdtempSync, rmSync, symlinkSync, unlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { observedWitnesses, type Cohort, type Observation, type QueryObservation, type Selection } from './discovery.ts';
import type { Analysis } from './evaluation.ts';
import { branchName, digest } from './publication.ts';
import { paths } from './state.ts';
import { promotedBound, promotedFailure, promotedLedger, targetFailure, unchangedDiscoveryErrors } from './target-gate.ts';

const seed='1'.repeat(40), evaluator=digest('control evaluator'), proof='(assert false)\n(check-sat)\n', path='selected.smt2';
function control(side:string):Analysis {
  const cases:Analysis['cases']={};
  for(let i=0;i<242;i++) cases[`control-${i}.smt2`]={outcome:'ACCEPT',wall:50};
  return {sha:seed,tree:digest(side).slice(0,40),evaluator,buildOk:true,ciPass:true,statsCases:242,tested:242,counts:{ACCEPT:242},pending:0,proofNodes:1000,checkMs:125,solveMs:27,families:[],cases,lemmas:11,assumed:0,evidenceSha256:digest(`control ${side}`)};
}
const left=control('before'),right=control('after');
function query(name:string,verdict:string,checkIndex=1,unsatOrdinal:number|null=1):QueryObservation {
  return {path:name,inputSha256:digest(name===path?proof:name),checkIndex,unsatOrdinal,verdict,pending:verdict==='ACCEPT'?0:null,eligible:false,familiesComplete:false,families:[]};
}
function part(name:string,n:number,family:number,checkIndex=1,ordinal=1,node=7):QueryObservation {
  const q=query(name,`PARTIAL ${n}`,checkIndex,ordinal), families=[['R','A',family],['other','B',n-family]] as const;
  q.families=families.filter(([, ,count])=>count).map(([rule,shape,count],i)=>({rule,shape,count,firstIndex:node+i,representative:`node ${node+i}: conclusion holds(x)`}));
  q.pending=n; q.eligible=q.familiesComplete=true; q.raw='diagnostic-logs/000000.stderr';
  q.evidence={code:3,stdout:q.verdict+'\n',stderr:`diagnostic\tchecked\tpending=${n}\tfamilies=${q.families.length}\n`+q.families.map(f=>`obligation\t${f.rule}\t${f.count}\t${f.firstIndex}\t${f.shape}\n`).join('')}; return q;
}
function rejected(name:string):QueryObservation {
  return {...query(name,'REJECT'),eligible:true,stage:'proof-entry',representative:'rule=R\nsource formula: holds(x)',raw:'diagnostic-logs/000000.stderr',evidence:{code:1,stdout:'REJECT\n',stderr:'diagnostic\trejected\tstage=proof-entry\tindex=8\n'}};
}
function inventory(a:Analysis,cohort:Cohort,...queries:QueryObservation[]) {
  if(cohort==='fstar-build') for(const q of queries) if(q.unsatOrdinal!==null) {
    q.raw='logs/000000.stderr'; delete q.evidence;
    if(q.verdict==='ACCEPT') q.familiesComplete=true;
  }
  const groups=Map.groupBy(queries,q=>q.path), rows:Observation['rows']=[], counts:Record<string,number>={}, queryCounts:Record<string,number>={};
  for(const [path,qs] of groups) {
    const vs=qs.map(q=>q.verdict.split(' ')[0]!);
    const outcome=cohort!=='fstar-build'?vs[0]!:['CRASH','TIMEOUT','ERROR','PROTOCOL_ERROR','REJECT','PARTIAL','UNKNOWN','ACCEPT','SAT'].find(v=>vs.includes(v))!;
    counts[outcome]=(counts[outcome]??0)+1; for(const v of vs)queryCounts[v]=(queryCounts[v]??0)+1;
    rows.push({path,outcome,verdict:cohort==='fstar-build'?outcome:qs[0]!.verdict});
  }
  return {complete:true,attempted:rows.length,counts,rows,queries,queryCounts,artifacts:{},sourceSha:a.tree,checkerSha256:digest(a.tree),selectionHash:digest(`selection:${cohort}`),discoveryVersion:digest('tools'),tree:a.tree,evaluator:a.evaluator,control:a.evidenceSha256!};
}
const other='other.smt2', keep='kept.smt2', error='prior-error.smt2';
const batch=(a:Analysis,t:QueryObservation,o=part(other,3,2),k=query(keep,'ACCEPT'),e=query(error,'CRASH'))=>inventory(a,'proofs',t,o,k,e);
const before=batch(left,part(path,4,2)), after=batch(right,part(path,3,1,1,1,26));
const w=[...observedWitnesses('proofs',before).values()].find(x=>x.path===path && x.ruleOrStage==='R')!;
const compare=(a:Observation,c=right)=>targetFailure(w,before,a,left,c);
assert.equal(compare(after),null,'smaller total and smaller family; renumbered proof nodes are not identities');
assert.deepEqual(unchangedDiscoveryErrors(before,after),[{path:error,outcome:'CRASH'}]);
// A scored PARTIAL can have a separately measured, reproducible diagnostic mismatch.
// It supplies no witness. The same fault on an unrelated input is not a new loss.
const replay=(o:typeof before,verdict:string)=>{
  const c=structuredClone(o);
  Object.assign(c.queries[1]!,{diagnosticInvalid:true,eligible:false,reason:'mismatched replay'});
  return {...c,diagnostics:[{path:other,outcome:'PARTIAL',verdict,matches_original:false,returncode:3}]};
};
const mismatch=replay(before,'PARTIAL 5'),unchanged=replay(after,'PARTIAL 5');
assert.equal(targetFailure(w,mismatch,unchanged,left,right),null);
assert.ok(unchangedDiscoveryErrors(mismatch,unchanged).some(e=>e.path===other && e.outcome==='DIAGNOSTIC_ERROR'));
assert.ok(targetFailure(w,mismatch,replay(after,'PARTIAL 7'),left,right));
assert.equal(compare(batch(right,part(path,3,0))),null,'absent family in a complete inventory is zero');
assert.equal(compare(batch(right,query(path,'ACCEPT'))),null);
assert.ok(compare(batch(right,part(path,4,2),query(other,'ACCEPT'))),'global/other case improvement is insufficient');
assert.ok(compare(batch(right,part(path,4,1))),'family improved but total did not');
assert.ok(compare(batch(right,part(path,3,2))),'total improved but family did not');
assert.ok(compare(batch(right,part(path,5,1))),'selected query got more pending');
for(const v of ['UNKNOWN timeout','SAT','REJECT','CRASH','PROTOCOL_ERROR','TIMEOUT','ERROR']) {
  assert.ok(compare(batch(right,v==='REJECT'?rejected(path):query(path,v))),`PARTIAL -> ${v} is not progress`);
}
assert.ok(compare(batch(right,part(path,3,1),part(other,4,1))),'unselected PARTIAL grew');
assert.ok(compare(batch(right,part(path,3,1),part(other,3,2),query(keep,'UNKNOWN timeout'))),'unselected ACCEPT lost');
assert.ok(compare(batch(right,part(path,3,1),part(other,3,2),query(keep,'ERROR'))),'new bad row');
assert.ok(compare(batch(right,part(path,3,1),part(other,3,2),query(keep,'ACCEPT'),query(error,'TIMEOUT'))),'previous error does not excuse a different fault');
const swapped=structuredClone(after); [swapped.queries[0]!.inputSha256,swapped.queries[1]!.inputSha256]=[swapped.queries[1]!.inputSha256,swapped.queries[0]!.inputSha256]; assert.ok(compare(swapped));
const edits:((o:typeof after)=>void)[]=[
  o=>{o.selectionHash=digest('different freeze/mode');}, o=>{o.control=left.evidenceSha256!;},o=>{o.discoveryVersion=digest('other tools');},o=>{o.complete=false;},
  o=>{o.rows.pop();o.attempted--;},o=>{o.queries.push(o.queries[0]!);}, o=>{o.queries.splice(2,1);},o=>{o.queries[1]!.path='other-input.smt2';},
  o=>{o.queries[0]!.unsatOrdinal=2;},o=>{o.queries[0]!.diagnosticInvalid=true;},o=>{o.queries[1]!.diagnosticInvalid=true;},
  o=>{o.queries[0]!.familiesComplete=false;},o=>{o.queries[0]!.families.shift();},o=>{o.queries[0]!.reason='readable family inventory truncated';},
  o=>{delete o.queries[0]!.evidence;},o=>{o.queries[0]!.evidence!.stdout='PARTIAL 4';},o=>{o.queries[0]!.evidence!.stderr=o.queries[0]!.evidence!.stderr.replace('\tR\t','\twrong\t');},
];
for(const edit of edits){const o=structuredClone(after);edit(o);assert.ok(compare(o),String(edit));}
const truncated=batch(right,part(path,3,0));truncated.queries[0]!.familiesComplete=false;assert.ok(compare(truncated),'absent due to truncation is not zero');
assert.ok(targetFailure({...w,ruleOrStage:'another'},before,after,left,right),'forged witness');
for(const edit of [
  (c:Analysis)=>{c.buildOk=false;},(c:Analysis)=>{c.ciPass=false;},(c:Analysis)=>{c.assumed++;},(c:Analysis)=>{c.tested--;},
  (c:Analysis)=>{delete c.cases['control-0.smt2']; c.cases['extra.smt2']={outcome:'ACCEPT',wall:0};},
  (c:Analysis)=>{c.cases['control-0.smt2']!.outcome='TIMEOUT';c.counts={ACCEPT:241,TIMEOUT:1};},
]) {const c=structuredClone(right);edit(c);assert.ok(compare(after,c),'242 control gate is strict, including budget-edge loss');}
const red=batch(left,rejected(path)), rw=[...observedWitnesses('proofs',red).values()].find(w=>w.path===path)!;
assert.equal(targetFailure(rw,red,batch(right,query(path,'ACCEPT')),left,right),null);
assert.ok(targetFailure(rw,red,after,left,right),'REJECT -> PARTIAL is not target success');

const session=(a:Analysis,target:QueryObservation,last=query(path,'ACCEPT',4,2))=>inventory(a,'fstar-build',query(path,'SAT',1,null),target,query(path,'UNKNOWN',3,null),last);
const ib=session(left,part(path,4,2,2,1)), ia=session(right,part(path,3,1,2,1)), iw=[...observedWitnesses('fstar-build',ib).values()].find(w=>w.ruleOrStage==='R')!;
assert.deepEqual([iw.checkIndex,iw.unsatOrdinal],[2,1]); assert.equal(targetFailure(iw,ib,ia,left,right),null);
const badSession=(change:(o:typeof ia)=>void)=>{const a=structuredClone(ia);change(a);assert.ok(targetFailure(iw,ib,a,left,right),String(change));};
badSession(o=>{o.queries[1]!.unsatOrdinal=2;}); badSession(o=>{o.queries[1]!.checkIndex=1;}); badSession(o=>{o.queries.pop();});
assert.ok(targetFailure(iw,ib,session(right,part(path,3,1,2,1),part(path,1,1,4,2)),left,right),'a lost earlier ACCEPT cannot hide behind an unchanged file outcome');
badSession(o=>{o.queries[0]!.verdict='UNKNOWN';}); badSession(o=>{o.queries[1]!.raw='diagnostic-logs/000000.stderr';});
badSession(o=>{o.queries[3]!.diagnosticInvalid=true;}); badSession(o=>{o.rows[0]!.outcome='ERROR';});
const closed=session(right,query(path,'ACCEPT',2,1)); assert.equal(closed.rows[0]!.outcome,'UNKNOWN');
assert.equal(targetFailure(iw,ib,closed,left,right),null,'one now-closed query remains a proof even in a mixed session');
const limit=promotedBound(iw,ia);assert.deepEqual(limit,{pending:3,family:1});
const retained=(o:typeof ia)=>({...o,rows:o.rows.map(r=>({...r,path:'case.smt2'})),queries:o.queries.map(q=>({...q,path:'case.smt2'}))});
assert.equal(promotedFailure(iw,limit,retained(ia)),null);assert.equal(promotedFailure(iw,limit,retained(closed)),null);
assert.ok(promotedFailure(iw,limit,retained(ib)),'an independently regressed promoted witness blocks even if the new witness improved');
assert.ok(promotedFailure(iw,limit,retained(session(right,part(path,3,2,2,1)))),'same total but earlier promoted family regressed');
assert.ok(promotedFailure(iw,{pending:0,family:0},retained(ia)),'promoted ACCEPT must remain ACCEPT');
const changedInput=retained(ia);for(const q of changedInput.queries)q.inputSha256=digest('other file');assert.ok(promotedFailure(iw,limit,changedInput));
const missing=retained(ia);missing.queries[1]!.unsatOrdinal=2;assert.ok(promotedFailure(iw,limit,missing));

// Read-only ledger reconstruction: fictional journal bytes in a fresh directory, never a publish permit.
const state=mkdtempSync(join(tmpdir(),'pulse-promoted-check-'));
try {
  const p={...paths(),state}, run=join(state,'runs','1'), root=join(state,'promoted-inputs',w.inputSha256);
  const afterOut=join(run,'publication','pair-Offline','after');
  for(const d of [join(run,'discovery'),afterOut,root])mkdirSync(d,{recursive:true,mode:0o700});
  const store=(p:string,o:unknown)=>{const bytes=JSON.stringify(o)+'\n';writeFileSync(p,bytes,{mode:0o600});return digest(bytes);};
  const s:Selection={cohort:'proofs',seed,root,corpusPath:'.',corpusCommit:seed,manifest:null,manifestSha256:null,identity:{},cases:[{path,sha256:w.inputSha256}]};
  const selectionHash=store(join(run,'discovery','selection.json'),s), head='c'.repeat(40), bound=promotedBound(w,after);
  const offerHash=store(join(run,'discovery','offer.json'),{offered:[w]}), priorLedgerHash=promotedLedger(p,0).digest;
  const buildHash=store(join(afterOut,'build.json'),{source_sha:after.sourceSha}),afterHash=store(join(afterOut,'evidence.json'),{'build.json':buildHash});
  const basisHash=store(join(run,'basis.json'),{kind:'regression-target',iteration:1,id:w.id,cohort:w.cohort,inputSha256:w.inputSha256,checkIndex:1,unsatOrdinal:1,ordinal:0,seed,selectionHash,offerHash,priorLedgerHash,k:1});
  const privateCommit='d'.repeat(40);
  store(join(run,'result.json'),{iteration:1,accepted_change:1,ok:true,commit:privateCommit});
  const receipt={kind:'regression-target',iteration:1,version:2,pr:null,branch:branchName,publicCommit:head,privateCommit,tree:right.tree,basisHash,afterDiscoveryHash:digest('certified candidate'),promotedBound:bound,afterOut,afterHash};
  const receiptFile=join(run,'publication','receipt.json'), receiptHash=store(receiptFile,receipt);
  store(join(run,'round-verdict.json'),{iteration:1,ordinal:0,outcome:'published',head,targetId:w.id});
  const file=join(run,'promoted.json'), blob=join(root,'case.smt2'); writeFileSync(blob,proof,{mode:0o600});
  const e={iteration:1,w,bound,head,tree:right.tree,sourceSha:after.sourceSha,corpusCommit:seed,seed,selectionHash,receiptHash,manifestSha256:null};
  assert.throws(()=>promotedLedger(p,1),'missing promoted entry'); store(file,e);
  const ledger=promotedLedger(p,1); assert.equal(ledger.entries.length,1);assert.notEqual(ledger.digest,promotedLedger(p,0).digest);
  store(file,{...e,bound:{pending:4,family:2}});assert.throws(()=>promotedLedger(p,1),'weakened stored bound');store(file,e);
  writeFileSync(blob,'changed');assert.throws(()=>promotedLedger(p,1),'changed case bytes');unlinkSync(blob);symlinkSync(file,blob);assert.throws(()=>promotedLedger(p,1),'aliased case bytes');unlinkSync(blob);writeFileSync(blob,proof);
  store(receiptFile,{...receipt,version:1});assert.throws(()=>promotedLedger(p,1),'downgraded/unconfirmed receipt');store(receiptFile,receipt);
  store(join(run,'round-verdict.json'),{iteration:1,ordinal:0,outcome:'empty',head,targetId:null});assert.throws(()=>promotedLedger(p,1),'cannot lose a promotion by editing its disposition');
} finally { rmSync(state,{recursive:true,force:true}); }
console.log('Target gates: strict 242-case control, batch and individual callback comparisons, and retained publication bounds checked (decision fixtures).');
