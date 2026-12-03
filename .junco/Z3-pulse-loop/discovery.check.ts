import assert from 'node:assert/strict';
import { mkdtempSync, mkdirSync, rmSync, unlinkSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { digest } from './publication.ts';
import { discoveryCursor, rotation, roundSlot, runArgs, seal, witnessPage, type Observation, type QueryObservation, type Selection } from './discovery.ts';

// A red build or paid retry must not change its caller's reserved ordinal. A new
// sweep changes the rotating seed even when the previous scan offered nothing.
const seed='1'.repeat(40);
for (const [ordinal,cohort] of rotation.entries()) {
  const slot=roundSlot(seed,ordinal);
  assert.deepEqual(slot,{ordinal,cohort,seed:`pulse:${seed}:${ordinal}`});
  assert.equal(roundSlot(seed,ordinal+6).cohort,slot.cohort);
  assert.notEqual(roundSlot(seed,ordinal+6).seed,slot.seed);
}
assert.throws(()=>roundSlot(seed,-1), /ordinal/);
const state=mkdtempSync(join(tmpdir(),'pulse-cursor-'));
try {
  for (const [k,ordinal] of [null,0,1].entries()) {
    const iteration=k+1, dir=join(state,'runs',String(iteration));
    mkdirSync(dir,{recursive:true,mode:0o700});
    seal(join(dir,'result.json'),{iteration});
    seal(join(dir,'round-verdict.json'),{iteration,ordinal,outcome:ordinal===null?'obsolete':'empty',targetId:null,head:seed});
    if (ordinal!==null) {
      mkdirSync(join(dir,'discovery'),{mode:0o700});
      seal(join(dir,'discovery','round.json'),{iteration,...roundSlot(seed,ordinal)});
    }
  }
  assert.equal(discoveryCursor(state,3,seed),2);
  assert.throws(()=>discoveryCursor(state,3,'2'.repeat(40)),/seed/);
  unlinkSync(join(state,'runs','2','round-verdict.json'));
  assert.throws(()=>discoveryCursor(state,3,seed),/ENOENT/);
} finally { rmSync(state,{recursive:true}); }
const q:QueryObservation={path:'session.smt2',inputSha256:digest('session'),checkIndex:2,unsatOrdinal:1,verdict:'PARTIAL 4',pending:4,familiesComplete:true,families:[],eligible:true};
const queries=Array.from({length:18},(_,i)=>({...q,checkIndex:i+2,unsatOrdinal:i+1,families:[{rule:'rewrite',shape:'eq(Int -> Int)',count:4,firstIndex:i,representative:'premise: none; conclusion: x + 0 = x'}]}));
const observation:Observation={complete:true,attempted:1,counts:{PARTIAL:1},rows:[],queries,queryCounts:{PARTIAL:queries.length},artifacts:{},sourceSha:seed,checkerSha256:digest('fixture')};
const first=witnessPage('fstar-build',observation,new Map());
assert.equal(first.eligible,18); assert.equal(first.offered.length,16);
const history=new Map(first.offered.map((w,i)=>[w.id,{attempts:Number(i===0),offered:1,exhausted:i===0}]));
const next=witnessPage('fstar-build',observation,history);
assert.equal(next.eligible,17); assert.equal(next.offered.some(w=>w.id===first.offered[0]!.id),false);
assert.ok(next.offered.slice(0,2).every(w=>!history.has(w.id)));
const id=digest(JSON.stringify(['fstar-build',q.inputSha256,2,1,'rewrite','eq(Int -> Int)']));
assert.ok([...first.offered,...next.offered].some(w=>w.id===id));
assert.deepEqual(witnessPage('fstar-build',{...observation,queries:[{...queries[0]!,eligible:false}]},new Map()).offered,[]);

// Exercise the command boundary separately from the tiny retained-binary integration.
const pins=['91c60596fd6a43de189a1ccba8080a3b48797537','a5da979aad0bdd976d5c08952ba73de3c17dc95f','273e4d2e88084cc49b736da0538fe1164406ca46'];
for(const [i,cohort] of rotation.entries()) {
  const interactive=cohort==='fstar-build', manifested=i<4, root='/private/input', report='/private/report';
  const selection:Selection={cohort,seed,root,corpusPath:interactive?'inputs/fstar-build':cohort==='proofs'?'regressions/proofs':cohort==='qfbv'?'regressions/smtlib-qfbv':'.',corpusCommit:pins[interactive?2:cohort==='smtlib-extended'?1:0]!,manifest:manifested?root+'/manifest.json':null,manifestSha256:null,identity:{},cases:[]};
  const args=runArgs(selection,'/private/after/checker/checker',report);
  const get=(key:string)=>args[args.indexOf(key)+1];
  assert.deepEqual([get('--expected-cases'),get('--total-timeout-seconds'),get('--memory-limit-mb')].map(Number),[[25,600,4096],[225,3600,4096],[285,3600,4096],[300,1800,4096],[583,1800,2048],[17,1800,2048]][i]);
  assert.deepEqual([args.includes('--manifest'),args.includes('--interactive'),args.includes('--readable')],[manifested,interactive,interactive]);
  assert.deepEqual([get('--max-cases'),get('--case-timeout-seconds'),get('--solver-timeout-ms')],['0','60','10000']);
}
console.log('Discovery: cohort budgets, per-query IDs, suppression and fair paging passed');
