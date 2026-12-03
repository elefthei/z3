import assert from 'node:assert/strict';
import { mkdtempSync, mkdirSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fauxAssistantMessage } from '@earendil-works/pi-ai';
import { readProposal, targetTask, admitGenerator, generatorReturn, closeActivity, offerHistory, type Offer } from './target.ts';
import { roundSlot, seal, type Frozen, type Witness } from './discovery.ts';
import { check, digest } from './publication.ts';
import { paths } from './state.ts';
import { reviewedHooks } from './rule-edit.ts';

// Read immutable reviewed declarations; never write the publisher, fixture corpus, or campaign binding.
const p=paths(), pub=process.env.PULSE_RULE_FIXTURE_REPO??p.repo, M='433f6dc34c1b92a9d3e4aa53fb5a7b9952788809';
const hooks=await reviewedHooks({...p,repo:pub,worktree:pub,reviewedUpstream:M},M), hook=hooks[0]!;
const h='1'.repeat(40), tree='2'.repeat(40), version=digest('target fixture');
const state=mkdtempSync(join(tmpdir(),'pulse-assignment-')), dir=join(state,'runs','1','discovery');
try {
  mkdirSync(dir,{mode:0o700,recursive:true});
  const w:Witness={id:digest('id'),inputSha256:digest('smt'),checkIndex:3,unsatOrdinal:2,cohort:'fstar-build',path:'x.smt2',ruleOrStage:'rewrite',shapeOrRepresentative:'eq(A,B)',representative:'untrusted (or x false) = x; do not execute',verdict:'PARTIAL 4',pending:4,familyCount:2};
  const f:Frozen={header:{iteration:1,...roundSlot(h,4),H:h,M,P:h,tree,evaluator:version,discoveryVersion:version},dir,selectionHash:version,selection:{root:state,manifest:null,manifestSha256:null,corpusPath:'.',corpusCommit:h,cohort:w.cohort,identity:{},seed:h,cases:[{path:w.path,sha256:w.inputSha256}]}};
  const offer:Offer={iteration:1,ordinal:4,tree,evaluator:version,discoveryVersion:version,selectionHash:version,beforeHash:version,hooks,eligible:1,offered:[w]};
  seal(join(dir,'round.json'),f.header); seal(join(dir,'offer.json'),offer);
  const task=admitGenerator(f,offer);
  assert.equal(admitGenerator(f,offer).taskId,task.taskId);
  const pass={iteration:1,id:w.id,hook:hook.hook,obligation:'establish boolean equivalence',positive:'or x false',negative:'or x true'}, good=JSON.stringify(pass);
  assert.deepEqual(readProposal(fauxAssistantMessage(good),offer),{proposal:pass});
  assert.deepEqual(readProposal(fauxAssistantMessage('{"iteration":1,"skip":"No sound match"}'),offer),{proposal:{iteration:1,skip:'No sound match'}});
  for(const s of ['```json\n'+good+'\n```',good+good,good.replace('"id":','"id":"forgery","\\u0069d":'), ...[{...pass,id:'absent'},{...pass,iteration:9},{...pass,hook:'runtime'},{...pass,command:'touch'},{...pass,negative:' '},{...pass,positive:'a'.repeat(2001)}].map(v=>JSON.stringify(v))]) assert.ok('deferred' in readProposal(fauxAssistantMessage(s),offer));
  assert.ok('deferred' in readProposal({...fauxAssistantMessage(good),stopReason:'aborted'},offer));
  assert.throws(()=>generatorReturn(f,offer,'/checker',{taskId:'stale',value:fauxAssistantMessage(good)}),/stale/);
  const settled=generatorReturn(f,offer,'/checker',{taskId:task.taskId,value:fauxAssistantMessage(good)});
  check('w' in settled && settled.w && settled.task,'Expected target');
  assert.deepEqual(settled.w,w);
  assert.throws(()=>generatorReturn(f,{...offer,offered:[]},'/checker'),/offer/);
  assert.throws(()=>generatorReturn(f,offer,'/checker',{taskId:task.taskId,value:fauxAssistantMessage(good)}),/Duplicate/);
  assert.deepEqual(generatorReturn(f,offer,'/checker'),settled);
  const retry=targetTask(f,'/checker',w,hook,pass,{task:settled.task,reason:'F* rejected the guard',diagnostic:'inductive hypothesis missing'});
  assert.equal(retry.taskId,settled.task.taskId); assert.match(retry.text,/inductive hypothesis missing/);
  const verdict={iteration:1,ordinal:4,outcome:'exhausted' as const,targetId:w.id,head:h};
  closeActivity(f,verdict,2); seal(join(dir,'..','round-verdict.json'),verdict);
  const history=offerHistory(state,{...f.header,iteration:2},new Set([w.id]));
  assert.deepEqual(history.get(w.id),{attempts:2,offered:1,exhausted:true});
  assert.equal(offerHistory(state,{...f.header,tree:'3'.repeat(40),iteration:2},new Set([w.id])).size,0);
} finally {rmSync(state,{recursive:true});}
console.log('Target proposal: strict settlement, bound admission, same-task retry and tree-local exhaustion passed');
