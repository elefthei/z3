import assert from 'node:assert/strict';
import { basename, dirname, join } from 'node:path';
import { lstatSync, mkdtempSync, mkdirSync, realpathSync, writeFileSync } from 'node:fs';
import { acquire, current, paths, prepare, next, evidenceBytes, type Paths } from './state.ts';
import { authenticateFailure, beginRecovery, type Recovery } from './recovery.ts';
import { checkProofBodies, pinnedProofParser, prepareRecovery, verifyRecovery } from './recovery-verify.ts';
import { assessBranch, repairBasis } from './branch-basis.ts';
import { analyze, evaluatorIdentity, forkPaths, regress } from './evaluation.ts';
import { Publisher, digest, check } from './publication.ts';
import { seal } from './discovery.ts';
import { requestPublication } from './certification.ts';
import { checkBranchRecord } from './branch-record.check.ts';
import { checkForkTransaction } from './fork-transaction.check.ts';
import { alternativeRepairEdits, alternativeRepairFile } from './branch-alternative.check.ts';
import { reproducedPins, seedHistoricalCache } from './repair-cache.ts';

// Real evidence/scoped local-bare transport only. Reopening the fixture never recalculates a new result in place.
export async function nativeRepairFixture(dir:string,patchFile:string,reproducedOut?:string) {
  assert.equal(realpathSync(dir),dir); assert.match(basename(dir),/^native-fork\.[A-Za-z0-9]+$/);
  assert.equal(dirname(dir),'/btrfs/junco-test-tmp');
  const state=join(dir,'Z3-pulse-loop-fstar-proofs-junco'),repo=join(dir,'fstar-proofs-junco-publisher'),id=JSON.parse(evidenceBytes(join(repo,'.git','pulse-binding.json')).toString());
  let p:Paths={...paths({...process.env,Z3_PULSE_LOOP_BASE:id.seed,Z3_PULSE_LOOP_STATE:state,Z3_PULSE_LOOP_REPO:repo}),reviewedUpstream:id.upstream};
  const pub=await Publisher.fixtureBranch(p,join(dir,'official.git'),join(dir,'fork.git'));
  const oldResult=join(dirname(patchFile),'result.json'),oldBytes=evidenceBytes(oldResult);
  assert.equal(digest(oldBytes),'b50e2d9877908329873cbbbb08f6aff5ead1b8ddf2fae4dca6c78b149d7ab88b');
  const original=JSON.parse(oldBytes.toString());
  assert.equal(digest(evidenceBytes(patchFile)),'7ef60a9c32c45af279efb87cfc545508d5bcb19bd23f00e459e8ed077818c750');
  let release=acquire(p);
  try {
    const parent=await pub.parent(id.head);assert.equal(parent.P,original.P);
    p=await forkPaths(p,pub,parent); assert.equal(await prepare(p),parent.P);
    const n=current(p) || next(p); assert.equal(n,1);
    const evaluator=await evaluatorIdentity(p),base=join(state,'baseline',parent.P,evaluator);
    mkdirSync(base,{recursive:true,mode:0o700});
    const stage=join(dir,'fixture-input.json');
    if(!lstatSync(stage,{throwIfNoEntry:false})) seal(stage,{evaluator,out:mkdtempSync(join(base,'attempt-'))});
    const s=JSON.parse(evidenceBytes(stage).toString());assert.equal(s.evaluator,evaluator);assert.equal(dirname(s.out),base);
    const solverRecord=join(dir,'fixture-red-solver.json');
    if(!lstatSync(join(s.out,'build.json'),{throwIfNoEntry:false})) {
      assert.equal(await regress(p,s.out),false,'Original native parent is not red');
      seal(solverRecord,{out:s.out,beforeSolverHash:digest(evidenceBytes(join(s.out,'z3-install/bin/z3')))});
    }
    const before=await analyze(p,s.out,parent.P);assert.ok(!before.buildOk && before.tested===0 && before.evidenceSha256);
    const r:Recovery=await authenticateFailure(p,pub,parent,s.out);
    if(reproducedOut) r.cache=join(dir,'authenticated-compiler-seed');
    if(!lstatSync(join(r.dir,'request.json'),{throwIfNoEntry:false})) {await beginRecovery(r);await prepareRecovery(p,r);}
    if(!lstatSync(join(r.dir,'result.json'),{throwIfNoEntry:false})) {
      const cwd=join(r.dir,'candidate');check(!(await pub.text(['diff','--name-only'],cwd)),'Incomplete native repair checkout; preserve fixture');
      await pub.git(['apply','--binary','--whitespace=nowarn','-'],cwd,evidenceBytes(patchFile));
      const path=join(cwd,alternativeRepairFile),inherited=evidenceBytes(path).toString(),replacement=alternativeRepairEdits(inherited);
      assert.notEqual(replacement,inherited,'Refusing to retry the unchanged, previously rejected repair');
      const pristine=(await pub.git(['cat-file','blob',`${parent.P}:${alternativeRepairFile}`])).toString();
      await pinnedProofParser(p);
      await checkProofBodies({...p,worktree:cwd},alternativeRepairFile,pristine,replacement,undefined,true);
      writeFileSync(path,replacement);
      if(reproducedOut) {
        const observed=JSON.parse(evidenceBytes(solverRecord).toString());assert.equal(observed.out,s.out);
        seedHistoricalCache(oldResult,s.out,r.cache!,[alternativeRepairFile],{out:reproducedOut,...reproducedPins,beforeSolverHash:observed.beforeSolverHash});
      }
      const v=await verifyRecovery(p,r);assert.equal(v.status,'verified',v.reason+' '+(v.stderr??''));assert.equal(v.tested,242);
    }
    const resultPath=join(r.dir,'result.json'),sealed=JSON.parse(evidenceBytes(resultPath).toString());
    assert.notEqual(sealed.patchSha256,original.patchSha256);assert.notEqual(sealed.tree,original.tree);
    const b=repairBasis(p,n,r,1),assessment=await assessBranch(p,pub,b,p,{...p,worktree:join(r.dir,'candidate')});
    const result=await checkBranchRecord(p,pub,assessment,{text:'Offline measured repair',stopReason:'stop'},()=>{release();release=acquire(p);});
    const loop={paths:p,publisher:pub,parent,sha:parent.P,iteration:n,result};
    const request=await requestPublication(loop);check(request.version===2,'Repair downgraded to untyped request');
    const receipt=await checkForkTransaction(pub,p,request);
    assert.equal(receipt.publicCommit,(await pub.observed()).H);assert.equal(receipt.pr,null);
    console.log(JSON.stringify({fixture:dir,baseline:before.buildOk,decision:b.kind,attempted:assessment.after.tested,counts:assessment.after.counts,receipt:receipt.publicCommit}));
    return {p,pub,receipt};
  } finally {release();}
}
