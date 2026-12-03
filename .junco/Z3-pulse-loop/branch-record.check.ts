import assert from 'node:assert/strict';
import { appendFileSync, existsSync, renameSync, unlinkSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import type { BranchAssessment } from './branch-basis.ts';
import type { Parent, Publisher } from './publication.ts';
import { branchIteration, evidenceBytes, prepare, recordBranch, recordNoBranch, recoverBranchImport, saveEvidence, StateConflict, type Paths, type Report } from './state.ts';

/** The caller owns a real assessed local bare-remote fixture; relock drops all in-memory capture authority. */
export async function checkBranchRecord(p: Paths, pub: Publisher, assessment: BranchAssessment, report: Report, relock: () => void, signal?: AbortSignal) {
  assert.ok(pub.isFixture && pub.pr === null && pub.state === p.state && p.state !== '/btrfs/Z3-pulse-loop-fstar-proofs-junco');
  const b = assessment.basis, n = b.iteration, dir = join(p.state,'runs',String(n)), w = p.worktree;
  const marker = join(p.state,'.pulse-local.json'), oldMarker = evidenceBytes(marker), ref = 'refs/heads/loop/pulse-local';
  const result = join(dir,'result.json'), pending = join(dir,'.result.pending.json'), intent = join(dir,'.branch-import.pending.json'), done = join(dir,'branch-import.json');
  const patch = join(dir,'attempt.patch'), sum = join(dir,'attempt.sha256'), bytes = evidenceBytes(b.patch);
  const git = (...args: string[]) => pub.text(args,w,signal);
  const apply = (...args: string[]) => pub.git(['apply','--binary','--whitespace=nowarn',...args,'-'],w,bytes,signal);
  assert.equal(await git('rev-parse','HEAD'),b.P);
  assert.equal(branchIteration(p,n-1),n);
  await assert.rejects(recordBranch(p,pub,{...assessment},report,signal),StateConflict);
  await assert.rejects(recordNoBranch(p,b,n,'deferred',signal),StateConflict);
  assert.ok(!existsSync(intent) && !existsSync(result));
  const accepted = await recordBranch(p,pub,assessment,report,signal), commit = accepted.commit;
  assert.ok(accepted.ok && commit); assert.equal(accepted.kind,b.kind); assert.equal(accepted.basisHash,assessment.basisHash);
  const decision = evidenceBytes(result), signature = evidenceBytes(sum), newMarker = evidenceBytes(marker), journal = evidenceBytes(done);
  await assert.rejects(recordBranch(p,pub,assessment,report,signal),StateConflict);
  assert.throws(()=>branchIteration(p,n-1),/awaits round disposition/);
  assert.throws(()=>branchIteration(p,n),/unacknowledged publication/);

  // Recreate only states the real transition produces, with the original immutable bytes and the same commit.
  const windows = ['intent','applied','indexed','patch','archived','pending','cas','marker','result+pending','result'] as const;
  for (const phase of windows) {
    assert.deepEqual(evidenceBytes(done),journal); assert.deepEqual(evidenceBytes(result),decision);
    assert.deepEqual(evidenceBytes(patch),bytes); assert.deepEqual(evidenceBytes(sum),signature);
    assert.equal(await git('rev-parse','HEAD'),commit);
    renameSync(done,intent);
    if (phase !== 'result' && phase !== 'result+pending') unlinkSync(result);
    if (['pending','cas','marker','result+pending'].includes(phase)) saveEvidence(pending,decision,true);
    if (!['marker','result+pending','result'].includes(phase)) saveEvidence(marker,oldMarker);
    if (!['cas','marker','result+pending','result'].includes(phase)) await git('update-ref',ref,b.P,commit);
    if (['intent','applied','indexed','patch'].includes(phase)) unlinkSync(sum);
    if (['intent','applied','indexed'].includes(phase)) unlinkSync(patch);
    if (phase === 'intent' || phase === 'applied') {
      await apply('--reverse','--index');
      if (phase === 'applied') await apply();
    }
    relock(); await assert.rejects(prepare(p,signal),/unfinished branch import/);
    if (phase === 'intent') {
      const other = join(w,'foreign-import-fixture.txt'); saveEvidence(other,'operator bytes\n',true);
      await assert.rejects(recoverBranchImport(p,pub,signal),/extra bytes/);
      assert.equal(evidenceBytes(other).toString(),'operator bytes\n'); assert.equal(await git('rev-parse','HEAD'),b.P); unlinkSync(other);
    }
    if (phase === 'applied') {
      const changed = (await git('diff','--name-only',b.P,'--')).split('\n')[0]!;
      assert.match(changed,/^fstar\/Z3\w+\.fst$/); const path = join(w,changed), exact = evidenceBytes(path);
      appendFileSync(path,'(* foreign change *)\n');
      await assert.rejects(recoverBranchImport(p,pub,signal),/not the exact/);
      assert.notDeepEqual(evidenceBytes(path),exact); assert.equal(await git('rev-parse','HEAD'),b.P); writeFileSync(path,exact);
    }
    if (phase === 'pending') {
      const bad = JSON.stringify({...accepted,commit:b.P}); saveEvidence(pending,bad);
      await assert.rejects(recoverBranchImport(p,pub,signal),StateConflict);
      assert.equal(evidenceBytes(pending).toString(),bad); assert.equal(await git('rev-parse','HEAD'),b.P);
      unlinkSync(pending); saveEvidence(pending,decision,true);
    }
    assert.deepEqual(await recoverBranchImport(p,pub,signal),accepted,phase);
    assert.equal(await git('rev-parse','HEAD'),commit); assert.equal(await git('write-tree'),b.tree);
    assert.equal(await git('status','--porcelain','--ignored','--untracked-files=all'),''); assert.deepEqual(evidenceBytes(marker),newMarker);
    assert.deepEqual(evidenceBytes(result),decision); assert.ok(!existsSync(intent) && !existsSync(pending));
    assert.equal(await recoverBranchImport(p,pub,signal),null);
  }
  return accepted;
}

/** Separate unopened decision: no assessor, primary patch, private commit, publication, or invented metrics. */
export async function checkNoBranchRecord(p: Paths, parent: Parent, n: number, signal?: AbortSignal) {
  assert.notEqual(p.state,'/btrfs/Z3-pulse-loop-fstar-proofs-junco');
  const dir = join(p.state,'runs',String(n)), marker = evidenceBytes(join(p.state,'.pulse-local.json'));
  const reason = 'no eligible witnessed rule in the measured cohort', pending = join(dir,'.result.unrecognized');
  const foreign = join(p.worktree,'nonaccepted-operator-fixture.txt');
  saveEvidence(pending,'unknown',true);
  await assert.rejects(recordNoBranch(p,parent,n,reason,signal),StateConflict);
  assert.equal(evidenceBytes(pending).toString(),'unknown'); unlinkSync(pending);
  saveEvidence(foreign,'keep me',true);
  await assert.rejects(recordNoBranch(p,parent,n,reason,signal),StateConflict);
  assert.equal(evidenceBytes(foreign).toString(),'keep me'); unlinkSync(foreign);
  const result = await recordNoBranch(p,parent,n,reason,signal);
  assert.deepEqual([result.ok,result.accepted_change,result.commit,result.patch,result.before,result.after,result.reasons],[false,0,null,null,{},null,[reason]]);
  assert.deepEqual(evidenceBytes(join(p.state,'.pulse-local.json')),marker);
  for (const name of ['attempt.patch','attempt.sha256','.result.pending.json','publication','basis.json','branch-import.json']) assert.ok(!existsSync(join(dir,name)));
  assert.deepEqual(JSON.parse(evidenceBytes(join(dir,'result.json')).toString()),result);
  await assert.rejects(recordNoBranch(p,parent,n,reason,signal),StateConflict);
  return result;
}
