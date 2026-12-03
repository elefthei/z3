import assert from 'node:assert/strict';
import { mkdir, mkdtemp, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { digest } from './publication.ts';
import { previousDiagnostic, proofDiagnostic } from './recovery.ts';

export async function checkRecoveryDiagnostic(){
  const source='module Z3Fixture\nlet untouched = 1\nlet step (x:nat) : Lemma (x >= 0) =\n  let next = x - 1 in\n  assert (next >= 0)\nlet other = true\n';
  const log='* Error 19 at Z3Fixture.fst(5,10-5,14):\n  - Subtyping check failed\n  - Failed to prove: next >= 0\nZ3Fixture.step, profiled FStarC.TypeChecker.Tc.process_one_decl:\t55 ms\n| F* verification failed: Z3Fixture.fst\n';
  const read=(name:string)=>{assert.equal(name,'Z3Fixture.fst');return source;};const d=proofDiagnostic(log,read);
  assert.equal(d.name,'Z3Fixture.step');assert.equal(d.file,'fstar/Z3Fixture.fst');assert.equal(d.line,5);assert.match(d.source,/^let step/);assert.ok(!d.source.includes('let other'));assert.match(d.diagnostic,/next >= 0/);
  for(const invalid of ['CMake: failed to configure',log.replace('Failed to prove:','Command failed:'),log.replace('Z3Fixture.step,','Z3Fixture.other,'),log.replace('(5,10-5,14)','(2,1-2,5)'),log+log]) assert.throws(()=>proofDiagnostic(invalid,read));
  const root=await mkdtemp(join(tmpdir(),'pulse-direct-edit-'));
  try {
    const evaluator='a'.repeat(64),old=join(root,evaluator),out=join(old,'after'),P='1'.repeat(40);
    const request={H:P,M:P,P,pr:null,out:'baseline',dir:join(root,'direct-edit',evaluator),evaluator,...d};
    const {source:decl,...fields}=request;
    await mkdir(out,{recursive:true});await writeFile(join(old,'request.json'),JSON.stringify({...fields,dir:old,sourceSha256:digest(decl)}));
    await assert.rejects(previousDiagnostic(request),/Unfinished private proof/);
    const result={...fields,status:'verified',ciPass:true,failedOut:'baseline',out,tree:'2'.repeat(40)};
    await writeFile(join(old,'result.json'),JSON.stringify(result));
    await assert.rejects(previousDiagnostic(request),/matching rejection/);
    await writeFile(join(old,'result.json'),JSON.stringify({...result,status:'rejected',ciPass:false}));
    await writeFile(join(out,'build.log'),log);await writeFile(join(out,'build.json'),JSON.stringify({sha:P,tree:result.tree,evaluator,build_log_sha256:digest(log)}));
    assert.match((await previousDiagnostic(request))!,/Z3Fixture\.fst:5 in Z3Fixture\.step/);
    await writeFile(join(out,'build.log'),log+'tampered');
    await assert.rejects(previousDiagnostic(request),/evidence changed/);
  } finally { await rm(root,{recursive:true,force:true}); }
}
