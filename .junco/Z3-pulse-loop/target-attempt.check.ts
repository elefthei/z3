import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { randomUUID } from 'node:crypto';
import { appendFileSync, chmodSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { basename, join } from 'node:path';
import { versionFrom } from './discovery.ts';
import { branchName, digest } from './publication.ts';
import { acquire, next, paths, prepare, saveEvidence } from './state.ts';
import { proofWorkspace, recoveryTools } from './recovery-tools.ts';
import { fixtureToolchain } from './recovery-verify.check.ts';
import { pinnedProofParser } from './recovery-verify.ts';
import { captureTargetAttempt, finishTargetAttempt, reserveTargetAttempt, revokeTargetAttempt, targetLedger, targetWorkspace, type TargetBinding } from './target-attempt.ts';

// Local ledger/checkout fixture, not a scored regression. The only build verdict it uses is an actual F* failure.
export async function checkTargetAttempts() {
  const tc=await fixtureToolchain(), base=mkdtempSync(join(process.env.PULSE_CHECK_TMPDIR??tmpdir(),'target-attempt-'));
  const state=join(base,'Z3-pulse-loop-fstar-proofs-junco'),repo=join(base,'fstar-proofs-junco-publisher'),corpus=join(base,'corpus');
  const mod='fstar/Z3Example.fst',other='fstar/Z3Control.fst',test='fstar/Z3ExampleTests.fst',files=[mod,test],hook='Z3Example.recognize';
  const src='module Z3Example\nlet recognize (x:bool) : bool = x\nlet sound (x:bool) : Lemma (requires (recognize x)) (ensures x) = ()\n';
  const bad=src.replace(': bool = x',': bool = (x) || true');
  const control='module Z3Control\nlet control (x:bool) : Lemma (x == x) = ()\n';
  const git=(cwd:string,...args:string[])=>execFileSync('/usr/bin/git',['-c','core.hooksPath=/dev/null','-c','user.name=Ledger fixture','-c','user.email=fixture@localhost',...args],{cwd,encoding:'utf8',env:{PATH:'/usr/bin:/bin',GIT_CONFIG_NOSYSTEM:'1',GIT_CONFIG_GLOBAL:'/dev/null'}}).trimEnd();
  const store=(dir:string,file:string,value:unknown)=>{const bytes=JSON.stringify(value)+'\n';saveEvidence(join(dir,file),bytes,true);return digest(bytes);};
  let release:(()=>void)|undefined;
  try {
    mkdirSync(repo,{mode:0o700});mkdirSync(corpus);mkdirSync(join(repo,'fstar/tools'),{recursive:true});
    writeFileSync(join(repo,mod),src);writeFileSync(join(repo,test),'module Z3ExampleTests\n');writeFileSync(join(repo,other),control);
    writeFileSync(join(repo,'fstar/tools/checker_modules.json'),JSON.stringify({modules:[basename(mod),basename(other)],tests:[basename(test)]}));
    git(repo,'init','--template=','-q');git(repo,'add','.');git(repo,'commit','-qm','ledger fixture');const P=git(repo,'rev-parse','HEAD'),tree=git(repo,'rev-parse','HEAD^{tree}');
    git(repo,'update-ref',`refs/pulse/parents/${P}/${P}`,P,'');
    writeFileSync(join(repo,'.git/pulse-binding.json'),JSON.stringify({version:1,pr:null,branch:branchName,seed:P,state,head:P,upstream:P,iteration:0,block:''}),{mode:0o600});
    const p={...paths({Z3_PULSE_LOOP_REPO:repo,Z3_PULSE_LOOP_STATE:state,Z3_PULSE_LOOP_CORPUS:corpus,Z3_PULSE_LOOP_BASE:P,FSTAR_EXE:tc.exe}),reviewedUpstream:P};
    release=acquire(p);await prepare(p);await pinnedProofParser(p);
    const evaluator=digest('offline attempt authority fixture'), identity='offline fixture input', discoveryVersion=versionFrom(identity);
    function round():TargetBinding {
      const iteration=next(p), d=join(state,'runs',String(iteration),'discovery'), taskId=randomUUID(),targetId=digest(`witness ${iteration}`);
      mkdirSync(d,{mode:0o700});const selectionHash=store(d,'selection.json',{fixture:iteration,identity}), ordinal=iteration-1;
      const roundHash=store(d,'round.json',{H:P,M:P,P,tree,iteration,ordinal,evaluator,discoveryVersion});store(d,'selection.seal.json',{round:roundHash,selection:selectionHash});
      const name='scan-'+randomUUID();mkdirSync(join(d,name),{mode:0o700});const beforeHash=store(join(d,name),'inventory.json',{kind:'ledger fixture'});
      store(d,'scan.json',{name,selectionHash,inventoryHash:beforeHash});
      const offerHash=store(d,'offer.json',{iteration,ordinal,tree,evaluator,discoveryVersion,selectionHash,beforeHash,offered:[{id:targetId}],hooks:[{hook,module:mod,tests:[test]}]});
      const proposal={iteration,id:targetId,hook},returnHash=store(d,'generator-return.json',{taskId:randomUUID(),offerHash,value:proposal});
      store(d,'assignment.json',{proposal,offerHash,returnHash,task:{taskId}});
      return {H:P,M:P,P,iteration,evaluator,discoveryVersion,taskId,targetId,hook,offerHash,selectionHash};
    }
    let b=round(), controller=new AbortController(), signal=controller.signal;
    await assert.rejects(reserveTargetAttempt(p,{...b,targetId:digest('not offered')},files,signal),/fabricated/);
    await assert.rejects(reserveTargetAttempt(p,{...b,taskId:'foreign'},files,signal),/fabricated/);
    await assert.rejects(reserveTargetAttempt(p,b,[...files,other],signal),/edit grant/);
    // Neither a mutable worktree nor an edit tool is available to the generator.
    const ro=await proofWorkspace(repo,P,[],()=>true,signal), reader=recoveryTools(()=>ro,true);
    assert.deepEqual(reader.map(t=>t.name),['read_proof']);writeFileSync(join(repo,mod),'worktree bytes are not authority');
    try {const response=await reader[0]!.execute('immutable',{path:mod});assert.ok(JSON.stringify(response.content).includes('let recognize'));}
    finally {writeFileSync(join(repo,mod),src);}
    const a=await reserveTargetAttempt(p,b,files,signal);assert.equal(a.k,1);assert.equal(a.dir,join(state,'runs','1','attempts','1'));
    assert.equal(git(a.workspace,'rev-parse','HEAD'),P);assert.equal(git(a.workspace,'remote'),'');assert.equal(git(a.workspace,'for-each-ref'),'');
    const grant=await targetWorkspace(a,()=>true,signal),tools=recoveryTools(()=>grant),edit=tools.find(t=>t.name==='edit_proof')!;
    await assert.rejects(reserveTargetAttempt(p,b,files,signal),/Concurrent/);
    await assert.rejects(edit.execute('foreign',{path:other,edits:[{oldText:control,newText:'changed'}]}),/outside permitted/);
    await edit.execute('edit',{path:mod,edits:[{oldText:src,newText:bad}]});assert.equal(readFileSync(join(a.workspace,mod),'utf8'),bad);
    await assert.rejects(captureTargetAttempt(p,a,signal,'Edited predicate'),/unreleased grant/);
    revokeTargetAttempt(a);await assert.rejects(edit.execute('late',{path:mod,edits:[]}),/No active proof/);
    const cap=await captureTargetAttempt(p,a,signal,'Edited predicate');assert.ok(cap.kind==='candidate');
    assert.equal(cap.files[mod]?.originalSha256,digest(src));assert.equal(cap.files[mod]?.candidateSha256,digest(bad));assert.notEqual(cap.tree,tree);assert.equal(digest(readFileSync(cap.patch)),cap.patchHash);
    await assert.rejects(captureTargetAttempt(p,a,signal,'second delivery'),/settlement/);
    const out=join(a.dir,'after'),cache=join(out,'fstar-cache');mkdirSync(out,{mode:0o700});mkdirSync(cache,{mode:0o700});
    const fstar=(file:string)=>spawnSync(tc.exe,['--cache_checked_modules','--cache_dir',cache,'--warn_error','@1..999','--smt',tc.z3,'--z3version',tc.version,basename(file)],{cwd:join(a.workspace,'fstar'),encoding:'utf8'});
    const dependency=fstar(other);assert.equal(dependency.status,0,dependency.stdout+dependency.stderr);
    const failed=fstar(mod),log=failed.stdout+failed.stderr;assert.ok(failed.status!==null && failed.status>0 && failed.status<128);assert.match(log,/Error \d+ at Z3Example\.fst/);assert.match(log,/failed to prove|post-condition/i);
    writeFileSync(join(out,'build.log'),log);writeFileSync(join(out,'build.json'),JSON.stringify({sha:P,tree:cap.tree,evaluator,exit_code:failed.status,build_log_sha256:digest(log)}));
    const reason='Pinned compiler rejected the broadened predicate';const rejected=await finishTargetAttempt(p,a,{status:'rejected',policyValid:true,reason,diagnostic:log,report:{exit:failed.status}},signal);
    assert.equal(rejected.afterOut,out);assert.equal(rejected.authorReportHash,digest('Edited predicate'));assert.ok(rejected.cacheHash);assert.equal(rejected.artifacts['after/build.log'],digest(log));
    await assert.rejects(finishTargetAttempt(p,a,{status:'rejected',policyValid:true,reason,report:null},signal),/No live/);
    // A corrupted cache cannot be a shortcut to another paid edit. Keep the failed reservation untouched.
    const checked=join(cache,basename(other)+'.checked'),valid=readFileSync(checked);appendFileSync(checked,'not the sealed cache');
    await assert.rejects(reserveTargetAttempt(p,b,files,signal),/cache changed/);writeFileSync(checked,valid);
    const invalid=await reserveTargetAttempt(p,b,files,signal);assert.equal(invalid.k,2);assert.equal(invalid.cache,cache);assert.equal(readFileSync(join(invalid.workspace,mod),'utf8'),bad);
    await targetWorkspace(invalid,()=>true,signal);writeFileSync(join(invalid.workspace,other),control+'let unrelated = true\n');revokeTargetAttempt(invalid);
    const denied=await captureTargetAttempt(p,invalid,signal,'An outside module also changed');assert.ok(denied.kind==='rejected');assert.equal(denied.result.policyValid,false);assert.equal(denied.result.afterOut,null);
    const partial=await reserveTargetAttempt(p,b,files,signal);assert.equal(partial.k,3);assert.equal(readFileSync(join(partial.workspace,other),'utf8'),control);assert.equal(readFileSync(join(partial.workspace,mod),'utf8'),bad);
    const interrupted=await targetWorkspace(partial,()=>true,signal);writeFileSync(join(partial.workspace,mod),bad+'// incomplete\n');controller.abort();assert.equal(interrupted.active(),false);revokeTargetAttempt(partial);
    release();release=acquire(p);controller=new AbortController();signal=controller.signal;
    assert.equal((await targetLedger(p,b,signal)).count,3);const resumed=await reserveTargetAttempt(p,b,files,signal);assert.equal(resumed.k,4);assert.equal(readFileSync(join(resumed.workspace,mod),'utf8'),bad);assert.match(readFileSync(join(partial.workspace,mod),'utf8'),/incomplete/);
    await targetWorkspace(resumed,()=>true,signal);revokeTargetAttempt(resumed);const repeated=await captureTargetAttempt(p,resumed,signal,'Same candidate');assert.ok(repeated.kind==='exhausted');assert.match(repeated.reason,/attempt 1/);
    assert.equal(existsSync(join(resumed.dir,'after')),false);assert.equal((await targetLedger(p,b,signal)).status,'exhausted');await assert.rejects(reserveTargetAttempt(p,b,files,signal),/exhausted/);
    chmodSync(cap.patch,0o600);appendFileSync(cap.patch,' ');chmodSync(cap.patch,0o400);await assert.rejects(targetLedger(p,b,signal),/changed|Changed/);
    b=round();const noEdit=await reserveTargetAttempt(p,b,files,signal);await targetWorkspace(noEdit,()=>true,signal);revokeTargetAttempt(noEdit);assert.equal((await captureTargetAttempt(p,noEdit,signal,'Inspected only')).kind,'exhausted');assert.equal(readFileSync(join(noEdit.dir,'attempt.patch'),'utf8'),'');
    b=round();const infeasible=await reserveTargetAttempt(p,b,files,signal);await targetWorkspace(infeasible,()=>true,signal);writeFileSync(join(infeasible.workspace,other),control+'// outside\n');revokeTargetAttempt(infeasible);
    const stopped=await captureTargetAttempt(p,infeasible,signal,'INFEASIBLE: the needed native rule is outside this hook');assert.ok(stopped.kind==='exhausted');assert.match(stopped.reason,/infeasibility/);assert.ok(stopped.result.files[other]);
    b=round();const corrupt=new AbortController(),tainted=await reserveTargetAttempt(p,b,files,corrupt.signal);await targetWorkspace(tainted,()=>true,corrupt.signal);
    git(tainted.workspace,'update-index','--assume-unchanged',mod);revokeTargetAttempt(tainted);await assert.rejects(captureTargetAttempt(p,tainted,corrupt.signal,'Done'),/Git metadata changed/);corrupt.abort();
    await assert.rejects(reserveTargetAttempt(p,b,files,signal),/integrity conflict/);
    b=round();for(let i=1;i<=99;++i){const c=new AbortController();const interrupted=await reserveTargetAttempt(p,b,files,c.signal);assert.equal(interrupted.k,i);c.abort();}
    assert.equal((await targetLedger(p,b,signal)).status,'exhausted');await assert.rejects(reserveTargetAttempt(p,b,files,signal),/exhausted/);
  } finally {
    release?.();const w=join(state,'worktree');if(existsSync(w))execFileSync('/usr/bin/btrfs',['subvolume','delete',w],{stdio:'pipe'});rmSync(base,{recursive:true,force:true});
  }
}
