import assert from 'node:assert/strict';
import { chmod, link, mkdir, readFile, readdir, unlink, writeFile } from 'node:fs/promises';
import { join } from 'node:path';
import { checkoutTestedTree, failedBuildEvidence, forkPaths, validatePatch } from './evaluation.ts';
import { branchName, digest, type Parent, type Publisher } from './publication.ts';
import { publicationFixture } from './publication.check.ts';
import { authenticateFailure, readFailure } from './recovery.ts';
import type { Paths } from './state.ts';

// A replay tests retained-evidence validation, not current compiler success or authority to publish.
async function checkRed(p:Paths,pub:Publisher,t:Parent) {
  const review='803df8055301cf5e65a3a05a2402a5da678652dd', module='Z3BvFreshModel.fst', file=`fstar/${module}`;
  const harness=await pub.git(['cat-file','blob',`${review}:fstar/tools/run_checker_regressions.py`]);
  const identity={policy:'upstream-pr-v1',parent:t.P,upstream:t.M,protectedCommit:review,harnessBlob:'da9f7dd490044153ce00d56f16509899fe9b8de6',
    harnessSha256:digest(harness),fstarSha256:'360741f618a1882b3bb6273afc98e7d564b76448c7a96b00d60c71c0d3abb46a',fstar:'F* 2026.10.25\n'};
  const evaluator=digest(JSON.stringify(identity)),base=join(p.state,'baseline',t.P,evaluator),out=join(base,'attempt-red');
  await mkdir(out,{recursive:true,mode:0o700});
  const tree=await pub.text(['rev-parse',`${t.P}^{tree}`]); await checkoutTestedTree(p,out,{sha:t.P,tree});
  const {modules,tests}=JSON.parse(await pub.text(['cat-file','blob',`${t.P}:fstar/tools/checker_modules.json`]));
  const source=await readFile(join(out,'source',file),'utf8'),line=source.split('\n').findIndex(s=>s.includes('if f <> g then lemma_symbol_member rest f'))+1;
  assert.ok(line>0);const name='Z3BvFreshModel.lemma_symbol_member';
  const log=`Verifying ${module}\n* Error 19 at ${module}(${line},1-${line},2):\n  - Failed to prove: fixture goal\n${name}, profiled FStarC.TypeChecker.Tc.process_one_decl:\t55 ms\n| F* verification failed: ${module}\n`;
  const selected=[...modules,...tests],scope={source_sha:t.P,backend:'ocaml',mode:'full',native_tests:true,fstar:identity.fstar.trim(),selected_count:selected.length,selected_modules:selected,registered_not_selected:[]};
  const build={sha:t.P,source_sha:t.P,tree,evaluator,exit_code:1,build_log_sha256:digest(log)};
  const save=(file:string,obj:unknown)=>writeFile(join(out,file),JSON.stringify(obj)+'\n');
  await Promise.all([save('build.json',build),save('evaluator.json',identity),save('scope-ocaml.json',scope),writeFile(join(out,'build.log'),log),writeFile(join(out,'run_checker_regressions.py'),harness)]);
  const read=()=>readFailure(pub,out,t.P,t.M,evaluator);
  assert.equal((await read()).name,name);
  assert.ok(!(await readdir(out)).includes('failed-build.json'),'historical diagnosis must not mint a current seal');
  await assert.rejects(authenticateFailure(p,pub,t,out),/failed-build.json/);
  const red=await failedBuildEvidence(out,t.P,tree,t.M,evaluator,true);assert.ok(red);
  assert.deepEqual(Object.keys(JSON.parse(red.inventory)).sort(),['build.json','build.log','evaluator.json','run_checker_regressions.py','scope-ocaml.json',`source/${file}`]);
  await writeFile(join(out,'failed-build.json'),red.inventory,{flag:'wx',mode:0o400});
  assert.equal((await read()).file,file);
  await assert.rejects(authenticateFailure(p,pub,t,out)); // Fixture evaluator is historical; local corpus is empty.
  for(const green of [join(base,'complete.json'),join(out,'evidence.json'),join(out,'proofs.exit.json')]) {
    await writeFile(green,'{}');await assert.rejects(read);await unlink(green);
  }
  await save('scope-ocaml.json',{...scope,native_tests:false});await assert.rejects(read,/incomplete native verification scope/);await save('scope-ocaml.json',scope);
  await writeFile(join(out,'build.log'),log+'changed\n');await assert.rejects(read,/log or pinned regression harness changed/);await writeFile(join(out,'build.log'),log);
  await save('build.json',{...build,exit_code:0});await assert.rejects(read,/not a failed native build/);await save('build.json',build);
  const old=join(out,'source',file);await writeFile(old,source+'\n');await assert.rejects(read,/unchanged tested source/);await writeFile(old,source);
  const hard=join(out,'extra');await link(join(out,'build.log'),hard);await assert.rejects(read,/unexpected private file/);await unlink(hard);
  await assert.rejects(readFailure(pub,out,t.P,t.M,'0'.repeat(64)),/evaluator directory changed/);
  await assert.rejects(readFailure(pub,join(out,'..','misplaced'),t.P,t.M,evaluator),/outside private baseline/);
  assert.equal((await read()).line,line);
}

export async function checkBranchPolicy() {
  const f=await publicationFixture(true,true),file='fstar/Z3BvFreshTests.fst';
  try {
    const {pub,git,repo,author}=f;
    await chmod(repo,0o700);await mkdir(f.p.state,{mode:0o700});
    git(author,'switch',branchName);
    const original=await readFile(join(author,file),'utf8'), fixed=original.replace('= assert_norm (extension_holds 1','= assert (1 == 1);\n    assert_norm (extension_holds 1');
    assert.notEqual(fixed,original);await writeFile(join(author,file),fixed);git(author,'commit','-qam','Keep the assertion and prepend a proof step');
    const h=git(author,'rev-parse','HEAD');git(author,'push',f.fork,`HEAD:refs/heads/${branchName}`);git(author,'switch','master');
    await pub.git(['fetch','--no-tags',f.fork,h]);await pub.git(['switch','--detach',h]);
    const b=await pub.initialize(h), t={H:h,M:b.upstream,P:b.seed};
    const p={...f.p,base:b.seed,reviewedUpstream:b.upstream,worktree:repo,fstarExe:process.env.FSTAR_EXE??f.p.fstarExe};
    const fp=await forkPaths(p,pub,t);
    await validatePatch(fp,t.P,repo);
    await assert.rejects(validatePatch(p,t.P,repo),/original test changed/); // Ordinary v1/PR gets no exception.
    await assert.rejects(forkPaths(p,pub,{...t,H:t.P}),/stale fork binding/);
    await checkRed(fp,pub,t);
    await f.advance('another-trunk-file','move\n');const next=await pub.parent(h),nextPaths=await forkPaths(p,pub,next);
    assert.notEqual(next.P,t.P);await validatePatch(nextPaths,next.P,repo);
    await assert.rejects(validatePatch(fp,next.P,repo),/differ from retained parent/);
    await writeFile(join(repo,file),original);git(repo,'add','--',file);
    const tree=git(repo,'write-tree');
    await assert.rejects(validatePatch(nextPaths,next.P,repo,{base:next.P,tree,files:new Set([file])}),/Keep the original test body/);
    git(repo,'restore','--source=HEAD','--staged','--worktree','--',file);
    await chmod(join(repo,file),0o755);git(repo,'add','--',file);await assert.rejects(validatePatch(nextPaths,next.P,repo),/non-regular|mode changed/);
    assert.deepEqual([f.calls.reads,f.calls.writes],[0,0]);assert.equal(f.head(),h);
  } finally {await f.close();}
}
if(import.meta.main)await checkBranchPolicy();
