import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { appendFile, chmod, mkdir, mkdtemp, readFile, realpath, rm, symlink, unlink, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { dirname, isAbsolute, join, resolve } from 'node:path';
import { beginRecovery, ensureNoRecovery, type Recovery } from './recovery.ts';
import { checkParentHelperNames, checkProofBodies, nextRecovery, prepareRecovery, recoveryBuildDiagnostic, recoveryLemma, verifyRecovery } from './recovery-verify.ts';
import { checkRecoveryRule } from './recovery-rule.check.ts';
import { digest } from './publication.ts';
import { paths } from './state.ts';

export async function fixtureToolchain() {
  const exe = process.env.FSTAR_EXE;
  assert.ok(exe && isAbsolute(exe), 'Proof fixtures require the absolute pinned FSTAR_EXE');
  assert.equal(execFileSync('/usr/bin/sha256sum',[exe],{encoding:'utf8'}).split(' ')[0],'360741f618a1882b3bb6273afc98e7d564b76448c7a96b00d60c71c0d3abb46a');
  const z3 = await realpath(resolve(import.meta.dir,'../../../build/z3'));
  const cache = await readFile(join(dirname(z3),'CMakeCache.txt'),'utf8');
  assert.ok(cache.split('\n').includes(`CMAKE_HOME_DIRECTORY:INTERNAL=${resolve(import.meta.dir,'../..')}`),'fixture requires the checkout-built solver');
  const version = /\bZ3 version (\d+\.\d+\.\d+)\b/.exec(execFileSync(z3,['-version'],{encoding:'utf8'}))?.[1];
  assert.ok(version);
  return {exe,z3,version};
}

export async function checkRecoveryProof() {
  const toolchain = await fixtureToolchain();
  await checkRecoveryRule(toolchain);
  assert.equal(recoveryBuildDiagnostic('* Error 19 at Z3TypedRootTests.fst(677,2-677,12):\n- Failed to prove: x == y\nThe SMT query timed out\nZ3TypedRootTests.plus_zero_is_identity, profiled FStarC.TypeChecker.Tc.process_one_decl:\n'),
    'F* Error 19 at fstar/Z3TypedRootTests.fst:677 in Z3TypedRootTests.plus_zero_is_identity; failed to prove: x == y (SMT query timed out)');
  const file='fstar/Z3Repair.fst',name='Z3Repair.step',helper='fstar/Z3Helper.fst',test='fstar/Z3OriginalTests.fst';
  const source=`module Z3Repair
let quoted = "let bogus : Lemma True = admit (); (*"
(* "some text" (* let step = () *) with Unicode: λ *)
let ordinary (x:nat) = x + 1
let rec step (x:nat) : Lemma (x >= 0) (decreases x) =
  if x = 0 then () else sibling (x - 1)
and sibling (x:nat) : Lemma (x >= 0) (decreases x) =
  if x = 0 then () else step (x - 1)
let last = false
open FStar.List.Tot
let unmodified = length [1;2]
let public_step = 0
`,ln=6;
  const other='module Z3Helper\nlet pos (x:nat) : Lemma (x >= 0) = ()\nlet compute (x:int) : int = x\n';
  const testBody='assert_norm (1 + 1 == 2);\n  assert (2 > 0)';
  const originalTest=`module Z3OriginalTests\nlet check () : Lemma True =\n  ${testBody}\n`;
  const editedTest=originalTest.replace(testBody,'(assert (0 == 0));\n  assert (1 > 0);\n  '+testBody);
  const helperDecl='private let helper_step (x:nat) : Lemma (x >= 0) = ()\n';
  const publicDecl="let rec public_step' (x:nat) : Lemma (x >= 0) (decreases x) = if x = 0 then helper_step x else public_step' (x - 1)\n";
  const inserted=source.replace('let rec step','(* Document λ (* and nested trivia *) *)\n'+helperDecl+publicDecl+'let rec step');
  const edited=inserted.replace('else sibling (x - 1)','else\n    let smaller : nat = x - 1 in\n    helper_step smaller;\n    assert (smaller < x);\n    sibling smaller')
    .replace('else step (x - 1)','else\n    let n = x - 1 in\n    step n');
  const otherEdit=other.replace('= ()','= let self = x in\n  assert (self >= 0)');
  assert.equal(recoveryLemma(source,file,name,ln),source.split('\n').slice(4,6).join('\n'));
  const dir=await mkdtemp(join(process.env.PULSE_CHECK_TMPDIR??tmpdir(),'pulse-proof-workspace-'));
  const git=(cwd:string,...args:string[])=>execFileSync('/usr/bin/git',['-c','core.hooksPath=/dev/null','-c','user.name=Proof fixture','-c','user.email=fixture@localhost',...args],
    {cwd,env:{PATH:'/usr/bin:/bin',GIT_CONFIG_NOSYSTEM:'1',GIT_CONFIG_GLOBAL:'/dev/null'},encoding:'utf8'}).trimEnd();
  try{
    const repo=join(dir,'publisher'),failed=join(dir,'failed');await mkdir(join(repo,'fstar/tools'),{recursive:true});
    await mkdir(failed);await writeFile(join(failed,'build.log'),'preserved');
    await writeFile(join(repo,file),source);await writeFile(join(repo,helper),other);await writeFile(join(repo,test),originalTest);
    await writeFile(join(repo,'fstar/tools/checker_modules.json'),JSON.stringify({modules:['Z3Repair.fst','Z3Helper.fst'],tests:['Z3OriginalTests.fst'],cherry_modules:[]}));
    await writeFile(join(repo,'.gitignore'),'*.private\n');
    git(repo,'init','-q','--template=');git(repo,'add','.');git(repo,'commit','-qm','Proof fixture');const P=git(repo,'rev-parse','HEAD'),evaluator='a'.repeat(64);
    git(repo,'update-ref',`refs/pulse/parents/${P}/${P}`,P);
    let attempt=0;
    async function fixture(){
      const state=join(dir,`private-${++attempt}`),p={...paths(),repo,state,reviewedUpstream:P};
      const r:Recovery={pr:1,H:P,M:P,P,evaluator,out:failed,dir:join(state,'proof-recovery',P,P,P,'direct-edit',evaluator),
        file,name,line:ln,source:recoveryLemma(source,file,name,ln),diagnostic:'Failed to prove: x >= 0'};
      await beginRecovery(r);await assert.rejects(ensureNoRecovery(p,r),/Pending private proof review/);
      await assert.rejects(verifyRecovery(p,r),/not prepared/);
      await assert.rejects(prepareRecovery(p,{...r,source:'foreign'}),/reservation/);
      await assert.rejects(prepareRecovery(p,{...r,dir:failed}),/Unbound/);
      await prepareRecovery(p,r);await assert.rejects(prepareRecovery(p,r),/already used/);
      return {r,p,w:join(r.dir,'candidate')};
    }
    const rejects: [RegExp,(w:string)=>unknown][]=[
      [/No proof files edited/,()=>{}],
      [/untracked or ignored/,w=>writeFile(join(w,'cache.private'),'ignored is still foreign')],
      [/Missing original proof declaration/,w=>writeFile(join(w,test),'module Z3OriginalTests\n')],
      [/original test body/,w=>writeFile(join(w,test),originalTest.replace('1 + 1 == 2','True'))],
      [/original test body/,w=>writeFile(join(w,test),originalTest.replace(testBody,'if true then () else '+testBody))],
      [/original test body/,w=>writeFile(join(w,test),originalTest.replace(testBody,'(assert True); // '+testBody))],
      [/already appears in immutable proof sources/,w=>writeFile(join(w,file),source+'\nlet check () : Lemma True = ()\n')],
      [/registered F\* proof modules/,w=>appendFile(join(w,'fstar/tools/checker_modules.json'),'\n')],
      [/nonregular/,async w=>{await unlink(join(w,file));await symlink(join(repo,file),join(w,file));}],
      [/Changed mode/,w=>chmod(join(w,file),0o700)],
      [/Git metadata changed/,w=>git(w,'switch','-c','other')],
      [/Git metadata changed/,w=>git(w,'remote','add','escape',repo)],
      [/Git metadata changed/,w=>git(w,'update-index','--assume-unchanged',file)],
      [/Git metadata changed/,async w=>{await writeFile(join(w,file),edited);git(w,'add','--',file);}],
    ];
    for(const [pattern,mutate] of rejects){
      const {w,r,p}=await fixture();await mutate(w);
      const result=await verifyRecovery(p,r);assert.equal(result.status,'rejected');assert.equal(result.ciPass,false);assert.equal(result.tested,0);
      const stored=JSON.parse(await readFile(join(r.dir,'result.json'),'utf8'));assert.match(stored.detail,pattern);
      const live=new AbortController().signal;
      await assert.rejects(nextRecovery(p,r,{...result},live),/No matching live/);
      if(stored.detail==='No proof files edited'){
        await assert.rejects(nextRecovery(p,r,result,AbortSignal.abort(new Error('cancelled'))),/cancelled/);
        await assert.rejects(nextRecovery(p,{...r,source:'stale'},result,live),/reservation/);
        await appendFile(join(r.dir,'result.json'),' ');
        await assert.rejects(nextRecovery(p,r,result,live),/rejection record changed/);
      }else if(result.patch){
        await appendFile(result.patch,'\n');
        await assert.rejects(nextRecovery(p,r,result,live),/Rejected patch changed/);
      }else if(stored.detail.startsWith('Recovery Git metadata changed')){
        await assert.rejects(nextRecovery(p,r,result,live),/No matching live/);
      }
      await assert.rejects(verifyRecovery(p,r),/already used/);assert.equal(await readFile(join(failed,'build.log'),'utf8'),'preserved');
    }
    const {w,r,p}=await fixture();await writeFile(join(w,file),edited);await writeFile(join(w,helper),otherEdit);
    await writeFile(join(w,test),editedTest);
    {
      const parser={...p,worktree:w},cache=join(dir,'checked-fixture');await mkdir(cache);
      const args=['--warn_error','@1..999','--cache_dir',cache,'--smt',toolchain.z3,'--z3version',toolchain.version];
      const cwd=join(w,'fstar');
      for(const candidate of [inserted,edited]){
        await writeFile(join(w,file),candidate);
        const names=await checkProofBodies(parser,file,source,candidate);
        assert.deepEqual(names,['helper_step',"public_step'"]);await checkParentHelperNames(repo,P,names);
        execFileSync(p.fstarExe,[...args,'Z3Repair.fst'],{cwd,stdio:'pipe'});
      }
      assert.deepEqual(await checkProofBodies(parser,helper,other,otherEdit),[]);
      execFileSync(p.fstarExe,[...args,'Z3Helper.fst'],{cwd,stdio:'pipe'});
      assert.deepEqual(await checkProofBodies(parser,test,originalTest,editedTest,undefined,true),[]);
      execFileSync(p.fstarExe,[...args,'Z3OriginalTests.fst'],{cwd,stdio:'pipe'});
      const impossible=source+'let impossible () : Lemma False = ()\n';
      assert.deepEqual(await checkProofBodies(parser,file,source,impossible),['impossible']);
      await writeFile(join(w,file),impossible);
      const unproved=spawnSync(p.fstarExe,[...args,'Z3Repair.fst'],{cwd,encoding:'utf8'});
      assert.ok(unproved.status!==null && unproved.status>0);
      const diagnostic=unproved.stdout+unproved.stderr;assert.match(diagnostic,/Error \d+ at Z3Repair\.fst/);assert.match(diagnostic,/False|failed to prove|post-condition/i);
      assert.deepEqual(await checkProofBodies(parser,file,source,source+helperDecl.replace(': Lemma',': FStar.Pervasives.Lemma')),['helper_step']);
      const qualified=source.replace('let rec step','(* A *)(* B *)\nprivate let rec step');
      const separated=qualified.replace('(* A *)',helperDecl+'(* A *)').replace('(* B *)','(* B *)\n'+publicDecl);
      assert.deepEqual(await checkProofBodies(parser,file,qualified,separated),['helper_step',"public_step'"]);
      await assert.rejects(checkProofBodies(parser,file,qualified,qualified.replace('private let rec step',helperDecl+'let rec step')));
      await assert.rejects(checkProofBodies(parser,file,qualified,qualified.replace('(* A *)','(* A *)(* not attached *)').replace('private let rec step',helperDecl+'private let rec step')));
      for(const bad of [
        source.replace('Lemma (x >= 0)','Lemma True'),source.replace('decreases x','decreases 0'),
        edited.replace('let last = false','let last = true'),edited.replace('x + 1','x - 1'),edited.replace('sibling smaller','admit ()'),
        edited.replace('sibling smaller','assert (smaller >= _); sibling smaller'),edited.replace('sibling smaller','assume (x > 0); sibling smaller'),
        edited.replace('sibling smaller','FStar.Unsafe.magic ()'),edited.replace('sibling smaller','sibling smaller\n#set-options "--lax"'),
        edited.replace('sibling smaller','sibling smaller and smuggled () : Lemma False = ()'),edited.replace('sibling smaller','sibling smaller\nlet extra = ()'),
        source.replace('else sibling','else (* comments alone do not fix a proof *) sibling'),
        ...[
          'assume val new_axiom : False','let new_computation () : Tot nat = 1',
          'let length () : Lemma True = ()', "let public_step () : Lemma True = ()",
          'noextract let unapproved () : Lemma True = ()', '[@@expect_failure] let unchecked_l () : Lemma False = ()',
          'let with_hole (v:_) : Lemma True = ()', 'let hole () : Lemma True = _',
          'let bad_type (v:int{admit ()}) : Lemma True = ()', 'let bad_proof () : Lemma False = FStar.Unsafe.magic ()',
          'let rec fresh_group () : Lemma True = () and extra_member () : Lemma True = ()',
          '#push-options "--lax"\n'+helperDecl+'#pop-options',helperDecl+helperDecl,
          helperDecl+'let extra = 0',helperDecl+'val extra : int',
        ].map(extra=>source+extra+'\n'),
        inserted.replace('(* "some text" (* let step = () *) with Unicode: λ *)',''),
        inserted.replace('let last = false\n',''),inserted.replace('and sibling','and moved'),
        inserted.replace(helperDecl,'[@@expect_failure]\n'+helperDecl),
        source.replace('let last = false\nopen FStar.List.Tot','open FStar.List.Tot\nlet last = false')+helperDecl,
        source.replace('(* "some text" (* let step = () *) with Unicode: λ *)','(* new *)\n'+helperDecl),
        edited.replace('sibling smaller','// IN F*: admit ()\n    sibling smaller'),
      ]){
        await assert.rejects(checkProofBodies(parser,file,source,bad),`Unexpectedly admitted: ${bad}`);
      }
      await writeFile(join(w,file),edited);
    }
    // This deliberately tiny real parent has neither the reviewed upstream ancestry nor a corpus.
    // Valid proof edits are captured but can never earn a verified result from this fixture.
    const result=await verifyRecovery(p,r),record=JSON.parse(await readFile(join(r.dir,'result.json'),'utf8'));
    assert.equal(result.status,'rejected');assert.equal(result.ciPass,false);assert.equal(record.files[file].candidateSha256,digest(edited));
    assert.equal(record.files[helper].originalSha256,digest(other));assert.equal(record.sourceSha256,digest(r.source));
    assert.equal(record.files[test].candidateSha256,digest(editedTest));
    assert.match(result.reason,/validating protected candidate/);
    const patch=await readFile(result.patch);assert.equal(record.patchSha256,digest(patch));assert.match(patch.toString(),/\+    let smaller : nat/);
    assert.equal(result.tree,git(w,'write-tree'));assert.equal(git(repo,'status','--porcelain'),'');assert.equal(git(repo,'rev-parse','HEAD'),P);
    assert.equal(await readFile(join(repo,file),'utf8'),source);assert.equal(await readFile(join(failed,'build.log'),'utf8'),'preserved');
  }finally{await rm(dir,{recursive:true,force:true});}
}
